# ELF の一般化 — axx の `-o` の仕組み

axx の `-o` は、**任意の CPU** 向けにリンクできる再配置可能オブジェクト（`ET_REL`
の `.o`）を書きます。ELF の組み立てに要る知識は 2 つに分かれ、それぞれ別の場所に
書きます。

- **機種に依存するもの** — リロケーション型、ELF クラス、RELA/REL、ELF ヘッダの
  欄、セクションヘッダの属性、命令語の中の欄の形、リロケーションの対や添え物、
  `r_info` の並び、加数の単位、セクショングループ、CFI の CIE の欄。これは
  **パターンファイル**に宣言します（2 節）。
- **プログラムに依存するもの** — シンボルの型・大きさ・束縛・可視性・共通
  シンボル、関数ごとの CFI（`.cfi_*`）。これは**ソースファイル**に宣言します
  （3 節、2.14 節）。

axx は 11 機種ぶんの組み込みの表を持っていますが、表はパターンファイルの宣言を
あらかじめ書いておいたものにすぎません。ELF を書くコードには機種番号で分かれる
処理が無く、表の項目はどれも宣言で書けます（5 節）。

実装は `axx.py`（Paxx）と `caxx.c`（Caxx）の両方にあり、同じ入力に対して
バイト単位で同じ ELF を出します。

---

## 1. 仕組み

`-o` の ELF は、次の 5 段で組み立てられます。

### 1.1 マシン記述を組む

`-m` の番号（無ければ `machine=`、それも無ければ 62）の組み込みの表を土台に、
パターンファイルの `.elf*` 宣言をかぶせて「実効表」を作ります。

- 同じ名前の型は宣言が表に勝ちます。表に無い型は宣言から加わります。
- `builtin=0` なら土台は空の表で、宣言だけが残ります。
- 宣言の綴り（型名）はパターンファイルを読み終えるまで綴りのまま置き、実効表を
  組むときに型番号へ解決します。使う側より後ろに宣言を書いても引けるのはこの
  ためです。
- 実効表は「(マシン番号, 宣言の世代番号)」を鍵にして覚えます。宣言が増える
  たびに世代番号が進むので、古い表が残ることはありません。

実効表が持つもの（宣言の欄の `mask=`・`encode=`・`extra=` は `.elftype` の行に、`diff=` は `.elf` と
`.elftype` のどちらにも、ほかの `名前=` は `.elf` の行に書きます）:

| 項目 | 中身 | 宣言 |
|---|---|---|
| 名前 | 診断に出す機種名 | `machine=` |
| クラス | ELF32 / ELF64 | `class=` |
| RELA / REL | 加数をどこに置くか | `rela=` |
| 型の表 | 名前 → 番号、番号 → 欄の幅、PC 相対の型の集合 | `.elftype` |
| 幅からの推定 | 欄の幅 → 既定の型 | `data=` |
| 外部参照の既定の型 | 型名の無い `.extern` の型 | `extern=` |
| DWARF の型 | `-g` の絶対参照の型 | `dwarf=` |
| PC 相対の推定 | 絶対型を PC 相対型に取り替えるか | `pcguess=` |
| 命令欄 | 型 → (マスク, オフセット, シフト, 補正) | `mask=` |
| 書き戻し関数 | 型 → 関数名（REL） | `encode=` |
| 添え物 | 型 → [(添える型, シンボルを持つか)] | `extra=` |
| ラベルの和と差 | 幅 → (足す型, 引く型)、型 → (足す型, 引く型) | `diff=` |
| `r_info` 関数 | 関数名 | `rinfo=` |
| 単位 | byte / word | `unit=` |
| CFI | CIE の欄、初期命令、レジスタ名 | `.elfcfi`、`.elfcfi::init`、`.elfcfi::reg` |

### 1.2 参照を追跡する

パス 2 で 1 行をアセンブルするとき、axx は「どの出力ワードがどのラベルから
来たか」を記録します。

- パターンの変数（`!t` など）がソースのオペランドを取り込むとき、その式が
  参照したラベルを変数に結び付けます。ラベルが 1 つならそのラベル、2 つ以上で
  `diff=` が宣言されていればラベルの和と差の候補、それ以外は「曖昧」です。
- 和と差の候補は、取り込んだ式の綴りを読んで各ラベルの符号を決めます。式が
  ラベル・数・`+`・`-`・括弧だけでできていて、どのラベルの係数も +1 か −1 なら
  和と差、そうでなければ曖昧です。括弧の前の `-` は中の符号を反転します。
  ラベルが 1 つでも符号が負なら、`diff=` があれば引く項だけの和と差、無ければ
  曖昧です。
- `binary_list` の要素を評価するとき、変数が使われたらその出力ワードの位置に
  ラベルを記録します。`.reloc::<変数>::<型>` の付いた変数なら、型と
  「オペランドの値 − ラベルの値」も一緒に記録します（命令欄のヒント）。
- 照合の試行が失敗したら、その試行で記録したものはすべて巻き戻します。

行の終わりに、同じラベルを指す連続したワードを 1 つの欄にまとめます。1 つの
ワードに別々のラベルが重なる欄は曖昧として捨てます。

### 1.3 型を決める

欄ごとに型を次の順で決めます（強い順）。

| 順位 | 決めるところ | 書き方 |
|---|---|---|
| 強 | ソースファイル | `.extern`／`.global`／`.EQU`／取り込み TSV の `::<型名>`、`.reloctype` |
| 中 | パターンファイル | `.reloc::<変数>::<型名>` |
| 弱 | 既定 | 欄のバイト幅からの推定（`data=`、実効表） |

- 型名を書かない `.extern ext` の既定の型（`extern=`）は「ソースファイル」に
  当たりません。`.reloc` が決めた型は上書きされず、既定の型は `.reloc` の無い
  参照（データなど）にだけ使われます。
- ソースの型が `.reloc` の型に勝っても、`.reloc` が教える「値は命令語のビット欄に
  入っている」という知識と加数の求め方はそのまま使われ、型番号だけが差し替わり
  ます。
- 幅から推定した型が PC 相対なのに、欄の値がラベルの値そのものなら、同じ幅の
  絶対型に取り替えます。逆に `pcguess=1` の機種では、推定した型が絶対型で
  欄の値がラベルの値と違えば、同じ幅の PC 相対型に取り替えます。取り替え先は
  実効表の型を宣言順に見て、同じ幅・逆の PC 相対性の最初の型です。
- 型が決まらない欄にはリロケーションを出しません（`-d` で報告します）。

### 1.4 加数を求める

加数はまずワードで求め、`unit=` の単位に直します（`byte` なら 1 ワードの
バイト数を掛け、`word` ならそのまま）。

| 欄の種類 | 加数 | 欄の中身（RELA） |
|---|---|---|
| データ（絶対型） | 欄の値 − ラベルの値 | 欄の値のまま |
| データ（PC 相対型） | 欄の値 − ラベルの値 ＋ 欄の位置（セクション先頭から） | 欄の値のまま |
| 命令欄（`mask=` の型） | オペランドの値 − ラベルの値 ＋ 補正 | マスクのビットを 0 |
| ラベルの和と差（`diff=`、幅） | 最初の足す型: 定数部、ほか: 0 | 0 |
| ラベルの和と差（`diff=`、型） | 同上（定数部はオペランドの値 − 和と差） | `mask=` があればマスクのビットを 0、無ければ組み立てた値のまま |

欄の値は、欄のワード列を対象のバイト順で 1 つの整数に読み、欄の幅で符号を
付けたものです。

### 1.5 書き出す

セクション、シンボル表、リロケーション、（`-g` なら）DWARF を組んで書きます。

- **セクション** — 属性は名前の規則（`.text` は実行、`.data`・`.bss` は書き込み、
  `.bss` は `SHT_NOBITS`、それ以外は割り当てのみ）に `.elfsection` が勝ちます。
  `sh_link` / `sh_info` は `link=` / `info=` から。ファイル内の位置は `sh_addralign`
  （16 を下限）に合わせます。
- **セクショングループ** — `.elfgroup` のグループはセクションヘッダ表の先頭
  （メンバーより前）に置き、メンバーとそのリロケーションセクションに
  `SHF_GROUP` を立てます。
- **シンボル表** — セクションシンボル、局所シンボル、外部参照、公開シンボルの
  順。値はセクション先頭からの位置で、単位は `unit=` に従います。型・大きさ・
  束縛・可視性はソースの宣言（3 節）から。
- **リロケーション** — 項目ごとに、`extra=` の添え物を同じ位置に続けます。
  RELA なら加数を項目に書きます。REL なら加数を欄へ書き戻します。書き戻しは
  `encode=` の関数、無ければ `mask=`・`shift=`、無ければ欄の幅ぶんの
  整数として。同じ位置に複数の項目があるときは最初の項目だけが書き戻します。
- **`r_info`** — `rinfo=` の関数、無ければ ELF の決まりの形
  （ELF64 は `(シンボル << 32) | 型`、ELF32 は `(シンボル << 8) | 型`）。
- **DWARF** — `.debug_info` / `.debug_abbrev` / `.debug_line` と、その
  リロケーション（`dwarf=` の型、`r_info` は同じ規則）。
- **CFI** — ソースの `.cfi_*` から `.eh_frame` と `.rela.eh_frame`（2.14 節）。
  リンカ緩和の機種では、表が使う局所シンボル `.Lcfi<n>` を局所シンボルの後ろに
  置きます。
- **セクションの数** — 節番号が `SHN_LORESERVE`（0xff00）以上のセクションが
  あれば、`e_shnum` / `e_shstrndx` を 0 番目のセクションヘッダに置き、シンボルの
  節番号を `.symtab_shndx`（`SHT_SYMTAB_SHNDX`）に書きます（`st_shndx` は
  `SHN_XINDEX`）。セクションの数に上限はありません。

---

## 2. 宣言（パターンファイル）

ELF の記述は 5 つの宣言で書けます。1 つの型の性質は、その型の行に並べます。

| 宣言 | 書くもの |
|---|---|
| `.elf::<名前=値> ...` | 機種全体の設定 |
| `.elftype::<名前>::<番号>[::<幅>][::<性質> ...]` | リロケーション型と、その性質の全部 |
| `.elfsection::<名前>::<名前=値> ...` | セクションヘッダの属性 |
| `.elfgroup::<名前>::<署名>::<フラグ>::<メンバー>[,...]` | セクショングループ |
| `.elfcfi::...`、`.elfcfi::init::<命令>`、`.elfcfi::reg::<レジスタ=番号> ...` | CFI の CIE の欄、初期命令、レジスタ名 |

```
.elf::machine=21 name=PowerPC64 class=64 pcguess=1 data=,addr16,addr32,addr64
.elftype::addr16::3::2::mask=0xffff offset=2
.elftype::addr32::1::4
.elftype::addr64::38::8
.elftype::rel24::10::4::pc mask=0x03fffffc shift=2 resolve
.elfsection::.text::flags=6 type=1 align=64
```

**`.elf` の名前。** 1 行にいくつ並べても、何行に分けても構いません。

| 名前 | 書くもの | 1 項目の宣言 |
|---|---|---|
| `machine=` `name=` | `e_machine` の番号と、診断に出す名前（`name=` は `machine=` と同じ行に書く） | `.elfmachine` |
| `class=` `rela=` | `32` / `64`、`1` / `0` | `.elfclass` `.elfrela` |
| `data=<1>,<2>,<4>,<8>` | 幅 1・2・4・8 バイトのデータの既定の型。空の項目は何も変えず、`0` は「型が無い」 | `.elfwidth` |
| `data<n>=` | 幅 n（1〜8）の既定の型 | `.elfwidth::<n>` |
| `extern=` `dwarf=` | 型名の無い `.extern` の型、`-g` の絶対参照の型 | `.elfextern` `.elfdwarf` |
| `diff<n>=<足す型>,<引く型>` | 幅 n のラベルの和と差 | `.elfdiff::<n>` |
| `flags=` `type=` `version=` `entry=` `osabi=` `abiversion=` | ELF ヘッダの欄 | `.elfheader` |
| `pcguess=` `relax=` `builtin=` `unit=` `rinfo=` | それぞれの設定 | `.elfpcguess` `.elfrelax` `.elfbuiltin` `.elfunit` `.elfrinfo` |

`class=` と同じ行の `data=`（`data4=` / `data8=`）がクラスの幅（32 なら 4、64 なら 8 バイト）の
型を決めていれば、その型が `extern=` と `dwarf=` の既定になります。違う型にするときだけ書きます。

**`.elftype` の性質。**

| 性質 | 書くもの | 1 項目の宣言 |
|---|---|---|
| `pc` | PC 相対の型 | `.elftype` の第 5 欄の 1 |
| `mask=` `offset=` `shift=` `bias=` | 命令語の中の欄（後の 3 つは `mask=` と一緒に書く。省略時 0） | `.elffield` |
| `resolve` | 同じセクションの局所ラベルへの参照を axx が解決する | `.elfresolve` |
| `anchor` | 行の最初のリロケーションの位置の局所シンボルを指す | `.elfanchor` |
| `encode=<関数>[,1]` | 欄へ書き戻す関数 | `.elfencode` |
| `extra=<添える型>[,1]` | 添えるリロケーション（いくつでも） | `.elfextra` |
| `diff=<足す型>,<引く型>` | この型の欄のラベルの和と差 | `.elfdiff` |
| `unaligned=<型>` | 境界に合わない位置で代わりに使う型 | `.elfunaligned` |

番号を書かずに `.elftype::<型>::<性質> ...` とすると、組み込みの表や前の行にある型へ性質だけを
足します（`.elftype::call26::mask=0x3ffffff shift=2 resolve`。`pc` は番号のある行にだけ書けます）。

**`.elfsection` の名前**は `flags=` `type=` `align=` `entsize=` と、`.elflink` にあたる `link=` `info=` です。

**書き方の決まり。** 並びは空白で区切り、`=` の前後と値の中に空白は置きません。空白のある値は
`name="My CPU"` のように `"` で囲みます。名前の大小は区別しません。知らない名前や置き場所の違う
性質は誤りです（*.elftype: unknown or misplaced attribute 'frob'.*）。

**1 項目ずつの宣言。** まとめ書きは、パターンファイルを読むときに下の表の 1 項目 1 行の宣言へ
開かれます。意味はまったく同じで、下の表の宣言もそのまま書け、混ぜても構いません。同じ項目は
後に書いた方が勝ちます。この先の説明と例はまとめ書きの名前で
書き、見出しの括弧に 1 項目の宣言の名前を添えます。

| 宣言 | 決めるもの |
|---|---|
| `.elfmachine::<番号>[::<名前>]` | `e_machine` の番号（と診断に出す名前） |
| `.elfclass::<32>` / `<64>` | ELF クラス |
| `.elfrela::<1>` / `<0>` | RELA（1、`rela`）か REL（0、`rel`）か |
| `.elftype::<名前>::<番号>[::<幅>[::<PC相対>]]` | リロケーション型 |
| `.elfwidth::<バイト幅>::<型>` | その幅の参照に使う既定の型 |
| `.elfextern::<型>` | `.extern` が型名を書かなかったときの既定の型 |
| `.elfdwarf::<型>` | `-g` の DWARF が書く絶対参照の型 |
| `.elfpcguess::<0>` / `<1>` | 幅から推定した絶対型を PC 相対型に取り替えるか |
| `.elfunaligned::<型>::<代わりの型>` | データの欄がその幅の境界に合わないとき、代わりに使う型 |
| `.elfheader::<欄名>::<値>` | ELF ヘッダの欄 |
| `.elfsection::<名前>::<sh_flags>[::<sh_type>[::<整列>[::<要素長>]]]` | セクションヘッダの属性 |
| `.elflink::<セクション>::<sh_link>[::<sh_info>]` | セクションの `sh_link` / `sh_info` |
| `.elfgroup::<名前>::<署名>::<フラグ>::<メンバー>[,...]` | セクショングループ |
| `.elffield::<型>::<マスク>[::<オフセット>[::<シフト>[::<補正>]]]` | 命令フィールド型 |
| `.elfresolve::<型>` | この型の PC 相対の欄が同じセクションの局所ラベルを指すなら、axx が解決してリロケーションを出さない |
| `.elfanchor::<型>` | この型の追加の再配置は、行の最初のリロケーションの位置に置く局所シンボルを指す |
| `.elfencode::<型>::<関数>` | REL で加数を欄へ書き戻す関数 |
| `.elfextra::<型>::<添える型>[::<シンボル>]` | 同じ位置に添えるリロケーション |
| `.elfdiff::<幅または型>::<足す型>::<引く型>` | ラベルの和と差を足す型と引く型の組で出す |
| `.elfrelax::<0>` / `<1>` | リンカがコードを縮めうるか |
| `.elfrinfo::<関数>` | `r_info` を組む関数 |
| `.elfunit::<byte>` / `<word>` | 加数とシンボル値の単位 |
| `.elfbuiltin::<0>` / `<1>` | 組み込みの表を土台にするか |
| `.elfcfi::<戻り番地の列>::<コード整列>::<データ整列>[::<詰め>]` | CFI の CIE の欄 |
| `.elfcfiinit::<命令>` | CIE の初期命令 |
| `.elfcfireg::<名前>::<DWARF 番号>` | CFI の指令に書くレジスタ名 |

共通の決まり:

- どの宣言も、`-m` で選んだ組み込みの表に**重ねる差分**です（`builtin=0`
  を除く）。表にある機種なら、書いた分だけが差し替わります。
- `<型>` のところには、`.elftype` で決めた名前・組み込みの名前・型番号（10 進、
  `0x` 付き 16 進）のどれでも書けます。名前の大小は区別しません。
- 宣言はどこに書いても構いません。パターンファイルを読み終えた時点でそろえられ
  ます。
- 数の欄は定数式で書けます。

### 2.1 `.elftype` — リロケーション型

```
.elftype::abs16::2::2          /* 型番号 2、欄は 2 バイト          */
.elftype::pcrel16::4::2::pc  /* 型番号 4、2 バイト、PC 相対 */
```

番号の次の欄がその型が書き換える欄のバイト幅（1〜8）で、`pc` を付けると PC 相対の
型です。加数の計算に欄の幅が要るので、`data=` や `extern=` から引かせる型、
命令欄の型には幅を書きます。番号は 1〜2147483647 です。3 つの型を 1 項目で持つ
複合型（MIPS64）は、3 バイトを詰めた番号で書けます（2.12 節）。

### 2.2 `data=` / `extern=` / `dwarf=`（`.elfwidth` / `.elfextern` / `.elfdwarf`）

```
.elf::data=abs8,abs16,abs32 extern=abs16 dwarf=abs32
.elf::data3=abs24              /* 3 バイトの欄 */
```

`data<n>=` の幅は 1〜8 のどれでも書けます。1 ワードが 8 ビットでない機種
（`.bits`）では参照の幅が 1 ワードのバイト数の倍数になり、8 ビット機でも 3 バイト
の欄を持つ ISA があるからです（`R_MN10300_24` など）。型に 0 と書くと「その幅には
型が無い」で、そういう参照にはリロケーションを出しません。

### 2.3 ELF ヘッダの欄（`.elfheader`）

```
.elf::flags=0x2a abiversion=1
```

| `.elf` の名前 | ELF ヘッダの欄 | 既定値 | 範囲 |
|---|---|---|---|
| `type` | `e_type` | 1（`ET_REL`） | 0〜0xFFFF |
| `flags` | `e_flags` | 0 | 0〜0xFFFFFFFF |
| `version` | `e_version` | 1（`EV_CURRENT`） | 0〜0xFFFFFFFF |
| `entry` | `e_entry` | 0 | 0〜0x7FFFFFFFFFFFFFFF |
| `osabi` | `e_ident[EI_OSABI]` | `--osabi` の値 | 0〜0xFF |
| `abiversion` | `e_ident[EI_ABIVERSION]` | 0 | 0〜0xFF |

機種固有の `e_flags`（ARM EABI の版数、RISC-V の ABI 印、MIPS の ISA など）を
出すための欄です。

### 2.4 `.elfsection` — セクションヘッダの属性

```
.elfsection::.vectors::flags=0x6                  /* ALLOC+EXECINSTR、型は既定のまま */
.elfsection::.noinit::flags=0x3 type=8            /* ALLOC+WRITE、SHT_NOBITS */
.elfsection::.note.axx::flags=0 type=7            /* 欄なし、SHT_NOTE、整列は 4 */
.elfsection::.vectors2::flags=0x6 type=1 align=2  /* 整列を明示して 2 */
.elfsection::.rodata.str1.1::flags=0x32 type=1 align=1 entsize=1
                                     /* ALLOC+MERGE+STRINGS、要素長 1   */
```

- セクション名は大小を区別せず丸ごと一致で引き当てます。
- `type=`（`sh_type`）を書かなければ名前の規則のまま残ります。`SHT_NOBITS`（8）の
  セクションは `sh_size` だけを持ち、中身をファイルに書きません。
- `align=` は `sh_addralign` で、0 か 2 の冪です。書かなければ 16、ただし
  `SHT_NOTE`（7）は 4 です（note の詰め物が整列値に従い、binutils が 4 か 8 しか
  読まないため。8 が要る note は 8 と書きます）。
- `entsize=` は `sh_entsize` です。`SHF_MERGE`（0x10）のセクションは、リンカが要素の
  幅を知るためにこれを要求します（文字列表なら 1）。

### 2.5 `link=` / `info=` — `sh_link` と `sh_info`（`.elflink`）

```
.elfsection::.meta::flags=0x82 link=.text  /* ALLOC+LINK_ORDER、sh_link -> .text */
```

値はセクション名（出力するセクション、`.rela.*` / `.rel.*`、`.symtab`、`.strtab`、
`.shstrtab`、`-g` の DWARF セクション。大小を区別しない）か数（10 進か `0x` 付き
16 進）です。見つからない名前は 0 と書き、警告します。`.rela.*` と `.symtab` の
`sh_link` / `sh_info` は axx が自分で正しい番号を入れます。

### 2.6 `.elfgroup` — セクショングループ

```
.elfsection::.text.foo::flags=0x6
.elfgroup::.group::foo::1::.text.foo   /* COMDAT、署名 foo */
```

- `<名前>` はグループのセクション名、`<署名>` は署名のシンボル名です。シンボル表に
  無く、セクション名と一致すればそのセクションシンボルを使います。
- `<フラグ>` はグループの中身の先頭の語（1 が `GRP_COMDAT`）です。
- メンバーには `SHF_GROUP`（0x200）が立ち、そのリロケーションセクションも
  グループに入ります。
- グループのセクションはセクションヘッダ表の先頭に置きます（gABI はグループを
  メンバーより前に置くことを求めます）。
- 出力に無いメンバーは警告して読み飛ばし、メンバーが残らないグループは出しません。

### 2.7 `mask=` — 命令フィールド型（`.elffield`）

```
.elftype::<型>::mask=<マスク> [offset=<オフセット>] [shift=<シフト>] [bias=<補正>]
```

値を素の連続バイトではなく命令語のビット欄に詰める型を宣言します。この型を
`.reloc::<変数>::<型>` で付けた行は、

- 加数が「オペランドの値 − ラベルの値 ＋ 補正」になります（`bl ext+8` なら 8）。
- RELA では命令語の欄は 0 で出力され、リンカが埋めます（GNU as と同じ形）。
- REL では加数を `<シフト>` ビット右へずらし、マスクの立っているビットへ下から
  順に詰めて欄に書き戻します。マスクの外（命令の残り）はそのまま残ります。
- そのオペランドの範囲・整列の検査はリンカに任されます。

欄の決まり:

- `<マスク>` はリンカが書き込むビットです。型の幅ぶんのワードを対象のバイト順で
  読んだ整数の中のビットで書きます。2 つの命令語にまたがる欄も 64 ビットのマスク
  1 つで書けます（RISC-V の `R_RISCV_CALL_PLT` は `0xfff00000fffff000`）。
- `<オフセット>`（省略時 0）は、その欄が、その行がオペランドのために出す最初の
  ワードから何バイト目に始まるかです。`r_offset` もそこを指します。
- `<シフト>`（省略時 0、0〜63）は REL の書き戻しで加数を右へずらすビット数です
  （語単位の欄なら 2）。
- `<補正>`（省略時 0）は加数に足す定数です。PC が命令の先頭より先を指す機種の
  ずれで、ARM の分岐は −8 です。
- 下から順に詰めるので、欄の中でビットの並びが入れ替わる型を REL で書き戻すには
  `encode=`（2.8 節）を使います。

```
.elftype::rel24::10::4::pc mask=0x03fffffc  /* PowerPC64 bl の LI 欄 */

.reloc::t::rel24
BL !t :: .call w4(0x48000001|((t-$$)&0x3fffffc))
.clrreloc::t
```

AArch64 の組み込みの表は、`call26`、`adrp`、`:lo12:` の型などをこの形で持って
います。

### 2.8 `encode=` — 書き戻し関数（`.elfencode`）

```
.elftype::<型>::encode=<関数>
```

REL のとき、その型の加数をミニ言語の関数で欄へ書き戻します。関数は
(欄の値, 加数) を受け取り、新しい欄の値を返します。欄の値は型の幅ぶんのワードを
対象のバイト順で読んだ整数、加数は負になりえます。丸めの要る欄、ビットの並びが
入れ替わる欄、ビットが他のビットの関数になっている欄（Thumb の J1/J2）も書けます。
`mask=` があってもこちらが書き戻しを受け持ちます。RELA では呼ばれません。

```
.elftype::hi16::5::4::mask=0xffff encode=hi16enc
.func hi16enc(f, a)
.return (f & 0xffff0000) | (((a + 0x8000) >> 16) & 0xffff)
.endfunc
```

### 2.9 `extra=` — 添えるリロケーション（`.elfextra`）

```
.elftype::<型>::extra=<添える型>[,<シンボル>]
```

`<型>` のリロケーションの後ろに、同じ位置で `<添える型>` を加数 0 で出します。
`<シンボル>` が 0（既定）ならシンボル番号 0、1 なら元と同じシンボルです。
RISC-V の `R_RISCV_RELAX` がこれです。

### 2.10 `diff=` — ラベルの和と差（`.elfdiff`）

```
.elf::diff<幅>=<足す型>,<引く型>
.elftype::<型>::diff=<足す型>,<引く型>
```

値がラベルの足し引き（`a-b`、`a-b+c-d+4`、`-(a-b)`、`a-(b-c)` など）の欄に、
足されるラベルそれぞれへの `<足す型>` と、引かれるラベルそれぞれへの `<引く型>` を
同じ位置に出します。足す型を先、引く型を後に並べ、定数部は最初の足す型の加数に
置きます（足すラベルが無ければ最初の引く型の加数に符号を反転して置きます）。

- `.elf` の `diff<幅>=` は、その幅のデータの欄が対象です。RELA では欄を 0 で出します
  （この種の型は欄の中身に足し引きするため）。
- `.elftype` の `diff=` は、`.reloc` でその型を付けた欄が対象です。欄の位置と幅は
  その型の `mask=` に従い、`mask=` が無ければ参照が出したワード列その
  もので、中身は組み立てた値のまま残します（ULEB128 のように、リンカが既存の
  長さを保って書き直す欄のため）。
- リンカがコードを縮める機種では、同じセクションの中の差もこの組で出す必要が
  あります。宣言の無い幅のラベルの和と差にはリロケーションを出しません。

### 2.11 `unit=` — 単位（`.elfunit`）

| `.elf::unit=` の値 | 加数 | `st_value` / `st_size` |
|---|---|---|
| `byte`（既定） | バイト | バイト |
| `word` | ワード | ワード |

`r_offset` と `sh_size` は常にバイトです。1 ワードが 8 ビットの機種では両者は同じ
値になります。

### 2.12 `rinfo=` — `r_info` の形（`.elfrinfo`）

```
.elf::rinfo=<関数>
```

関数は (シンボル番号, 型番号) を受け取り、`r_info` を返します。`-g` の DWARF の
リロケーションにも使われます。MIPS64 は型を最上位バイトに置きます。

```
.elf::rinfo=rinfo64
.func rinfo64(sym, t)
.return sym | (((t >> 16) & 0xff) << 40) | (((t >> 8) & 0xff) << 48) | ((t & 0xff) << 56)
.endfunc
```

`encode=` と `rinfo=` の関数は 2 つの引数を取り、数を返します。そうでなければ
エラーです。

### 2.13 `pcguess=` / `builtin=`（`.elfpcguess` / `.elfbuiltin`）

`pcguess=1` は 1.3 節の「絶対型 → PC 相対型」の取り替えを有効にします
（組み込みの表では m68k が 1）。`builtin=0` は組み込みの表を土台にせず、
パターンファイルの宣言だけで記述を組みます。

### 2.14 CFI — `.elfcfi` と `.cfi_*`（`.elfcfiinit` / `.elfcfireg`）

ソースの `.cfi_*` 指令（GNU as と同じ書き方）から `.eh_frame` を組みます。機種に
依存する部分はパターンファイルで宣言します。

```
.elfcfi::16::1::-8                     /* RA の列、コード整列、データ整列 */
.elfcfi::init::def_cfa rsp, 8  /* CIE の初期命令（書いた順） */
.elfcfi::init::offset rip, -8
.elfcfi::reg::rsp=7 rip=16     /* レジスタ名 → DWARF 番号 */
```

- `.elfcfi` の 4 つ目の値（省略可）は CIE と FDE を詰める単位（省略時はポインタの大きさ）です。
- CIE は拡張文字列 `zR`（`.cfi_personality` で `P`、`.cfi_lsda` で `L`、
  `.cfi_signal_frame` で `S`）、FDE の番地は `DW_EH_PE_pcrel|sdata4` です。
  番地には、実効表の型を宣言順に見て最初の 4 バイトの PC 相対のデータ型
  （命令欄の型を除く）を使います。同じ設定の関数は CIE を共有します。
- 命令の位置の進みは 6 ビット・1・2・4 バイトのうち収まる最小の形、各命令は
  GNU as・llvm-mc と同じ形です。
- `diff4=` があれば（リンカ緩和の機種）、関数の長さと位置の進みを足す型・
  引く型の組で書き、そのための局所シンボル `.Lcfi<n>` を置きます。コード整列は
  1 でなければなりません。
- ソースに書ける指令: `startproc [simple]`、`endproc`、`def_cfa`、
  `def_cfa_offset`、`def_cfa_register`、`adjust_cfa_offset`、`offset`、
  `rel_offset`、`val_offset`、`restore`、`undefined`、`same_value`、`register`、
  `remember_state`、`restore_state`、`return_column`、`signal_frame`、
  `window_save`、`negate_ra_state`、`escape`、`personality`、`lsda`、
  `sections`（読み飛ばす）。

### 2.15 `relax=`（`.elfrelax`） — リンカがコードを縮めるか

```
.elf::relax=<0> / <1>
```

1（`diff=` を宣言したときの既定）なら、リンカがコードを緩和しうるので、ラベル差は
セクションの中のものも足す型・引く型のリロケーションで書き、2.14 節の CFI も位置の
進みをリロケーションで書きます。0（それ以外の既定）なら、リンク時に何も動きません。
どのラベルも 1 つのセクションで定義され、足す項と引く項の数が同じ差は定数で、
リロケーションを出さず欄に書きます。CFI も普通の形です。GNU as の `-mno-relax` や、
緩和なしの llvm-mc が書くのと同じです。セクションをまたぐ差や外部シンボルとの差は、
それでも対になります。

```
.elf::diff4=add32,sub32 relax=0
```

```
dword dat2-dat     ->  距離そのもの、リロケーションなし
dword ext-dat      ->  R_RISCV_ADD32 ext   R_RISCV_SUB32 dat
```

`riscv64.axx` と `riscv64full.axx` は 0 です（そこでは `R_RISCV_RELAX` を出しません）。
それを出す `elfpair.axx` は 1 を宣言しています。`--elfdesc` は宣言されたときだけ
これを出します。

### 2.16 `resolve`（`.elfresolve`） — その場で解決する分岐

```
.elftype::<型>::resolve
```

`<型>`（`mask=` を持つ PC 相対の命令欄の型、2.7 節）の欄が、いまアセンブルして
いるセクションの局所ラベルを指すなら、リロケーションは出しません。リンカが書くのと
同じ値 `(ラベル + 加数 + 補正 − 位置) >> シフト` を、マスクのビットへ下から詰めて
書きます。GNU as と llvm-mc がセクション内の分岐を自分で解決するのと同じです。
`encode=` の関数（2.8 節）を持つ型は、代わりにその関数が (欄の値, `ラベル +
加数 + 補正 − 位置`) から書きます。欄の中でビットが並び替わる型 — AArch64 の
`adr`、RISC-V の B・J・CB・CJ 形式、`auipc` + `jalr` に分かれる RISC-V の
`call` — はこれで書きます。

ラベルはこのセクションで定義され、`.global` でも `.weak` でもないこと。それ以外の
参照はリロケーションのままです。欄に収まらない値や `1 << シフト` の倍数でない値は
エラーです。`-o` ではパターンの範囲検査をリンカに任せているためです。値が範囲検査の
ある変位である型にだけ使います（SPARC の `%pc10` のような切り詰める型に書くと範囲外と
報告されます）。緩和する機種（`relax=1`、2.15 節）では何も解決しません。

```
.elftype::wdisp22::8::4::pc mask=0x3fffff shift=2 resolve
```

```
start: nop
       nop
       ba start      ->  10bf fffe   リロケーションなし（2 語前）
       nop
       ba ext        ->  1080 0000   R_SPARC_WDISP22 ext
```

`sparc.axx` は WDISP30・WDISP22・WDISP19・WDISP16、`ppc64.axx` / `ppc64le.axx` は
REL24・REL14、`mips_isa.axx` は PC16・PC21_S2・PC26_S2・PC19_S2、`riscv64.axx` /
`riscv64full.axx` は BRANCH・JAL・CALL_PLT（と RVC_BRANCH・RVC_JUMP）、
`aarch64.axx` は JUMP26・CALL26・CONDBR19・TSTBR14・LD_PREL_LO19・ADR_PREL_LO21
を解決します。どれも llvm-mc 19 が解決するものと同じです。

### 2.17 `anchor`（`.elfanchor`） — 命令そのものを指すリロケーション

```
.elftype::<型>::anchor
```

`.reloc` の追加の再配置（`<型>@<オフセット>` の並び）のうち、ここで宣言した型の
ものは、シンボルではなく、その行の最初のリロケーションの位置に axx が置く局所
シンボルを指し、加数は型の補正だけです。RISC-V の `auipc` の対がこれで、2 つ目の
命令の `%pcrel_lo` は `%pcrel_hi` を持つ `auipc` を指します。

```
.elftype::pcrel_lo12_i::anchor
.reloc::v::pcrel_hi20::::pcrel_lo12_i@4
LA d,!v :: .call pair_i(v-$$,d,0x13|(d<<15)|(d<<7))
.clrreloc::v
```

```
la a0,ext   ->  auipc a0,0    R_RISCV_PCREL_HI20    ext + 0
                addi  a0,a0,0 R_RISCV_PCREL_LO12_I  .Lanchor0 + 0
```

局所シンボルの名前は `.Lanchor<n>` です（`.Lcfi<n>` と同じく、ラベルと重なる間は
`_` を足します）。1 つの位置には、いくつのリロケーションが指しても 1 つのシンボルを
置きます。効くのは追加の再配置だけで、`.reloc` が直接 `pcrel_lo12_i` を付けた行
（`%pcrel_lo(label)`）は今までどおりそのラベルを指します。並べる型は `mask=` を
持つこと、オフセットは 0〜255 です。

### 2.18 `unaligned=`（`.elfunaligned`） — 境界に合わないデータの型

```
.elftype::<型>::unaligned=<代わりの型>
```

`.reloc` が型を付けていない欄（データ）で、決まった型が `<型>` で、欄のセクションの
中の位置が欄の幅の倍数でなければ、`<代わりの型>` にします。境界に合わない位置用の
型を持つ機種のためのもので、`sparc.axx` は `r64` / `r32` / `r16` に `R_SPARC_UA64` /
`UA32` / `UA16` を当てています（llvm-mc と同じ）。型を欄の幅から推測したあと、
`pcguess=` の取り替え（2.13 節）のあとに見ます。

```
.elftype::r64::32::8::unaligned=ua64
        .section .data
        WORD    ext             ; .data+0  -> R_SPARC_32
        XWORD   ext+8           ; .data+4  -> R_SPARC_UA64（4 は 8 の倍数でない）
```

---

## 3. 宣言（ソースファイル）— シンボル表の属性

シンボル表の型・大きさ・束縛・可視性はどの機種でも同じ形の欄で、プログラムの
側の情報なのでソースに書きます。リンカはここを見て仕事を変えます。

- `STT_FUNC` でないシンボルには、ARM / AArch64 のリンカが中継命令（veneer）を
  作りません。
- 大きさが 0 のシンボルは `--gc-sections` が範囲を決められません。
- 弱いシンボル（`STB_WEAK`）で、既定の実装を上書きできるライブラリを作れます。
- `SHN_COMMON` のシンボルは、複数のオブジェクトの同じ変数をリンカが 1 つに
  まとめます。
- `st_other` の上位ビットには機種固有の意味が載ります（PowerPC64 ELFv2 の
  局所入口のずれはビット 5〜7）。

| 宣言 | 決めるもの |
|---|---|
| `.type <名前>::<種別>` | `st_info` の型欄（`STT_*`） |
| `.size <名前>::<式>` | `st_size` |
| `.weak <名前>` | 束縛を `STB_WEAK` にする |
| `.hidden <名前>` / `.protected <名前>` / `.internal <名前>` | `st_other` の可視性（`STV_*`） |
| `.other <名前>::<値>` | `st_other` のバイトそのもの |
| `.comm <名前>::<大きさ>[::<整列>]` | `SHN_COMMON` のシンボル |

- どれも `名前1::…, 名前2::…` とカンマで並べられます。
- 宣言していないシンボルは `STT_NOTYPE`、大きさ 0、可視性 `STV_DEFAULT` です。

**`.type` の種別。** 名前でも番号（0〜15）でも書けます。

| 種別 | `STT_*` | 使うところ |
|---|---|---|
| `notype` | 0 | 型を言わない（既定） |
| `object` | 1 | データ |
| `func`（`function`） | 2 | 関数の入口 |
| `section` | 3 | セクションシンボル |
| `file` | 4 | ファイル名シンボル |
| `common` | 5 | 共通シンボル |
| `tls`（`tls_object`） | 6 | スレッド局所データ |
| `gnu_ifunc`（`ifunc`） | 10 | GNU の間接関数 |

**`.size`。** 値はワード数で、`unit=byte` なら 1 ワードのバイト数を掛けて
`st_size` に入ります。関数の終わりのラベルとの差で書くのが普通です
（`.size func::func_end-func`）。

**`.weak`。** このファイルで定義されていれば `.global` と同じく外へ出し、束縛だけ
弱くします。定義されていなければ型名なしの `.extern` と同じに登録するので、
`.weak maybe` だけで「解決できなければ 0 になる参照」が書けます。弱いシンボルは
必ず大域側に置きます（ELF は局所シンボルを弱くすることを許しません）。

**`.other`。** 下位 2 ビットが可視性、上位 6 ビットが機種固有です。可視性の宣言は
下位 2 ビットだけを書き換えるので、`.other` の後に書いても上位は残ります。

**`.comm`。** `st_value` が整列（バイト、既定 1）、`st_size` が大きさです。型は
`.type` が無ければ `STT_OBJECT` です。名前は外部シンボルとして登録され、参照には
リロケーションが出ます。

実例は同梱の `elfsym.axx` / `elfsym.s`（EM_MN10300）です。

---

## 4. `-m` / `-f`

| | 書いたとき | 書かないとき |
|---|---|---|
| `-m` | その番号が対象（`machine=` より優先） | `machine=`、それも無ければ 62（x86-64） |
| `-f` | その ELF クラス | `class=`、それも無ければ実効表のクラス（表に無い機種は ELF64） |

`-m` が勝つので、同じパターンファイルを別の `e_machine` 番号で使い回せます。
慣習と違う組み合わせ（`-m 62 -f 32`、x32 ABI のレイアウト）は警告付きで受け入れ
ます。

---

## 5. 組み込みの表と `--elfdesc`

組み込みの表を持つ機種は i386(3)、m68k(4)、PowerPC(20)、PowerPC64(21)、
s390x(22)、ARM(40)、SuperH(42)、SPARCV9(43)、x86-64(62)、AArch64(183)、
RISC-V(243) です。表の項目は 1.1 節の実効表の項目そのもので、どれも宣言で
書けます。AArch64 の命令欄は `mask=` の形、m68k の推定は `pcguess=` の形で
持っています。

`--elfdesc` は、いま有効な記述（`-m` の機種の表に宣言を重ねた実効表）を、
`.elf::builtin=0` で始まるまとめ書き（2 節）の宣言として標準出力へ書き出して終わります。

```
$ axx test.axx -m 4 --elfdesc
.elf::builtin=0 machine=4 name=m68k class=32 rela=1 pcguess=1 unit=byte
.elf::data1=abs8 data2=abs16 data4=pc32 extern=pc32 dwarf=abs32
.elftype::abs32::1::4
.elftype::abs16::2::2
.elftype::abs8::3::1
.elftype::pc32::4::4::pc
.elftype::rel32::4::4::pc
.elftype::pc16::5::2::pc
.elftype::pc8::6::1::pc
```

この出力をパターンファイルに貼れば（あるいは include すれば）、組み込みの表なしで
同じ ELF が出ます。`encode=` / `rinfo=` が名前を挙げる関数は書き出さないので、
関数を定義したパターンファイルと一緒に使います。組み込みの 11 機種、AArch64・
PowerPC64（両バイト順）・RISC-V の命令セット、同梱の ELF 系パターンファイルで、
`--elfdesc` を通した出力が元の出力とバイト単位で一致することを確かめています。

---

## 6. 宣言が足りないとき

**黙って壊れた `.o` を出さない**のが方針です。

- 型の決まらない参照、宣言の無い幅のラベル差には、リロケーションを出しません
  （`-d` で報告します）。
- `-m` に組み込みの表に無い番号を書いて `-o` を出すときは警告します。
- 宣言に書いた型名が引けないときは、宣言が出そろった時点で 1 回だけ警告します。
- `encode=` / `rinfo=` の関数が無い、引数の数が違う、数を返さないときは
  エラーです。
- CFI では、`.cfi_startproc` の外の指令、閉じていない関数、データ整列係数で
  割り切れないオフセット、`remember_state` の無い `restore_state`、知らない
  シンボルや符号化、`.elfcfi` の無いパターンファイルがエラーです。
- `-g` の DWARF は、絶対参照の型が分かるときだけ出します。
- ELF32 の既定の `r_info` は型欄が 8 ビットです。255 を超える型番号は別の型に
  化けるので、型ごとに 1 回警告します（シンボル番号が 24 ビットに入らないときも
  同じ）。`rinfo=` が形を決めているときは警告しません。

---

## 7. 範囲

axx が出すのは再配置可能オブジェクト（`ET_REL`）です。`binary_list` の中では、
同じセクションのラベルと `$$` をセクション先頭からの相対値で埋めます（場所は
リンカが決めるため）。実行ファイル（`ET_EXEC`）や共有ライブラリ（`ET_DYN`）を
出すには、リロケーションを型ごとの計算式で解決し、プログラムヘッダや動的リンクの
表を組む必要があり、それはリンカの仕事です。番地の決まった生のイメージは `-b` で
出せます。

---

## 8. 例

宣言は 2 節のまとめ書きで書いてあります。同梱のテスト用ファイル（`elfgen.axx` など）は同じ記述を
1 項目ずつの宣言で書いたもので、出る `.o` は同じです。

### 8.1 EM_MSP430 (105) — 表の無い機種

```
.bits::8
.elf::machine=105 name=MSP430 class=32 rela=1 data=abs8,abs16,abs32 extern=abs16
.elf::flags=0x2a abiversion=1
.elftype::abs32::1::4
.elftype::abs16::2::2
.elftype::pcrel16::4::2::pc
.elftype::abs8::3::1

CALL !t :: 0xb0,0x12,t,t>>8
.reloc::t::pcrel16
JMP !t :: 0x00,0x3c,t,t>>8
.clrreloc::t
DB !t :: t
DW !t :: t,t>>8
DD !t :: t,t>>8,t>>16,t>>24
```

```
        .extern ext1                    ; 型は extern= から
        .extern ext2::abs32             ; .elftype の名前
        .global start
start:
        call    ext1                    ->  R_MSP430_ABS16   ext1 + 0
        jmp     start                   ->  R_MSP430_PCR16   start + 6
        dw      start                   ->  R_MSP430_ABS16   start + 0
        db      start                   ->  R_MSP430_ABS8    start + 0
        dd      ext2                    ->  R_MSP430_ABS32   ext2 + 0
```

同梱の `elfgen.axx` / `elfgen.s` です。優先順位の例は `elfprio.axx` /
`elfprio.s` です。

### 8.2 PowerPC64 (21) — 表に宣言を重ねる

`ppc64.axx`（ビッグエンディアン、ELFv1）と `ppc64le.axx`（リトルエンディアン、
ELFv2）はバイト順と ELF の記述だけを持つラッパーで、命令セット本体の
`ppc64_isa.axx` を取り込みます。64 ビット PowerPC ELF ABI の型と命令欄（`REL24`、`REL14`、
`ADDR16` 系、`ADDR16_DS`、`D34`、`PCREL34` など）を、型ごとに 1 行の `.elftype` で与えます。16 ビット欄のオフセットはビッグエンディアンで 2、
リトルエンディアンで 0 です。`.text` は `.elfsection` で 64 バイト整列です。`ppc64.axx` から抜き出すと次のとおりです。

```
.elf::machine=21 name=PowerPC64 class=64 pcguess=1 data=,addr16,addr32,addr64
.elftype::rel24::10::4::pc mask=0x03fffffc shift=2 resolve
.elftype::addr16_ha::6::2::mask=0xffff offset=2
.elftype::addr16_lo_ds::57::2::mask=0xfffc offset=2
.elftype::pcrel34::132::8::pc mask=0x0003ffff0000ffff
.elfsection::.text::flags=6 type=1 align=64
```

```
bl      ext+8           ->  R_PPC64_REL24         ext + 8
addis   3,2,msg@ha      ->  R_PPC64_ADDR16_HA     msg + 0
addi    3,3,msg@l       ->  R_PPC64_ADDR16_LO     msg + 0
ld      4,msg@l(3)      ->  R_PPC64_ADDR16_LO_DS  msg + 0
pld     5,ext@pcrel     ->  R_PPC64_PCREL34       ext + 0
.quad   ext             ->  R_PPC64_ADDR64        ext + 0
```

GNU as 2.42 とリロケーション・リンク結果が一致します。

### 8.3 ARM (40) — 表なし、REL の命令欄

`elfrel.axx` は `builtin=0` で ARM を記述し、REL の命令欄を `shift=` と `bias=` で
書き戻します。`extern=` と `dwarf=` は `class=32` の幅の型 `abs32` になります。

```
.elf::builtin=0 machine=40 name=ARM class=32 rela=0 flags=0x05000000 data=,,abs32
.elftype::abs32::2::4
.elftype::rel32::3::4::pc
.elftype::call::28::4::pc mask=0x00ffffff shift=2 bias=-8     /* imm24、語単位、PC+8 */
.elftype::jump24::29::4::pc mask=0x00ffffff shift=2 bias=-8
.elftype::movw_abs_nc::43::4::mask=0x000f0fff                 /* imm4:imm12 */
.elftype::movt_abs::44::4::mask=0x000f0fff
```

```
bl   ext                   ->  eb fffffe   R_ARM_CALL         ((0 − 8) >> 2)
bl   ext+16                ->  eb 000002   R_ARM_CALL         ((16 − 8) >> 2)
movw r1,%lo16(dat+0x12345) ->  e302 1345   R_ARM_MOVW_ABS_NC
```

命令語・リロケーションは llvm-mc と一致し、`ld.lld -m armelf` でリンクした結果も
一致します。

### 8.4 RISC-V (243) — 命令欄、添え物、ラベル差、グループ

`riscv64.axx` は組み込みの表がデータ型しか持たない機種で、`CALL_PLT`・`BRANCH`・
`JAL`・`HI20`・`LO12_I`/`_S`・`PCREL` 対を `mask=` つきの `.elftype` で与え、
`ld -m elf64lriscv` でリンクできる `.o` を出します。RISC-V には 8・16 ビットの
絶対型が無いので、`data=0,0,abs32,abs64` でその幅を「型なし」に
しています。

`elfpair.axx` はこれを取り込み、リンカ緩和に要るものを足します。

```
.elf::relax=1 diff4=add32,sub32 diff8=add64,sub64
.elftype::relax::51
.elftype::call::extra=relax
.elftype::set6::53::1::mask=0x3f diff=set6,sub6
.elftype::sub6::52::1
.elftype::set_uleb128::60::diff=set_uleb128,sub_uleb128
.elftype::sub_uleb128::61
.elftype::pcrel32::57::4::pc
.elfcfi::1::1::-8
.elfcfi::init::def_cfa sp, 0
.elfcfi::reg::ra=1 sp=2
.elfsection::.text.foo::flags=6
.elfgroup::.group::foo::1::.text.foo
.elfsection::.meta::flags=0x82 link=.text
```

```
call  ext                ->  R_RISCV_CALL_PLT ext + 0, R_RISCV_RELAX
dword lend-_start        ->  R_RISCV_ADD32 lend + 0,   R_RISCV_SUB32 _start + 0
dword ext-_start+4       ->  R_RISCV_ADD32 ext + 4,    R_RISCV_SUB32 _start + 0
quad  foo-d0             ->  R_RISCV_ADD64 foo + 0,    R_RISCV_SUB64 d0 + 0
dword lend-_start+d0-d1+4 -> ADD32 lend + 4, ADD32 d0, SUB32 _start, SUB32 d1
dword -(lend-_start)     ->  R_RISCV_ADD32 _start + 0, R_RISCV_SUB32 lend + 0
uleb  lend-_start+300    ->  R_RISCV_SET_ULEB128 lend + 300, R_RISCV_SUB_ULEB128 _start
adv6  lend-_start        ->  R_RISCV_SET6 lend + 0,    R_RISCV_SUB6 _start
```

リロケーション・COMDAT グループ・`SHF_LINK_ORDER` のセクションヘッダは llvm-mc と
一致します。`ld.lld` のリンカ緩和で `call` が `jal` に縮んだ後も、どの差の値も
正しくなります（ULEB128 は長さを保ち、6 ビットの欄は上位ビットを保ちます）。

同じファイルは CFI も宣言していて（`.elfcfi::1::1::-8`、`R_RISCV_32_PCREL`）、
`diff4=` があるので、関数の長さと位置の進みは `.Lcfi<n>` に対する
ADD32/SUB32 で書かれます。リンク後の表は、llvm-mc の出力をリンクしたものと同じ
位置になります。

### 8.5 MIPS (8) — 書き戻し関数と `r_info`

`elfmips.axx`（MIPS32、REL）は `R_MIPS_26` と `R_MIPS_LO16` を `mask=` の欄へ、
`R_MIPS_HI16` を `encode=` の関数（`(加数 + 0x8000) >> 16`）で書き戻します。

```
.elf::builtin=0 machine=8 name=MIPS class=32 rela=0 flags=0x50001001 data=,,r32
.elftype::r32::2::4
.elftype::r26::4::4::mask=0x03ffffff shift=2
.elftype::hi16::5::4::mask=0xffff encode=hi16enc
.elftype::lo16::6::4::mask=0xffff
```

```
lui   3,%hi(ext+0x18000)    ->  3c03 0002   R_MIPS_HI16
addiu 3,3,%lo(ext+0x18000)  ->  2463 8000   R_MIPS_LO16
jal   ext+8                 ->  0c00 0002   R_MIPS_26
```

命令語・リロケーションは llvm-mc と一致し、`ld.lld` でリンクした `.text` も
バイト単位で一致します。

`elfmips64.axx`（MIPS64 n64、リトルエンディアン）は `rinfo=` の関数で型を `r_info` の
最上位バイトに置き、`readelf -r` が各項目を `R_MIPS_64/R_MIPS_NONE/R_MIPS_NONE`
のように llvm-mc の出力と同じに読みます。

```
.elf::builtin=0 machine=8 name=MIPS class=64 rela=1 flags=0x60000001 data=,,r32,r64 rinfo=rinfo64
.elftype::r32::2::4
.elftype::hi16::5::4::mask=0xffff
.elftype::lo16::6::4::mask=0xffff
.elftype::r64::18::8
```

### 8.6 x86-64 — CFI

`elfcfi.axx` は x86-64 の命令をいくつかだけ持ち、CFI を宣言します。

```
.elfcfi::16::1::-8
.elfcfi::init::def_cfa rsp, 8
.elfcfi::init::offset rip, -8
.elfcfi::reg::rax=0 rdx=1 rcx=2 rbx=3 rsi=4 rdi=5 rbp=6 rsp=7 rip=16
.elfsection::.eh_frame::flags=0x2 type=0x70000001
```

```
f:
        .cfi_startproc
        push    rbp
        .cfi_def_cfa_offset 16
        .cfi_offset rbp, -16
        mov     rbp,rsp
        .cfi_def_cfa_register rbp
        ...
        ret
        .cfi_endproc
```

`llvm-dwarfdump --eh-frame` が読む表（`0x1: CFA=RSP+16: RBP=[CFA-16], RIP=[CFA-8]`
など）は llvm-mc の出力と一致し、詰めを 4 にすると `.eh_frame` はバイト単位で
一致します。AArch64（`R_AARCH64_PREL32`）でも一致します。

### 8.7 1 ワード 16 ビットの機種 — 単位

`elfword.axx` は `.bits::16` の架空の機種で、`unit=word` により加数と
シンボル値をワードで書きます。

```
.elf::builtin=0 machine=0x5757 name=W16 class=32 rela=1 unit=word data=,abs16,abs32
.elftype::abs32::1::4
.elftype::abs16::2::2
.elftype::jmp12::3::2::mask=0x0fff
```

```
j   f+3      ->  jmp12  f + 3      (byte なら f + 6)
dw  mid+1    ->  abs16  mid + 1    (byte なら mid + 2)
mid          st_value 1            (byte なら 2)
```

---

## 9. 実装の対応

両実装の関数は同じ規則で書かれ、互いに名前を指し合っています。

| 段 | axx.py | caxx.c |
|---|---|---|
| 実効表 | `elf_machine_table()` | `elf_machine_effective()`、`elf_field_effective()` |
| 命令欄の記述 | `insn_reloc_field_decl()` | `insn_reloc_field_decl()` |
| ビットの書き戻し | `_field_deposit()` | `field_deposit()` |
| ラベルの和と差 | `_elf_v2l_second()`、`_elf_v2l_finish()`、`_elf_diff_resolve()` | `label_get_value()`、`elf_v2l_finish()`、`elf_diff_resolve()` |
| 関数の呼び出し | `_elf_call_func()` | `elf_call_func()` |
| `r_info` | `_elf_r_info()` | `weo_rinfo()` |
| CFI の記録 | `cfi_processing()` | `adir_cfi()` |
| CFI の命令 | `_cfi_op_bytes()` | `cfi_op_bytes()` |
| `.eh_frame` | `_build_eh_frame()`、`_cfi_points()` | `build_eh_frame()`、`cfi_points()` |
| 書き出し | `write_elf_obj()` | `write_elf_obj()` |
| `--elfdesc` | `elf_desc_text()` | `elf_desc_print()` |
| 宣言の検査 | `check_elfdecls()` | `check_elfdecls()` |
