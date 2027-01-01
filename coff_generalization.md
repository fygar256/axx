# COFF の一般化 — axx の `--objfmt coff` の仕組み

axx の `-o` に `--objfmt coff` を付けると、**任意の CPU** 向けに COFF の再配置可能
オブジェクト（Windows の `.obj`）を書きます。ELF の一般化（`elf_generalization.md`）と
同じ考え方で、機種やリンカで変わるものは**パターンファイル**に宣言します。

- `.coff` — ファイルのヘッダと、ファイル全体の決まり（2.1 節）
- `.cofftype` — リロケーションの型と、加数を欄へ書く方法（2.2 節）
- `.coffsection` — セクションの属性、整列、COMDAT、書き出す名前（2.3 節）
- `.coffsymbol` — シンボルの書き出す名前、記憶クラス、型、補助レコード（2.5 節）

プログラムで変わるもの（シンボルの束縛や型、`.cfi_*`）は、ELF と同じ書き方で
**ソースファイル**に書きます。命令の行も ELF と同じものを使います。`.coffsection` と
`.coffsymbol` は、そのプログラムだけのことならソースファイルにも書けます（2.6 節）。

COFF を書くコードには、機種番号で分かれる処理がありません。実装は `axx.py`（Paxx）、
`caxx.c`（Caxx）、`faxxsrc/coff*.fs`（Faxx）にあり、同じ入力に対してバイト単位で同じ
COFF を出します。

---

## 1. 仕組み

`-o` の COFF は、次の 4 段で組み立てられます。

1. **機種の記述を組む。** ELF の実効表（`elf_generalization.md` の 1.1 節）に、`.cofftype` の
   対応を重ねます。ELF に無い名前の型は、COFF だけの型として加わります。
2. **参照を追跡し、型と加数を決める。** ELF と同じ処理です（同 1.2〜1.4 節）。
3. **加数を欄へ書く。** COFF の再配置に加数の欄は無いので、加数は命令やデータの欄に
   置きます。書き方は `.cofftype` が決めます。
4. **書き出す。** ヘッダ、セクションヘッダ、中身と再配置、シンボル表、文字列表の順です。

次のものは、中身に応じて自動で決まります。

- **再配置が多いとき** — 1 つのセクションで 65,535 個以上になると、先頭の項目に本当の数を
  置き、`IMAGE_SCN_LNK_NRELOC_OVFL` を立てます。
- **セクションが多いとき** — 65,279 個を超えると bigobj のヘッダにします。
- **長い名前** — 8 バイトを超える名前は文字列表に置きます。セクション名の位置が 7 桁の
  数に収まらなければ、`//` と 64 進 6 桁の形で書きます。

---

## 2. 宣言（パターンファイル）

### 2.1 `.coff` — ヘッダと全体の決まり

```
.coff machine=0x8664 secrel=secrel32
```

| 性質 | 意味 | 省いたとき |
|---|---|---|
| `machine=数` | 機種の番号（0〜65535） | エラー（必ず書く） |
| `flags=数` | ファイルヘッダの Characteristics（0〜65535）。bigobj では Flags の欄 | 0 |
| `time=数` | 時刻の欄（32 ビット） | 0 |
| `endian=little` / `big` | ヘッダ、再配置、シンボル表のバイト順 | `little` |
| `align=数` | 整列を宣言していないセクションの整列（2 の冪、8192 まで） | 16 |
| `prefix=文字列` | 外へ見えるシンボル名の前に付ける文字列 | 付けない |
| `weak=数` | 弱い外部シンボルの探し方（1〜4） | 3 |
| `secrel=型` | `-g` で使う、セクションの先頭からの位置の型 | 使わない |
| `bigobj=0` / `1` | bigobj のヘッダにするか | 自動 |
| `builtin=0` / `1` | 組み込みのセクションの行（2.4 節）を使うか | 1 |
| `file=文字列` | 先頭に置く `.file` シンボルの名前。`*` はソースファイルの名前になる | 置かない |
| `aligncomm=0` / `1` | `.comm` の整列を `.drectve` に書くか | 0 |
| `filealign=数` | 中身、再配置、シンボル表を置くファイルの中の位置の整列（2 の冪、8192 まで） | 4 |
| `weakname=綴り` | 弱いシンボルの本体に付ける名前。`*` はシンボルの名前になる | `.weak.*.default` と、ファイルで最初の大域シンボルの名前 |
| `opthdr=16 進` | ヘッダの後ろに置くオプションヘッダの中身。大きさの欄も書く | 置かない |

- `prefix=_` と書くと、`.global`・`.extern`・`.weak`・`.comm` の名前が `_main` のように
  なります。ファイルの中だけの名前には付きません。i386 の C の名前に使えます。
- `weak=` の数は順に、ライブラリを探さない（1）、ライブラリを探す（2）、別名（3）、
  逆依存（4）です。
- `aligncomm=1` は、`.comm 名前::大きさ::整列` の整列を ` -aligncomm:"名前",5`（2 の何乗か）と
  いうリンカへの指示にします。COFF のシンボルに整列の欄が無いためです。
- `endian=` はヘッダや表のバイト順です。命令とデータの並びは `.bits` が決めます。
- `.coff` は何行に分けても書けます。同じ性質は後の行が効きます。

### 2.2 `.cofftype` — リロケーション型

```
.cofftype 型の名前 = 番号 [性質 ...]
```

左の型の参照を、右の COFF の番号で書きます。左には ELF の型の名前（組み込みのものか、
`.elftype` で決めたもの）を書きます。ELF に無い名前を書くと COFF だけの型になり、
ソースで `dd func@imgrel32` のように使えます。

欄へ書く値は「加数 + `add`」です。

| 性質 | 意味 |
|---|---|
| `width=幅` | 欄のバイト数（1〜8）。省くと ELF の型の幅、それも無ければ参照の幅 |
| `add=数` | 値に足す数。x86-64 の `REL32` は欄の終わりから数えるので `add=4` |
| `mask=数 shift=数` | 値を `shift` ビット右へずらし、`mask` の立ったビットへ下から順に入れる |
| `offset=数` | 再配置の位置の欄を、値を書く欄の位置からずらす数（負も書ける） |
| `encode=関数` | `関数(欄, 値)` の返す値を新しい欄にする。範囲外は関数が `.raise 3` で知らせる |
| `noadd` | 加数を書けない型。加数が 0 でなければエラー |
| `pair=番号[,関数]` | 同じ位置に、対になる 2 つ目の再配置を続ける |
| `index` | 再配置を出さず、相手のシンボルの「シンボル表での番号」を欄へ書く |

値が欄に収まらなければエラーになり、ファイルは書かれません。

**`pair=`。** 上位 16 ビットだけを持つ命令などでは、リンカが桁上がりを計算するために
下位の値も要ります。COFF は、これを対の再配置（PAIR）の**シンボルの欄**に置きます。
`pair=18` なら加数をそのまま置き、`pair=18,low16` なら `low16(元の欄, 加数)` の値を
置きます。書くのは下位 32 ビットです。

**`index`。** `.gfids$y`（制御フローガードの表）や `.sxdata` のように、番地ではなくシンボルの
番号を並べるセクションに使います。番号に加数と `add` を足した値を書きます。再配置が無いので、
`.cofftype` の番号は使われません（0 と書いてください）。`noadd`・`pair=`・`offset=` とは一緒に書けません。

**`offset=`。** 再配置の位置に、欄ではなく命令の先頭などを書く機種に使います。欄が命令の
3 バイト目から始まり、COFF の再配置が命令の先頭を指すなら `offset=-2` です。対の再配置も
同じ位置になります。

`.elftype` の `extra=` で添える型と、`diff=` の対も、`.cofftype` があれば COFF に出ます。

### 2.3 `.coffsection` — セクション

```
.coffsection 名前    [性質 ...]
.coffsection 接頭辞* [性質 ...]
```

| 性質 | 意味 |
|---|---|
| `flags=数` | Characteristics をこの値にする |
| `set=数` | 立てるビット |
| `clear=数` | 下ろすビット |
| `align=数` | 整列（2 の冪、8192 まで）。`0` は整列の欄を書かない |
| `vaddr=数`、`vsize=数` | セクションヘッダの VirtualAddress と VirtualSize の欄（省けば 0） |
| `checksum=数` | 補助レコードの CheckSum の欄。省くと、COMDAT なら中身から計算し、ほかは 0 |
| `symclass=数` | セクションのシンボルの記憶クラス（省けば 3） |
| `comdat=シンボル` | COMDAT にする。代表のシンボルを書く |
| `select=選び方` | `any`（省いたとき）・`noduplicates`・`same_size`・`exact`・`largest`・`newest` |
| `assoc=セクション` | 書いたセクションと残る・消えるを共にする（associative COMDAT） |
| `name=名前` | オブジェクトに書き出すセクション名 |

**当たる行の決め方。** 名前の一致が最も強く、次に長い接頭辞、短い接頭辞の順です。
宣言した行は組み込みの行より先に見ます。大文字と小文字は区別しません。同じ名前を
2 度書くと、後の行が前の行を置き換えます。

**属性。** 基本の値は、ELF と同じ規則（`.elfsection` の宣言も効く）で決めた属性から
作ります。次に、`flags=`・`set=`・`clear=` のどれかを持つ最も強い行を 1 つ選び、
`flags=`、`clear=`、`set=` の順に当てます。

**整列。** 次の順に見て、最初に見つかったものを使います。

1. `.coffsection` の `align=`
2. `flags=` や `set=` の中の整列の欄
3. `.elfsection` の `align=`
4. 組み込みの行
5. `.coff` の `align=`（省けば 16）

**番地。** `vaddr=` を書くと、そのセクションの再配置の位置もこの番地から数えます。Microsoft の
仕様では、オブジェクトの番地は 0 です。LLVM のツールは、0 でない番地のセクションに再配置があると
読みません。

**COMDAT。** `comdat=` のシンボルは、そのセクションの中で定義されている必要があります。
照合に使うチェックサムも書きます。`comdat=` と `assoc=` は、1 つの行に両方は書けません。

**書き出す名前。** axx の中ではセクションを名前で区別しますが、COFF では同じ名前の
セクションをいくつでも持てます。`name=` を使うと、別々のセクションを同じ名前で出せます。

**`*` の行。** `comdat=`・`assoc=`・`name=` の値の `*` は、行の名前の `*` に当たった綴りに
置き換わります。関数ごとのセクションを、2 行でまとめて COMDAT にできます。

```
.coffsection .text$fn_*  name=.text$mn comdat=*
.coffsection .rdata$fn_* name=.rdata assoc=.text$fn_*
```

`.text$fn_f1` は `.text$mn` という名前で出て、`f1` の COMDAT になります。`*` の行の
`comdat=` は、そのシンボルがそのセクションにあるときだけ効きます。`assoc=` は、相手が
COMDAT のときだけ効きます。どちらも、効かなければふつうのセクションになります。

**中身の有無。** Characteristics の種類が「未初期化データ」（`0x80`）だけのセクションは、
大きさだけを書いて中身を書きません。0 でない中身があればエラーです。

ELF のために書いた `.elfgroup`（`flags=1`）も、そのまま COMDAT になります。署名の
シンボルを持つセクションが代表（`select=any`）、ほかの要素が associative です。`flags=0` の
グループは COFF に当たるものが無いので、警告を出して省きます。

### 2.4 組み込みの行

Windows で決まっているセクションは、宣言しなくてもそのまま使えます。次の行が先に
書いてあるのと同じです。

```
.coffsection .drectve flags=0xa00 align=1
.coffsection .debug*  set=0x02000000 align=1
.coffsection .idata*  set=0x80000000 align=4
.coffsection .tls*    set=0x80000000
.coffsection .pdata*  align=4
.coffsection .xdata*  align=4
.coffsection .crt$*   align=8
```

`.coff builtin=0` と書くと、この行をすべて外します。外して同じ行を宣言すれば、出る
ファイルは 1 バイトも変わりません。

`.elfsection` で属性を宣言したセクションには、組み込みの行の `set=` を当てません。

### 2.5 `.coffsymbol` — シンボル

```
.coffsymbol 名前    [性質 ...]
.coffsymbol 接頭辞* [性質 ...]
.coffsymbol 名前 = 値 [性質 ...]
```

上の 2 つは、ソースにあるシンボルの書き方を決めます。

| 性質 | 意味 | 省いたとき |
|---|---|---|
| `name=名前` | 書き出す名前。`*` は行の `*` に当たった綴りになる | ソースの名前（外へ見える名前なら `prefix=` を付ける） |
| `class=数` | 記憶クラス（0〜255） | 外へ見えれば 2、ファイルの中だけなら 3、弱い外部シンボルは 105 |
| `type=数` | 型（0〜65535） | `.type 名前::func` なら 0x20、ほかは 0 |
| `aux=中身` | 補助レコードの中身（16 進と `{...}`）。レコードの大きさの倍数まで 0 で埋める | 弱い外部シンボルのほかは無し |
| `weak=数` | 弱い外部シンボルの探し方（1〜4） | `.coff weak=` |
| `omit=0` / `1` | ファイルの中だけのシンボルを、再配置から参照されないなら書かない | 0 |
| `default=シンボル` | 定義の無い弱いシンボルの、代わりに使うシンボル | 値 0 の絶対シンボル |

- 名前は大文字と小文字を区別します。行の強さはセクションと同じ順（完全な名前、長い接頭辞、
  短い接頭辞）で、性質ごとに、それを持つ最も強い行を使います。
- `name=` の名前に `prefix=` は付きません。axx のラベルに書けない C++ の名前
  （`?f@@YAXXZ`）も出せます。
- `default=` のシンボルは、同じオブジェクトのシンボル表にある必要があります。
- `omit=1` は、外へ見えるシンボル、弱いシンボル、COMDAT の代表には効きません。
  `.coffsymbol * omit=1` と書くと、再配置の指さないラベルがすべて表から消えます。`default=` や
  `aux={シンボル}` だけで使うラベルには `omit=0` と書いてください。

**`aux=` の `{...}`。** 補助レコードには、組み立てるまで決まらない数を置く欄があります。その場所に
`{...}` を書くと、4 バイトの数になります。

| 書き方 | 値 |
|---|---|
| `{シンボル}` | シンボル表での番号。ソースの名前、`.coffsymbol` で足した名前、セクション名の順に探す |
| `{ラベル-ラベル}` | 同じセクションの 2 つのラベルの差（バイト） |

`接頭辞*` の行では、`{...}` の中の `*` も、行の `*` に当たった綴りになります。次の行は、`fn_` で
始まる関数に、`.bf` の番号と関数の大きさを持つ「関数の定義」の補助レコードを付けます。

```
.coffsymbol fn_* type=0x20 aux={bf_*}{end_*-fn_*}
.coffsymbol bf_* name=.bf class=101
```

3 つ目の形は、ソースに無いシンボルを表に足します。

| 性質 | 意味 | 省いたとき |
|---|---|---|
| `name=名前` | 書き出す名前。同じ名前のシンボルをいくつでも足せる | 行の名前 |
| `class=数` | 記憶クラス | 3 |
| `type=数` | 型 | 0 |
| `section=数` | セクションの欄。`-1` は絶対、`-2` はデバッグ、`0` は未定義 | -1 |
| `aux=中身` | 補助レコードの中身（上と同じ書き方） | 無し |

```
.coffsymbol @feat.00 = 0x800
```

`=` の前後には空白が要ります。足したシンボルは表の先頭（`.file` の次）に並びます。

### 2.6 ソースファイルに書く

`.coffsection` と `.coffsymbol` は、同じ書き方でソースファイルにも書けます。

```
        .coffsection .pick$one comdat=one select=largest
        .coffsymbol  f name=?f@@YAXXZ
```

ソースの行は、パターンファイルのどの行よりも強く効きます。置く場所は問いません。ELF を
書くときは無視します。

---

## 3. `-g` と `.cfi_*`

- **`-g`** は ELF と同じ DWARF（`.debug_abbrev`・`.debug_info`・`.debug_line`）を書きます。
  `.elf dwarf=` の型（無ければ機種の既定）に `.cofftype` が要ります。
- **`secrel=`** を宣言すると、DWARF の表どうしの位置も再配置にします。複数の
  オブジェクトの表が 1 つに並んでも、正しい場所を指します。`-g` を使う機種では書いて
  ください。
- **`.cfi_*`** は `.eh_frame` になります。リンカが命令を縮める機種
  （`relax=` の付いた型のある機種）では使えず、エラーになります。

Windows の例外処理が読む `.pdata` / `.xdata` は、`@imgrel32` を使ってソースに書けます。

---

## 4. `--elfdesc` で確かめる

```
axx パターンファイル ソース --elfdesc --objfmt coff
```

ELF の記述に続けて、COFF の宣言を書き出します。出たものは宣言としてそのまま読めます。

---

## 5. 例

### 5.1 i386 — 名前の接頭辞

```
.bits 8 little
.elf machine=3 data=abs8,abs16,abs32
.coff machine=0x14c prefix=_ secrel=secrel32
.cofftype abs32 = 6 width=4
.cofftype pc32 = 20 width=4 add=4
.cofftype imgrel32 = 7 width=4
.cofftype secrel32 = 11 width=4
.reloc e = pc32
CALL !e :: 0xe8,@@[4,*(e-$.,%%)]
.clear reloc e
RET :: 0xc3
DD !e :: @@[4,*(e,%%)]
```

```
        .extern puts
        .global main
        .section .text
main:   call puts
        ret
        .section .data
        dd main+4
```

`llvm-readobj -r` の結果です。ソースの `puts` が `_puts` になります。

```
Section (1) .text {
  0x1 IMAGE_REL_I386_REL32 _puts (4)
}
Section (2) .data {
  0x0 IMAGE_REL_I386_DIR32 _main (5)
}
```

### 5.2 架空のビッグエンディアン機 — 対の再配置

```
.bits 8 big
.elf builtin=0 machine=40000 class=32 data=,,w32 extern=w32
.elftype w32 = 1 width=4
.elftype hi16 = 2 width=4 mask=0xffff shift=16
.coff machine=0x01f2 endian=big
.cofftype w32 = 2
.cofftype hi16 = 16 width=4 encode=put_hi pair=18,low16
.func put_hi(f, v)
    .return (f & 0xffff0000) | (((v + 0x8000) >> 16) & 0xffff)
.endfunc
.func low16(f, a)
    .return a & 0xffff
.endfunc
.reloc e = hi16
LUI !e :: @@[4,(0x3c000000|(e>>16&0xffff))>>(8*(3-%%))]
.clear reloc e
```

`lui ext+0x12348` は命令 `3c 00 00 01` と、2 つの再配置になります。

| 位置 | シンボルの欄 | 型 |
|---|---|---|
| `00 00 00 00` | `00 00 00 02`（`ext`） | `00 10` |
| `00 00 00 00` | `00 00 23 48`（加数の下位） | `00 12` |

### 5.3 x86-64 — COMDAT

```
.include "patfile/x86_64.axx"
.coffsection .text$pick comdat=pick
.coffsection .rdata$pick assoc=.text$pick
```

```
        .global pick
        .section .text$pick
pick:   lea rax,[rip+tab]
        ret
        .section .rdata$pick
tab:    dq 1
```

`pick` を持つオブジェクトをいくつリンクしても、残るのは 1 つです。`.rdata$pick` も一緒に
残り、一緒に消えます。

すべての性質を使う例は `testpat/coffgen.axx`（x86-64）、`testpat/coffbe.axx`
（ビッグエンディアン）、`testpat/coffsym.axx`（シンボルと名前）、`testpat/coffraw.axx`
（オプションヘッダ、番地、補助レコードの番号など）にあります。

---

## 6. 宣言が足りないとき

次のときはエラーになり、ファイルは書かれません。

- `.coff machine=` が無い
- 参照の型に `.cofftype` が無い
- 加数が欄に収まらない、`noadd` の型に加数がある
- `comdat=` のシンボルがそのセクションに無い
- `assoc=` のセクションが出力に無い
- `secrel=` の型や、`encode=`・`pair=` の関数が無い
- 整列が 2 の冪でない、8192 を超える
- 中身の無いセクション（`.bss`）に再配置がある
- 未初期化と宣言したセクションに、0 でない中身がある
- `default=` のシンボルがシンボル表に無い、定義のある弱いシンボルに `default=` がある
- 値を書いた `.coffsymbol` の名前がソースにもある
- `offset=` でずらした位置がセクションの外になる
- `aux=` の `{シンボル}` が表に無い、`{ラベル-ラベル}` が同じセクションの 2 つのラベルでない
- bigobj のファイルに `opthdr=` がある（bigobj のヘッダに、その大きさの欄が無い）

---

## 7. 範囲

- `axx.py`・`caxx`・`faxx` が対応します。`faxx` のセクションは 4,096 個までです。
- COFF に欄の無い `.size` と可視性は書きません。`.comm` の整列は `aligncomm=1` のときだけ
  書き、無ければリンカが大きさから決めます。
- 廃止された COFF の行番号の表（PointerToLinenumbers）は書きません。欄は 0 です。
- シンボル表の並びは、`.file`、足したシンボル、セクション、ソースのシンボルの順に決まっています。
- 扱うのはオブジェクトファイルです。`.exe` と `.dll` はリンカが作ります。
- CodeView（`.debug$S`・`.debug$T`）と SEH の表（`.pdata`・`.xdata`）は自動では作りません。ソースにデータとして書けます。
- リロケーションの番号とその意味は、使うリンカの仕様に合わせて書いてください。

---

## 8. 試験

`./testcoff` で確かめられます。

- `axx.py`・`caxx`・`faxx` の出すバイト列が一致すること
- `llvm-readobj` で読めること（ビッグエンディアンのヘッダは、バイト列を直接確かめます）
- `lld-link` でリンクでき、COMDAT が 1 つになり、DWARF が正しいこと
- 同じ名前で出した COMDAT、`.comm` の整列、弱いシンボルの `default=`、`.gfids$y` を、リンカが
  受け取ること
- 組み込みの行を宣言に置き換えても、同じファイルになること
- ヘッダ、番地、補助レコードの番号などの欄に、宣言した値が入ること（バイト列を直接読みます）
- 誤った宣言が、どの実装でも同じ診断になること

LLVM のツールが無い環境では、その項目だけを省きます。

---

## 9. 実装の対応

| 内容 | `axx.py` | `caxx.c` | `faxxsrc/` |
|---|---|---|---|
| `.coff` を読む | `coff_processing` | `dir_coff` | `coff1.fs` の `de-coff` |
| `.cofftype` を読む | `cofftype_processing` | `dir_cofftype` | `de-cofftype` |
| `.coffsection` を読む | `_coffsection_put` | `coffsection_put` | `co-sec-put` |
| `.coffsymbol` を読む | `_coffsymbol_put` | `coffsymbol_put` | `co-sym-put` |
| ソースの行 | `coffdecl_processing` | `adir_coffdecl` | `co-src-dir` |
| 組み込みの行 | `_COFF_SECS` | `COFF_SECS` | `co-builtin-rows` |
| 加数を欄へ書く | `_coff_patch` | `coff_patch` | `coff2.fs` の `co-patch` |
| COFF を書く | `_coff_write` | `coff_write` | `coff3.fs` の `co-write` |
| `--elfdesc` | `coff_desc_text` | `coff_desc_print` | `elf4.fs` の `coff-desc` |
