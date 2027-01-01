# COFF の一般化 — axx の `--objfmt coff` の仕組み

axx の `-o` に `--objfmt coff` を付けると、**任意の CPU** 向けに COFF の再配置可能
オブジェクト（Windows の `.obj`）を書きます。ELF の一般化（`elf_generalization.md`）と
同じ考え方で、機種やリンカで変わるものは**パターンファイル**に宣言します。

- `.coff` — ファイルのヘッダと、ファイル全体の決まり（2.1 節）
- `.cofftype` — リロケーションの型と、加数を欄へ書く方法（2.2 節）
- `.coffsection` — セクションの属性、整列、COMDAT（2.3 節）

プログラムで変わるもの（シンボルの束縛や型、`.cfi_*`）は、ELF と同じ書き方で
**ソースファイル**に書きます。命令の行も ELF と同じものを使います。

COFF を書くコードには、機種番号で分かれる処理がありません。実装は `axx.py`（Paxx）と
`caxx.c`（Caxx）にあり、同じ入力に対してバイト単位で同じ COFF を出します。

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
- **長い名前** — 8 バイトを超える名前は文字列表に置きます。

---

## 2. 宣言（パターンファイル）

### 2.1 `.coff` — ヘッダと全体の決まり

```
.coff machine=0x8664 secrel=secrel32
```

| 性質 | 意味 | 省いたとき |
|---|---|---|
| `machine=数` | 機種の番号（0〜65535） | エラー（必ず書く） |
| `flags=数` | ファイルヘッダの Characteristics（0〜65535） | 0 |
| `time=数` | 時刻の欄（32 ビット） | 0 |
| `endian=little` / `big` | ヘッダ、再配置、シンボル表のバイト順 | `little` |
| `align=数` | 整列を宣言していないセクションの整列（2 の冪、8192 まで） | 16 |
| `prefix=文字列` | 外へ見えるシンボル名の前に付ける文字列 | 付けない |
| `weak=数` | 弱い外部シンボルの探し方（1〜4） | 3 |
| `secrel=型` | `-g` で使う、セクションの先頭からの位置の型 | 使わない |
| `bigobj=0` / `1` | bigobj のヘッダにするか | 自動 |
| `builtin=0` / `1` | 組み込みのセクションの行（2.4 節）を使うか | 1 |

- `prefix=_` と書くと、`.global`・`.extern`・`.weak`・`.comm` の名前が `_main` のように
  なります。ファイルの中だけの名前には付きません。i386 の C の名前に使えます。
- `weak=` の数は順に、ライブラリを探さない（1）、ライブラリを探す（2）、別名（3）、
  逆依存（4）です。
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
| `encode=関数` | `関数(欄, 値)` の返す値を新しい欄にする。範囲外は関数が `.raise 3` で知らせる |
| `noadd` | 加数を書けない型。加数が 0 でなければエラー |
| `pair=番号[,関数]` | 同じ位置に、対になる 2 つ目の再配置を続ける |

値が欄に収まらなければエラーになり、ファイルは書かれません。

**`pair=`。** 上位 16 ビットだけを持つ命令などでは、リンカが桁上がりを計算するために
下位の値も要ります。COFF は、これを対の再配置（PAIR）の**シンボルの欄**に置きます。
`pair=18` なら加数をそのまま置き、`pair=18,low16` なら `low16(元の欄, 加数)` の値を
置きます。書くのは下位 32 ビットです。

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
| `align=数` | 整列（2 の冪、8192 まで） |
| `comdat=シンボル` | COMDAT にする。代表のシンボルを書く |
| `select=選び方` | `any`（省いたとき）・`noduplicates`・`same_size`・`exact`・`largest`・`newest` |
| `assoc=セクション` | 書いたセクションと残る・消えるを共にする（associative COMDAT） |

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

**COMDAT。** `comdat=` のシンボルは、そのセクションの中で定義されている必要があります。
照合に使うチェックサムも書きます。`comdat=` と `assoc=` は、名前を全部書いた行だけで
使え、1 つの行に両方は書けません。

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

すべての性質を使う例は `testpat/coffgen.axx`（x86-64）と `testpat/coffbe.axx`
（ビッグエンディアン）にあります。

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

---

## 7. 範囲

- `axx.py` と `caxx` が対応します。`faxx` は 3 つの宣言を読み飛ばすので、同じパターン
  ファイルで ELF とバイナリを出せます。
- COFF に欄の無い `.size`、可視性、`.comm` の整列は書きません。`.comm` の整列は、リンカが
  大きさから決めます。
- 扱うのはオブジェクトファイルです。`.exe` と `.dll` はリンカが作ります。
- CodeView（`.debug$S`・`.debug$T`）は自動では作りません。ソースにデータとして書けます。
- リロケーションの番号とその意味は、使うリンカの仕様に合わせて書いてください。

---

## 8. 試験

`./testcoff` で確かめられます。

- `axx.py` と `caxx` の出すバイト列が一致すること
- `llvm-readobj` で読めること（ビッグエンディアンのヘッダは、バイト列を直接確かめます）
- `lld-link` でリンクでき、COMDAT が 1 つになり、DWARF が正しいこと
- 組み込みの行を宣言に置き換えても、同じファイルになること
- 誤った宣言が、両実装で同じ診断になること

LLVM のツールが無い環境では、その項目だけを省きます。

---

## 9. 実装の対応

| 内容 | `axx.py` | `caxx.c` |
|---|---|---|
| `.coff` を読む | `coff_processing` | `dir_coff` |
| `.cofftype` を読む | `cofftype_processing` | `dir_cofftype` |
| `.coffsection` を読む | `coffsection_processing` | `dir_coffsection` |
| 組み込みの行 | `_COFF_SECS` | `COFF_SECS` |
| COFF を書く | `_coff_write` | `coff_write` |
| `--elfdesc` | `coff_desc_text` | `coff_desc_print` |
