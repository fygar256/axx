# axx — 1行から始まる、あらゆるCPUのアセンブラ

2026年12月4日

## 30秒で分かること

axx は、**テキストファイル1枚を書くだけで、どんな命令セットのアセンブラでも手に入る**「一般アセンブラ」です。

> axx は、命令の構文・符号化・VLIW の束・ELF の再配置までを宣言だけで記述し、4004 から Itanium までを 1 つの本体で扱う、プロセッサ汎用性の極めて高い一般アセンブラである。

```
RET :: 0xc3
```

この1行で、x86_64 の `RET` 命令のアセンブラが完成します。同じ形（`命令の書き方 :: エラー条件 :: 出力`）を並べていけば、Intel 4004 から AVX-512 付きの x86_64、SVE/SME2 付きの AArch64、本物の Intel Itanium、Qualcomm Hexagon、TI C6000 まで、実在の CPU のアセンブラになります。C++ も Scheme も、コード生成の手順も要りません。

- GitHub: https://github.com/fygar256/axx
- 作者: fygar256（前川田井介）
- ライセンス: MIT
- 名前の由来: **A**rbitrary e**X**tended **X** assembler

axx の「一般」は「広く使える汎用品」という意味ではなく、「すべてのアセンブラに共通する仕組み」という意味です。アセンブラを、ISA ごとに作るプログラムから、ISA を記述するデータへと定義し直したところに、このツールの魅力があります。

## 1986年に生まれ、38年を経て花開いたアイデア

axx の着想・名前・C による試作は、作者が大学生だった1986年、東京電子設計でのアルバイト中に生まれました。38年後に当時のプログラムリストが見つかり、2024年4月に Python で書き直されて公開されました。

この38年の間に、VLIW、EPIC、8ビットでないワード幅、スケーラブルベクトル拡張など、多様なハードウェアが登場しました。axx はそれらを、核となる設計を変えずに受け止めています。38年は、アイデアの骨格が通用し続けるかを確かめる検証期間にもなりました。

公開後の開発もたいへん活発で、2026年12月4日の時点でコミット数は1,650を超え、今も改良が続いています。

## 実際に確かめられること

宣伝文句ではなく、手を動かして確かめられることを書きます。下の結果は、2026年12月4日に作者の手元で実行して確かめたものです。

| 試したこと | 結果 |
| --- | --- |
| `caxx patfile/x86_64.axx asmsrc/hello.s -o out.o` | `ELF 64-bit LSB relocatable, x86-64` を約0.11秒で出力。Python 版・Forth 版も同じバイト列 |
| マクロで書いた `x86_64m.axx` で同じソースをアセンブル | `x86_64.axx` と同じバイト列 |
| `caxx patfile/intel2att.axx asmsrc/intel2att.s -V` を GNU as へ | 翻訳した AT&T 記法がそのまま通る |
| `caxx patfile/8080toz80.axx asmsrc/hello8080.s -V` | CP/M の hello world が Z80 記法に。ラベル・コメント・字下げも保持 |
| `caxx patfile/z80.axx asmsrc/z80.s -v` | 番地・ソース行・出力バイトの並ぶリスティング |
| `itanium.axx` の全パターン行を乱数のオペランドで ia64-linux-gnu-as 2.43.1 と照合 | 7,393束がすべて一致。`-o` の624個のリロケーションも一致 |
| Hexagon の duplex の全組を llvm-mc 19（`-mattr=+duplex`）と照合 | 4,932パケットがすべて一致。llvm-mc が duplex にしない228組は axx もすべて拒否 |
| VLIW・EPIC 関連の41組を Python・C・Forth の3実装で照合 | 出力も診断もバイト単位で同一 |

## 三つの実装が同じ仕様を支える

axx には独立した実装が3つあり、同じ入力に対してバイト単位で同じ出力を出します。

| 実装 | ファイル | 規模 | 特長 |
| --- | --- | --- | --- |
| Paxx（Python） | `axx.py` | 14,806行 | リファレンス実装。新機能はまずここに入る |
| Caxx（C） | `caxx.c` | 25,720行 | 高速。約24,000パターンの x86_64 でも hello が約0.1秒 |
| Faxx（Forth） | `faxx.fs`、`faxxsrc/`（69ファイル） | 16,440行 | gforth で動き、ccforth で実行ファイルにもできる |

同梱の `test1` スクリプトは、192組のパターン/ソースの対を Caxx と Paxx でアセンブルし（片側316回の実行）、`cmp` で比べます。`-b` のイメージに加えて、ELF32/ELF64 のオブジェクト、DWARF、リスティング、翻訳テキスト、標準エラーの診断まで照合します。`test2` は同じ組を Caxx と Faxx で比べます。C 版と Forth 版は256ビット整数を自前で持ち、式とミニ言語の回り込みまで Python 版と同じに動きます。仕様が実装から独立して定まっていることを示す、心強い体制です。

## axx の仕組みと魅力

### 1. 仕様書をそのまま書き写せる1行1命令

命令の構文、範囲チェック、出力が1行にまとまります。8048 の例です。

```
ADD A,R!n :: n>7;5 :: n|0x68
```

`add a,r1` から 0x69 が出力され、レジスタ番号が範囲を超えるとエラー5になります。データシートの命令表とほぼ同じ見た目で書けるので、読みやすく、直しやすいのが特長です。

### 2. トークナイザを持たない自由な構文

axx は1文字単位で照合するので、文法を書き手が決められます。`MOV A,B` のような伝統的な形はもちろん、`r1 = r2 + r3` のような代入風の命令や、ARM64 の `{v0.4s}` のような記法も、特別扱いなしで書けます。`.symbolc` / `.labelc` で識別子に使う文字まで宣言できるので、MIPS の `$v0` もそのまま扱えます。LLVM のアセンブラ生成機構（TableGen/AsmMatcher）は、ニーモニックを持たない Hexagon の `r0 = r1` 構文のために専用の対応を必要としましたが、axx にはその前提が最初からありません。

### 3. 書く順番を気にしなくてよい照合

一致したパターンのうち、最も特殊なものを特異度スコアで自動的に選びます。「特殊なパターンを先に書く」という約束から解放されるので、数万行のパターンファイルでも安心して育てていけます。`.unordered` を書けば、ディレクティブの順番も自由になります。

### 4. 三層構造: 宣言の安心感と計算の力を両立

- **マクロ層**（`!def` / `!if` / `!while`）: 読み込み前にパターンやソースを生成します。x86_64 の全パターン（AVX-512/EVEX まで）は平らに書くと23,420パターン行ですが、マクロで書いた `x86_64m.axx` は9,170行のファイルで、読み込み時に同じパターン集合へ展開されます。
- **パターン層**: 宣言的な核です。意図的にチューリング不完全にしてあるので、照合は必ず停止します。
- **ミニ言語**（`.func` / `.call`）: 式で書けない符号化だけを、名前で呼んで計算します。代入、`.if`/`.elif`、`.while`、`.for`、再帰、配列、文字列、グローバル（`.let` / `.global`）を備え、ラベルやロケーションカウンタも読めます。

```
BR !t :: .call rel8(t)

.func rel8(target)
d = target - $.
.if d < -128 || d > 127 .then
.raise 2
.endif
.emit(d & 0xff)
.return
.endfunc
```

AArch64 の論理即値はビットマスクを `N:immr:imms` に分解する探索が必要で、固定の式では表せませんが、ミニ言語のおかげで命令群全体が86パターン行に収まっています。ミニ言語はチューリング完全で、その証明も同梱しています（`axx_turing_proof_ja.md`）。

### 5. 機種を知らないコードが、リンクできる ELF を出す

`-o` で ELF32/64 のリロケータブルオブジェクトを出力し、GNU ld や ld.lld にそのまま渡せます。`-g` で DWARF、`.cfi_*` で `.eh_frame` も付きます。ELF を書くコードには機種ごとの分岐が一切なく、リロケーション型、REL/RELA、命令語の中のビット欄、`r_info` の並びまで、すべてパターンファイルの宣言で書きます。組み込みの11機種の表も、宣言をあらかじめ書いておいたものです（`elf_generalization.md`）。

### 6. VLIW・EPIC も宣言だけで組める

複数の命令を1つの語にまとめる組み方も、ELF と同じくパターンファイルの宣言で書きます。アセンブラ本体に機種ごとの分岐はありません（`vliw_epic_generalization.md`）。

- `.vliw`: 束の形を `.vliw bits=128 insn=41 template=5` のように名前で並べます。束のビット数・命令の幅・テンプレートの幅と位置・空きを埋める NOP・組み方（`fixed`・`var`・`pack`）
- `.epic`: 命令の種類の並びからテンプレートを引く表。`{1,5,7}` のような**索引の集合**とその名前（`M=1,5,7`）、`order=sort` や `order=1,0` による**スロットの並べ替え**が書けます
- `.vliw` の `slots=`: テンプレートやスロットが**飛び飛びの欄**にある機種のためのマスク
- `!!&` と `.vliw` の `nest=`: スロットの中に**入れ子のバンドル**を組みます

本物の Itanium の全命令は30行の `.epic` でテンプレートを選び、Hexagon の duplex は `r0 = add(r0,#1) !!& r1 = memw(r2+#4)` と書けます。どちらも参照アセンブラとバイト単位で一致しています。

### 7. アセンブリ言語どうしの翻訳器にもなる

出力欄に文字列テンプレートを書き、`.textmode` を宣言すると、パターンファイルがソース間の翻訳器になります。

- `8080toz80.axx`: Intel 8080 のソースを Z80 の記法へ
- `intel2att.axx`: x86-64 の Intel 記法を AT&T 記法へ（45行の記述が展開後3,422行のパターンに）
- `a64tox64_axx.axx`: AArch64 のアセンブリを x86_64 へ翻訳し、axx だけで実行ファイルまで作れます

### 8. 任意のワード幅と浮動小数点

`.bits 12` のように1〜64ビットのワード幅を指定でき、ビットスライスや4ビット機も守備範囲です。浮動小数点即値は `!F` / `!D` / `!Q` で半精度〜4倍精度まで扱えます。

### 9. 理論的な裏付け

命令型アセンブリ言語で、アセンブリから機械語への写像が**1対1**で、**有限静的変換**である ISA、つまり **generic processor ISA** なら、axx はどのプロセッサのアセンブリでも処理できます。「1対1」とは各命令行がそれぞれ1つの機械語の断片に対応すること、「静的」とは各行の機械語がその行の文字列・パターンファイルの宣言・ラベルの値だけで決まること、「有限」とは命令形式が有限個で、各行の出力が有限のワード列で、符号化の計算が終わることです。この命題の説明は技術マニュアル1.7節に、証明は `axx_generality_proof.md` にあります。`axxsemantics` は axx を表示的意味論で形式化し、relaxation をラベル環境の上の不動点として位置づけています。

## 対象アーキテクチャ

`patfile/` にはプロセッサの ISA 用と翻訳用のパターンファイルが36本、`testpat/` には axx の機能を試すテスト用が57本同梱されています。主な ISA は外部の参照アセンブラとバイト単位で照合済みで、ELF はそのままリンクできます。

| ISA | 対応範囲 | 照合・リンク |
| --- | --- | --- |
| x86_64 | x86_64-v3、セグメント、AVX/AVX2、BMI1/2、x87、EVEX/AVX-512 | VEX/EVEX は llvm-mc 19 準拠、ld でリンク |
| AArch64 | A64 全般、Advanced SIMD、暗号、SVE/SVE2、SME/SME2 | llvm-mc 19 / ld.lld 19 |
| PowerPC64 | Power ISA v3.1（POWER10）、BE/LE、VMX、VSX、MMA、前置命令 | GNU as、GNU ld |
| RISC-V | RV64 全体: I/M/A/F/D/Q/Zfh/C、ビット操作、スカラ暗号、H 拡張、V 1.0 | llvm-mc、`ld -m elf64lriscv` |
| MIPS | MIPS I〜MIPS64 Release 6、BE/LE、o32/n64、DSP・MSA など各拡張 | GNU as / llvm-mc、GNU ld |
| SPARC | V7/V8/V9、VIS 1〜3、UA2005/2007、LEON | llvm-mc、ld.lld |
| Hexagon | V5〜V73 のスカラー命令（HVX を除く）、パケット、定数拡張子、new-value、endloop、`!!&` による明示の duplex（定数拡張子つき） | llvm-mc 19 / ld.lld 19 |
| TI C6000 | C674x の32ビット命令、C64x+ の compact の16ビット命令とヘッダ付きフェッチパケット、実行パケット、述語、SPLOOP | tic6x-elf-as 2.43.1 / tic6x-elf-ld |
| Itanium | IA-64 の全命令、テンプレートのあるバンドル（束の途中の停止）、述語、in/loc/out、gas の `@gprel` などの演算子 | ia64-linux-gnu-as 2.43.1 / ia64-linux-gnu-ld |
| レガシー | 68000、6809、6800、6502、Z80、8080、8051、8048、4004 | capstone、objdump、MAME、ucsim。境目とエラーのテストつき |
| 特殊 | VLIW・EPIC の機能の試験、Brainfuck 仮想 CPU | 3実装で照合 |

ARM（A32/T32）、RV32、32ビット PowerPC のパターンファイルは、これからの楽しみとして残されています。設計上の限界ではなく、手が回っていないというだけです。パターンファイルの形式は技術マニュアルに完全に書かれているので、どなたでも書き始められます。

## 似たツールとの違い

多くの CPU に対応するアセンブラは、CPU ごとの知識を自分のソースコードに持っています。axx はその知識をすべてパターンファイルへ移したので、核は小さく、どの CPU でも同じで、CPU を足すことはアセンブラを直して作り直すことではなく、テキストファイルを書くことになります。

| ツール | CPU の足し方・書き方 | オブジェクト出力 | 向いている用途 |
| --- | --- | --- | --- |
| **axx** | 自由構文のパターンファイル1つ。作り直し不要 | ELF32/64（宣言から生成）、DWARF、CFI、Windows の COFF（`.obj`） | 歴史的 CPU・自作 CPU・珍しい ISA を、読み通せる分量の記述で実 OS につなぐ |
| GNU as | binutils の中に CPU ごとの C コード、作り直し | ELF・COFF・Mach-O など | GNU の本番ツールチェーン |
| LLVM MC | TableGen ＋ 多くの手書き C++、作り直し | ELF・COFF・Mach-O・wasm | 主要アーキテクチャの本番ツールチェーン |
| customasm | 宣言的なルール（Rust 製） | binary・hexdump・intelhex などのダンプ形式 | ROM やエミュレータ向けの自作 CPU |
| fasmg | 命令をマクロ（`macro`・`calminstruction`）で書く。作り直し不要 | binary・ELF・PE・COFF・Mach-O など。どれもマクロで書かれている | x86 の開発、出力形式を自分で定義したいとき |
| CGEN | Scheme で命令の意味論を記述 | binutils の一部を生成 | GNU binutils/GDB の組み込み系移植 |

- **自作 CPU に、その日のうちにアセンブラ。** FPGA のソフトコアや紙の上の教育用 CPU でも、命令表をパターンファイルに書き写せば、すぐにアセンブルし、ELF をリンクできます。
- **アセンブラと翻訳器が1つの道具。** 出力欄にバイトではなく文字列を書けば、同じ仕組みでアセンブリ言語どうしを翻訳できます。
- **束の組み方も宣言で。** Hexagon の duplex の組み合わせ方や Itanium のテンプレートは、LLVM や binutils では C/C++ のコードに書かれていますが、axx では `.epic` と `.vliw` の宣言で表せます。

特定の主要 CPU を大きなツールチェーンの中で深く最適化して扱うなら、GNU as や LLVM MC が適任です。axx は別の軸、つまりどんな CPU にもすばやく、読み通せる記述で届くことで先を行っています。

## こんな方におすすめです

- 好きな古い CPU や自作 CPU で、本物の ELF を出せるアセンブラが欲しい方
- OS やブートローダーを自作していて、珍しいターゲットのツールチェーンを組みたい方
- アセンブリ言語どうしの翻訳や移植を、宣言だけで済ませたい方
- 「アセンブラの本質とは何か」という設計そのものに興味がある方
- 大きな ISA のパターンファイルを AI と一緒に作りたい方（宣言的で機械的な形式なので相性抜群です。`axx_ai_pattern_guide_ja.md` に手順があります）

## 試してみる

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                                                   # caxx・paxx・axx をビルド
./axx patfile/z80.axx asmsrc/z80.s -v                  # Z80 のリスティング
./axx patfile/x86_64.axx asmsrc/hello.s -o out.o       # x86_64 の ELF オブジェクト
./axx patfile/x86_64.axx asmsrc/hello_win.s -o out.obj --objfmt coff   # Windows の COFF オブジェクト
./axx patfile/8080toz80.axx asmsrc/hello8080.s -V      # 8080 → Z80 の翻訳
./bfsh/bf_x86_64_linux.sh run                          # Brainfuck で Mandelbrot 集合を描画
make faxx                                              # Forth 版を ccforth でビルド（任意）
sudo make install                                      # 任意: caxx・paxx・faxx と man ページを入れる
```

`bfsh/` には CPU と OS ごとのスクリプト（x86_64、AArch64、PowerPC64、MIPS、RISC-V、SPARC）がそろっており、qemu 上でも `mandelbrot.bf` を楽しめます。

## ドキュメント

| 内容 | 日本語 | English |
| --- | --- | --- |
| 技術マニュアル（完全リファレンス） | `Technical_Manual_ja.md` | `Technical_Manual.md` |
| 紹介論文 | `axx_introduction_paper.md` | `axx_introduction_paper_en.md` |
| ELF の一般化 | `elf_generalization.md` | `elf_generalization_en.md` |
| VLIW・EPIC の一般化 | `vliw_epic_generalization.md` | `vliw_epic_generalization_en.md` |
| マクロ層 | `MACRO.md` | `macro_en.md` |
| ミニ言語 | `MINI.md` | `mini_en.md` |
| AI と書くパターンファイル | `axx_ai_pattern_guide_ja.md` | `axx_ai_pattern_guide_en.md` |
| 一般性の命題の証明 | `axx_generality_proof.md` | `axx_generality_proof_en.md` |
| チューリング完全性の証明 | `axx_turing_proof_ja.md` | `axx_turing_proof_en.md` |
| 表示的意味論 | `axxsemantics` | — |
| man ページ | — | `axx.1.gz` |

## 一緒に育てていきませんか

ARM（A32/T32）、RV32、32ビット PowerPC のパターンファイルは、協力者を歓迎しているテーマです。実機やエミュレータでの照合も含めて、一人でやり切るには荷が重い作業です。1行の `RET :: 0xc3` から始まる世界を、ぜひ一緒に広げてください。

---

*「実際に確かめられること」の表は、2026年12月4日にリポジトリの今の版をビルドし、実行して確かめたものです。*
