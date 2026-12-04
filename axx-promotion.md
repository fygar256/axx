# axx — 1986年に生まれ、38年間眠っていたアセンブラ

## 30秒で分かること

axx は、**どんな命令セットのアセンブラも、1個の宣言的なテキストファイルだけで作れる**ことを目指したツールです。

```
RET :: 0xc3
```

これで x86_64 の `RET` 命令1個分のアセンブラが完成します。C++もSchemeも要りません。この一行と同じ形式（`命令の書き方 :: エラー条件 :: 出力バイト列`）を並べていくだけで、Intel 4004 からx86_64のAVX-512まで、実在するCPUのアセンブラを作れます。

- GitHub: https://github.com/fygar256/axx
- 作者: fygar256（前川田井介）
- ライセンス: MIT

## なぜこれを作ったか

axxのアイデアと名前、そしてCで書かれた試作コードは、作者が大学生だった1986年、東京電子設計でのアルバイト中に生まれました。それから38年、原本のリストが偶然発掘され、2024年にPythonで書き直されて初めて世に出ました。

この空白の38年は、単なる放置期間ではありません。VLIW、EPIC、ワード幅が8ビットでないプロセッサ——その間に登場したハードウェアの多様化を経ても、このアイデアの骨格が通用し続けるかどうかの検証期間でもありました。実際、axxはそれら全てに対応しています。本物のIntel Itanium（IA-64）やQualcomm Hexagon、TI C6000も、パターンファイルの宣言だけで動いています。

## 何が実際に検証できているか

宣伝文句ではなく、実際に手を動かして確かめられることだけを書きます。

**3つの独立実装がバイト単位で一致する。** axxにはPython実装（`axx.py`、通称Paxx、14,806行）、C実装（`caxx.c`、通称Caxx、25,720行）、Forth実装（`faxx.fs`と`faxxsrc/`、通称Faxx、16,440行）があります。同梱の`test1`スクリプトは、4004からx86_64、AArch64、PowerPC64、MIPS、SPARC、Hexagon、C6000、Itanium、Brainfuck仮想CPUまで、同梱の160組のパターン/ソースの対をCaxxとPaxxでアセンブルし（片側278回の実行）、`cmp`でバイト単位比較します。`-b`のイメージに加えて、ELF32/ELF64のオブジェクト、DWARF、リスティング、テキスト出力、標準エラーの診断まで比較されます。`test2`は同じ組をCaxxとFaxxで比べます。実行すると`test all passed`——本当に一致します。これは主張ではなく、誰でもクローンして再現できる事実です。

**実際にELFオブジェクトが生成できる。**

```sh
axx patfile/x86_64.axx asmsrc/hello.s -o out.o
file out.o
# => out.o: ELF 64-bit LSB relocatable, x86-64, version 1 (SYSV), not stripped
```

`-o`は、FreeBSDとLinux向けに、ELF32/64のリロケータブルオブジェクトを`ld`にそのまま渡せる形で出力します。DWARFデバッグ情報の埋め込みにも対応しています。11機種はリロケーション番号の表を組み込みで持っていますが、それ以外の`e_machine`でも出力できます——リロケーション型、ELFクラス、RELA/REL、ヘッダの欄、セクションの属性など、必要なものはパターンファイルで宣言できるからです。同じ土俵の類似ツール(後述)には無い機能です。

**VLIW・EPICも宣言だけで組める。** 複数の命令を1つの語にまとめる組み方も、パターンファイルの宣言で書きます。`.vliw`で束の形を、`EPIC::`で命令の種類の並びからテンプレートを引く表（`{1,5,7}`のような索引の集合や、`sort`によるスロットの並べ替えも書けます）を、`.vliwlayout`で飛び飛びの欄を、`!!&`と`.vliwsub`で入れ子のバンドルを宣言します。本物のItaniumの全命令は30行の`EPIC::`でテンプレートを選び、ia64-linux-gnu-asと7,393束・624個のリロケーションがすべて一致しました。Hexagonのduplex（2つの副命令を1語に詰める形）は`r0 = add(r0,#1) !!& r1 = memw(r2+#4)`と書け、llvm-mcと4,932パケットがすべて一致します。詳しくは[vliw_epic_generalization.md](vliw_epic_generalization.md)にあります。

**文法そのものが自由。** axxにはトークナイザがありません。1文字単位でマッチングするので、`MOV A,B`のような伝統的な「ニーモニック＋オペランド」形式だけでなく、`r1 = r2 + r3`のような代入式スタイルの命令も、特別扱いなしで普通のパターンとして書けます。これは伊達ではなく、LLVMのアセンブラ生成機構(TableGen/AsmMatcher)が、ニーモニックを持たないHexagonの`r0 = r1`という構文のために専用のパッチを必要とした、という実例と対照的です。axxは最初からこの制約を持っていません。

**マクロ層による保守性。** 同じ命令を並べて手で書く必要はありません。x86_64のフルセット(AVX-512/EVEXまで含む)は、生の形だと28,659パターン行ですが、マクロを使った版は6,531行——4分の1です。読み込み時に、バイト単位で同一のパターン集合へ展開されます。約24,000パターンとの照合でも、C実装で`hello.s`のアセンブルが0.2秒程度と実用上問題ありません。

**式で書けない符号化は、計算で書ける。** パターンの出力欄は通常ただのデータ（`0x03,d`なら2バイト出力）ですが、`.call f(d)`と書くと、同じパターンファイル内に書いた小さな手続き型言語（ミニ言語）の関数を実行できます。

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

代入、`.if`/`.elif`、`.while`、`.for`、再帰、配列、文字列、デバッグ用の`.echo`を備え、アセンブラ本体の式評価器を通してラベル、ロケーションカウンタ、`.setsym`のシンボルも読めます。実例が`aarch64_logical_mini.axx`です。AArch64の論理即値は、ビットマスクを`N:immr:imms`に分解する探索が必要で、固定の式では表せませんが、ミニ言語のおかげで命令群全体が86行のパターンに収まっています。両実装は256ビットの回り込みまで同一仕様でこの言語を実行します。リファレンスは[MINI.md](MINI.md) / [mini_en.md](mini_en.md)です。

## 対象アーキテクチャ

同梱済みで実際に動くもの:

- **x86_64**(x86_64-v3: セグメントアドレッシング、AVX/AVX2、BMI1/BMI2、x87、EVEX/AVX-512)
- **AArch64**(A64命令セット——データ処理、分岐、システム、ロード/ストア、スカラ浮動小数点、Advanced SIMD、暗号とスカラ拡張、さらにSVE、SVE2、SME、SME2: Z/Pレジスタファイル、プレディケーション、ギャザー/スキャッターを含むSVEロード/ストア全体、SVE2の拡幅・複素演算、SMEのZA配列と外積、SME2のpredicate-as-counterレジスタ、ZT0ルックアップテーブル、マルチベクタ演算)
- **PowerPC64**(Power ISA v3.1 / POWER10、ビッグエンディアン/リトルエンディアン: 固定小数点、拡張ニーモニック付きの分岐、浮動小数点、10進浮動小数点、VMX、VSX、4倍精度、プレフィックス付きマスク形式を含むMMA、プレフィックス命令。64バイト境界をまたぐプレフィックス命令の前にはnopを挿入。`-o`では64ビットPowerPC ABIのELFリロケーション——`REL24`、`REL14`、`@l` / `@ha` / `@high` / `@highest`などの`ADDR16`系、`D34` / `PCREL34`——を出すので、GNU ldでリンクできる)
- **RISC-V**(RV64: 基本命令セット、M、A、F、D、Q、Zfh、Cとその Zcb / Zcmp / Zcmt、ビット操作とスカラ暗号の各グループ、Zicond、キャッシュブロック命令、名前によるCSR指定、特権命令とハイパーバイザ命令、暗号・ビット操作部分を含むベクトル拡張1.0、GNUの擬似命令——`riscv64full.axx`。LLVMのアセンブラと突き合わせて確認済み。`-o`のRISC-Vリロケーションは`ld -m elf64lriscv`でリンクできる。`riscv64.axx`はリロケーションの宣言方法を示す小さなRV64Iのファイル)
- **MIPS**(MIPS IからMIPS64 Release 6まで、ビッグエンディアン/リトルエンディアン、o32とn64: Release 2のビット欄・バイト入れ替え命令を含む整数命令一式、特権命令、ペアドシングルとCOP1Xを含むFPU、COP2、拡張のDSP・MSA・MT・VZ・EVA・MIPS-3D・SmartMIPS・MCU・XPA・CRC・GINV、Release 6で符号の変わった命令と新命令(コンパクト分岐、PC相対ロードと`auipc`、3オペランドの乗除算、`cmp.cond.fmt`など)、`$at`を使わない範囲のGNUの擬似命令、`%hi` / `%lo` / `%higher` / `%highest` / `%got` / `%call16` / TLS系 / `%pcrel`のリロケーション修飾子——`mips.axx`・`mipsel.axx`・`mips64.axx`・`mips64el.axx`とRelease 6の`mipsr6.axx`・`mipsr6el.axx`・`mips64r6.axx`・`mips64r6el.axx`。基本命令はGNU asと、拡張とRelease 6はllvm-mcとバイト単位で照合済み。`-o`ではo32はELF32のREL、n64はELF64のRELAで出し、どちらもGNU ldでリンクできる)
- **SPARC**(V7 / V8 / V9とVIS 1〜3を1つのファイル`sparc.axx`で: 整数命令一式、`,a` / `,pt` / `,pn`付きのBicc / BPcc / FBfcc / FBPfcc / BPr、Tcc、条件付きmove、代替空間形式と`casa` / `casxa`を含むロード/ストア全体、4倍精度を含むFPop全体、UltraSPARC Architecture 2005 / 2007の追加命令、積和演算、特権・ハイパー特権レジスタ、V8のコプロセッサ命令とLEON拡張、`set` / `setx` / `mov` / `cmp`などの合成命令、`%hi` / `%lo` / `%hh` / `%hm` / `%h44` / `%m44` / `%l44` / GOT / TLSのオペランド修飾子。llvm-mcとバイト単位で照合済みで、llvm-mcに無い行はアーキテクチャマニュアルと照合。`-o`ではld.lldでリンクできるELF64 SPARCV9オブジェクトを出す——同梱のBrainfuckインタプリタ`bf_sparc.s`はqemu-sparc64上でmandelbrot.bfを実行できる)
- **Qualcomm Hexagon**(V5〜V73のスカラー命令(HVXを除く)、`!!`のパケット、parse bits、定数拡張子、new-value、endloop、`!!&`による明示のduplex。LLVM 19の命令表から生成し、全行をllvm-mc 19と照合済み。`-o`のELF32はld.lld 19でリンクできる)
- **TI TMS320C6000**(C674xの32ビット命令(C62x・C64x・C64x+・C67x・C67x+)、C64x+のcompactの16ビット命令とヘッダ付きフェッチパケット、実行パケット、述語、SPLOOP。tic6x-elf-as 2.43.1と照合済みで、tic6x-elf-ldでリンクできる)
- **Intel Itanium**(IA-64の全命令: テンプレートのあるバンドルと束の途中の停止、述語、in/loc/out、gasの`@gprel`などの演算子、`data1`〜`data8`。binutils 2.43.1の命令表から生成し、全行をia64-linux-gnu-as 2.43.1と照合済み。`-o`のELF64はia64-linux-gnu-ldでリンクできる)
- **Motorola 6809 / 68000 / 6800**、**MOS 6502**、**Zilog Z80**、**Intel 8080 / 8051 / 8048 / 4004**

AArch64で未対応なのは、SVE2.1、SME2.1、および検証に使った参照アセンブラ自体も受け付けないオプション拡張(FEAT_SME_F16F16、FEAT_SME_B16B16、FEAT_SME_LUTv2、FEAT_FAMINMAX)です。

ARM(A32/T32)は、まだパターンファイルがありません（ELF32ターゲットとしての32ビットPowerPCも同様で、PowerPC64のファイルは64ビットABIを対象としています）。RISC-VはRV64用があります(RV32用はまだありません)。これは設計上の限界ではなく、実機やエミュレータでの検証環境が今のところ用意できておらず、作者一人では手が回っていないというだけの、労力上の制約です。パターンファイルの文法は[Technical_Manual_ja.md](Technical_Manual_ja.md)に詳細な仕様があり、アーキテクチャ固有の事情で書けなくなる部分はありません。パターン層そのものは意図的にチューリング不完全にしてあり、それがパターンマッチングの停止性を保証しています。本当に計算が必要な符号化には、上で紹介したミニ言語という逃げ道があり、それは出力欄で名前を指定して呼び出したときにだけ動きます。

## 似たツールとの違い

**customasm**(Rust製、活発に開発中)は、axxと同じく宣言的パターンファイルでアセンブラを作る発想を共有していて、`#subruledef`による部分文法の合成など、構造化の面で優れた機能を持っています。ただし出力形式はROM・エミュレータ向けのダンプ形式(binary、hexdump、intelhexなど)に限られ、ELFのようなリンク可能なオブジェクト出力はありません。「自作の仮想CPU・FPGA実装で遊ぶ」用途にはcustomasmが、「実OS上でリンクして動くバイナリを作る」用途にはaxxが向いています。

**LLVM MC**は、clangやrustcが実際に使っている本番品質のツールチェーンで、対応アーキテクチャの広さもオブジェクト出力の完成度(ELF/COFF/Mach-O/wasm)も別次元です。ただし宣言的な記述(TableGen)だけでは完結せず、多くの場合数千行規模の手書きC++が必要です。「今すぐ本番で使いたい主要アーキテクチャ」ならLLVM、「歴史的CPUや変わったISAを、一人が読める分量の宣言だけで動かしたい」ならaxx、という住み分けです。

**CGEN**はSchemeで書く命令記述言語で、GNU binutils/GDBの一部の組み込み系アーキテクチャ移植に使われていますが、命令の意味論(RTL)を記述する言語であり、axxのような表層テキストのパターンマッチとは発想が異なります。

## こんな人に向いています

- 自分の好きな古いCPU(あるいは自作CPU)向けに、本物のELFオブジェクトを吐けるアセンブラが欲しい人
- OS自作・ブートローダー自作で、変わったターゲット向けのツールチェーンを組みたい人
- 「アセンブラの本質とは何か」という設計そのものに興味がある人
- 大規模ISAのパターンファイルを書く作業に、AIによる支援を活用したい人(宣言的で機械的な形式なので相性が良い)

## 試してみる

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                                                     # caxx・paxx・axxをこのディレクトリにビルド
sudo make install                                        # 任意: caxx・paxxを/usr/local/binに、man pageを/usr/share/man/man1に入れる
./axx patfile/z80.axx asmsrc/z80.s -v                    # Z80のサンプルをアセンブルしてリスト表示
./axx patfile/x86_64.axx asmsrc/hello.s -o out.o         # x86_64のhello worldをELFオブジェクトに
./axx patfile/ppc64.axx asmsrc/hello_ppc64.s -o hello.o  # PowerPC64 BEのhello world
powerpc64-linux-gnu-ld hello.o -o hello                  # GNU ldでリンクできる
./axx patfile/sparc.axx asmsrc/bf_sparc.s -o bf.o --osabi FreeBSD   # SPARC V9のBrainfuckインタプリタ
ld.lld -o bf bf.o && qemu-sparc64-static ./bf mandelbrot.bf         # ld.lldでリンクし、qemu(bsd-user)で実行
./bfsh/bf_riscv64_linux.sh run    # RISC-VのBrainfuckインタプリタを組み立て、qemu上でmandelbrot.bfを実行
```

`bfsh/`にはCPUとOSごとに同様のスクリプトがあります(`bf_<CPU>_<OS>.sh`: x86_64、AArch64、PowerPC64、MIPS、RISC-V、SPARC)。`run`を付けると`mandelbrot.bf`まで組み立てて実行します。オプションと各スクリプトが使うqemuはTechnical_Manual_ja.mdの付録A.4にあります。

ARM(A32/T32)向けのパターンファイルは、まだ存在しません。実機・エミュレータでの検証も含めて、一人でやり切るには荷が重い作業です。興味のある方の力を借りられたら、と思っています。

---

*このドキュメントに書かれた検証結果(3実装のバイト一致、ELFオブジェクトの実生成、行数比較、ItaniumとHexagonの照合など)は、いずれも実際にリポジトリをクローンし、ビルドし、実行した上で確認したものです。*
