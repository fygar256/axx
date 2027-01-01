# axx チュートリアル

axx は、**パターンファイル**に書いたプロセッサの命令の形に従って、アセンブリのソースを機械語に
する汎用のアセンブラです。アセンブラ本体はどのプロセッサも知りません。Z80 でも x86-64 でも、
パターンファイルを差し替えるだけで、そのプロセッサのアセンブラになります。

このチュートリアルでは、架空の小さな 8 ビット CPU「TOY」のパターンファイルを一から書きながら、
axx の使い方を順に見ていきます。載せた出力は、どれも実際に組んで確かめたものです。詳しい規則は
技術マニュアル（`Technical_Manual_ja.md`）にあります。

---

## 1. 準備

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                 # caxx（C 版）・paxx（Python 版）・axx（paxx の写し）を作る
sudo make install    # 任意: /usr/local/bin に入れる
```

axx には同じ動きをする実装が 3 つあります。どれを使っても、同じ入力からバイト単位で同じ
出力が出ます。

| コマンド | 実装 | 特徴 |
|---|---|---|
| `caxx` | C | いちばん速い |
| `paxx`（`axx`） | Python | 仕様の基準 |
| `faxx` | Forth | `make faxx` で作る（ccforth が要る） |

使い方はどれも同じです。

```sh
caxx パターンファイル ソース -v            # 一覧（番地・ソース・出たバイト）を表示
caxx パターンファイル ソース -b out.bin    # 機械語をそのままファイルへ
caxx パターンファイル ソース -o out.o      # ELF の再配置可能オブジェクト
caxx パターンファイル ソース -o out.obj --objfmt coff   # Windows の COFF オブジェクト
```

以下では `caxx` を使いますが、`paxx`・`faxx` に読み替えても同じです
（`--objfmt coff` は `caxx` と `paxx` だけが対応しています）。

---

## 2. いちばん小さなパターンファイル

パターンファイルの 1 行は、1 つの命令の形と、その機械語です。

```
// step1.axx -- いちばん小さなパターンファイル
NOP  :: 0x00
HALT :: 0x76
```

- `::` の左が命令の形、右が出すバイトの並び（`binary_list`）です。
- `/*` から `*/` までと、行頭の `//` から行末まではコメントです。
- 大文字で書いた文字は、ソースの大文字にも小文字にも当たります。

ソース `step1.s`:

```
        nop
        halt
        nop
```

```sh
$ caxx step1.axx step1.s -v
0000000000000000 step1.s 1         nop // 0x00
0000000000000001 step1.s 2         halt // 0x76
0000000000000002 step1.s 3         nop // 0x00
$ caxx step1.axx step1.s -b step1.bin
raw: wrote step1.bin (3 bytes)
```

`-v` の一覧は、左から番地・ファイル名・行番号・ソース・`//` の後ろに出たバイトです。

---

## 3. 欄は 3 つ: 形・エラーの条件・出すバイト

パターンの行は、ふつう 3 つの欄を持ちます。

```
命令の形 :: エラーの条件 :: 出すバイト
```

真ん中の欄（`error_patterns`）は空でもかまいません。上の `NOP :: 0x00` のように `::` が
1 つだけの行は、真ん中を省いた形です。この章から先は、3 つの欄で書きます。

---

## 4. オペランドを読む

命令の形の中で、`!` で始まる名前は、その位置に書かれた**式**を読みます。読んだ値は、
同じ名前で右の欄から使えます（右の欄では `!` を付けません）。

```
LD A,!n :: :: 0x3e,n
```

`ld a,10` は `0x3e 0x0a`、`ld a,4*3` は `0x3e 0x0c` になります。

**エラーの条件。** 真ん中の欄には「条件;エラーコード」をカンマで区切って並べます。条件が
真ならエラーです。

```
LD A,!n :: n>255;3 :: 0x3e,n
```

コード 3 は「Value out of range.」（値が範囲外）です。主なコードは次のとおりです。

| コード | メッセージ |
|---|---|
| 1 | Invalid syntax. |
| 2 | Address out of range. |
| 3 | Value out of range. |
| 5 | Register out of range. |
| 6 | Port number out of range. |

自分のメッセージは `.error` で付けられます（9 章）。

---

## 5. レジスタ: シンボルと小文字の変数

レジスタの名前は `.set` で番号を決めます。命令の形の中の**小文字の名前**は、その位置に
書かれた**シンボルの値**を読む変数です。

```
.set A = 7
.set B = 0
.set C = 1
.set D = 2
.check r = A,B,C,D
.check s = A,B,C,D
MOV r,s :: :: 0x40|r<<3|s
```

- `mov c,a` は、`r` が C（1）、`s` が A（7）を読み、`0x40|1<<3|7` = `0x4f` を出します。
- `.check r = A,B,C,D` は、変数 `r` に書けるシンボルを A・B・C・D に限ります。限らないと、
  パターンファイルのどのシンボルでも当たってしまうので、レジスタの変数には `.check` を
  付けるのがおすすめです。

---

## 6. TOY のパターンファイル

ここまでの道具で、TOY の命令を一通り書けます。

```
// toy.axx -- チュートリアルの小さな 8 ビット CPU「TOY」
// レジスタ
.set A = 7
.set B = 0
.set C = 1
.set D = 2
.check r = A,B,C,D
.check s = A,B,C,D
// 命令
NOP           ::                          :: 0x00
HALT          ::                          :: 0x76
LD r,!n       :: n>255;3                  :: 0x06|r<<3,n
MOV r,s       ::                          :: 0x40|r<<3|s
ADD A,r       ::                          :: 0x80|r
INC r         ::                          :: 0x04|r<<3
JP !a         :: a>0xffff;2               :: 0xc3,a,a>>8
JR !a         :: a-$$-2<-128||a-$$-2>127;2 :: 0x18,a-$$-2
OUT (!p),A    :: p>255;6                  :: 0xd3,p
RET           ::                          :: 0xc9
RET !c        :: c>255;3                  :: 0xc2,c
```

新しく出てきたものを説明します。

- **`$$`** はいまの命令の番地です。`JR` の `a-$$-2` は、次の命令から飛び先までの相対の距離です。
  届かないときは条件が真になり、コード 2（番地の範囲外）になります。
- **`a,a>>8`** は 16 ビットの番地を下位・上位の順に 2 バイトで出します。
- **`RET`** と **`RET !c`** のように、オペランドの有無で命令コードが違うものは 2 行に分けて
  書きます。`RET` は `0xc9`、`RET 3` は `0xc2 0x03`、`RET 0` は `0xc2 0x00` になります。
- パターンの行の順序は関係ありません。axx はいちばん具体的に当たる行を選びます。

TOY では使いませんが、1 行にまとめる書き方もあります。**`[[ ]]`** は**省略してもよい部分**で、
省くとその中の変数は 0 になります。出すバイトの要素の頭の **`;`** は「値が 0 なら出さない」です。
x86 の `rep` のような、付けても付けなくてもよい接頭辞に向いています。

```
.set REP = 0xf3
.check rep = REP
[[rep]]MOVSB :: :: ;rep,0xa4
```

`movsb` は `0xa4`、`rep movsb` は `0xf3 0xa4` になります。0 も意味のある値になるオペランドに
`;` を付けると、0 を書いたときにそのバイトが消えてしまうので、`RET !c` のように行を分けます。

ソース `toy.s`:

```
; toy.s -- TOY のプログラム
        .org 0x100
start:  ld a,10
        ld b,0
loop:   add a,b
        inc b
        jr loop
        mov c,a
        out (0x10),a
        ret
        ret 3
        jp start
COUNT:  .equ 3
        ld d,COUNT*2
msg:    .db "Hi",0
        halt
```

```sh
$ caxx toy.axx toy.s -v
0000000000000000 toy.s 1 ; toy.s -- TOY のプログラム //
0000000000000000 toy.s 2         .org 0x100 //
0000000000000100 toy.s 3 start:  ld a,10 // 0x3e 0x0a
0000000000000102 toy.s 4         ld b,0 // 0x06 0x00
0000000000000104 toy.s 5 loop:   add a,b // 0x80
0000000000000105 toy.s 6         inc b // 0x04
0000000000000106 toy.s 7         jr loop // 0x18 0xfc
0000000000000108 toy.s 8         mov c,a // 0x4f
0000000000000109 toy.s 9         out (0x10),a // 0xd3 0x10
000000000000010b toy.s 10         ret // 0xc9
000000000000010c toy.s 11         ret 3 // 0xc2 0x03
000000000000010e toy.s 12         jp start // 0xc3 0x00 0x01
0000000000000111 toy.s 13 COUNT:  .equ 3 //
0000000000000111 toy.s 14         ld d,COUNT*2 // 0x16 0x06
0000000000000113 toy.s 15 msg:    .db "Hi",0 // 0x48 0x69 0x00
0000000000000116 toy.s 16         halt // 0x76
```

ソースの側の書き方です。

- `ラベル:` は、その行の番地に名前を付けます。前方の参照（後ろで定義するラベル）も使えます。
- `;` から行末まではコメントです。
- `.org` は番地を移し、`.equ` は名前に値を付け、`.db` はバイト（と文字列）をそのまま出します。
- アセンブリの行は、ラベルを除いて大文字・小文字を区別しません。

`-b` で書き出すと、`.org 0x100` の前は 0 で埋められ、279 バイトのファイルになります。

---

## 7. エラーの出方

わざと誤りを書いてみます。

```
        .org 0x100
far:    nop
        ld a,300
        ld e,1
        .org 0x300
        jr far
```

```sh
$ caxx toy.axx bad.s -b bad.bin
Line 3 Error code 3 Value out of range.:
 error - Syntax error.  [bad.s:4]
Line 6 Error code 2 Address out of range.:
 error - one or more errors were reported during assembly; output would be incomplete or wrong.
         Aborting: no output file written.
```

- 3 行目は `n>255` が真になってコード 3 です。
- 4 行目の `e` は `.check` で許したレジスタにないので、どのパターンにも当たらず
  *Syntax error* です。
- 6 行目の `jr` は 0x100 まで届かないので、コード 2 です。
- エラーがあれば、出力ファイルは書きません。

---

## 8. 1 行に文を並べる: `::`

短い命令が続くところは、`::` で区切って 1 行に並べられます。

```
; multi.s -- 1 行に文を並べる
        .org 0x100
start:  ld a,1 :: ld b,2 :: ld c,3
loop:   add a,b :: inc b :: jr loop   ; 3 つの文の行
        out (0x10),a :: ret
msg:    .db "a::b",0 :: halt
```

```sh
$ caxx toy.axx multi.s -v
0000000000000000 multi.s 1 ; multi.s -- 1 行に文を並べる //
0000000000000000 multi.s 2         .org 0x100 //
0000000000000100 multi.s 3 start:  ld a,1  // 0x3e 0x01
0000000000000102 multi.s 3 ld b,2  // 0x06 0x02
0000000000000104 multi.s 3 ld c,3 // 0x0e 0x03
0000000000000106 multi.s 4 loop:   add a,b  // 0x80
0000000000000107 multi.s 4 inc b  // 0x04
0000000000000108 multi.s 4 jr loop   ; 3 つの文の行 // 0x18 0xfc
000000000000010a multi.s 5         out (0x10),a  // 0xd3 0x10
000000000000010c multi.s 5 ret // 0xc9
000000000000010d multi.s 6 msg:    .db "a::b",0  // 0x61 0x3a 0x3a 0x62 0x00
0000000000000112 multi.s 6 halt // 0x76
```

- 並べた文は、左から順に、1 行ずつ書いたのとまったく同じに組まれます。`-v` の一覧には文ごとに
  1 行ずつ出ます。行番号はどれも同じです。
- `"a::b"` のように文字列の中の `::` は区切りになりません。文字定数 `':'` の中、`;` から後ろの
  コメントの中、`\::` と書いたものも同じです。
- `;` のコメントは最後の文に付きます。

2 つ目からの文も `ラベル:` で始められます。エラーは文ごとに出ます。

```
        nop :: here: inc a :: jr here
        ld a,300 :: ld e,1 :: ld b,256
```

```sh
$ caxx toy.axx multi2.s -b multi2.bin
Line 2 Error code 3 Value out of range.:
 error - Syntax error.  [multi2.s:2]
Line 2 Error code 3 Value out of range.:
 error - one or more errors were reported during assembly; output would be incomplete or wrong.
         Aborting: no output file written.
```

2 行目の 3 つの文が、それぞれ自分のエラーを出しています（`ld a,300` と `ld b,256` は値の範囲外、
`ld e,1` は 7 章と同じ *Syntax error*）。

**気を付けること。** `.equ` の `::型`（12 章の ELF で使うリロケーションの型）のように、`::` を自分の書き方に
使う指令があります。`ラベル: .equ`・`.extern`・`.global` などで始まる文は行末までがその文になり、
後ろの `::` では区切られません。これらは行の最後に置きます。

```
COUNT:  .equ 3 :: ld d,COUNT
        ld d,COUNT :: halt
```

```sh
$ caxx toy.axx multi3.s -b multi3.bin
 warning - unknown reloctype 'ld d,count' in .EQU for machine 62  [multi3.s:1]
raw: wrote multi3.bin (3 bytes)
```

1 行目の `ld d,COUNT` は `.equ` の型の名前として読まれ、組まれません。2 行目のように `.equ` の行を
別にすれば、ねらいどおりになります。

---

## 9. 自分のエラーメッセージとミニ言語

**`.error`** でコードにメッセージを付けられます。

```
.error 7 = "the bit number must be 0 to 7"
BIT !b,(!a) :: b>7;7 :: 0xcb,0x40|b<<3,a
```

`bit 9,(0x20)` は `Line 1 Error code 7 the bit number must be 0 to 7:` になります。

**ミニ言語。** 式だけでは書きにくい計算は、パターンファイルの中に関数として書けます。
`.call` で呼ぶと、返り値が出すバイトになります。

```
.func parity(v)
p = 0
.while v
p = p ^ (v & 1)
v = v >> 1
.endwhile
.return p
.endfunc
DATA !n :: n>255;3 :: n,.call parity(n)
```

```
0000000000000003 step3.s 2         data 7 // 0x07 0x01
0000000000000005 step3.s 3         data 0x81 // 0x81 0x00
```

ミニ言語には `.if`・`.while`・`.for`・配列・文字列・グローバル（`.let`）などがあり、
チューリング完全です。詳しくは `MINI.md` にあります。

---

## 10. 機械語でなくテキストを出す

出すバイトの欄に `"..."` を書くと、文字列を出します。`{{ }}` の中は式の値に置き換わります。
`-V` で、作った文字列を表示します。これで、あるアセンブリ言語を別の書き方に**翻訳**できます。

```
MOVE R!d,!v :: :: "LD R{{d}},{{.hex(v)}}"
```

```sh
$ caxx step3.axx step3t.s -V        # step3t.s は「move r1,0x2a」の 1 行
LD R1,2a
```

同梱の `patfile/8080toz80.axx` は、8080 のソースを Z80 のソースに翻訳します。

---

## 11. 構造化アセンブリを命令形に落とす

10 章の翻訳を使うと、`if` や `while` のような**構造化構文**を、`cmp` と条件分岐の並びに
落とす翻訳器も書けます。ここでは x86-64 の `if a == b` … `endif` だけを扱う最小のものを
作ります。

```
// struct.axx -- IF / ENDIF を cmp と条件分岐に落とす最小の翻訳器
.textmode
.let n=0
.let st=[]
.func s_if(a, b)
.global n, st
n = n + 1
st = st + [n]
.return "cmp " + .exp(a) + ", " + .exp(b) + "\n\tjne _L" + .str(n)
.endfunc
.func s_endif()
.global st
t = .len(st) - 1
l = st[t]
st = st[0:t]
.return "\n_L" + .str(l) + ":"
.endfunc
IF !La \=\= !Lb :: .call s_if(a,b)
ENDIF           :: .call s_endif()
```

- **`.textmode`** は、パターンに当たらない行をそのまま出し、ソースのコメントと字下げを
  残します。`inc ebx` のような普通の命令は、手を加えずに通ります。
- **`!La`** は式を読み、書かれたままの綴りを覚えます。関数の中の `.exp(a)` がその綴りを返すので、
  `eax` も `0x10+4` も書いたとおりに出ます。`.textmode` では、`eax` のような未定義の名前も
  エラーになりません。
- **`\=\=`** と書くのは、`!La` の式が `==` まで読み進まないように、式をそこで止める
  ためです（`\` を付けた文字はソースの同じ文字に当たります）。
- **`.let`** で宣言したグローバルは、行をまたいで値を持ち越します。`if` でラベルの番号を
  スタック `st` に積み、`endif` で下ろすので、入れ子にできます。
- `.call` が返した文字列は、そのまま出力のテキストになります。`\n` で区切れば複数の行を
  出せます。axx のラベルは行頭にしか置けないので、ラベルの前で改行しています。

```
	if eax == 1		; eax が 1 なら
	  inc ebx
	  if ecx == 0
	    inc edx
	  endif
	endif
	ret
```

```sh
$ caxx struct.axx struct.s -V
	cmp eax, 1
	jne _L1 ; eax が 1 なら
	  inc ebx
	  cmp ecx, 0
	jne _L2
	    inc edx
	  
_L2:
	
_L1:
	ret
```

出てきたテキストは、そのまま `patfile/x86_64.axx` でアセンブルできます。

**同梱の `patfile/structx64.axx`** は、これを全部そろえた翻訳器です。

| 構文 | 意味 |
|---|---|
| `IF a op b` … `ELSEIF a op b` … `ELSE` … `ENDIF` | 条件分岐 |
| `WHILE a op b` … `ENDW` | 先に判定するループ |
| `REPEAT` … `UNTIL a op b` | 後で判定するループ |
| `BREAK` / `CONTINUE`（`BREAK IF a op b` / `CONTINUE IF a op b`） | ループを抜ける／次の回へ |

`op` は `==` `!=` `<` `<=` `>` `>=` と、符号なしの `u<` `u<=` `u>` `u>=` です。
`a`・`b` には、レジスタ・即値・ラベル式・`[...]`・`DWORD [...]` などを `x86_64.axx` の
書き方のまま書けます。対応しない `ENDIF` や、ループの外の `BREAK` はエラーになります。

```sh
caxx patfile/structx64.axx asmsrc/sample.sx -V > sample.s    # 構造化 → 命令形
caxx patfile/x86_64.axx sample.s -o sample.o                  # 命令形 → ELF
ld sample.o -o sample && ./sample ; echo $?                    # 163
```

`asmsrc/sample.sx` は、1 から 20 のうち 3 の倍数を合計し、15 を超えたら 100 を足して終了
コードにする Linux のプログラムです（FreeBSD では、リンクの後で `brandelf -t Linux sample`
を付けると Linuxulator で走ります）。仕組みの詳しい説明は、技術マニュアルの 3.18 節
「例: 構造化アセンブリから命令形アセンブリへ」にあります。

---

## 12. ELF のオブジェクトを出す

`-o` で、リンカに渡せる ELF の再配置可能オブジェクトを出せます。そのためには、パターン
ファイルに ELF の機種とリロケーションの型を宣言します。

```
// elf.axx -- ELF の再配置可能オブジェクトを出す最小の宣言（x86-64 の形を借りる）
.elf machine=62 name=X86_64 class=64 rela=1 data4=abs32 extern=abs32
.elftype abs32 = 10 width=4
CALL !a :: 0xe8,a,a>>8,a>>16,a>>24
```

```sh
$ caxx elf.axx elf.s -o elf.o        # elf.s は「.extern func」と「call func」
$ readelf -r elf.o
  Offset          Info           Type           Sym. Value    Sym. Name + Addend
000000000001  00020000000a R_X86_64_32       0000000000000000 func + 0
```

外部のシンボル `func` への 4 バイトの参照に、`R_X86_64_32` のリロケーションが付きました。
`patfile/x86_64.axx` などの同梱のパターンファイルには、その機種の ELF の宣言がそろって
います。

---

## 13. VLIW: 複数の命令を 1 つの束に

VLIW の機種では、`!!` で結んだ命令を 1 つの束（バンドル）にまとめます。`.vliw` に、束の
ビット数（`bits=`）・命令のビット数（`insn=`）・空きを埋める NOP（`nop=`）を名前で並べて書きます。

```
// vliw.axx -- 8 ビットの命令 4 つを 1 つの 32 ビットの束にする VLIW
.bits 8 big
.vliw bits=32 insn=8 nop=0x00
ADD !a :: 0x10|(a&15)
SUB !a :: 0x20|(a&15)
```

```
0000000000000000 vliw.s 1         add 1 !! sub 2 !! add 3 // 0x11 0x22 0x13 0x00
0000000000000004 vliw.s 2         sub 4 // 0x24
```

- `!!` で結んだ 3 命令が 1 つの 32 ビットの束になり、空きのスロットは NOP（0x00）で埋まります。
- `!!` の無い行は、ふつうの 1 命令として組みます。
- `.bits 8 big` は出力のバイト順をビッグエンディアンにします（既定はリトルエンディアン）。

### テンプレートのある束（EPIC）

Itanium のように、命令の種類の並びを「テンプレート」の欄に書く機種では、`template=` でその
ビット数を書き、`.epic` で並びごとのテンプレートの値を決めます。

```
// epic.axx -- 命令 3 つと 8 ビットのテンプレートを 1 つの 32 ビットの束にする EPIC
.bits 8 big
.vliw bits=32 insn=8 template=8 nop=0x00
.epic M=1 I=2 Any=M,I
.epic M,I => 0x01
.epic M,M,I => 0x02
.epic I,Any order=1,0 => 0x03
LD !a :: :: 0x10|(a&15) :: 1
ADD !a :: :: 0x20|(a&15) :: 2
```

```
0000000000000000 epic.s 1         ld 1 !! add 2 // 0x11 0x22 0x00 0x01
0000000000000004 epic.s 2         ld 1 !! ld 2 !! add 3 // 0x11 0x12 0x23 0x02
0000000000000008 epic.s 3         add 1 !! ld 2 // 0x12 0x21 0x00 0x03
```

- パターン行の第 4 欄（`1`・`2`）が、その命令の種類の番号（索引）です。
- `.epic M=1 I=2 Any=M,I` は索引に名前を付けます。名前は大文字で始めます。`Any` は M か I の
  どちらでもよい、の意味になります。
- `.epic M,I => 0x01` は「M、I の順の束のテンプレートは 0x01」です。束の右端の 1 バイトに入ります。
- `order=1,0` は、1 つ目の命令をスロット 1 に、2 つ目をスロット 0 に置きます。3 行目の束では
  `ld` が前に来ています。

入れ子の束（Hexagon の duplex）、飛び飛びの欄、束ごとの形式、先読みなども、`.vliw` の性質などの宣言で
書けます。`vliw_epic_generalization.md` にまとめてあります。

---

## 14. この先

| 知りたいこと | 読むもの |
|---|---|
| パターンファイル・ソース・式の全部の規則 | `Technical_Manual_ja.md` |
| ミニ言語 | `MINI.md` |
| マクロ | `MACRO.md` |
| VLIW / EPIC | `vliw_epic_generalization.md` |
| ELF の出力の仕組み | `elf_generalization.md` |
| COFF の出力の仕組み | `coff_generalization.md` |
| AI にパターンファイルを書かせるための手引き | `axx_ai_pattern_guide_ja.md` |

実際のプロセッサのパターンファイルは `patfile/` に、そのソースは `asmsrc/` にあります。

```sh
caxx patfile/z80.axx asmsrc/z80.s -v
caxx patfile/x86_64.axx asmsrc/hello.s -o hello.o
```

4004・8080・Z80・6502・6800・6809・8048・8051・68000・x86-64・AArch64・RISC-V・MIPS・
SPARC・PowerPC・Itanium・Hexagon・C6000 などがそろっています。新しいプロセッサを足すときは、
いちばん近いものを写して直すのが早道です。
