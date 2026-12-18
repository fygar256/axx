# structx64.axx 仕様書

x86_64 構造化アセンブリ → 命令形アセンブリ 翻訳器

| 項目 | 内容 |
|---|---|
| ファイル | `patfile/structx64.axx`（312 行、7.6 KB） |
| 種類 | `.textmode` の翻訳器（テキスト置換モード） |
| 入力 | 構造化アセンブリ（`.sx`）。`x86_64.axx` の記法に構造化構文を足したもの |
| 出力 | `x86_64.axx` でそのままアセンブルできる命令形アセンブリ |
| 動く実装 | `axx.py`・`caxx`・`faxx`（3 実装で `-V` の出力は一致） |
| サンプル | `asmsrc/sample.sx`（終了コード 163） |
| テスト | `testsrc/structx64.sx`・`testsrc/structx64_err.sx`（test1/test2 の b355〜b358e） |

---

## 1. 概要

structx64.axx は、x86_64 のアセンブリソースに書かれた構造化構文
（`IF` / `ELSEIF` / `ELSE` / `ENDIF`、`WHILE` / `ENDW`、`REPEAT` / `UNTIL`、
`BREAK` / `CONTINUE`）を、`cmp` 命令・条件分岐命令・自動生成のラベルに書き換えます。

構造化構文でない行（普通の命令・ラベル・ディレクティブ・コメント）は、
`.textmode` の素通しによってそのまま出力されます。したがって、既存の
`x86_64.axx` 用ソースに構造化構文を混ぜて書くことができます。

## 2. 使い方

```sh
caxx patfile/structx64.axx prog.sx -V > prog.s    # 構造化 → 命令形
caxx patfile/x86_64.axx prog.s -o prog.o          # 命令形 → ELF オブジェクト
ld prog.o -o prog
```

- 翻訳には `-V`（テキスト出力）を使います。
- FreeBSD の Linuxulator で走らせるときは、リンクの後で `brandelf -t Linux prog` を付けます。
- `caxx patfile/structx64.axx -p out.axx` で、マクロ層を展開した後のパターン（83 行）を読めます。

## 3. 入力の書き方

### 3.1 行の扱い

- 構造化構文は **1 文が 1 行**です。ソース行の `::`（マルチステートメント）で
  1 行に並べることもできます。

  ```
  	if eax == 4 :: nop :: endif
  ```

- 行頭の字下げは自由です。出力では、書き換えたテキストの前に元の字下げが残ります。
- 行末のコメント（`;` 以降）は、書き換えたテキストの最後の行の後ろに残ります。
- 構造化構文の**キーワードは大文字小文字を区別しません**（`IF`・`if`・`ElseIf` はどれも同じ）。
  符号なし演算子の `u` も `U` と書けます。
- 構造化構文でない行は、`.textmode` の規則でそのまま出力されます
  （トークン間の空白は 1 つにまとまります）。

### 3.2 ラベルとの同居はできない

構造化構文の前に同じ行でラベルを置くことはできません。

```
foo:	if eax == 3        ; 構造化構文として認識されない（そのまま素通し）
```

ラベルは前の行に分けて書きます。

```
foo:
	if eax == 3
```

## 4. 構文

### 4.1 文法

```
構造化文 ::= IF 条件
           | ELSEIF 条件
           | ELSE
           | ENDIF
           | WHILE 条件
           | ENDW
           | REPEAT
           | UNTIL 条件
           | BREAK
           | CONTINUE
           | BREAK IF 条件
           | CONTINUE IF 条件

条件     ::= オペランド 比較演算子 オペランド

if 文    ::= IF 条件 文* { ELSEIF 条件 文* } [ ELSE 文* ] ENDIF
while 文 ::= WHILE 条件 文* ENDW
repeat 文::= REPEAT 文* UNTIL 条件
```

`文*` には、普通の命令行と、構造化文の組（入れ子）を何個でも書けます。

### 4.2 構文の意味

| 構文 | 意味 |
|---|---|
| `IF a op b` … `ENDIF` | 条件が成り立つときだけ中を実行する |
| `ELSEIF a op b` | 前の節の条件が成り立たず、この条件が成り立つときに実行する。いくつでも書ける |
| `ELSE` | どの条件も成り立たないときに実行する。省略可。1 つの `IF` に 1 つまで、最後の節 |
| `WHILE a op b` … `ENDW` | 先に判定するループ。条件が成り立つ間くり返す |
| `REPEAT` … `UNTIL a op b` | 後で判定するループ。中を 1 回以上実行し、条件が**成り立ったら抜ける** |
| `BREAK` | いちばん内側のループ（`WHILE` / `REPEAT`）を抜ける |
| `CONTINUE` | いちばん内側のループの次の回へ進む（`WHILE` は先頭の判定へ、`REPEAT` は `UNTIL` の判定へ） |
| `BREAK IF a op b` | 条件が成り立てば `BREAK` |
| `CONTINUE IF a op b` | 条件が成り立てば `CONTINUE` |

## 5. 条件

### 5.1 比較演算子

| 演算子 | 意味 | 区分 |
|---|---|---|
| `==` | 等しい | — |
| `!=` | 等しくない | — |
| `<` | より小さい | 符号付き |
| `<=` | 以下 | 符号付き |
| `>` | より大きい | 符号付き |
| `>=` | 以上 | 符号付き |
| `u<` | より小さい | 符号なし |
| `u<=` | 以下 | 符号なし |
| `u>` | より大きい | 符号なし |
| `u>=` | 以上 | 符号なし |

演算子の前後の空白は省けます（`eax==1`）。`u` と比較記号の間に空白があってもかまいません。

### 5.2 オペランド

`a` と `b` は `x86_64.axx` の記法のまま書きます。書かれた綴りがそのまま `cmp a, b` に入ります。

| 形 | 例 |
|---|---|
| レジスタ | `eax`、`rbx`、`al` |
| 即値・ラベル式 | `20`、`0x41`、`-1`、`val-start+2*3` |
| メモリ | `[rbx+8]`、`[RIP+val]`、`[rbx+rcx*4+16]` |
| 8 ビット変位のメモリ | `[rbx+8]B` |
| サイズ指定つきのメモリ | `BYTE [rbx]`、`WORD [rbx+8]`、`DWORD [rsi]`、`QWORD [rbx]`、`DWORD [rbx+8]B` |

**`cmp a, b` として正しい組み合わせであること**は書き手が保証します。翻訳器は
組み合わせを検査しないので、次のような組は `x86_64.axx` でのアセンブル時に誤りになります。

- `a` が即値（`if 1 == eax`）
- メモリどうし（`if [rbx] == [rcx]`）
- サイズの分からないメモリと即値（`if [rsi] == 1` — `DWORD [rsi]` のように書く）
- `x86_64.axx` が持たない形（`CMP reg, DWORD [..]`、`CMP QWORD [RIP+..], imm` など）

## 6. 変換規則

### 6.1 ラベルの命名

自動生成のラベルは `_S<ブロック番号>_<名前>` の形です。

- **ブロック番号**は、`IF` / `WHILE` / `REPEAT` が現れるたびにファイルの先頭から
  1, 2, 3, … と振られます。入れ子の深さには関係なく、ファイル内で一意です。
- **名前**は次のとおりです。

| ブロック | 名前 | 位置 |
|---|---|---|
| IF | `0`, `1`, `2`, … | p 番目の節の条件が成り立たないときの飛び先（次の節の頭） |
| IF | `end` | `ENDIF` の位置 |
| WHILE | `cont` | 先頭の判定 |
| WHILE | `end` | `ENDW` の後 |
| REPEAT | `top` | ループの頭 |
| REPEAT | `cont` | `UNTIL` の判定 |
| REPEAT | `end` | `UNTIL` の後 |

ソース側で `_S<数字>_` で始まるラベルを使うと衝突するおそれがあるので、避けてください。

### 6.2 分岐命令の選び方

`IF` / `ELSEIF` / `WHILE` / `UNTIL` は条件を**裏返した**分岐で節を飛び越し
（`UNTIL` は「成り立たなければ頭へ戻る」）、`BREAK IF` / `CONTINUE IF` は条件を
**そのまま**の分岐で飛びます。

| 演算子 | 裏返した分岐 | そのままの分岐 |
|---|---|---|
| `==` | `jne` | `je` |
| `!=` | `je` | `jne` |
| `<` | `jge` | `jl` |
| `<=` | `jg` | `jle` |
| `>` | `jle` | `jg` |
| `>=` | `jl` | `jge` |
| `u<` | `jae` | `jb` |
| `u<=` | `ja` | `jbe` |
| `u>` | `jbe` | `ja` |
| `u>=` | `jb` | `jae` |

### 6.3 各構文の出力

以下、`n` はブロック番号、`J̄` は裏返した分岐、`J` はそのままの分岐です。
ラベルで始まる出力の前には改行が入ります（axx のラベルは行頭にしか置けないため）。
そのため出力に空の行が混ざることがあります。

**IF / ELSEIF / ELSE / ENDIF**

| 入力 | 出力 |
|---|---|
| `IF a op b` | `cmp a, b` / `J̄ _Sn_0` |
| p 番目の `ELSEIF a op b`（p = 0, 1, …） | `jmp _Sn_end` / `_Sn_p:` / `cmp a, b` / `J̄ _Sn_(p+1)` |
| `ELSE`（直前の節が p 番目） | `jmp _Sn_end` / `_Sn_p:` |
| `ENDIF`（`ELSE` なし、最後の節が p 番目） | `_Sn_p:` / `_Sn_end:` |
| `ENDIF`（`ELSE` あり） | `_Sn_end:` |

**WHILE / ENDW**

| 入力 | 出力 |
|---|---|
| `WHILE a op b` | `_Sn_cont:` / `cmp a, b` / `J̄ _Sn_end` |
| `ENDW` | `jmp _Sn_cont` / `_Sn_end:` |

**REPEAT / UNTIL**

| 入力 | 出力 |
|---|---|
| `REPEAT` | `_Sn_top:` |
| `UNTIL a op b` | `_Sn_cont:` / `cmp a, b` / `J̄ _Sn_top` / `_Sn_end:` |

**BREAK / CONTINUE**（n はいちばん内側のループのブロック番号）

| 入力 | 出力 |
|---|---|
| `BREAK` | `jmp _Sn_end` |
| `CONTINUE` | `jmp _Sn_cont` |
| `BREAK IF a op b` | `cmp a, b` / `J _Sn_end` |
| `CONTINUE IF a op b` | `cmp a, b` / `J _Sn_cont` |

### 6.4 入れ子と BREAK / CONTINUE の対象

- ブロックはいくらでも入れ子にできます。
- `BREAK` / `CONTINUE` は、間にある `IF` を飛び越えて、**いちばん内側の
  `WHILE` / `REPEAT`** を指します。

### 6.5 副作用

生成されるコードは `cmp` と分岐だけなので、変わるのは **RFLAGS** だけです。
レジスタとメモリは変わりません。

## 7. エラー

対応の誤りは `.error` で定義したコードで報告します。

| コード | メッセージ | 起きるとき |
|---|---|---|
| 90 | `ELSEIF/ELSE without IF` | いちばん内側のブロックが `IF`（`ELSE` の前）でないときの `ELSEIF` / `ELSE`。`ELSE` の後の `ELSEIF` / `ELSE` も含む |
| 91 | `ENDIF without IF` | いちばん内側のブロックが `IF` でないときの `ENDIF` |
| 92 | `ENDW without WHILE` | いちばん内側のブロックが `WHILE` でないときの `ENDW` |
| 93 | `UNTIL without REPEAT` | いちばん内側のブロックが `REPEAT` でないときの `UNTIL` |
| 94 | `BREAK/CONTINUE outside loop` | ループの外の `BREAK` / `CONTINUE`（条件付きも含む） |

```
Line 2 Error code 91 ENDIF without IF:
Line 7 Error code 94 BREAK/CONTINUE outside loop:
```

- 誤りのあった行は何も出力せず、ブロックのスタックも変えずに次の行へ進みます。
  そのため 1 回の実行で複数の誤りが報告されます。
- 誤りが 1 つでもあれば、終了コードは 1 になります。

## 8. 制限事項

- **閉じていないブロックはファイル末で検出しません**（`ENDIF` / `ENDW` / `UNTIL` の
  書き忘れ）。生成されたラベルが定義されないまま残るので、`x86_64.axx` での
  アセンブル時に未定義のラベルとして見つかります。
- **構造化構文に見えても形の合わない行は素通しされます。** 次の例は誤りにならず、
  そのまま出力されて `x86_64.axx` 側で誤りになります。
  - 条件のない `WHILE eax`、演算子の分からない `IF eax <> 1`
  - 2 語の `ELSE IF`（`ELSEIF` と書く）
  - 同じ行のラベルの後の構造化構文（3.2 節）
- 条件は 1 つの比較だけです。`&&` / `||` による複合条件はありません。
- 対象は x86_64（`x86_64.axx` の記法）だけです。

## 9. 実装

### 9.1 全体の構成

| 部分 | 内容 |
|---|---|
| `.textmode` | テキスト置換モード。パターンに合わない行は素通し |
| `.error::90`〜`94` | エラーコードとメッセージ |
| `.sub::opd` | オペランドの形を並べたサブテーブル |
| `.let` のグローバル | ブロックのスタックと分岐命令の表 |
| `.func` | ミニ言語の補助関数（ラベル生成・スタック操作・各構文の出力） |
| マクロ層（`!def` / `!while`） | 比較演算子ごとのパターンの生成 |

### 9.2 オペランドの捕捉

サブテーブル `.sub::opd` に、オペランドの形を長いものから順に並べます。

```
BYTE \[!La\]B   WORD \[!La\]B   DWORD \[!La\]B   QWORD \[!La\]B
BYTE \[!La\]    WORD \[!La\]    DWORD \[!La\]    QWORD \[!La\]
\[!La\]B        \[!La\]         !La
```

パターン側では `!S{{opd}}a` でオペランド全体を捕らえ、`.exp(a)` で**書かれた綴り**を
取り出して関数に渡します。

### 9.3 ブロックのスタック

行をまたいで値を持ち越すため、ミニ言語のグローバル（`.let`）で持ちます。

| 変数 | 内容 |
|---|---|
| `nlab` | 最後に振ったブロック番号（初期値 0） |
| `sid` | 各ブロックの番号の配列 |
| `skind` | 各ブロックの種類の配列。0 = IF、1 = WHILE、2 = REPEAT、3 = ELSE の後の IF |
| `spart` | IF の何番目の節にいるかの配列 |
| `jinv` | 演算子番号 → 裏返した分岐 |
| `jpos` | 演算子番号 → そのままの分岐 |

演算子番号 k は `0:==  1:!=  2:<=  3:<  4:>=  5:>  6:u<=  7:u<  8:u>=  9:u>` です。

### 9.4 関数

| 関数 | 働き |
|---|---|
| `lb(id, s)` | ラベル `_S<id>_<s>` を作る |
| `cj(a, b, j, t)` | `cmp a, b` と分岐 `j t` の 2 行を作る |
| `push(kind)` | ブロック番号を 1 進めてスタックに積み、番号を返す |
| `pop()` | スタックから 1 つ下ろす |
| `inloop()` | いちばん内側の `WHILE` / `REPEAT` の番号を返す。無ければ 0 |
| `s_if` / `s_elseif` / `s_else` / `s_endif` | IF 系の出力 |
| `s_while` / `s_endw` | WHILE 系の出力 |
| `s_repeat` / `s_until` | REPEAT 系の出力 |
| `s_jmp(s)` / `s_jif(a, b, k, s)` | BREAK / CONTINUE（条件なし・条件付き）の出力 |

各構文の `binary_list` は `.call` で関数を呼び、関数は `"\n"` を含む文字列を返します。
テキスト置換モードでは、返された文字列がそのまま出力テキストになります。
誤りのときは `.raise` でエラーコードを出し、空の文字列を返します。

### 9.5 パターンの生成

条件付きの 6 構文（`BREAK IF`・`CONTINUE IF`・`ELSEIF`・`IF`・`WHILE`・`UNTIL`）と
10 個の演算子の組を、マクロ層の `!while` で生成します。29 行の記述が、展開後 83 行の
パターンになります。

並べ方には次の意味があります。

- `BREAK IF` / `CONTINUE IF` を、条件なしの `BREAK` / `CONTINUE` より先に置く。
- `ELSEIF` を `IF` より先に置く。
- `<=` を `<` より先に（`>=` を `>` より先に）置き、`<=` が `<` と `=b` に分かれないようにする。
- 演算子は `\=\=` のようにエスケープし、`!S{{opd}}a` の式の読み取りをそこで止める。

## 10. 変換例

入力（`asmsrc/sample.sx` の一部）:

```
	while ecx <= 20			; i が 20 以下の間
	  if edx != 0			; 3 の倍数でなければ
	    inc	ecx
	    continue
	  endif
	  add	ebx, ecx
	  inc	ecx
	endw
	if ebx > 15
	  add	ebx, 100
	elseif ebx == 0
	  mov	ebx, 1
	else
	  mov	ebx, 2
	endif
	repeat
	  inc	edi
	  break if edi u>= 1000
	until DWORD [rsi] u< 1
```

出力:

```
	
_S1_cont:
	cmp ecx, 20
	jg _S1_end ; i が 20 以下の間
	  cmp edx, 0
	je _S2_0 ; 3 の倍数でなければ
	    inc ecx
	    jmp _S1_cont
	  
_S2_0:
_S2_end:
	  add ebx, ecx
	  inc ecx
	jmp _S1_cont
_S1_end:
	cmp ebx, 15
	jle _S3_0
	  add ebx, 100
	jmp _S3_end
_S3_0:
	cmp ebx, 0
	jne _S3_1
	  mov ebx, 1
	jmp _S3_end
_S3_1:
	  mov ebx, 2
	
_S3_end:
	
_S4_top:
	  inc edi
	  cmp edi, 1000
	jae _S4_end
	
_S4_cont:
	cmp DWORD [rsi], 1
	jae _S4_top
_S4_end:
```

## 11. 関連ファイルと文書

| ファイル | 内容 |
|---|---|
| `patfile/structx64.axx` | 翻訳器本体 |
| `patfile/x86_64.axx` | 出力をアセンブルする ISA パターン |
| `asmsrc/sample.sx` | サンプル（1〜20 の 3 の倍数の和に 100 を足し、終了コード 163） |
| `testsrc/structx64.sx` | 全構文・10 個の演算子・オペランドの形・入れ子のテスト |
| `testsrc/structx64_err.sx` | 対応の誤り（コード 90〜94）のテスト |
| `Technical_Manual_ja.md` 3.18 節 | 「例: 構造化アセンブリから命令形アセンブリへ」 |
| `tutorial.md` 10 章 | 「構造化アセンブリを命令形に落とす」（最小の struct.axx から） |
