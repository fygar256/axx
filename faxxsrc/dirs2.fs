\ dirs2.fs -- パターン側ディレクティブ (続き)

decimal

\ ---- UTF-8 と get_string ----
: utf8-enc ( cp sb -- ) { cp sb }
  cp 128 < if cp sb sb-c exit then
  cp 2048 < if cp 6 rshift 192 or sb sb-c  cp 63 and 128 or sb sb-c exit then
  cp 65536 < if cp 12 rshift 224 or sb sb-c  cp 6 rshift 63 and 128 or sb sb-c  cp 63 and 128 or sb sb-c exit then
  cp 18 rshift 240 or sb sb-c  cp 12 rshift 63 and 128 or sb sb-c
  cp 6 rshift 63 and 128 or sb sb-c  cp 63 and 128 or sb sb-c ;

lazy-sb rp-b
: utf8-seq-len ( a u -- n )                           \ 先頭の UTF-8 文字のバイト数 (不正なら 1)
  { a u }
  u 0= if 0 exit then
  a c@ { c }
  c $80 < if 1 exit then
  c $c2 >= c $df <= and if u 2 >= if a 1+ c@ $c0 and $80 = if 2 exit then then 1 exit then
  c $e0 >= c $ef <= and if
    u 3 >= if a 1+ c@ $c0 and $80 = a 2 + c@ $c0 and $80 = and if
      c $e0 = if a 1+ c@ $a0 >= else true then
      c $ed = if a 1+ c@ $9f <= and then if 3 exit then
    then then 1 exit
  then
  c $f0 >= c $f4 <= and if
    u 4 >= if a 1+ c@ $c0 and $80 = a 2 + c@ $c0 and $80 = and a 3 + c@ $c0 and $80 = and if
      c $f0 = if a 1+ c@ $90 >= else true then
      c $f4 = if a 1+ c@ $8f <= and then if 4 exit then
    then then 1 exit
  then
  1 ;
: hex2 ( n -- ) dup 4 rshift dup 10 < if 48 + else 87 + then rp-b sb-c 15 and dup 10 < if 48 + else 87 + then rp-b sb-c ;
: repr1 ( a u -- a' u' ) { a u }                       \ Python の repr
  false false { sq dq }
  u 0 ?do a i + c@ dup 39 = if true to sq then 34 = if true to dq then loop
  sq dq 0= and if 34 else 39 then { q }
  rp-b sb-clear  q rp-b sb-c
  0 { k }
  begin k u < while
    a k + c@ { c }
    c 92 = c q = or if 92 rp-b sb-c c rp-b sb-c k 1+ to k else
    c 10 = if s" \n" rp-b sb+ k 1+ to k else
    c 9 = if s" \t" rp-b sb+ k 1+ to k else
    c 13 = if s" \r" rp-b sb+ k 1+ to k else
    c 32 < c 127 = or if s" \x" rp-b sb+ c hex2 k 1+ to k else
    c 128 >= if
      a k + u k - utf8-seq-len { l }
      l 1 = if s" \udc" rp-b sb+ c hex2 k 1+ to k
      else a k + l rp-b sb+ k l + to k then
    else c rp-b sb-c k 1+ to k then then then then then then
  repeat
  q rp-b sb-c
  rp-b sb$ sdup ;
bind repr1 pat-repr

\ 読めない字句の警告に出す抜き出し。axx.py の s[idx:idx + 8] と同じく UTF-8 で 8 文字
\ ぶん (読めないバイトは 1 文字) を repr で出す。終端の NUL も 1 文字に数える
\ (caxx.c の factor の警告と同じ)。
create tok-nul 0 c,
: tok-excerpt-impl ( a u -- a' u' ) { a u } 0 0 { k nc }
  begin k u < nc 8 < and while a k + u k - utf8-seq-len k + to k  nc 1+ to nc repeat
  nc 8 < if a k tok-nul 1 sconcat else a k then repr1 ;
bind tok-excerpt-impl tok-excerpt

\ パターンファイルの式の後ろに残った文字をエラーにする (黙って捨てない)。空白・タブ
\ だけか、残りが allowed のどれかで始まるなら何もしない。caxx.c の pat_trailing() と
\ 同じ規則である。
: pat-trailing ( wa wu fa fu a u idx pa pu -- f ) { wa wu fa fu a u ix pa pu }
  a u ix u min /string trim { ra ru }
  ru 0= if false exit then
  ra c@ pa pu in-str? if false exit then
  mb-reset s"  error - " mb+ wa wu mb+ s" : unexpected text after " mb+ fa fu mb+ s" : " mb+
  ra ru repr1 mb+ s" ." mb+ mb-get diag-e
  true ;
\ パターンファイルの式で因子のあるべきところに因子が無ければ (`1+` `n|`) エラーにする。
\ caxx.c の pat_missing() と同じ規則である。
: pat-missing ( wa wu a u -- f ) { wa wu a u }
  expr-missing @ 0= if false exit then
  false expr-missing !
  mb-reset s"  error - " mb+ wa wu mb+ s" : an operand is missing in the expression " mb+
  a u trim repr1 mb+ s" ." mb+ mb-get diag-e
  true ;
\ VLIW の宣言の欄の式を a u の k から読む (axx.py の _vexpr()、caxx.c の vliw_expr())。式の後ろに文字が残るか
\ (pa pu のどれかで始まるなら構わない)、因子が欠けていれば誤り (黙って捨てない)。空の欄は検査しない
variable vx-i  variable vx-k
: vexpr1 ( wa wu fa fu a u k pa pu -- q idx bad ) { wa wu fa fu a u k pa pu }
  false expr-missing !
  true wrap-hold !  0 wrap-op cell+ !
  a u k expr-pat vx-i !
  false wrap-hold !
  k vx-k !
  begin vx-k @ u < if a vx-k @ + c@ dup 32 = swap 9 = or else false then while 1 vx-k +! repeat
  vx-k @ u >= if vx-i @ false exit then
  wa wu a k + vx-i @ k - pat-missing if vx-i @ true exit then
  wa wu fa fu a u vx-i @ pa pu pat-trailing vx-i @ swap ;
: vexpr ( wa wu fa fu a u k pa pu -- q idx bad )
  vexpr1 dup 0= if wrap-op cell+ @ if wrap-op @ wrap-op cell+ @ warn-wrap then then ;

lazy-sb gs-b
: hex-run ( a u k maxn -- val k' n ) { a u k mx } 0 0 { v n }
  begin k u < n mx < and if a k + c@ xdig? else false then while
    v 16 * a k + c@ hexv + to v  k 1+ to k  n 1+ to n
  repeat
  v k n ;
: get-string ( a u -- a' u' ) { a u } 0 { k }
  gs-b sb-clear
  begin k u < if a k + c@ spc? else false then while k 1+ to k repeat
  k u >= if s" " exit then
  a k + c@ 34 <> if s" " exit then
  k 1+ to k
  begin k u < while
    a k + c@ 92 = k 1+ u < and if
      a k 1+ + c@ { nc }
      nc 34 = if 34 gs-b sb-c k 2 + to k else
      nc 92 = if 92 gs-b sb-c k 2 + to k else
      nc 110 = if 10 gs-b sb-c k 2 + to k else
      nc 116 = if 9 gs-b sb-c k 2 + to k else
      nc 114 = if 13 gs-b sb-c k 2 + to k else
      nc uc 88 = if
        a u k 2 + 2 hex-run { v k2 n }
        k2 to k
        n 0> if v gs-b utf8-enc else
          mb-reset s"  warning - '\x' escape requires at least one hex digit; treated as literal 'x' in: " mb+ a u repr1 mb+
          mb-get diag-w  120 gs-b sb-c
        then
      else nc uc 85 = if
        nc 117 = if 4 else 8 then { nd }
        a u k 2 + nd hex-run { v k2 n }
        k2 to k
        n nd = if v gs-b utf8-enc else
          mb-reset s"  warning - '\" mb+ nc mb-c s" ' escape requires " mb+ nd mb-n s"  hex digits; treated as literal characters in: " mb+ a u repr1 mb+
          mb-get diag-w
          nc gs-b sb-c  a k n - + n gs-b sb+
        then
      else nc gs-b sb-c k 2 + to k
      then then then then then then then
    else
      a k + c@ 34 = if gs-b sb$ exit then
      a k + c@ gs-b sb-c  k 1+ to k
    then
  repeat
  mb-reset s"  warning - unterminated string literal: " mb+ a u repr1 mb+ mb-get diag-w
  gs-b sb$ ;

\ ---- 小さなもの ----
: field-nonblank ( row first -- a u )                      \ i[first..] の最初の空でない欄 (空白を除く)
  { r f }
  6 f ?do r i rf trim dup if unloop exit then 2drop loop 0 0 ;

: exec-clearsym ( row -- ) 2 rf dup if
    2dup skey sym-target @ om-del 2dup ssym-del asym-del
  else 2drop  sym-target @ om-clear  strsyms om-clear
    arrsyms om-used 0 ?do i arrsyms om-live? if i arrsyms om-val @ arr-free then loop arrsyms om-clear
  then ;

: low-word ( q -- n ) @ ;
: exec-padding ( row -- ) { r }
  r 2 rf nip if r 2 rf else r 1 rf nip if r 1 rf else s" " then then
  dup 0= if 2drop 0 else 0 expr-pat drop @ then padding-v ! ;

: exec-bits ( row -- ) { r } 0 0 { wa wu }
  3 1 do
    r i rf { fa fu }
    fu 0> if
      fa fu slower s" big" str=cs if true endian-big ! else
      fa fu slower s" little" str=cs if false endian-big ! else
      wu 0= if fa to wa  fu to wu else
        mb-reset s"  error - .bits: multiple word-width fields given (" mb+ wa wu repr1 mb+ s"  and " mb+ fa fu repr1 mb+ s" )." mb+
        mb-get diag-e
      then then then
    then
  loop
  wu 0> if
    false undef-flag !  false expr-missing !
    wa wu 0 expr-pat { v vi }
    s" .bits" wa wu pat-missing { bad }
    bad 0= if s" .bits" s" the word width" wa wu vi s" " pat-trailing to bad then
    bad if false undef-flag ! exit then
    undef-flag @ 0= v qundef-derived? 0= and
    v q-neg? 0= and v 64 q-nonneg-gt? 0= and v q-zero? 0= and if
      v @ bts !
    else
      mb-reset s"  error - .bits: word width must be an integer in 1..64, got " mb+ wa wu repr1 mb+ s" ." mb+ mb-get diag-e
    then
    false undef-flag !
  then ;

: exec-symbolc ( row -- ) 2 rf dup 0> if
    sw-tab 256 erase
    256 0 do i alnc? if 1 sw-tab i + c! then loop
    0 ?do dup i + c@ 255 and 1 swap sw-tab + c! loop drop
  else 2drop then ;

: vliw-trim ( a u -- a' u' )                      \ 前後のスペースとタブを落とす
  begin dup 0> if over c@ dup 32 = swap 9 = or else false then while 1 /string repeat
  begin dup 0> if 2dup + 1- c@ dup 32 = swap 9 = or else false then while 1- repeat ;

\ q の立っているビットの数
: cell-popcnt ( x -- n ) 0 swap begin dup while dup 1- and swap 1+ swap repeat drop ;
: q-popcnt ( q -- n ) { a } 0 4 0 do a i qw cell-popcnt + loop ;
: q-bit ( q k -- f ) { a k } a k 64 / qw k 63 and rshift 1 and ;
\ 値 v を mask の立っているビットへ下から順に詰める (axx.py の _vliw_deposit())
: q-deposit ( mask v -- r ) { m v } q0 { r } 0 { k }
  256 0 do
    m i q-bit if
      k 256 < if v k q-bit if r i 64 / cells + dup @ 1 i 63 and lshift or swap ! then then
      k 1+ to k
    then
  loop r ;

\ q (256 ビット) と bq の間の写し
: q>bq ( q a -- ) { v a } a MBQ erase 256 0 ?do v i q-bit if a i bq-set then loop ;
: bq>q ( a -- q ) { a } q0 { r }
  256 0 ?do a i bq-bit if r i 64 / cells + dup @ 1 i 63 and lshift or swap ! then loop r ;

create vnop-big MBQ allot
\ 長さを問わずそのまま読む数 (16 進 0x… か 10 進。前後の空白のあとはカンマか欄の終わり) を a u の k から dst (bq)
\ へ読む (axx.py の _vliw_long())。読めれば 次の位置・VLIW-MAXBITS を超えたか・真、数でなければ偽
: vl-xdigit ( c -- n|-1 ) { c }
  c 48 >= c 57 <= and if c 48 - exit then
  c 65 >= c 70 <= and if c 55 - exit then
  c 97 >= c 102 <= and if c 87 - exit then
  -1 ;
: vl-ch ( a u p -- c ) { a u p } p u < if a p + c@ else 0 then ;
: vl-dec? ( c -- f ) dup 48 >= swap 57 <= and ;
variable vl-d  variable vl-b  variable vl-over
: vliw-long-lit ( a u k dst -- k' over true | false ) { a u k dst }
  k { p }
  begin a u p vl-ch dup 32 = swap 9 = or while p 1+ to p repeat
  a u p vl-ch 48 = a u p 1+ vl-ch dup 120 = swap 88 = or and a u p 2 + vl-ch vl-xdigit 0>= and { hex }
  hex if p 2 + else p then { b }
  b { e }
  hex if
    begin a u e vl-ch vl-xdigit 0>= while e 1+ to e repeat
  else
    a u b vl-ch 48 = if b 1+ to e else
      a u b vl-ch dup 49 >= swap 57 <= and if
        begin a u e vl-ch vl-dec? while e 1+ to e repeat
      then
    then
  then
  e b = if false exit then
  e { q }
  begin a u q vl-ch dup 32 = swap 9 = or while q 1+ to q repeat
  q u < if a q + c@ 44 <> else false then if false exit then
  dst MBQ erase  false vl-over !
  hex if
    e b - 0 ?do
      a e 1- i - + c@ vl-xdigit vl-d !
      4 0 ?do
        vl-d @ i rshift 1 and if
          j 4 * i + vl-b !
          vl-b @ VLIW-MAXBITS >= if true vl-over ! then
          dst vl-b @ bq-set
        then
      loop
    loop
  else
    e b - 0 ?do
      a b + i + c@ 48 - vl-d !
      MBQ 0 ?do dst i + c@ 10 * vl-d @ + dup 255 and dst i + c! 8 rshift vl-d ! loop
      vl-d @ if true vl-over ! then
    loop
  then
  q vl-over @ true ;

\ NOP の欄が "..." なら、埋める NOP をその命令としてパターンで組む (NOP のバイトは 0)。
\ 第 5 欄は fixed (既定)・var・pack。axx.py の vliwp() と同じ順に調べる。
\ 第 5 欄は「組み方,スロット 0 の側,テンプレートの側」 (xv-vliw)。
variable vlw-mode  variable vlw-low  variable vlw-left
: vlw-rcomma ( a u -- k ) { a u } u { k }           \ 最後のカンマの位置
  begin k 1- to k  k 0< if true else a k + c@ 44 = then until k ;
: vlw-bad ( a u ma mu -- f ) { a u ma mu }
  mb-reset s"  error - .vliw: " mb+ ma mu mb+ s" , got '" mb+ a u mb+ s" '." mb+ mb-get diag-e false ;
: vlw-sides ( a u -- f ) { a u }
  a u vlw-rcomma { c2 }  a c2 vlw-rcomma { c1 }
  a c1 vliw-trim { ma mu }
  a c1 1+ + c2 c1 - 1- vliw-trim { fa fu }
  a c2 1+ + u c2 - 1- vliw-trim { sa su }
  -1 vlw-mode !  -1 vlw-low !  -1 vlw-left !
  ma mu s" FIXED" str=ci if 0 vlw-mode ! then
  ma mu s" VAR" str=ci if 1 vlw-mode ! then
  ma mu s" PACK" str=ci if 2 vlw-mode ! then
  vlw-mode @ 0< if ma mu s" the mode must be fixed, var or pack" vlw-bad exit then
  fa fu s" HIGH" str=ci if 0 vlw-low ! then
  fa fu s" LOW" str=ci if 1 vlw-low ! then
  vlw-low @ 0< if fa fu s" first= must be high or low" vlw-bad exit then
  sa su s" RIGHT" str=ci if 0 vlw-left ! then
  sa su s" LEFT" str=ci if 1 vlw-left ! then
  vlw-left @ 0< if sa su s" side= must be right or left" vlw-bad exit then
  true ;
: exec-vliw ( row -- ) { r }
  r 1 rf vliw-trim nip 0= r 2 rf vliw-trim nip 0= or if
    s"  error - .vliw: bits= and insn= are required." diag-e exit
  then
  0 0 { ta tu }
  r 4 rf vliw-trim { fa fu }
  fu 0> if fa c@ 34 = else false then if
    fu 2 < if true else fa fu + 1- c@ 34 <> then if
      s"  error - .vliw: the NOP instruction must be a quoted string." diag-e exit
    then
    fa 1+ fu 2 - vliw-normalize vliw-trim to tu to ta
    tu 0= if true else ta c@ 46 = then if
      s"  error - .vliw: the NOP instruction must be an instruction (not empty and not a directive)." diag-e exit
    then
    tu 256 >= if
      s"  error - .vliw: the NOP instruction is too long (at most 255 characters)." diag-e exit
    then
  then
  r 5 rf vlw-sides 0= if exit then
  vlw-mode @ { mode }
  s" .vliw" s" the bundle bits" r 1 rf 0 s" " vexpr if 2drop exit then drop { v1 }
  s" .vliw" s" the instruction bits" r 2 rf 0 s" " vexpr if 2drop exit then drop { v2 }
  s" .vliw" s" the template bits" r 3 rf 0 s" " vexpr if 2drop exit then drop { v3 }
  \ NOP は数をそのまま書けば長さを問わず読む (式なら 256 ビット)
  false { nlit }  false { nover }
  tu 0= if r 4 rf 0 vnop-big vliw-long-lit if to nover drop true to nlit then then
  tu nlit or if q0 else
    s" .vliw" s" the nop value" r 4 rf 0 s" " vexpr if 2drop exit then drop
  then { nopq }
  nlit nover and if
    mb-reset s"  error - .vliw: the nop value has more than " mb+ VLIW-MAXBITS mb-n s"  bits." mb+ mb-get diag-e exit
  then
  \ 範囲は値全体で見る (下位 64 ビットだけでは 0xffffffffffffffff が -1 として通る)。表示も値そのもの
  \ (caxx.c の dir_vliwp()、axx.py の vliwp() と同じ)
  v1 @ { b }  v2 @ { n }  v3 @ { t }
  b 0< b 8192 > or b qn v1 q= 0= or if s"  error - .vliw: bits= is out of range (must be 0..8192)." diag-e exit then
  n 0< n 8192 > or n qn v2 q= 0= or if
    mb-reset s"  error - .vliw: insn=" mb+ v2 q>dec mb+ s"  is out of range (must be 0..8192)." mb+ mb-get diag-e exit
  then
  t 0< t 8192 > or t qn v3 q= 0= or if s"  error - .vliw: template= is out of range (must be 0..8192)." diag-e exit then
  mode vlw-low @ 0<> and if
    s"  error - .vliw: first=low works only in the fixed mode." diag-e exit
  then
  mode if
    \ テンプレートはバンドルの前 (負) か後ろ (正) に置くバイトの語なので、8 の倍数
    t 8 mod if s"  error - .vliw: the var and pack modes need template= that is a multiple of 8." diag-e exit then
    b 0<= b 8 mod 0<> or n 0<= or n 8 mod 0<> or if
      s"  error - .vliw: the var and pack modes need bits= and insn= that are positive multiples of 8." diag-e exit
    then
  then
  mode vliw-mode !  vlw-low @ 0<> vliw-lowfirst !  ta vliw-noptext tu move  tu vliw-noptext-n !
  b vliw-bits !  n vliw-instbits !  vlw-left @ if t negate to t then  t vliw-tmplbits !  true vliw-flag !
  \ NOP のコードの値そのものを (ビット p をバイト p/8 のビット p mod 8 に) 持つ (埋めるときに vnopw がワードに分ける)
  nlit 0= if nopq vnop-big q>bq then
  vnop-big vliw-nop MBQ move
  vnop-big bq-bitlen 7 + 8 / vliw-nopn ! ;

: bang4? ( a u j -- f ) { a u j }                   \ j から `!!!!` か
  j 4 + u > if false exit then
  true 4 0 ?do a j + i + c@ 33 <> if drop false then loop ;
: epic-skipsp ( a u j -- j' ) { a u j }
  begin j u < if a j + c@ dup 32 = swap 9 = or else false then while j 1+ to j repeat j ;
\ EPIC の組の添字リスト (arr) の並び: [索引の数 n][集合の大きさ c0..c(n-1)][集合の値を続けて]
\ [並べ方 (0 書いた順 / 1 sort / 2 番号の並び)][番号の並び n 個 (2 のとき)]
: ia-num! ( n ia k -- ) arr-item >r qn r> item-num! ;
: ia-num ( ia k -- n ) arr-item item-q q>n ;

\ 索引の後ろの `!!!!` は、その命令の後ろの停止 (束の途中の停止。ビット k がスロット k の後ろ)。
\ `{a,b,...}` は索引の集合 (命令の索引がその中にあれば当たる)。第 3 欄は並べ方: `sort` (索引の
\ 小さい順、等しければ書いた順) か、書いた順の命令を置くスロットの番号の並び
\ 解析の途中の状態 (1 語の局所変数を抑えるため。gforth の局所の領域があふれる)
variable epc-ia  variable epc-cnts  variable epc-vals  variable epc-ncap
variable epc-cnt  variable epc-nv  variable epc-stops  variable epc-ok  variable epc-p  variable epc-num
variable epc-ix
\ .epic と命令の索引の値を 32 ビットの符号付きにそろえる (収まらない値はすべて同じ印)。caxx.c の
\ epic_idx_int()、axx.py の _epic_idx() と同じ
-2147483648 constant EPIC-IDX-OUT
: epic-idx ( q -- n ) { q }
  q q>n { n }  n qn q q= 0= if EPIC-IDX-OUT exit then
  n -2147483648 < n 2147483647 > or if EPIC-IDX-OUT exit then
  n ;
: ep-val+ ( q -- ) epic-idx epc-nv @ epc-ncap @ < if epc-vals @ epc-nv @ cells + !  1 epc-nv +! else drop then ;
: epc-cnt+ ( c -- ) epc-cnt @ epc-ncap @ < if epc-cnts @ epc-cnt @ cells + !  1 epc-cnt +! else drop then ;
\ 集合 `{a,b,...}` を読む (j は `{` の位置)
: epc-set ( sa su j -- idx ) { sa su j }
  epc-nv @ { c0 }  j 1+ { idx }
  begin
    sa su idx expr-pat { v ni }
    v ep-val+
    sa su ni epic-skipsp to idx
    idx su < if sa idx + c@ 44 = else false then if idx 1+ to idx false else
      idx su < if sa idx + c@ 125 = else false then if idx 1+ to idx true else
        s"  error - .epic: missing '}' in an index set." diag-e
        false epc-ok !  true
      then
    then
  until
  epc-ok @ if epc-nv @ c0 - epc-cnt+ then
  idx ;
\ 索引の欄を読む
: epc-indices ( sa su -- idx ) { sa su }
  0 { idx }
  begin
    sa su idx epic-skipsp { j }
    j su < if sa j + c@ 123 = else false then if
      sa su j epc-set to idx
    else
      sa su idx expr-pat { v ni }
      v ep-val+  1 epc-cnt+
      ni to idx
    then
    epc-ok @ if
      sa su idx epic-skipsp to j
      sa su j bang4? if
        epc-cnt @ 0> if 1 epc-stops @ epc-cnt @ 1- + c! then
        sa su j 4 + epic-skipsp to idx
      else j to idx then                 \ `{0} , {1}` の `}` の後ろの空白
      idx su < if sa idx + c@ 44 = else false then if idx 1+ to idx false else true then
    else true then
  until idx ;
: epc-put ( n -- ) epc-ia @ epc-p @ ia-num!  1 epc-p +! ;
\ 並べ方の番号の並びを読んで検査する
: epc-order-list ( oa ou -- ) { oa ou }
  epc-cnt @ { cnt }  0 { no } 0 { k }
  false expr-missing !
  begin
    oa ou k expr-pat { v ki }
    no cnt < if v q>n epc-ia @ epc-p @ no + ia-num! then
    no 1+ to no
    oa ou ki epic-skipsp to k
    k ou < if oa k + c@ 44 = else false then if k 1+ to k false else true then
  until
  s" .epic" oa ou pat-missing if false epc-ok ! exit then
  s" .epic" s" the order" oa ou k s" " pat-trailing if false epc-ok ! exit then
  no cnt <> { bad }
  bad 0= if
    cnt 0 ?do
      epc-ia @ epc-p @ i + ia-num { o }
      o 0< o cnt >= or if true to bad then
      i 0 ?do epc-ia @ epc-p @ i + ia-num o = if true to bad then loop
    loop
  then
  bad if
    s"  error - .epic: the order must place each instruction in a different slot (0 to the number of instructions - 1)." diag-e
    false epc-ok !
  then
  cnt epc-p +! ;
\ 添字リストを組む
: epc-build ( oa ou -- ) { oa ou }
  0 epc-p !
  epc-cnt @ epc-put
  epc-cnt @ 0 ?do epc-cnts @ i cells + @ epc-put loop
  epc-nv @ 0 ?do epc-vals @ i cells + @ epc-put loop
  ou 0= if 0 epc-put exit then
  oa ou s" SORT" str=ci if 1 epc-put exit then
  2 epc-put  oa ou epc-order-list ;
\ 停止の並び a (0 なら停止なし) と b (n バイト。any は b に停止があるか) が同じか
: stops-same? ( a b n any -- f ) { a b n any }
  a 0= if any 0= exit then
  any 0= if false exit then
  a n b n compare 0= ;
\ 重複を避けて表に足す
: epc-add ( r -- ) { r }
  epc-ia @ { ia }  epc-p @ { p }  epc-cnt @ { cnt }
  \ 束の途中の停止は索引ごとの 0/1 のバイトの並び (停止が無ければ 0)
  false { anys }  cnt 0 ?do epc-stops @ i + c@ if true to anys then loop
  false { dup? }
  vliw-set @ 0 ?do
    vliw-idx-a i cells + @ { oa2 }
    oa2 arr-n p = if
      true { same }
      p 0 ?do oa2 i arr-item item-q ia i arr-item item-q q= 0= if false to same then loop
      same vliw-stops-a i cells + @ epc-stops @ cnt anys stops-same? and if
        vliw-pat-a i cells + @ vliw-pat-u i cells + @ r 2 rf str=cs vliw-num-a i cells + @ epc-num @ = and if true to dup? then
      then
    then
  loop
  dup? 0= vliw-set @ VLIW-SET-MAX >= and if
    s"  error - .epic: too many .epic declarations." diag-e ia arr-free exit
  then
  dup? 0= if
    anys if cnt allocate throw dup epc-stops @ swap cnt move else 0 then vliw-stops-a vliw-set @ cells + !
    ia vliw-idx-a vliw-set @ cells + !
    epc-num @ vliw-num-a vliw-set @ cells + !
    r 2 rf hdup vliw-pat-u vliw-set @ cells + !  vliw-pat-a vliw-set @ cells + !
    1 vliw-set +!
  else ia arr-free then ;
\ 第 4 欄の束の形式の番号の値 v を検査して置く
: epc-lnum ( v -- ) { v }
  v q-neg? v 255 q-nonneg-gt? or if
    s"  error - .epic: the format number must be 0 to 255." diag-e  false epc-ok !
  else v q>n epc-num ! then ;
: epic-row ( row -- ) { r }
  r 1 rf nip 0= if exit then
  r 1 rf { sa su }
  r 3 rf vliw-trim { oa ou }
  sa su 44 count-ch 1+ epc-ncap !
  epc-ncap @ 3 * oa ou 44 count-ch + 8 + arr-new epc-ia !
  epc-ncap @ cells allocate throw epc-cnts !
  epc-ncap @ cells allocate throw epc-vals !
  epc-ncap @ 1 max allocate throw epc-stops !  epc-stops @ epc-ncap @ 1 max erase
  0 epc-cnt !  0 epc-nv !  true epc-ok !
  false expr-missing !
  sa su epc-indices epc-ix !
  epc-ok @ if
    s" .epic" sa su pat-missing if false epc-ok ! else
      s" .epic" s" an index" sa su epc-ix @ s" " pat-trailing if false epc-ok ! then
    then
  then
  epc-ok @ if
    epc-cnt @ 0> if epc-stops @ epc-cnt @ 1- + c@ else 0 then if
      s"  error - .epic: '!!!!' after the last index code (the stop at the end of the bundle is the value of !!!! in the template)." diag-e
      false epc-ok !
    then
  then
  epc-ok @ if oa ou epc-build then
  \ 第 4 欄: 束の形式の番号 (.vliw::format=。0 か省けば既定の形式)
  0 epc-num !
  epc-ok @ if r 4 rf vliw-trim nip if
    s" .epic" s" the format number" r 4 rf 0 s" " vexpr if 2drop false epc-ok ! else drop epc-lnum then
  then then
  epc-cnts @ free throw  epc-vals @ free throw
  epc-ok @ 0= if epc-ia @ arr-free  epc-stops @ free throw exit then
  epc-p @ epc-ia @ !  \ 個数を格納
  r epc-add
  epc-stops @ free throw ;
: exec-epic ( row -- ) epic-row ;

\ `slots=`・`nest=` のテンプレートのマスク (dst-t へ) とスロットのマスクの並び (dst-s へ。bq の並び) を読む。
\ どのスロットのマスクも 1〜width ビット (負なら問わない) を立て (立てたビットの数がそのスロットの命令の幅)、
\ マスクどうし (テンプレートとも) は重ならないこと。数をそのまま書いたマスクは VLIW-MAXBITS まで長さを問わず
\ 読む (式なら 256 ビット)。読めればマスクの数、だめなら -1 (axx.py の _vliw_masks() と同じ検査)
variable vm-badval  variable vm-over  variable vm-k  variable vm-ov
create vm-tmp MBQ allot  create vm-seen MBQ allot
: vliw-masks ( wa wu ta tu sa su width dst-t dst-s -- n ) { wa wu ta tu sa su width dt ds }
  false vm-badval !  false vm-over !
  dt MBQ erase
  ta tu vliw-trim nip if
    ta tu 0 dt vliw-long-lit if
      vm-over @ or vm-over !  drop
    else
      wa wu s" the template mask" ta tu 0 s" " vexpr if 2drop -1 exit then drop { v }
      v q-neg? if true vm-badval ! then
      v dt q>bq
    then
  then
  0 { n } 0 { k }
  sa su vliw-trim nip if
    begin
      sa su k vm-tmp vliw-long-lit if
        vm-ov !  vm-k !
        vm-ov @ if true vm-over ! then
        n VLIW-MAXMASK < vm-tmp bq-zero? and vm-ov @ 0= and if true vm-badval ! then
      else
        wa wu s" a slot mask" sa su k s" ," vexpr if 2drop -1 exit then vm-k ! { v }
        n VLIW-MAXMASK < v q-zero? v q-neg? or and if true vm-badval ! then
        v vm-tmp q>bq
      then
      n VLIW-MAXMASK < if vm-tmp ds n MBQ * + MBQ move then
      n 1+ to n
      sa su vm-k @ epic-skipsp to k
      k su < if sa k + c@ 44 = else false then if k 1+ to k false else true then
    until
  then
  n 0= vm-badval @ or if
    mb-reset s"  error - " mb+ wa wu mb+ s" : give the template mask and at least one slot mask (positive)." mb+ mb-get diag-e -1 exit
  then
  n VLIW-MAXMASK > if
    mb-reset s"  error - " mb+ wa wu mb+ s" : at most " mb+ VLIW-MAXMASK mb-n s"  slot masks." mb+ mb-get diag-e -1 exit
  then
  vm-over @ if
    mb-reset s"  error - " mb+ wa wu mb+ s" : a mask has bits beyond " mb+ VLIW-MAXBITS mb-n s" ." mb+ mb-get diag-e -1 exit
  then
  dt vm-seen MBQ move
  n 0 ?do
    width 0>= if ds i MBQ * + bq-popcnt width > else false then if
      mb-reset s"  error - " mb+ wa wu mb+ s" : a slot mask must have 1 to " mb+
      width mb-n s"  bits set (the instruction bits)." mb+ mb-get diag-e -1 unloop exit
    then
    vm-seen ds i MBQ * + bq-overlap? if
      mb-reset s"  error - " mb+ wa wu mb+ s" : the masks overlap." mb+ mb-get diag-e -1 unloop exit
    then
    vm-seen ds i MBQ * + bq-or!
  loop
  n ;
\ マスクの並び (テンプレートと n 個のスロット) の、立っているいちばん上のビットの位置 + 1
: vm-bitlen ( dt ds n -- hi ) { dt ds n } dt bq-bitlen n 0 ?do ds i MBQ * + bq-bitlen max loop ;

\ `.vliw::slots::<テンプレートのマスク>::<スロットのマスク>,...[::<番号>[::<束のビット数>]]` — fixed の
\ バンドルの欄の置き場所。番号 (1〜255) をつければ、その番号を書いた .epic の行に当たった束だけが使う形式
\ (入れ子の束ではその段の nest= のマスクの代わり)。番号 0 か省けば既定の形式。束のビット数 (1〜8192) を
\ 書けば、その形式の束はそのビット数 (axx.py の vliw_slots() と同じ)
create vm-t MBQ allot  VLIW-MAXMASK MBQ * lazy vm-s
create vm-tq QB allot  VLIW-MAXMASK QB * lazy vm-sq
create lay-new LAYSZ allot  variable lay-nt  variable lay-put  variable lay-t
: lay-push ( a -- ) lay-t @ lay-nt @ LAYSZ * + LAYSZ move  1 lay-nt +! ;
: lay-what ( row -- a u ) 3 rf vliw-trim nip if s" .vliw::format" else s" .vliw::slots" then ;
: exec-vliw-slots ( row -- ) { r }
  0 { num }  0 { bits }
  r 3 rf vliw-trim nip if
    r lay-what s" the number" r 3 rf 0 s" " vexpr if 2drop exit then drop { v }
    v q-neg? if -1 else v 255 q-nonneg-gt? if 256 else v q>n then then to num
  then
  r 4 rf vliw-trim nip if
    r lay-what s" the bundle bits" r 4 rf 0 s" " vexpr if 2drop exit then drop { v2 }
    v2 q-neg? if -1 else v2 VLIW-MAXBITS q-nonneg-gt? if VLIW-MAXBITS 1+ else v2 q>n then then to bits
    bits 1 < bits VLIW-MAXBITS > or if
      mb-reset s"  error - " mb+ r lay-what mb+ s" : the bundle bits must be 1 to " mb+ VLIW-MAXBITS mb-n s" ." mb+ mb-get diag-e exit
    then
  then
  num 0< num 255 > or if mb-reset s"  error - " mb+ r lay-what mb+ s" : the number must be 0 to 255." mb+ mb-get diag-e exit then
  r lay-what r 1 rf r 2 rf -1 vm-t vm-s vliw-masks { n }
  n 0< if exit then
  bits if vm-t vm-s n vm-bitlen bits > else false then if
    mb-reset s"  error - " mb+ r lay-what mb+ s" : a mask has bits beyond the bundle bits." mb+ mb-get diag-e exit
  then
  num 0= if
    true VG-HASL vg !  n VG-NLS vg !  bits VG-LBITS vg !
    vm-t MBQ vbytes-intern VG-LT vg !  vm-s n MBQ * vbytes-intern VG-LS vg !
    exit
  then
  \ 番号つきの表を写して番号 num を替え (無ければ番号の順に足し)、同じ中身の表にまとめる
  num lay-new !  bits lay-new cell+ !  n lay-new 2 cells + !
  vm-t MBQ vbytes-intern lay-new 3 cells + !  vm-s n MBQ * vbytes-intern lay-new 4 cells + !
  VG-NLAYS vg @ 1+ LAYSZ * allocate throw lay-t !
  0 lay-nt !  false lay-put !
  VG-NLAYS vg @ 0 ?do
    VG-LAYS vg @ i LAYSZ * + @ num >= lay-put @ 0= and if lay-new lay-push  true lay-put ! then
    VG-LAYS vg @ i LAYSZ * + @ num <> if VG-LAYS vg @ i LAYSZ * + lay-push then
  loop
  lay-put @ 0= if lay-new lay-push then
  lay-t @ lay-nt @ LAYSZ * vbytes-intern VG-LAYS vg !  lay-nt @ VG-NLAYS vg !
  lay-t @ free throw ;

: lower-name? ( a u -- f ) { a u }                 \ [a-z][a-z0-9_]* (空も可)
  u 0= if true exit then
  a c@ dup 97 >= swap 122 <= and 0= if false exit then
  true u 1 ?do a i + c@ { c } c 97 >= c 122 <= and c 48 >= c 57 <= and or c 95 = or 0= if drop false then loop ;

\ `.vliw::nest=1::<ビット数>::<命令のビット数>::<テンプレートのマスク>::<スロットのマスク>,...[::<関数>]`
\ — var・pack のパケットの 1 スロットを `!!&` で結んだ命令の入れ子のバンドルとして組む
\ (axx.py の vliw_nest() と同じ)
: vliw-nest-impl ( row a u -- ) { r da du }
  r 4 rf vliw-trim nip 0= if
    mb-reset s"  error - " mb+ da du mb+ s"  needs bits=, insn= and slots=." mb+ mb-get diag-e exit
  then
  da du s" the bits" r 1 rf 0 s" " vexpr if 2drop exit then drop { bq }
  da du s" the instruction bits" r 2 rf 0 s" " vexpr if 2drop exit then drop { nq }
  bq q-neg? bq 256 q-nonneg-gt? or if -1 else bq q>n then { b }
  nq q-neg? nq 256 q-nonneg-gt? or if -1 else nq q>n then { n }
  b 1 < b 256 > or n 1 < or n b > or if
    mb-reset s"  error - " mb+ da du mb+ s" : the bits must be 1-256 and the instruction bits 1 to the bits." mb+ mb-get diag-e exit
  then
  da du r 3 rf r 4 rf n vm-t vm-s vliw-masks { ns }
  ns 0< if exit then
  vm-t vm-s ns vm-bitlen b > if
    mb-reset s"  error - " mb+ da du mb+ s" : a mask has bits beyond the bundle bits." mb+ mb-get diag-e exit
  then
  vm-t bq>q vm-tq q!
  ns 0 ?do vm-s i MBQ * + bq>q vm-sq i QB * + q! loop
  r 5 rf vliw-trim { fa fu }
  fa fu lower-name? 0= fu 127 > or if
    mb-reset s"  error - " mb+ da du mb+ s" : '" mb+ fa fu mb+ s" ' is not a function name." mb+ mb-get diag-e exit
  then
  true VG-HASS vg !  b VG-SBITS vg !  n VG-SN vg !  ns VG-NSM vg !
  fa VG-FN vg fu move  fu VG-FNU vg !
  vm-tq VG-ST vg q!  vm-sq ns vmask-intern VG-SS vg ! ;
: nest-name ( lv -- a u ) s" .vliw::nest=" rot n>s sconcat ;
: exec-vliw-nest ( row -- ) 1 nest-name vliw-nest-impl ;

\ `reloc=` の行の (位置, PC の基点, 関数) の綴り。欄が 1 つ (`.vliw::reloc::word`) なら第 2 欄に入っている
\ (axx.py の _vliw_reloc_fields())
: vliw-reloc-fields ( row -- pa pu ba bu fa fu ) { r }
  r 1 rf nip 0= if r 2 rf s" " s" " exit then
  r 1 rf r 2 rf r 3 rf ;
\ `.vliw::reloc::<位置>[::<PC の基点>[::<関数>]]` — 束の中のリロケーションの決め方。位置は word (欄の本当の
\ ワード位置) か式 (束の番地からのバイト。式の !!@ はスロットの番号)、PC の基点は bundle か offset (省けば
\ word なら offset、式なら bundle)、関数は (型, スロットの番号) → 型。位置を省けば既定に戻す
\ (axx.py の vliw_reloc() と同じ)
: exec-vliw-reloc ( row -- ) { r }
  r vliw-reloc-fields vliw-trim { fa fu } vliw-trim { ba bu } vliw-trim { pa pu }
  pu 0= if false VG-HASR vg !  exit then
  pa pu s" word" str=ci { word }
  bu 0= if word else
    ba bu s" bundle" str=ci if false else
      ba bu s" offset" str=ci if true else
        mb-reset s"  error - .vliw::reloc: the PC base must be bundle or offset, got '" mb+ ba bu mb+ s" '." mb+ mb-get diag-e exit
      then
    then
  then { pcoff }
  fa fu lower-name? 0= if
    mb-reset s"  error - .vliw::reloc: the function must be a name, got '" mb+ fa fu mb+ s" '." mb+ mb-get diag-e exit
  then
  true VG-HASR vg !  word VG-RWORD vg !  pcoff VG-RPCOFF vg !
  word if s" " else pa pu intern then VG-RPOS vg cell+ ! VG-RPOS vg !
  fa fu intern VG-RFN vg cell+ ! VG-RFN vg ! ;
\ `nest=2` 〜 `nest=255`: 段 lv の入れ子の宣言 (書き方は nest=1 と同じ)。1 段目の欄で読んでから、段の
\ 宣言の表を写して段 lv を替え (同じ中身の表にまとめる)、1 段目の欄を元へ戻す
create nest-tmp SUBDSZ allot
: exec-vliw-nestn ( row lv -- ) { r lv }
  nest-tmp sub-save  false VG-HASS vg !
  r lv nest-name vliw-nest-impl
  VG-HASS vg @ if
    VG-NSUBD vg @ lv 1- max { nn }
    nn SUBDSZ * 1 max allocate throw { t }
    t nn SUBDSZ * erase
    VG-NSUBD vg @ if VG-SUBN vg @ t VG-NSUBD vg @ SUBDSZ * move then
    t lv 2 - SUBDSZ * + sub-save
    t nn SUBDSZ * vbytes-intern VG-SUBN vg !  nn VG-NSUBD vg !
    t free throw
  then
  nest-tmp sub-load ;
