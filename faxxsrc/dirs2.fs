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

\ NOP の欄が "..." なら、埋める NOP をその命令としてパターンで組む (NOP のバイトは 0)。
\ 第 5 欄は fixed (既定)・var・pack。axx.py の vliwp() と同じ順に調べる。
: exec-vliw ( row -- ) { r }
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
  r 5 rf vliw-trim { ma mu }
  -1 { mode }
  mu 0= if 0 to mode then
  ma mu s" FIXED" str=ci if 0 to mode then
  ma mu s" VAR" str=ci if 1 to mode then
  ma mu s" PACK" str=ci if 2 to mode then
  mode 0< if
    mb-reset s"  error - .vliw: the mode must be fixed, var or pack, got '" mb+ ma mu mb+ s" '." mb+ mb-get diag-e exit
  then
  r 1 rf 0 expr-pat drop { v1 }  r 2 rf 0 expr-pat drop { v2 }
  r 3 rf 0 expr-pat drop { v3 }
  tu if 0 else r 4 rf 0 expr-pat drop @ then { nop }
  v1 @ { b }  v2 @ { n }  v3 @ { t }
  b -8192 < b 8192 > or if s"  error - .vliw: vliwbits is out of range (must be -8192..8192)." diag-e exit then
  n -8192 < n 8192 > or if
    mb-reset s"  error - .vliw: vliwinstbits " mb+ n mb-n s"  is out of range (must be -8192..8192)." mb+ mb-get diag-e exit
  then
  \ 負の命令のビット数は、スロット 0 を下位に置く (fixed だけ)
  n 0< { lowfirst }  n abs to n
  t -8192 < t 8192 > or if s"  error - .vliw: vliwtemplatebits is out of range (must be -8192..8192)." diag-e exit then
  mode if
    \ テンプレートはバンドルの前 (負) か後ろ (正) に置くバイトの語なので、8 の倍数
    t 8 mod if s"  error - .vliw: the var and pack modes need vliwtemplatebits that is a multiple of 8." diag-e exit then
    b 0<= b 8 mod 0<> or n 0<= or n 8 mod 0<> or lowfirst or if
      s"  error - .vliw: the var and pack modes need vliwbits and vliwinstbits that are positive multiples of 8." diag-e exit
    then
  then
  mode vliw-mode !  lowfirst vliw-lowfirst !  ta vliw-noptext tu move  tu vliw-noptext-n !
  b vliw-bits !  n vliw-instbits !  t vliw-tmplbits !  true vliw-flag !
  \ NOP のコードの値そのものを 8 バイトで持つ (埋めるときに vnopw がワードに分ける)
  8 vliw-nopn !
  8 0 ?do nop 255 and vliw-nop i + c!  nop 8 rshift to nop loop ;

: bang4? ( a u j -- f ) { a u j }                   \ j から `!!!!` か
  j 4 + u > if false exit then
  true 4 0 ?do a j + i + c@ 33 <> if drop false then loop ;
: epic-skipsp ( a u j -- j' ) { a u j }
  begin j u < if a j + c@ dup 32 = swap 9 = or else false then while j 1+ to j repeat j ;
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

\ EPIC の組の添字リスト (arr) の並び: [索引の数 n][集合の大きさ c0..c(n-1)][集合の値を続けて]
\ [並べ方 (0 書いた順 / 1 sort / 2 番号の並び)][番号の並び n 個 (2 のとき)]
: ia-num! ( n ia k -- ) arr-item >r qn r> item-num! ;
: ia-num ( ia k -- n ) arr-item item-q q>n ;

\ 索引の後ろの `!!!!` は、その命令の後ろの停止 (束の途中の停止。ビット k がスロット k の後ろ)。
\ `{a,b,...}` は索引の集合 (命令の索引がその中にあれば当たる)。第 3 欄は並べ方: `sort` (索引の
\ 小さい順、等しければ書いた順) か、書いた順の命令を置くスロットの番号の並び
\ 解析の途中の状態 (1 語の局所変数を抑えるため。gforth の局所の領域があふれる)
variable epc-ia  variable epc-cnts  variable epc-vals  variable epc-ncap
variable epc-cnt  variable epc-nv  variable epc-stops  variable epc-ok  variable epc-p
: ep-val+ ( q -- ) q>n epc-nv @ epc-ncap @ < if epc-vals @ epc-nv @ cells + !  1 epc-nv +! else drop then ;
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
: epc-indices ( sa su -- ) { sa su }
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
      then
      idx su < if sa idx + c@ 44 = else false then if idx 1+ to idx false else true then
    else true then
  until ;
: epc-put ( n -- ) epc-ia @ epc-p @ ia-num!  1 epc-p +! ;
\ 並べ方の番号の並びを読んで検査する
: epc-order-list ( oa ou -- ) { oa ou }
  epc-cnt @ { cnt }  0 { no } 0 { k }
  begin
    oa ou k expr-pat { v ki }
    no cnt < if v q>n epc-ia @ epc-p @ no + ia-num! then
    no 1+ to no
    oa ou ki epic-skipsp to k
    k ou < if oa k + c@ 44 = else false then if k 1+ to k false else true then
  until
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
      same vliw-stops-a i cells + @ epc-stops @ cnt anys stops-same? and if vliw-pat-a i cells + @ vliw-pat-u i cells + @ r 2 rf str=cs if true to dup? then then
    then
  loop
  dup? 0= vliw-set @ VLIW-SET-MAX >= and if
    s"  error - .epic: too many .epic declarations." diag-e ia arr-free exit
  then
  dup? 0= if
    anys if cnt allocate throw dup epc-stops @ swap cnt move else 0 then vliw-stops-a vliw-set @ cells + !
    ia vliw-idx-a vliw-set @ cells + !
    r 2 rf hdup vliw-pat-u vliw-set @ cells + !  vliw-pat-a vliw-set @ cells + !
    1 vliw-set +!
  else ia arr-free then ;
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
  sa su epc-indices
  epc-ok @ if
    epc-cnt @ 0> if epc-stops @ epc-cnt @ 1- + c@ else 0 then if
      s"  error - .epic: '!!!!' after the last index code (the stop at the end of the bundle is the value of !!!! in the template)." diag-e
      false epc-ok !
    then
  then
  epc-ok @ if oa ou epc-build then
  epc-cnts @ free throw  epc-vals @ free throw
  epc-ok @ 0= if epc-ia @ arr-free  epc-stops @ free throw exit then
  epc-p @ epc-ia @ !  \ 個数を格納
  r epc-add
  epc-stops @ free throw ;
: exec-epic ( row -- ) epic-row ;

\ `.vliwlayout`・`.vliwsub` のテンプレートのマスク (dst-t へ) とスロットのマスクの並び (dst-s へ) を読む。
\ どのスロットのマスクも 1〜width ビット (負なら問わない) を立て (立てたビットの数がそのスロットの命令の幅)、
\ マスクどうし (テンプレートとも) は重ならないこと。読めればマスクの数、だめなら -1 (axx.py の _vliw_masks() と同じ検査)
: vliw-masks ( wa wu ta tu sa su width dst-t dst-s -- n ) { wa wu ta tu sa su width dt ds }
  ta tu vliw-trim nip if ta tu 0 expr-pat drop else q0 then dt q!
  0 { n } 0 { k }
  sa su vliw-trim nip if
    begin
      sa su k expr-pat { v ki }
      n VLIW-MAXMASK < if v ds n QB * + q! then
      n 1+ to n
      sa su ki epic-skipsp to k
      k su < if sa k + c@ 44 = else false then if k 1+ to k false else true then
    until
  then
  n 0= dt q-neg? or { bad }
  n VLIW-MAXMASK min 0 ?do ds i QB * + dup q-zero? swap q-neg? or if true to bad then loop
  bad if
    mb-reset s"  error - " mb+ wa wu mb+ s" : give the template mask and at least one slot mask (positive)." mb+ mb-get diag-e -1 exit
  then
  n VLIW-MAXMASK > if
    mb-reset s"  error - " mb+ wa wu mb+ s" : at most " mb+ VLIW-MAXMASK mb-n s"  slot masks." mb+ mb-get diag-e -1 exit
  then
  dt qcopy { seen }
  n 0 ?do
    width 0>= if ds i QB * + q-popcnt width > else false then if
      mb-reset s"  error - " mb+ wa wu mb+ s" : a slot mask must have 1 to " mb+
      width mb-n s"  bits set (the instruction bits)." mb+ mb-get diag-e -1 unloop exit
    then
    seen ds i QB * + qand q-zero? 0= if
      mb-reset s"  error - " mb+ wa wu mb+ s" : the masks overlap." mb+ mb-get diag-e -1 unloop exit
    then
    seen ds i QB * + qor to seen
  loop
  n ;

\ `.vliwlayout::<テンプレートのマスク>::<スロットのマスク>,...` — fixed のバンドルの欄の置き場所
\ (axx.py の vliwlayout() と同じ)
create vm-t QB allot  create vm-s VLIW-MAXMASK QB * allot
: exec-vliwlayout ( row -- ) { r }
  s" .vliwlayout" r 1 rf r 2 rf -1 vm-t vm-s vliw-masks { n }
  n 0< if exit then
  true VG-HASL vg !  n VG-NLS vg !
  vm-t VG-LT vg q!  vm-s n vmask-intern VG-LS vg ! ;

: lower-name? ( a u -- f ) { a u }                 \ [a-z][a-z0-9_]* (空も可)
  u 0= if true exit then
  a c@ dup 97 >= swap 122 <= and 0= if false exit then
  true u 1 ?do a i + c@ { c } c 97 >= c 122 <= and c 48 >= c 57 <= and or c 95 = or 0= if drop false then loop ;

\ `.vliwsub::<ビット数>::<命令のビット数>::<テンプレートのマスク>::<スロットのマスク>,...[::<関数>]`
\ — var・pack のパケットの 1 スロットを `!!&` で結んだ命令の入れ子のバンドルとして組む
\ (axx.py の vliwsub() と同じ)
: vliwsub-impl ( row a u -- ) { r da du }
  r 4 rf vliw-trim nip 0= if
    mb-reset s"  error - " mb+ da du mb+ s"  needs bits, instruction bits, a template mask and slot masks." mb+ mb-get diag-e exit
  then
  r 1 rf 0 expr-pat drop { bq }  r 2 rf 0 expr-pat drop { nq }
  bq q-neg? bq 256 q-nonneg-gt? or if -1 else bq q>n then { b }
  nq q-neg? nq 256 q-nonneg-gt? or if -1 else nq q>n then { n }
  b 1 < b 256 > or n 1 < or n b > or if
    mb-reset s"  error - " mb+ da du mb+ s" : the bits must be 1-256 and the instruction bits 1 to the bits." mb+ mb-get diag-e exit
  then
  da du r 3 rf r 4 rf n vm-t vm-s vliw-masks { ns }
  ns 0< if exit then
  vm-t qcopy { all }
  ns 0 ?do all vm-s i QB * + qor to all loop
  b 256 < if all b qshr q-zero? 0= else false then if
    mb-reset s"  error - " mb+ da du mb+ s" : a mask has bits beyond the bundle bits." mb+ mb-get diag-e exit
  then
  r 5 rf vliw-trim { fa fu }
  fa fu lower-name? 0= fu 127 > or if
    mb-reset s"  error - " mb+ da du mb+ s" : '" mb+ fa fu mb+ s" ' is not a function name." mb+ mb-get diag-e exit
  then
  true VG-HASS vg !  b VG-SBITS vg !  n VG-SN vg !  ns VG-NSM vg !
  fa VG-FN vg fu move  fu VG-FNU vg !
  vm-t VG-ST vg q!  vm-s ns vmask-intern VG-SS vg ! ;
: exec-vliwsub ( row -- ) s" .vliwsub" vliwsub-impl ;

\ `.vliwreloc` の行の (位置, PC の基点, 関数) の綴り。欄が 1 つ (`.vliwreloc::word`) なら第 2 欄に入っている
\ (axx.py の _vliwreloc_fields())
: vliwreloc-fields ( row -- pa pu ba bu fa fu ) { r }
  r 1 rf nip 0= if r 2 rf s" " s" " exit then
  r 1 rf r 2 rf r 3 rf ;
\ `.vliwreloc::<位置>[::<PC の基点>[::<関数>]]` — 束の中のリロケーションの決め方。位置は word (欄の本当の
\ ワード位置) か式 (束の番地からのバイト。式の !!@ はスロットの番号)、PC の基点は bundle か offset (省けば
\ word なら offset、式なら bundle)、関数は (型, スロットの番号) → 型。位置を省けば既定に戻す
\ (axx.py の vliwreloc() と同じ)
: exec-vliwreloc ( row -- ) { r }
  r vliwreloc-fields vliw-trim { fa fu } vliw-trim { ba bu } vliw-trim { pa pu }
  pu 0= if false VG-HASR vg !  exit then
  pa pu s" word" str=ci { word }
  bu 0= if word else
    ba bu s" bundle" str=ci if false else
      ba bu s" offset" str=ci if true else
        mb-reset s"  error - .vliwreloc: the PC base must be bundle or offset, got '" mb+ ba bu mb+ s" '." mb+ mb-get diag-e exit
      then
    then
  then { pcoff }
  fa fu lower-name? 0= if
    mb-reset s"  error - .vliwreloc: the function must be a name, got '" mb+ fa fu mb+ s" '." mb+ mb-get diag-e exit
  then
  true VG-HASR vg !  word VG-RWORD vg !  pcoff VG-RPCOFF vg !
  word if s" " else pa pu intern then VG-RPOS vg cell+ ! VG-RPOS vg !
  fa fu intern VG-RFN vg cell+ ! VG-RFN vg ! ;
\ `.vliwsub2` 〜 `.vliwsub255`: 段 lv の入れ子の宣言 (書き方は .vliwsub と同じ)。1 段目の欄で読んでから、段の
\ 宣言の表を写して段 lv を替え (同じ中身の表にまとめる)、1 段目の欄を元へ戻す
create vsub-tmp SUBDSZ allot
: exec-vliwsubn ( row lv -- ) { r lv }
  vsub-tmp sub-save  false VG-HASS vg !
  r r 0 rf vliw-trim vliwsub-impl
  VG-HASS vg @ if
    VG-NSUBD vg @ lv 1- max { nn }
    nn SUBDSZ * 1 max allocate throw { t }
    t nn SUBDSZ * erase
    VG-NSUBD vg @ if VG-SUBN vg @ t VG-NSUBD vg @ SUBDSZ * move then
    t lv 2 - SUBDSZ * + sub-save
    t nn SUBDSZ * vbytes-intern VG-SUBN vg !  nn VG-NSUBD vg !
    t free throw
  then
  vsub-tmp sub-load ;
