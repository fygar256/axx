\ mini4.fs -- ミニ言語: 制御文、実行の入口、.call の引数 (ObjectGenerator.mini_call)

decimal

: mi-while ( s -- ) { s }
  begin
    s 0 sf @ mi-eval mi-truth
  while
    mi-tick
    s 1 mi-for-body if exit then
  repeat ;

: mi-if ( s -- ) { s }
  s 0 sf @ mi-eval mi-truth if s 1 sf @ mi-block else s 2 sf @ mi-block then ;

: for-bounds ( s -- start stop step ) { s }
  s 2 sf @ { n }  s 3 sf @ { p }
  3 cells mi-alloc { b }
  n 0 ?do p i cells + @ mi-eval s" a range bound" need-int q>n b i cells + ! loop
  n 1 = if 0 b @ 1 exit then
  n 2 = if b @ b cell+ @ 1 exit then
  b @ b cell+ @ b 2 cells + @ ;

: mi-for ( s -- ) { s }
  s for-bounds { start stop step }
  step 0= if rt-head s" range() step must not be zero" mb+ mini-throw then
  start { i }
  begin step 0> if i stop < else i stop > then while
    mi-tick
    i mi-n s 0 sf s@ mini-set
    s 4 mi-for-body if exit then
    i step + to i
  repeat ;

: mi-forin ( s -- ) { s }
  s 2 sf @ mi-eval { arr }
  arr v-kind 0= if rt-head s" '.for " mb+ s 0 sf s@ mb+ s"  in' needs an array or a string" mb+ mini-throw then
  arr mi-copy { cp }
  cp v-str? if cp v-str nip else cp ma-len then 0 ?do
    mi-tick
    cp v-str? if cp v-str drop i + c@ mi-n else cp i ma-ref mi-copy then s 0 sf s@ mini-set
    s 3 mi-for-body if unloop exit then
  loop ;

: mi-exec-impl ( s -- ) { s }
  s sn-set-pos
  mi-tick
  s @ case
    S-ASSIGN of s 3 sf @ mi-eval s 2 sf @ s 7 sf @ s 8 sf @ s 0 sf s@ mini-store endof
    S-CALLASSIGN of s mi-callassign endof
    S-EMIT of s 0 sf @ 0 ?do s 1 sf @ i cells + @ mi-eval emit-value loop endof
    S-RAISE of s mi-raise endof
    S-ECHO of s mi-echo endof
    S-CALL of s mi-call-stmt endof
    S-BREAK of 1 ctl-m ! endof
    S-CONT of 2 ctl-m ! endof
    S-RETURN of s 0 sf @ ?dup if mi-eval else 0 then mini-ret ! 3 ctl-m ! endof
    S-NONLOCAL of s mi-nonlocal endof
    S-GLOBAL of s mi-global endof
    S-IF of s mi-if endof
    S-WHILE of s mi-while endof
    S-FOR of s mi-for endof
    S-FORIN of s mi-forin endof
    rt-head s" bad statement" mb+ mini-throw
  endcase ;
bind mi-exec-impl mi-exec

\ 関数を走らせる。返り値は mini-ret の写し (なければ 0)
: mini-run ( f args n -- ret|0 ) { f args n }
  0 nout !  0 steps !  0 nframes !  0 ctl-m !
  fallback-names om-clear
  f mf-file drop f mf-file nip f mf-line set-rt
  false gl-loaded !
  \ .global で書いたグローバルは、誤りで抜けたときもヒープへ書き戻す (axx.py と同じ)
  f args n ['] mi-call catch ?dup if >r gl-store r> throw then
  gl-store ;

\ ---- .let の初期値 (axx.py の Assembler._eval_lets() と同じ) ----
\ 式はミニ言語の式。前の .let の名前と関数は使えるが、ラベルと $$ は使えない。
1 lazy-om let-nl
: eval-let ( i -- ) { i }
  i let-ent { e }
  e 2 cells + s@ e 4 cells + @ { fa fu ln }
  fa fu ln set-pos  fa fu ln set-rt
  e s@ fa fu ln mini-lex
  ntok @ 3 < { bad }                     \ ccforth の else を避ける
  bad 0= if 0 tk-kind 2 <> 1 tk-kind 6 <> or 1 tk-s s" =" str=cs 0= or to bad then
  bad if ps-err-head s" '.let' needs 'name=expression'" mb+ mini-throw then
  0 tk-s pstr { na nu }
  2 xp-start xp-parse-all { ex }
  ex mi-eval mi-copy  na nu gl-work om-put ! ;
: eval-lets-impl ( -- )
  gl-heap gl-free-vals
  lets-n @ 0 ?do
    0 mia-top !  0 nout !  0 steps !  0 ctl-m !
    true letmode !  false gl-loaded !  gl-load
    \ 一番外の枠はグローバルの表そのもの
    gl-work fr-vars !  let-nl fr-nl !  0 fr-gl !  0 fr-func !  1 nframes !
    i ['] eval-let catch ?dup if
      nip dup X-MINI <> if throw then drop
      mb-reset s"  error - " mb+ merr-buf merr-u @ mb+ mb-get diag-e
    then
    gl-store  false letmode !  0 nframes !
  loop
  gl-heap gl-init gl-copy ;
variable gl-line-set
\ ---- .global(名前, k) (内部の綴りは #>(k)名前) の先読み (axx.py の _LookAhead、caxx.c の LookAhead) ----
\ la-na la-nu はパターンファイルの #> が読むグローバルの名前、la-cur はこのパスの行ごとの値 (行 i の名前 j は
\ i * la-nn + j 番目のセル。ヒープの値)、la-prev は前のパス (パス 1 の前の反復か、パス 2 なら最後の反復) の値
1024 constant LA-MAXN
LA-MAXN cells lazy la-na  LA-MAXN cells lazy la-nu
variable la-prev  0 la-prev !  variable la-nprev  0 la-nprev !
variable la-cur  0 la-cur !  variable la-ncur  0 la-ncur !  variable la-ccur  0 la-ccur !
\ パスの頭: このパスの値を前のパスの値にして、数え直す
: la-begin-pass ( -- )
  la-prev @ ?dup if
    la-nprev @ la-nn @ * 0 ?do dup i cells + @ pv-free loop free throw
  then
  la-cur @ la-prev !  la-ncur @ la-nprev !
  0 la-cur !  0 la-ncur !  0 la-ccur !  0 la-count !  -1 la-line ! ;
\ 行を組み終えたときのグローバルの値を積む
: la-record-impl ( -- )
  la-ncur @ la-ccur @ >= if
    la-ccur @ 2* 64 max la-ccur !
    la-cur @ ?dup if la-ccur @ la-nn @ * cells resize throw else la-ccur @ la-nn @ * cells 1 max allocate throw then la-cur !
  then
  la-nn @ 0 ?do
    la-na i cells + @ la-nu i cells + @ gl-heap om-find ?dup if @ pv-dup else q0 mi-int pv-dup then
    la-cur @ la-ncur @ la-nn @ * i + cells + !
  loop
  1 la-ncur +!  1 la-count +! ;
\ 名前 a u の番号 (無ければ -1)
: la-index ( a u -- j ) { a u }
  -1 la-nn @ 0 ?do la-na i cells + @ la-nu i cells + @ a u str=cs if drop i leave then loop ;
\ パターンファイルの欄の綴り a u から、#>名前・#>(k)名前 が読む名前を集める (書いた順、重複なし。axx.py の
\ _la_scan_names())
variable las-q  variable las-d  variable las-h  variable las-e
: la-namech? ( c -- f ) dup 95 = over 48 58 within or over 65 91 within or swap 97 123 within or ;
: la-scan-text ( a u -- ) { a u }
  0 las-q !
  begin las-q @ 1+ u < while
    a las-q @ + c@ 35 = a las-q @ + 1+ c@ 62 = and if
      las-q @ 2 + las-q !
      las-q @ u < if a las-q @ + c@ 40 = else false then if
        0 las-d !  false las-e !
        begin las-q @ u < las-e @ 0= and while
          a las-q @ + c@ 40 = if 1 las-d +! then
          a las-q @ + c@ 41 = if -1 las-d +!  las-d @ 0= if true las-e ! then then
          1 las-q +!
        repeat
      then
      las-q @ las-h !
      begin las-q @ u < if a las-q @ + c@ la-namech? else false then while 1 las-q +! repeat
      las-q @ las-h @ > if
        a las-h @ + las-q @ las-h @ - la-index 0< la-nn @ LA-MAXN < and if
          a las-h @ + las-q @ las-h @ - intern la-nu la-nn @ cells + !  la-na la-nn @ cells + !  1 la-nn +!
        then
      then
    else 1 las-q +! then
  repeat ;
: la-scan-impl ( -- )
  0 la-nn !
  nrows @ 0 ?do 6 0 ?do j i rf dup if la-scan-text else 2drop then loop loop ;
\ 値 v のハッシュ (収束の確かめ)
: la-vhash ( v -- h ) { v }
  v v-arr? if
    v ma-len { n }  n 1+
    n 0 ?do 31 * v i ma-ref recurse xor loop exit
  then
  v v-str? if v v-str fnv 7 xor exit then
  v v-q QB fnv ;
: la-hash-impl ( -- h )
  la-ncur @ la-nn @ * { n }  n 977 *
  n 0 ?do 1000003 * la-cur @ i cells + @ la-vhash xor loop ;
bind la-hash-impl la-hash
create gl-subs 256 cells allot  gl-subs 256 cells erase     \ 段ごと (入れ子は 255 段まで)
1 lazy-om gl-ppre  1 lazy-om gl-ppost                     \ 入れ子のバンドルの関数を呼ぶ前と後
: gl-sub ( lv -- om ) cells gl-subs + dup @ ?dup if nip exit then 1 om-new dup rot ! ;
: gl-hook-impl ( n -- )
  case
    1 of gl-init gl-heap gl-copy la-begin-pass endof
    2 of gl-heap gl-line gl-copy  true gl-line-set ! endof
    3 of gl-line-set @ if gl-line gl-heap gl-copy then endof
    4 of gl-heap gl-best gl-copy endof
    5 of gl-best gl-heap gl-copy endof
    6 of gl-heap gl-iv0 gl-copy endof
    7 of gl-iv0 gl-ivprev gl-copy endof
    8 of gl-ivprev gl-heap gl-copy endof
    9 of eval-lets-impl endof
    10 of gl-heap swap gl-sub gl-copy endof
    11 of gl-sub gl-heap gl-copy endof
    12 of gl-heap gl-ppre gl-copy endof
    13 of gl-heap gl-ppost gl-copy endof
    14 of gl-ppre gl-heap gl-copy endof
    15 of gl-ppost gl-heap gl-copy endof
    16 of la-scan-impl endof
    17 of la-record-impl endof
  endcase ;
bind gl-hook-impl gl-hook

\ パターンファイルの式の .global(名前)・.global(名前)[添字] (内部の綴りは #<名前) でミニ言語のグローバルを読む。
\ 数ならその値、配列なら [添字] の要素 (範囲外は 0、ミニ言語の a[i] と同じ)。文字列と、添字の無い配列はエラーで 0。
\ axx.py の _mini_global_value() と同じ。
: gl-is-arr ( la lu -- q ) { la lu }
  mb-reset s"  error - '" mb+ la lu mb+ s" ' is an array global; write '" mb+ la lu mb+ s" [index]'." mb+ mb-get xerr q0 ;
: gl-value-at ( v la lu -- q ) { v la lu }          \ グローバルの値 v を読む (la lu は診断の綴り)
  v v-arr? if
    cur 91 <> if la lu gl-is-arr exit then
    caps-pat @ { sp }  true caps-pat !
    1 adv expr { iv }
    sp caps-pat !
    cur 93 = if 1 adv else
      mb-reset s"  error - '" mb+ la lu mb+ s" [': missing ']'." mb+ mb-get xerr
    then
    iv q-neg? iv @ v ma-len >= or if q0 exit then
    v iv @ ma-ref to v
    v v-arr? if la lu gl-is-arr exit then
  then
  v v-str? if
    mb-reset s"  error - '" mb+ la lu mb+ s" ' is a string and has no numeric value." mb+ mb-get xerr
    q0 exit
  then
  v v-q ;
: gl-none ( ra ru -- ) { ra ru }
  mb-reset s"  error - '.global(" mb+ ra ru mb+ s" )': no .let global named '" mb+ ra ru mb+ s" '." mb+ mb-get xerr ;
: gl-num-get-impl ( a u chk -- q | f ) { a u chk }
  a u gl-heap om-find { sl }
  chk if sl 0<> exit then
  sl 0= if a u gl-none q0 exit then
  sl @  s" .global(" a u sconcat s" )" sconcat  gl-value-at ;
bind gl-num-get-impl gl-num-get
\ パターンファイルの式の .global(名前, k) (内部の綴りは #>(k)名前。ep は # の位置): グローバル 名前 の、k 行あとの行を
\ 組んだ直後の値 (前のパスの値。無ければ、いまの値と同じ種類の空の値) と診断の綴り。誤りなら 0 0 0。
\ axx.py の mini_ahead_ref() と同じ
: gl-ahead-ref ( -- v la lu )
  2 adv
  1 { k }
  cur 40 = if
    caps-pat @ { sp }  true caps-pat !
    1 adv expr { kq }
    sp caps-pat !
    cur 41 = if 1 adv else s"  error - '.global': missing ')'." xerr then
    kq qundef? if 0 else kq q-neg? if kq @ else kq 2147483647 q-nonneg-gt? if 2147483647 else kq @ then then then to k
  then
  symword { ra ru }
  ra ru gl-heap om-find { sl }
  sl 0= if ra ru gl-none 0 0 0 exit then
  s" .global(" ra ru sconcat s" , " sconcat k n>s sconcat s" )" sconcat { la lu }
  k 1 < if
    mb-reset s"  error - '" mb+ la lu mb+ s" ': the number of lines ahead must be 1 or more." mb+ mb-get xerr 0 0 0 exit
  then
  ra ru la-index { j }
  la-line @ k + { li }
  j 0>= li 0>= and li la-nprev @ < and if la-prev @ li la-nn @ * j + cells + @ else 0 then { v }
  v 0= if
    \ 値が無ければ (最初の反復、後ろに行が無い)、いまの値と同じ種類の空の値 (数なら 0)
    sl @ v-arr? if 0 mi-arr else sl @ v-str? if s" " mi-s else q0 mi-int then then to v
  then
  v la lu ;
: gl-ahead-term-impl ( -- q ) gl-ahead-ref { v la lu } v if v la lu gl-value-at else q0 then ;
bind gl-ahead-term-impl gl-ahead-term
\ a の k からが配列か文字列のグローバル 1 つだけ (後ろが , か終わり) なら、その値と次の位置。.call の引数と
\ binary_list の要素で、添字なしの配列を丸ごと使うため (axx.py の _mini_whole_global() と同じ)
: gl-whole ( a u k -- v end true | false ) { a u k }
  a u k 35 60 at2? { now }
  now a u k 35 62 at2? or 0= if false exit then
  k 2 + { s0 }
  now 0= if a u s0 g-at 40 = if a u s0 g-close 1+ to s0 then then
  a u s0 word-at { e0 }
  s0 e0 >= if false exit then
  a s0 + e0 s0 - gl-heap om-find { sl }
  sl 0= if false exit then
  sl @ v-kind 0= if false exit then
  a u e0 sp-at { e }
  e u < if a e + c@ 44 <> if false exit then then
  now if sl @ e true exit then
  a u k sub-ctx { oa ou op }
  gl-ahead-ref 2drop { v }
  oa ou op sub-unctx
  v 0= if q0 mi-int to v then
  v e true ;

\ ---- .call の引数 ----
: skip-str ( a u k -- k' ) { a u k }                     \ "..." の次の位置
  k 1+ to k
  begin k u < while
    a k + c@ 92 = k 1+ u < and if k 2 + to k else
      a k + c@ 34 = if k 1+ exit then
      k 1+ to k
    then
  repeat k ;

: mini-diag ( -- ) size-mode @ 0= if mb-get diag-e then ;

\ 文字列引数: エスケープは \\ \" \n \t の 4 つ。成功なら v k'、失敗なら 0 -1
lazy-sb ma-sb
: arg-str ( a u k name-a name-u -- v k' ) { a u k na nu }
  ma-sb sb-clear
  k 1+ to k
  begin
    k u >= if
      mb-reset s"  error - '.call " mb+ na nu mb+ s" ': unterminated string in the argument list." mb+ mini-diag
      0 -1 exit
    then
    a k + c@ { c }
    c 34 = if ma-sb sb$ mi-s k 1+ exit then
    c 92 = if
      k 1+ u < if a k 1+ + c@ else 0 then mini-escape 0= if
        mb-reset s"  error - '.call " mb+ na nu mb+ s" ': unknown escape in a string in the argument list." mb+ mini-diag
        0 -1 exit
      then
      ma-sb sb-c  k 2 + to k
    else c ma-sb sb-c k 1+ to k then
    false
  until
  0 -1 ;

: match-close ( a u k -- j|-1 ) { a u k }
  0 { depth } k { j }
  begin j u < while
    a j + c@ { c }
    c 34 = if a u j skip-str to j else
    c 40 = c 91 = or if depth 1+ to depth j 1+ to j else
    c 41 = c 93 = or if
      depth 1- to depth
      depth 0= if j exit then
      j 1+ to j
    else j 1+ to j then then then
  repeat -1 ;

: sym-name-at ( a u k -- ka ku e true | false ) { a u k }
  k { j }
  begin j u < if a j + c@ corec? else false then while j 1+ to j repeat
  j k = if false exit then
  a u j skip-sp-from { e }
  e u < if a e + c@ 44 <> if false exit then then
  a k + j k - e true ;

defer mini-arg-one ( a u k name-a name-u depth valued -- v k' )   \ depth は配列の入れ子の深さ、valued は値を読む引数か

: arg-arrsym ( ka ku na nu -- v|0 ) { ka ku na nu }
  ka ku asym-get { arr }
  arr arr-n mi-arr { r }
  arr arr-n 0 ?do
    arr i arr-item { it }
    it item-kind 1 = if
      it item-str { ia iu }
      ma-sb sb-clear 34 ma-sb sb-c ia iu ma-sb sb+ 34 ma-sb sb-c
      ma-sb sb$ sdup 0 na nu arg-str { sv k2 }
      sv 0= if 0 unloop exit then
      sv r ma-push
    else it item-q qundef-derived? if q0 else it item-q then mi-int r ma-push then
  loop r ;

\ `名前=` で始まる引数なら、その名前と値の位置
: arg-name ( a u k -- pa pu k' true | false ) { a u k }
  a u k word-at { w }
  a u w sp-at { q }
  w k > a u q g-at 61 = and a u q 61 61 at2? 0= and 0= if false exit then
  a k + w k -  a u q 1+ sp-at  true ;
: param-reads? ( fn i -- f ) { fn i } i fn mf-np < i 0>= and if fn i mf-pvalued else true then ;
: param-index ( fn pa pu -- i ) { fn pa pu }
  fn mf-np 0 ?do fn i mf-pname pa pu str=cs if i unloop exit then loop -1 ;
: mi-call-args ( ta tu na nu fn -- args n ok ) { ta tu na nu fn }
  tu 2 + mi-args { args }  0 0 { n ai }
  begin
    ta tu ai sp-at to ai
    ai tu <
  while
    ta ai + c@ 44 = if ai 1+ to ai else
      n { pix }
      ta tu ai arg-name if { pa pu k2 }
        pa pu args n arg-slot cell+ s!
        k2 to ai  fn pa pu param-index to pix
      else
        n if args n 1- arg-slot cell+ @ 0<> else false then if
          mb-reset s"  error - '.call " mb+ na nu mb+ s" ': a positional argument cannot follow a named one." mb+ mini-diag
          args n false exit
        then
      then
      ta tu ai na nu 0 fn pix param-reads? mini-arg-one { v i2 }
      v 0= if args n false exit then
      v args n arg-slot !  n 1+ to n
      i2 to ai
      ta tu ai sp-at to ai
      ai tu < if ta ai + c@ 44 = if ai 1+ to ai else tu to ai then then
    then
  repeat
  args n true ;
\ k からの .call を実行する。出したワードは mout に、返り値は ret (無ければ 0)。nk は次の位置。誤りなら ok が偽
\ (axx.py の _mini_run()、caxx.c の mini_run_call())。
\ catch が誤りを返すと、渡した引数の数だけセルが下に残るので一緒に捨てる
: mi-invoke ( a u k -- ret nk ok ) { a u k }
  k 5 + to k
  a u k skip-sp-from to k
  k { j }
  begin j u < if a j + c@ corec? else false then while j 1+ to j repeat
  a k + j k - { na nu }
  a u j skip-sp-from to k
  \ 名前が空か行末なら誤り (以前は偽を積んで報告せずに進み、空の名前の関数を探していた)
  na nu nip 0= k u >= or if true else a k + c@ 40 <> then if
    mb-reset s"  error - '.call' needs 'name(argument, ...)'." mb+ mini-diag 0 u false exit
  then
  a u k match-close { e }
  e 0< if
    mb-reset s"  error - '.call " mb+ na nu mb+ s" ': unbalanced parentheses." mb+ mini-diag 0 u false exit
  then
  a k 1+ + e k 1+ - { ta tu }
  e 1+ { nk }
  na nu mfuncs om-find ?dup 0= if
    mb-reset s"  error - '.call': no function named " mb+ na nu repr1 mb+ s"  (define it with '.func " mb+ na nu mb+ s" (...) ... .endfunc')." mb+ mini-diag 0 nk false exit
  then
  @ { fn }
  ta tu na nu fn mi-call-args { args n ok }
  ok 0= if 0 nk false exit then
  fn args n ['] mini-run catch dup X-MINI = if
    2drop 2drop mb-reset s"  error - " mb+ merr-buf merr-u @ mb+ mini-diag 0 nk false exit
  then
  throw
  nk true ;
\ 引数か配列の要素の .call g(...): g の返り値。.emit のワードがあれば、返り値も続けた配列
\ (axx.py の _mini_arg_call()、caxx.c の mini_arg_call())
: arg-call ( a u k na nu -- v k' ) { a u k na nu }
  a u k mi-invoke { ret nk ok }
  ok 0= if 0 -1 exit then
  a u nk sp-at to nk
  nk u < if a nk + c@ 44 <> else false then if
    mb-reset s"  error - '.call " mb+ na nu mb+ s" ': unexpected text after a '.call' in the argument list." mb+ mini-diag 0 -1 exit
  then
  nout @ 0= ret 0<> and if ret nk exit then
  nout @ 1+ mi-arr { r }
  nout @ 0 ?do mout i QB * + mi-int r ma-push loop
  ret if
    ret v-arr? if ret ma-len 0 ?do ret i ma-ref r ma-push loop else ret r ma-push then
  then
  r nk ;
\ 前に ; を付けた要素を除く値か (数の 0・空の文字列・空か [0] の配列)
: ma-blank? ( v -- f ) { v }
  v v-str? if v v-str nip 0= exit then
  v v-arr? 0= if v v-q q-zero? exit then
  v ma-len 0= if true exit then
  v ma-len 1 <> if false exit then
  v 0 ma-ref { e }
  e v-kind if false else e v-q q-zero? then ;
\ .sub の並びの綴りの @@[] と %% を開く (binary_list と同じ順)
: list-text ( a u -- a' u' ) { a u }
  a u s" @@[" search nip nip if a u expand-binlist drop 0 sub-expand to u to a then
  a u pct-replace ;

: arg-array ( a u k na nu depth -- v k' ) { a u k na nu dp }
  a u k match-close { j }
  j 0< if
    mb-reset s"  error - '.call " mb+ na nu mb+ s" ': unbalanced '[' in the argument list." mb+ mini-diag 0 -1 exit
  then
  a j + c@ 93 <> if
    mb-reset s"  error - '.call " mb+ na nu mb+ s" ': unbalanced '[' in the argument list." mb+ mini-diag 0 -1 exit
  then
  a k 1+ + j k - 1- { ia iu }
  4 mi-arr { r }  0 { i }
  begin
    ia iu i skip-sp-from to i
    i iu <
  while
    ia i + c@ 44 = if i 1+ to i else
      0 { semi }                 \ ; は値が 0 か空のとき、;; はいつも、その要素を除く (binary_list と同じ)
      begin i iu < if ia i + c@ 59 = else false then while i 1+ to i  semi 1+ to semi repeat
      ia iu i sp-at to i
      ia iu i na nu dp true mini-arg-one { v i2 }
      v 0= if 0 -1 exit then
      semi 1 = if v ma-blank? else semi then 0= if v r ma-push then
      i2 to i
      ia iu i skip-sp-from to i
      i iu < if ia i + c@ 44 = if i 1+ to i else iu to i then then
    then
  repeat
  r j 1+ ;

\ .sub の並び la lu を引数にする: 配列 (1 つなら、その値)。one が偽なら、拾った綴り ca cu を付ける
: arg-list ( la lu one ca cu na nu depth -- v | 0 ) { la lu one ca cu na nu dp }
  la lu list-text to lu to la
  s" [" la lu sconcat s" ]" sconcat { wa wu }
  wa wu 0 na nu dp 1+ arg-array drop { v }
  v 0= if 0 exit then
  la 0 lu split-end lu = v ma-len 1 = and if v 0 ma-ref to v then
  one 0= if ca cu v mi-cap to v then
  v ;
: arg-num ( a u k -- v k' ) expr-pat { q pos } q qundef-derived? if q0 else q then mi-int pos ;
\ パターン変数だけの引数: 値に拾った綴りを付ける (vd が偽なら値は計算せず、綴りだけを渡す)。.sub の並びを
\ 受けた変数は配列、r[0] はその要素
: sep-at? ( a u k -- f ) { a u k } k u < if a k + c@ 44 = else true then ;
: arg-subwhole ( sl na nu depth -- v ) { sl na nu dp }
  sl vslot-name 0 sub-expand false sl vtext na nu dp arg-list ;
: arg-subitem ( a u kb sl na nu depth -- v k' true | false ) { a u kb sl na nu dp }   \ kb は [ の位置
  a u kb bracket-end { be }
  be 0< if false exit then
  a u  a u be sp-at  sep-at? 0= if false exit then
  a u kb sub-ctx { oa ou op }
  sl sub-item { la lu }
  ep @ { e2 }
  oa ou op sub-unctx
  la lu true 0 0 na nu dp arg-list { v }
  v if v e2 else 0 -1 then true ;
: arg-var ( a u k na nu depth vd -- v k' true | false ) { a u k na nu dp vd }
  a k + u k - varlen-at { n }
  n 0= if false exit then
  a k + n false vslot { sl }
  sl 0< if false exit then
  a u k n + sp-at { ve }
  a u ve sep-at? { alone }
  alone vd 0= and if sl vtext q0 mi-int mi-cap ve true exit then
  sl vsub? if sl vsub-num? 0= alone and else false then if
    sl na nu dp arg-subwhole { v }
    v if v ve else 0 -1 then true exit
  then
  sl vsub? if a u k n + g-at 91 = else false then if a u k n + sl na nu dp arg-subitem exit then
  alone 0= if false exit then
  a u k arg-num { x e3 }
  sl vtext x mi-cap e3 true ;
: arg-sym ( a u k na nu -- v k' true | false ) { a u k na nu }   \ 文字列・配列のシンボル 1 つだけ
  a u k sym-name-at 0= if false exit then
  { ka ku e }
  ka ku supper { ua uu }
  ua uu strsyms om-find if
    ua uu ssym-get drop { sa su }
    ma-sb sb-clear 34 ma-sb sb-c sa su ma-sb sb+ 34 ma-sb sb-c
    ma-sb sb$ sdup 0 na nu arg-str drop e true exit
  then
  ua uu arrsyms om-find if
    ua uu na nu arg-arrsym dup 0= if -1 else e then true exit
  then
  false ;
: arg-one-impl ( a u k na nu depth valued -- v k' ) { a u k na nu dp vd }
  a k + c@ 91 = if
    dp MI-MAX-NEST >= if
      mb-reset s"  error - '.call " mb+ na nu mb+ s" ': arrays nest too deeply (more than 64 levels)." mb+ mini-diag 0 -1 exit
    then
    a u k na nu dp 1+ arg-array exit
  then
  a k + c@ 34 = if a u k na nu arg-str exit then
  a k + c@ 46 = if a k + u k - sub-nonnum? else false then if a u k na nu arg-call exit then
  a u k na nu arg-sym if exit then
  a u k gl-whole if { gv ge } gv av-dup ge exit then
  a u k na nu dp vd arg-var if exit then
  a u k arg-num ;
bind arg-one-impl mini-arg-one

\ ---- .call の実行 ----
: mi-call-finish ( ret n0 semi drp nk -- k' ) { ret n0 semi drp nk }
  nout @ 0 ?do mout i QB * + obj+ loop
  ret if ret obj-value then
  nobj @ n0 - { cnt }
  drp cnt 1 = semi and if n0 obj-q q-zero? else false then or if n0 nobj ! nk exit then
  \ .textmode では文字列の戻り値（NUL の手前まで）をテキストとしても出す（-V と -b の両方）。
  \ axx.py の makeobj() の call_text、caxx.c の mini_call_binary() の rettxt と同じ規則。
  textmode @ ret 0<> and if ret v-str? else false then if
    ret v-str { ta tu }  0 { tn }
    begin tn tu < if ta tn + c@ 0<> else false then while tn 1+ to tn repeat
    semi tn 0= and 0= if ta tn emit-template then
  then
  nk ;
\ binary_list の要素が配列か文字列のグローバル 1 つなら、丸ごと (要素ごと、1 バイトごとに) 出す。違えば -1
: gl-whole-out ( a u k semi drp -- k' | -1 ) { a u k semi drp }
  a u k gl-whole 0= if -1 exit then
  { v e }
  nobj @ { n0 }
  v obj-value
  nobj @ n0 - 1 = semi and if n0 obj-q q-zero? else false then drp or if n0 nobj ! then
  e ;
: mini-call-impl ( a u k semi drp -- k' ) { a u k semi drp }
  a k + c@ 35 = if a u k semi drp gl-whole-out exit then
  0 mia-top !
  a u k mi-invoke { ret nk ok }
  ok 0= if nk exit then
  ret nobj @ semi drp nk mi-call-finish ;
bind mini-call-impl mini-call
