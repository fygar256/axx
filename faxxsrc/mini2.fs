\ mini2.fs -- ミニ言語: 関数の表と文の構文木

decimal

\ ---- 関数 ----
14 cells constant FNSZ
: fnf ( f i -- addr ) cells + ;
: mf-name ( f -- a u ) s@ ;
: mf-np ( f -- n ) 2 fnf @ ;
: mf-param ( f i -- p ) 6 * cells swap 3 fnf @ + ;     \ 引数 1 つ: 名前 a u、既定値の綴り a u (無ければ 0)、その式、値を読むか
: mf-pname ( f i -- a u ) mf-param s@ ;
: mf-pdef ( f i -- a u ) mf-param 2 cells + s@ ;
: mf-pexpr ( f i -- e|0 ) mf-param 4 cells + @ ;
: mf-pvalued ( f i -- f ) mf-param 5 cells + @ ;
: mf-parent ( f -- p ) 4 fnf @ ;
: mf-children ( f -- om ) 5 fnf @ ;
: mf-body ( f -- b|0 ) 10 fnf @ ;
: mf-file ( f -- a u ) 11 fnf 2@ swap ;
: mf-line ( f -- ln ) 13 fnf @ ;

1 lazy-om mfuncs                      \ 名前 -> func ptr (トップレベル)
create fstk 64 cells allot
variable fs-n

: mf-new ( na nu params-ptr np parent fa fu ln -- f ) { na nu pp np parent fa fu ln }
  FNSZ allocate throw { f } f FNSZ erase
  na nu pstr f s!  np f 2 fnf !  pp f 3 fnf !  parent f 4 fnf !
  1 om-new f 5 fnf !
  64 5 * cells allocate throw f 6 fnf !  0 f 7 fnf !  64 f 8 fnf !
  fa fu pstr f 11 fnf s! ln f 13 fnf !
  f ;
: mf-add-line ( a u fa fu ln f -- ) { a u fa fu ln f }
  f 7 fnf @ f 8 fnf @ >= if
    f 8 fnf @ 2* f 8 fnf !
    f 6 fnf @ f 8 fnf @ 5 * cells resize throw f 6 fnf !
  then
  f 6 fnf @ f 7 fnf @ 5 * cells + { e }
  a u pstr e s!  fa fu pstr e 2 cells + s!  ln e 4 cells + !
  1 f 7 fnf +! ;
: mf-line@ ( f i -- a u fa fu ln ) { f i }
  f 6 fnf @ i 5 * cells + { e }
  e s@ e 2 cells + s@ e 4 cells + @ ;

\ ---- `.func` のヘッダ ----
: hdr-ident-end ( a u i -- j ) { a u i }
  begin i u < if a i + c@ mini-name-char? else false then while i 1+ to i repeat i ;
: skip-sp-from ( a u i -- i' ) { a u i } begin i u < if a i + c@ dup 32 = swap 9 = or else false then while i 1+ to i repeat i ;
create fh-pn 64 6 * cells allot
variable fh-np  variable fh-name-a  variable fh-name-u  variable fh-err  variable fh-eu

: fh-add-param ( a u -- )
  strip-st dup 0= if 2drop exit then
  fh-np @ 64 >= if 2drop fh-err @ 0= if s"  error - '.func': more than 64 parameters." pstr fh-eu ! fh-err ! then exit then
  { a u }                                          \ `名前=既定値`
  fh-np @ 6 * cells fh-pn + { p }
  a u 61 find-ch { q }
  a q strip-st pstr p s!
  q u < if a q 1+ + u q - 1- pstr else 0 0 then p 2 cells + s!
  0 p 4 cells + !  true p 5 cells + !
  1 fh-np +! ;
: fh-split-params ( a u -- )                  \ カンマで割って strip して空は飛ばす
  { a u } 0 { st }
  begin st u < while
    a st u split-end { z }
    a st + z st - fh-add-param
    z 1+ to st
  repeat ;

\ 名前・引数・エラーを fh-* に
: parse-func-header ( a u -- ) strip-st { t n }
  0 fh-err !  0 fh-np !  0 fh-name-u !  0 fh-name-a !
  t n 1 hdr-ident-end { i0 }
  t n i0 skip-sp-from { ix }
  ix 1+ n < if t ix + 2 s" ::" str=cs else false then if
    s"  error - '.func::' is the old notation; write '.func NAME(ARG, ...)'." pstr fh-eu ! fh-err ! exit
  then
  t n ix hdr-ident-end { j }
  t ix + j ix - pstr fh-name-u ! fh-name-a !
  t n j skip-sp-from { k }
  k n >= if exit then
  t k + c@ 40 <> if
    mb-reset s"  error - '.func': expected '(' or end of line after the name, got " mb+ t k + n k - repr1 mb+ mb-get pstr fh-eu ! fh-err ! exit
  then
  -1 { e } n 0 ?do t n 1- i - + c@ 41 = if n 1- i - to e leave then loop
  e k < if s"  error - '.func': missing closing ')' in the parameter list." pstr fh-eu ! fh-err ! exit then
  t e 1+ + n e 1+ - strip-st nip if
    mb-reset s"  error - '.func': trailing text after ')': " mb+ t e 1+ + n e 1+ - strip-st repr1 mb+ mb-get pstr fh-eu ! fh-err ! exit
  then
  t k 1+ + e k 1+ - fh-split-params ;

\ ---- 文の構文木 ----
13 cells constant SNSZ
1 constant S-ASSIGN  2 constant S-CALLASSIGN  3 constant S-EMIT  4 constant S-RAISE  5 constant S-ECHO
6 constant S-CALL  7 constant S-BREAK  8 constant S-CONT  9 constant S-RETURN  10 constant S-NONLOCAL
11 constant S-IF  12 constant S-WHILE  13 constant S-FOR  14 constant S-FORIN  15 constant S-ASSIGNSL
16 constant E-SLICET  17 constant S-GLOBAL

variable mp-loop  variable mp-nest
variable mp-ln-tab  variable mp-ln-n                \ 構文解析中の関数の行
: sn-new ( kind fa fu ln -- s ) { kind fa fu ln }
  SNSZ allocate throw { s } s SNSZ erase
  kind s !  fa s cell+ !  fu s 2 cells + !  ln s 3 cells + !  s ;
: sf ( s i -- addr ) 4 + cells + ;
: sn-pos ( s -- fa fu ln ) dup cell+ @ over 2 cells + @ rot 3 cells + @ ;

create sbt 65536 cells allot
variable sbt-n
: sbt-mark ( -- m ) sbt-n @ ;
: sbt-push ( s -- ) sbt-n @ 65536 >= abort" mini block too large" sbt sbt-n @ cells + !  1 sbt-n +! ;
: sbt-finish ( m -- blk ) { m }
  sbt-n @ m - { n }
  n 1+ pcells { b }  n b !
  n 0 ?do sbt m i + cells + @ b i 1+ cells + ! loop
  m sbt-n !  b ;

: ml-text ( i -- a u ) 5 * cells mp-ln-tab @ + s@ ;
: ml-pos ( i -- fa fu ln ) 5 * cells mp-ln-tab @ + dup 2 cells + s@ rot 4 cells + @ ;
: ml-kw ( i -- ka ku ) ml-text dot-kw ;

: ender? ( i enders -- f )                           \ i 行目のキーワードが enders のどれか
  { i en }
  i ml-kw { ka ku }
  ka ku s" .ELIF" str=cs en 1 and 0<> and if true exit then
  ka ku s" .ELSE" str=cs en 2 and 0<> and if true exit then
  ka ku s" .ENDIF" str=cs en 4 and 0<> and if true exit then
  ka ku s" .NEXT" str=cs en 8 and 0<> and if true exit then
  ka ku s" .ENDWHILE" str=cs en 16 and 0<> and if true exit then
  false ;
: any-ender? ( ka ku -- f )
  2dup s" .ELIF" str=cs >r 2dup s" .ELSE" str=cs r> or >r 2dup s" .ENDIF" str=cs r> or >r
  2dup s" .NEXT" str=cs r> or >r s" .ENDWHILE" str=cs r> or ;

: mini-nest ( i -- ) 1 mp-nest +!
  mp-nest @ 1000 > if
    ml-pos mfail-pos s" '.if'/'.while'/'.for' blocks nest too deeply (more than 1000 levels)" mb+ mini-throw
  then drop ;

\ 行 i をトークンにする
: lex-line ( i -- ) dup ml-text rot ml-pos mini-lex ;

variable ts-fa variable ts-fu variable ts-ln
: set-pos ( fa fu ln -- ) { fa fu ln } fa ps-fa ! fu ps-fu ! ln ps-ln ! fa ts-fa ! fu ts-fu ! ln ts-ln ! ;

defer parse-mblock ( i enders -- blk i' )

\ 引数リスト `( e, e )` を読む: ( -- n ptr )  '(' は消費済みと別に呼び出し側
: xp-paren-list ( -- n ptr ) s" (" xp-expect-op xp-list { n p } s" )" xp-expect-op n p ;

: simple-return ( -- s ) ;

: make-sn ( kind -- s ) ts-fa @ ts-fu @ ts-ln @ sn-new ;

: ps-call-tail ( from -- na nu n ptr )               \ .call 名(引数...)
  xp-start
  xp-peek-kind 2 <> if ps-err-head s" '.call' needs a function name" mb+ mini-throw then
  xp-peek-s pstr { na nu } 1 xp-i +!
  s" (" xp-expect-op xp-callargs { n p }
  xp-at-end? 0= if ps-err-head s" unexpected text after '.call'" mb+ mini-throw then
  na nu n p ;

: ps-dot-return ( -- s )
  S-RETURN make-sn { s }
  ntok @ 1 > if 1 xp-start xp-parse-all s 0 sf ! else 0 s 0 sf ! then s ;
: ps-dot-raise ( -- s )
  ntok @ 1 <= if ps-err-head s" '.raise' needs an error code" mb+ mini-throw then
  S-RAISE make-sn { s }  1 xp-start xp-parse-all s 0 sf !  s ;
: ps-dot-emit ( -- s )
  1 xp-start xp-paren-list { n p }
  xp-at-end? 0= if ps-err-head s" unexpected text after '.emit(...)'" mb+ mini-throw then
  n 0= if ps-err-head s" '.emit' needs at least one value" mb+ mini-throw then
  S-EMIT make-sn { s }  n s 0 sf !  p s 1 sf !  s ;
: ps-dot-echo ( -- s )
  1 xp-start xp-paren-list { n p }
  xp-at-end? 0= if ps-err-head s" unexpected text after '.echo(...)'" mb+ mini-throw then
  S-ECHO make-sn { s }  n s 0 sf !  p s 1 sf !  s ;
: ps-dot-break ( kw-a kw-u -- s ) { ka ku }
  ntok @ 1 <> if ps-err-head s" unexpected text after '" mb+ ka ku slower mb+ s" '" mb+ mini-throw then
  mp-loop @ 0<= if
    ps-err-head s" '" mb+ ka ku slower mb+ s" ' must be inside a '.while' or '.for' loop" mb+ mini-throw
  then
  ka ku s" .BREAK" str=cs if S-BREAK else S-CONT then make-sn ;
: ps-dot-call ( -- s )
  1 ps-call-tail { na nu n p }
  S-CALL make-sn { s }  na nu s 0 sf s!  n s 2 sf !  p s 3 sf !  s ;
: ps-dot-names ( kind la lu -- s ) { kind la lu }   \ .nonlocal / .global の名前の並び
  32 2 * pcells { names } 0 { cnt } 1 { j }
  begin j ntok @ < while
    j tk-kind 2 <> if ps-err-head s" '" mb+ la lu mb+ s" ' needs variable names" mb+ mini-throw then
    j tk-s pstr cnt 2 * cells names + s!  cnt 1+ to cnt  j 1+ to j
    j ntok @ < if
      j tk-kind 6 <> j tk-s s" ," str=cs 0= or if ps-err-head s" '" mb+ la lu mb+ s" ' names must be separated by ','" mb+ mini-throw then
      j 1+ to j
    then
  repeat
  cnt 0= if ps-err-head s" '" mb+ la lu mb+ s" ' needs variable names" mb+ mini-throw then
  kind make-sn { s }  cnt s 0 sf !  names s 1 sf !  s ;

: ps-dot ( -- s ) 0 tk-s { va vu }
  va vu s" .RETURN" str=cs if ps-dot-return exit then
  va vu s" .RAISE" str=cs if ps-dot-raise exit then
  va vu s" .EMIT" str=cs if ps-dot-emit exit then
  va vu s" .ECHO" str=cs if ps-dot-echo exit then
  va vu s" .BREAK" str=cs va vu s" .CONTINUE" str=cs or if va vu ps-dot-break exit then
  va vu s" .CALL" str=cs if ps-dot-call exit then
  va vu s" .NONLOCAL" str=cs if S-NONLOCAL s" .nonlocal" ps-dot-names exit then
  va vu s" .GLOBAL" str=cs if S-GLOBAL s" .global" ps-dot-names exit then
  ps-err-head s" unknown statement " mb+ va vu slower repr1 mb+ mini-throw 0 ;

\ 複合代入の演算子の番号 (E-BIN の番号。違えば 0)
: cmpd-op ( a u -- id ) { a u }
  a u s" **" str=cs if 19 exit then
  a u s" <<" str=cs if 12 exit then
  a u s" >>" str=cs if 13 exit then
  u 1 <> if 0 exit then
  a c@ { c }
  c 43 = 14 and  c 45 = 15 and or  c 42 = 16 and or  c 47 = 17 and or  c 37 = 18 and or
  c 38 = 11 and or  c 124 = 9 and or  c 94 = 10 and or ;
variable as-idx  variable as-path  variable as-np      \ 最後の添字、その前の添字の並びと数
: slice-idx? ( e -- f ) dup if @ E-SLICET = then ;
: ps-subscripts ( -- )                              \ 名前の後ろの [添字]... を as-idx・as-path に
  0 as-idx !  0 as-path !  0 as-np !
  begin s" [" xp-at-op? while
    as-idx @ if
      as-idx @ slice-idx? if ps-err-head s" an index cannot follow a slice in an assignment" mb+ mini-throw then
      as-path @ 0= if 64 pcells as-path ! then
      as-idx @ as-np @ as-path @ xl-add as-path !  1 as-np +!
    then
    1 xp-i +!
    0 0 { lo hi }
    s" :" xp-at-op? 0= if xp-or to lo then
    s" :" xp-eat-op if
      s" ]" xp-at-op? 0= if xp-or to hi then
      E-SLICET en-new! { sl } lo sl 0 ef ! hi sl 1 ef ! sl as-idx !
    else lo as-idx ! then
    s" ]" xp-expect-op
  repeat ;
\ `名前 += 式` は `名前 = 名前 + (式)`。添字は書くときと読むときに 1 回ずつ評価する
: ps-compound ( id -- e ) { id }
  xp-i @ { p }  p tk-s { oa ou }  ntok @ { nt }
  as-idx @ slice-idx? if ps-err-head s" '" mb+ oa ou mb+ s" =' cannot be used on a slice" mb+ mini-throw then
  p 1 ?do
    i tk-kind 3 = if i tk-s s" .CALL" str=cs else false then if
      ps-err-head s" '.call' cannot be used in the index of '" mb+ oa ou mb+ s" ='" mb+ mini-throw
    then
  loop
  p ntok !  0 xp-start xp-parse-all { cur-e }
  nt ntok !  p 2 + xp-start xp-parse-all { rhs }
  id cur-e rhs xp-bin ;
: tk-op? ( i a u -- f ) { i a u } i ntok @ < if i tk-kind 6 = i tk-s a u str=cs and else false then ;
\ 代入 `名前[添字]... = 値` / `名前 = .call f(...)` / `名前 += 値`
: ps-assign ( -- s ) 0 tk-s pstr { na nu }
  1 xp-start
  ps-subscripts
  as-idx @ as-path @ as-np @ { idx pth npt }
  xp-peek-kind 6 = if xp-peek-s cmpd-op else 0 then { opid }
  opid if xp-i @ 1+ s" =" tk-op? else false then if
    opid ps-compound { cv }
    S-ASSIGN make-sn { s0 }  na nu s0 0 sf s!  idx s0 2 sf !  cv s0 3 sf !  pth s0 7 sf !  npt s0 8 sf !  s0 exit
  then
  s" =" xp-expect-op
  xp-i @ { from }
  from ntok @ < if from tk-kind 3 = from tk-s s" .CALL" str=cs and else false then if
    from 1+ ps-call-tail { fa fu n p }
    S-CALLASSIGN make-sn { s }
    na nu s 0 sf s!  idx s 2 sf !  fa fu s 3 sf s!  n s 5 sf !  p s 6 sf !  pth s 7 sf !  npt s 8 sf !  s exit
  then
  xp-parse-all { val }
  S-ASSIGN make-sn { s }  na nu s 0 sf s!  idx s 2 sf !  val s 3 sf !  pth s 7 sf !  npt s 8 sf !  s ;

: ps-simple ( i -- s ) { i }
  i ml-pos set-pos
  i lex-line
  ntok @ 0= if ps-err-head s" empty statement" mb+ mini-throw then
  0 tk-kind 3 = if ps-dot exit then
  0 tk-kind 2 <> if ps-err-head s" statement must be a directive or an assignment" mb+ mini-throw then
  ps-assign ;

: mini-err ( i -- ) ml-pos mfail-pos ;

\ ---- .if ----
variable if-d
: ps-if-header ( i -- cond )                       \ .if / .elif の条件
  { i }
  i ml-pos set-pos
  i lex-line
  i mini-nest
  ntok @ 0= if true else ntok @ 1- tk-kind 3 <> ntok @ 1- tk-s s" .THEN" str=cs 0= or then if
    i mini-err s" '" mb+ i ml-kw slower mb+ s" ' must end with '.then'" mb+ mini-throw
  then
  -1 ntok +!  1 xp-start xp-parse-all ;
: empty-block ( -- b ) 1 pcells { b } 0 b ! b ;
: ps-if-else ( ni fa fu ln -- else-b ni' ) { ni fa fu ln }
  ni ml-pos set-pos ni lex-line
  ntok @ 1 > if ni mini-err s" unexpected text after '.else'" mb+ mini-throw then
  ni 1+ 4 parse-mblock { eb ni2 }
  ni2 mp-ln-n @ >= if fa fu ln mfail-pos s" '.if' is never closed with '.endif'" mb+ mini-throw then
  eb ni2 ;
: ps-if-chain ( i -- node i' ) { i }
  i ml-pos { fa fu ln }
  i ps-if-header { cond }
  i 1+ 7 parse-mblock { then-b ni }
  ni mp-ln-n @ >= if fa fu ln mfail-pos s" '.if' is never closed with '.endif'" mb+ mini-throw then
  ni ml-kw { nka nku }
  empty-block { else-b }
  nka nku s" .ELIF" str=cs if
    ni recurse to ni { e2 }
    sbt-mark { m } e2 sbt-push m sbt-finish to else-b
  else nka nku s" .ELSE" str=cs if
    ni fa fu ln ps-if-else to ni to else-b
  then then
  -1 mp-nest +!
  S-IF fa fu ln sn-new { s }
  cond s 0 sf !  then-b s 1 sf !  else-b s 2 sf !  s ni ;

\ ---- .for のヘッダ ----
: ps-for-header ( i -- kind var-a var-u a b ) { i }
  i ml-pos set-pos  i lex-line
  ntok @ 4 < if true else 1 tk-kind 2 <> then if
    i mini-err s" '.for' needs 'variable in range(...)' or 'variable in array'" mb+ mini-throw
  then
  1 tk-s pstr { va vu }
  2 tk-kind 2 <> 2 tk-s s" in" str=cs 0= or if
    i mini-err s" '.for " mb+ va vu mb+ s" ' must be followed by 'in range(...)' or 'in array'" mb+ mini-throw
  then
  3 tk-kind 2 <> 3 tk-s s" range" str=cs 0= or ntok @ 5 < or if
    true
  else 4 tk-kind 6 <> 4 tk-s s" (" str=cs 0= or then if
    3 xp-start xp-parse-all { e }
    14 va vu e 0 exit                              \ forin: kind 14
  then
  4 xp-start
  s" (" xp-expect-op xp-list { n p } s" )" xp-expect-op
  xp-at-end? 0= if i mini-err s" unexpected text after 'range(...)'" mb+ mini-throw then
  n 1 < n 3 > or if i mini-err s" range() takes 1 to 3 arguments, got " mb+ n mb-n mini-throw then
  13 va vu n p ;
: ps-for ( i -- node i' ) { i }
  i ml-pos { fa fu ln }
  i mini-nest
  i ps-for-header { kind va vu a b }
  1 mp-loop +!
  i 1+ 8 parse-mblock { body ni }
  -1 mp-loop +!
  ni mp-ln-n @ >= if fa fu ln mfail-pos s" '.for' is never closed with '.next'" mb+ mini-throw then
  -1 mp-nest +!
  kind fa fu ln sn-new { s }
  va vu s 0 sf s!
  kind 13 = if a s 2 sf !  b s 3 sf !  body s 4 sf !  else a s 2 sf !  body s 3 sf ! then
  s ni ;
: ps-while ( i -- node i' ) { i }
  i ml-pos { fa fu ln }
  i mini-nest
  i ml-pos set-pos  i lex-line
  1 xp-start xp-parse-all { cond }
  1 mp-loop +!
  i 1+ 16 parse-mblock { body ni }
  -1 mp-loop +!
  ni mp-ln-n @ >= if fa fu ln mfail-pos s" '.while' is never closed with '.endwhile'" mb+ mini-throw then
  -1 mp-nest +!
  S-WHILE fa fu ln sn-new { s }  cond s 0 sf !  body s 1 sf !  s ni ;

: parse-mblock-impl ( i enders -- blk i' ) { i en }
  sbt-mark { m }
  begin i mp-ln-n @ < while
    i en ender? if m sbt-finish i exit then
    i ml-kw { ka ku }
    ka ku any-ender? if
      i mini-err s" '" mb+ ka ku slower mb+ s" ' without a matching opener" mb+ mini-throw
    then
    ka ku s" .IF" str=cs if i ps-if-chain 1+ to i sbt-push else
    ka ku s" .WHILE" str=cs if i ps-while 1+ to i sbt-push else
    ka ku s" .FOR" str=cs if i ps-for 1+ to i sbt-push else
      i ps-simple sbt-push i 1+ to i
    then then then
  repeat
  m sbt-finish i ;
bind parse-mblock-impl parse-mblock

\ ---- 引数の値を本体が読むか (綴りを調べるだけなら読まない。その引数の値は計算しない) ----
\ axx.py の _mini_param_valued()、caxx.c の mini_param_valued() と同じ
: mini-reads ( pa pu -- f ) { pa pu }              \ いまのトークンの並びに、変数 pa pu の値を読む所があるか
  ntok @ 0 ?do
    i tk-kind 2 = if i tk-s pa pu str=cs else false then if
      i 2 >= if i 2 - cap-fn 0<> i 1- tk-s s" (" str=cs and else false then
      i 1+ ntok @ < if i 1+ tk-kind 6 = i 1+ tk-s s" )" str=cs and else false then and
      0= if true unloop exit then
    then
  loop false ;
: mini-inner-reads ( pa pu f -- f ) { pa pu f }    \ 内側の関数に .nonlocal pa pu があるか
  f 7 fnf @ 0 ?do
    f i mf-line@ { la lu fa fu ln }
    la lu dot-kw s" .NONLOCAL" str=cs if
      la lu fa fu ln mini-lex  pa pu mini-reads if true unloop exit then
    then
  loop
  f mf-children om-used 0 ?do
    i f mf-children om-live? if
      pa pu i f mf-children om-val @ recurse if true unloop exit then
    then
  loop false ;
: param-valued? ( f pa pu -- f ) { f pa pu }
  f mf-np 0 ?do
    f i mf-pdef { da du }
    da if da du f mf-file f mf-line mini-lex  pa pu mini-reads if true unloop exit then then
  loop
  f 7 fnf @ 0 ?do
    f i mf-line@ mini-lex  pa pu mini-reads if true unloop exit then
  loop
  f mf-children om-used 0 ?do
    i f mf-children om-live? if
      pa pu i f mf-children om-val @ mini-inner-reads if true unloop exit then
    then
  loop false ;
: parse-params ( f -- ) { f }
  f mf-np 0 ?do
    f i mf-pdef { da du }
    da if
      f mf-file f mf-line set-pos  da du f mf-file f mf-line mini-lex
      0 xp-start xp-parse-all  f i mf-param 4 cells + !
    then
  loop
  f mf-np 0 ?do f f i mf-pname param-valued?  f i mf-param 5 cells + ! loop ;

\ ---- 関数の本体の構文解析 ----
: parse-func-body ( f -- ) { f }
  f 6 fnf @ mp-ln-tab !  f 7 fnf @ mp-ln-n !
  0 mp-loop !  0 mp-nest !  0 sbt-n !  0 ntok !
  0 0 parse-mblock { b ni }
  ni mp-ln-n @ < if
    ni ml-pos mfail-pos s" '" mb+ ni ml-text strip-st mb+ s" ' has no matching opener" mb+ mini-throw
  then
  b f 10 fnf !
  f parse-params ;

: mini-text-report ( -- ) mb-reset s"  error - " mb+ merr-buf merr-u @ mb+ mb-get diag-e ;
: walk-compile ( om -- ) { om }
  om om-used 0 ?do
    i om om-live? if
      i om om-val @ { f }
      f ['] parse-func-body catch dup X-MINI = if
        2drop mini-text-report  empty-block f 10 fnf !
      else dup if throw else drop then then
      f mf-children recurse
    then
  loop ;
: compile-funcs ( -- ) mfuncs walk-compile ;

\ ---- パターンファイルの読み込みからの口 ----
: ident-name? ( a u -- f ) { a u }
  u 0= if false exit then
  u 0 ?do a i + c@ dup aln? swap 95 = or 0= if false unloop exit then loop true ;

: fs-push ( f -- ) fstk fs-n @ cells + !  1 fs-n +! ;
variable fr-fa variable fr-fu variable fr-ln
: dummy-func ( parent -- ) { parent }
  s" ?" 0 0 parent fr-fa @ fr-fu @ fr-ln @ mf-new fs-push ;
: fn-register-new ( parent -- ) { parent }
  fh-err @ if fh-err @ fh-eu @ diag-e parent dummy-func exit then
  fh-name-a @ fh-name-u @ ident-name? 0= if
    mb-reset s"  error - '.func' needs a name made of letters, digits and '_': " mb+ fh-name-a @ fh-name-u @ repr1 mb+ mb-get diag-e
    parent dummy-func exit
  then
  false false { bad dflt }
  fh-np @ 0 ?do
    bad 0= if
      i 6 * cells fh-pn + s@ ident-name? 0= if
        mb-reset s"  error - '.func " mb+ fh-name-a @ fh-name-u @ mb+ s" ': bad parameter name " mb+ i 6 * cells fh-pn + s@ repr1 mb+ mb-get diag-e
        true to bad
      else dflt i 6 * 2 + cells fh-pn + s@ drop 0= and if
        mb-reset s"  error - '.func " mb+ fh-name-a @ fh-name-u @ mb+ s" ': parameter " mb+ i 6 * cells fh-pn + s@ repr1 mb+
        s"  needs a default value, because the one before it has one." mb+ mb-get diag-e
        true to bad
      then then
      i 6 * 2 + cells fh-pn + s@ drop 0<> to dflt
    then
  loop
  bad if parent dummy-func exit then
  fh-np @ 6 * 1 max pcells { pp }  fh-pn pp fh-np @ 6 * cells move
  fh-name-a @ fh-name-u @ pp fh-np @ parent fr-fa @ fr-fu @ fr-ln @ mf-new { f }
  parent if parent mf-children else mfuncs then { tab }
  fh-name-a @ fh-name-u @ tab om-find if
    mb-reset s"  warning - function " mb+ fh-name-a @ fh-name-u @ repr1 mb+
    s"  is defined more than once; the later definition wins." mb+ mb-get diag-w
  then
  fh-name-a @ fh-name-u @ tab om-put f swap !
  f fs-push ;

: fs-top ( -- f ) fstk fs-n @ 1- cells + @ ;
: mini-open? ( ka ku -- f ) 2dup s" .IF" str=cs >r 2dup s" .FOR" str=cs r> or >r s" .WHILE" str=cs r> or ;
: mini-close? ( ka ku -- f ) 2dup s" .ENDIF" str=cs >r 2dup s" .NEXT" str=cs r> or >r s" .ENDWHILE" str=cs r> or ;

\ pat-line から: 関数の中、または `.func` の行
: func-handle-impl ( ra ru ka ku fa fu ln -- ) { ra ru ka ku fa fu ln }
  fa fr-fa ! fu fr-fu ! ln fr-ln !
  ka ku s" .FUNC" str=cs if
    fs-n @ 64 >= if s"  error - '.func' nesting is deeper than 64." diag-e exit then
    ra ru parse-func-header
    fs-n @ 0> if fs-top else 0 then fn-register-new
    exit
  then
  fs-top { cur }
  ka ku s" .ENDFUNC" str=cs if
    cur 9 fnf @ 0<> if
      mb-reset s"  error - '.func " mb+ cur mf-name mb+ s" ': '.endfunc' while a block ('.if'/'.while'/'.for') is still open." mb+ mb-get diag-e
    then
    -1 fs-n +!  exit
  then
  ka ku mini-open? if 1 cur 9 fnf +! else
  ka ku mini-close? if
    -1 cur 9 fnf +!
    cur 9 fnf @ 0< if
      mb-reset s"  error - '.func " mb+ cur mf-name mb+ s" ': " mb+ ka ku slower mb+ s"  without a matching block opener." mb+ mb-get diag-e
      0 cur 9 fnf !
    then
  then then
  ra ru strip-st nip if ra ru fa fu ln cur mf-add-line then ;
bind func-handle-impl func-handle
: mini-func-active? ( -- f ) fs-n @ 0<> ;
: mini-func-end-file ( fa fu -- )
  begin fs-n @ 0> while
    fs-top { f }
    2dup mb-reset s"  error - pattern file '" mb+ mb+ s" ' ends while function " mb+ f mf-name repr1 mb+
    s"  is still open (missing '.endfunc')." mb+ mb-get diag-e
    -1 fs-n +!
  repeat 2drop ;

bind mini-func-active? func-active?
bind mini-func-end-file func-end-file
\ ---- .let の本文 (axx.py の PatternFileReader.lets と同じ) ----
\ 1 個 5 セル: 本文 a u、ファイル名 a u、行番号
variable lets-a  variable lets-n  variable lets-cap
: lets-add ( a u fa fu ln -- ) { a u fa fu ln }
  lets-n @ lets-cap @ >= if
    lets-cap @ 2* 16 max { nc }
    lets-a @ 0= if 8 allocate throw lets-a ! then      \ ccforth の else を避ける
    lets-a @ nc 5 * cells resize throw lets-a !
    nc lets-cap !
  then
  lets-n @ 5 * cells lets-a @ + { e }
  a u pstr e s!  fa fu pstr e 2 cells + s!  ln e 4 cells + !
  1 lets-n +! ;
: let-ent ( i -- e ) 5 * cells lets-a @ + ;
bind lets-add pat-let-add
: mini-func-reset ( -- ) mfuncs om-clear 0 fs-n !  0 lets-n ! ;
bind mini-func-reset pat-func-reset
bind compile-funcs pat-func-compile
