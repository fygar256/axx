\ mini3.fs -- ミニ言語の評価器 (MiniInterp): 値、式、文

decimal

\ ---- 値の領域 (.call ごとに捨てる) ----
134217728 constant MIA-SIZE
MIA-SIZE lazy mia
variable mia-top
\ mi-alloc には手を入れない (中に分岐や語の呼び出しを足すと、ccforth が値を取り違えて文字列の
\ 連結や繰り返しが欠けた。gforth では正しく動く)。領域の使い過ぎは mi-tick が文ごとに見る
: mi-alloc ( n -- a ) 7 + -8 and mia-top @ over + MIA-SIZE > abort" mini memory full"
  mia-top @ mia + swap mia-top +! ;
: mi-str ( a u -- a' u ) { a u } u 1+ mi-alloc { d } a d u move 0 d u + c! d u ;

\ 値: 0 整数 [0][q 4 cells] / 1 文字列 [1][a][u] / 2 配列 [2][ptr][n][cap] (要素も値で、配列の中に配列も書ける)。
\ 種類に 4 が足してあれば、パターン変数が拾った綴りを持ち、その番地と長さが値の前の 2 セルにある。
\ 値は代入や引数で丸ごと写る (整数と文字列は書き換えないので共有する)
: mi-int ( q -- v ) 5 cells mi-alloc { v } 0 v ! v cell+ q! v ;
: mi-n ( n -- v ) qn mi-int ;
: mi-s ( a u -- v ) mi-str 3 cells mi-alloc { a u v } 1 v ! a v cell+ ! u v 2 cells + ! v ;
: mi-arr ( cap -- v ) { cap }
  4 cells mi-alloc { v }
  cap 4 max cells mi-alloc { p }
  2 v !  p v cell+ !  0 v 2 cells + !  cap 4 max v 3 cells + !  v ;
: v-kind ( v -- t ) @ 3 and ;
: v-q ( v -- q ) cell+ ;
: v-str ( v -- a u ) cell+ s@ ;
: v-arr? ( v -- f ) @ 3 and 2 = ;
: v-str? ( v -- f ) @ 3 and 1 = ;
: v-capped? ( v -- f ) @ 4 and 0<> ;
: v-cap ( v -- a u ) 2 cells - s@ ;
: v-cells ( v -- n ) v-kind dup 0= if drop 5 else 2 + dup 3 = if drop 3 else drop 4 then then ;
: mi-cap ( a u v -- v' ) { a u v }              \ 綴りを持つ写し (配列の要素の置き場は共有)
  v v-cells { n }
  n 2 + cells mi-alloc { p }
  a u p s!  v p 2 cells + n cells move
  v v-kind 4 or p 2 cells + !  p 2 cells + ;
: mi-nocap ( v -- v' ) { v }                    \ 綴りの無い写し (無ければそのまま)
  v v-capped? 0= if v exit then
  v v-cells { n }
  n cells mi-alloc { w }
  v w n cells move  v v-kind w !  w ;
: ma-len ( v -- n ) 2 cells + @ ;
: ma-ref ( v i -- e ) cells swap cell+ @ + @ ;
: ma-set ( e v i -- ) cells swap cell+ @ + ! ;
: ma-push ( e v -- ) { e v }
  v 2 cells + @ v 3 cells + @ >= if
    v 3 cells + @ 2* { nc }
    nc cells mi-alloc { np }
    v cell+ @ np v 2 cells + @ cells move
    np v cell+ !  nc v 3 cells + !
  then
  e v cell+ @ v 2 cells + @ cells + !  1 v 2 cells + +! ;
: ma-copy ( v -- v' ) { v }                     \ 配列を入れ子ごと写す (綴りも持っていく)
  v ma-len mi-arr { r }
  v ma-len 0 ?do v i ma-ref dup v-arr? if recurse then r ma-push loop
  v v-capped? if v v-cap r mi-cap else r then ;
: ma-plain! ( v -- ) { v }                      \ 配列から綴りを落とす (その場で)
  v v-kind v !
  v ma-len 0 ?do
    v i ma-ref dup v-arr? if recurse else mi-nocap v i ma-set then
  loop ;

-5102 constant X-MRT
variable rt-fa  variable rt-fu  variable rt-ln
: rt-head ( -- ) rt-fa @ rt-fu @ rt-ln @ mfail-pos ;
: rt-err ( a u -- ) rt-head mb+ mini-throw ;
: set-rt ( fa fu ln -- ) rt-ln ! rt-fu ! rt-fa ! ;

\ ---- 状態 ----
4000000 constant MAX-STEPS
128 constant MI-MAX-DEPTH
1048576 constant MAX-EMIT
1048576 constant MAX-ARRAY
variable steps
variable nframes
create fr-vars 130 cells allot
create fr-nl 130 cells allot
create fr-func 130 cells allot
create fr-gl 130 cells allot                  \ .global の名前 (無ければ 0)
variable letmode                              \ .let の式 (ラベル・$$ は使えない)

\ ---- グローバル (.let / .global) ----
\ gl-heap はいまの値、gl-init は .let を読んだときの値で、どちらもヒープに置く。.call の
\ 間は gl-work (値は値の領域) で読み書きし、最初の .global で gl-heap から作り、終わりに
\ ヒープへ書き戻す。axx.py の State.mini_globals / mini_let_init と同じ。
\ .global の名前は枠の番号 129 (fr-vars の空き) で gl-work を指す。
129 constant GL-FRAME
1 lazy-om gl-heap   1 lazy-om gl-init   1 lazy-om gl-work
1 lazy-om gl-line   1 lazy-om gl-best   1 lazy-om gl-iv0   1 lazy-om gl-ivprev
variable gl-loaded
: pv-dup ( v -- pv ) { v }                \ ヒープへの深い写し
  v v-arr? if
    v ma-len { n }  n 4 max { cap }
    4 cap + cells allocate throw { d }
    2 d !  d 4 cells + d cell+ !  n d 2 cells + !  cap d 3 cells + !
    n 0 ?do v i ma-ref recurse d i ma-set loop d exit
  then
  v v-str? if
    v v-str { a u }
    3 cells u + 1+ allocate throw { d }
    1 d !  d 3 cells + { p }  a p u move  0 p u + c!  p d cell+ !  u d 2 cells + !  d exit
  then
  5 cells allocate throw { d }  v d 5 cells move  0 d !  d ;
: pv-free ( pv -- ) { d }
  d v-arr? if d ma-len 0 ?do d i ma-ref recurse loop then
  d free throw ;
: av-dup ( pv -- v ) { d }                \ 値の領域への深い写し
  d v-arr? if
    d ma-len mi-arr { r }
    d ma-len 0 ?do d i ma-ref recurse r ma-push loop r exit
  then
  d v-str? if d v-str mi-s exit then
  d v-q mi-int ;
: gl-free-vals ( om -- ) { om }
  om om-used 0 ?do i om om-live? if i om om-val @ pv-free then loop
  om om-clear ;
: gl-copy ( src dst -- ) { src dst }                \ ヒープの表の写し (axx.py の _mini_gcopy())
  src dst = if exit then
  dst gl-free-vals
  src om-used 0 ?do
    i src om-live? if i src om-val @ pv-dup  i src om-key dst om-put ! then
  loop ;
: gl-load ( -- )                                     \ この .call の gl-work を作る
  gl-loaded @ if exit then
  gl-work om-clear
  gl-heap om-used 0 ?do
    i gl-heap om-live? if i gl-heap om-val @ av-dup  i gl-heap om-key gl-work om-put ! then
  loop
  gl-work GL-FRAME cells fr-vars + !  true gl-loaded ! ;
: gl-store ( -- )                                    \ gl-work をヒープへ書き戻す
  gl-loaded @ 0= if exit then
  gl-work om-used 0 ?do
    i gl-work om-live? if
      i gl-work om-val @ pv-dup { nv }
      i gl-work om-key gl-heap om-put { slot }
      slot @ ?dup if pv-free then  nv slot !
    then
  loop
  false gl-loaded ! ;
QB MAX-EMIT * lazy mout
create mout-str 1 cells allot                 \ (未使用)
variable nout
1 lazy-om mini-suspects
1 lazy-om fallback-names
variable mini-ret                              \ 返り値 (0 なら値なし)
variable ctl-m                                 \ 0 なし 1 break 2 continue 3 return

: need-int ( v what-a what-u -- q ) { v wa wu }
  v v-arr? if wa wu rt-head mb+ s"  must be a number, not an array" mb+ mini-throw then
  v v-str? if wa wu rt-head mb+ s"  must be a number, not a string" mb+ mini-throw then
  v v-q ;
: is-zero? ( q -- f ) q-zero? ;
: need-arrlen ( n -- ) MAX-ARRAY > if rt-head s" array longer than the maximum length 1048576" mb+ mini-throw then ;
64 constant MI-MAX-NEST
: ma-nested? ( v -- f ) { v }                     \ 要素に配列があるか
  false v ma-len 0 ?do v i ma-ref v-arr? if drop true leave then loop ;
\ 入れ子の深さと要素の総数を検査し、総数を返す
: ma-check ( v depth -- n ) { v d }
  d MI-MAX-NEST > if rt-head s" arrays nest too deeply (more than 64 levels)" mb+ mini-throw then
  v ma-len { n }
  v ma-len 0 ?do
    n MAX-ARRAY > if leave then
    v i ma-ref v-arr? if v i ma-ref d 1+ recurse n + to n then
  loop
  n need-arrlen n ;
: ma-check1 ( v -- v ) dup ma-nested? if dup 1 ma-check drop then ;
: text-of ( v -- a u )                               \ + でつなぐ側の文字列
  dup v-str? if v-str exit then
  s" an operand" need-int q>dec ;

\ ---- 変数 ----
: top-frame ( -- n ) nframes @ 1- ;
: frame-for ( a u -- fr|-1 ) { a u }
  top-frame { t }
  t cells fr-gl + @ ?dup if a u rot om-find if GL-FRAME exit then then
  a u t cells fr-nl + @ om-find 0= if t exit then
  t 0 ?do
    a u t 1- i - cells fr-vars + @ om-find if t 1- i - unloop exit then
  loop -1 ;

: core-eval ( a u -- v )                              \ 本体の式評価器でラベル・$$・#名前を読む
  { a u }
  letmode @ if rt-head a u core-text repr1 mb+ s"  is not available here" mb+ mini-throw then
  a u 0 expr-mini { q pos }
  q qundef-derived? if q0 else q then mi-int ;
: core-name? ( a u -- f ) { a u }
  a u labels om-find if true exit then
  a u supper numsyms om-find if true exit then
  a u relax-prev om-find 0<> ;

: permissive? ( -- f )
  pass @ 2 <> pass @ 1 = relax-optimistic @ 0= and 0= and ;

: mini-get ( a u -- v ) { a u }
  a u frame-for { fr }
  fr 0< if rt-head s" '.nonlocal " mb+ a u mb+ s" ' found no enclosing definition of " mb+ a u repr1 mb+ mini-throw then
  a u fr cells fr-vars + @ om-find ?dup if @ exit then
  letmode @ if rt-head a u repr1 mb+ s"  is used before it is set" mb+ mini-throw then
  permissive? { perm }
  perm if a u mini-suspects om-find 0<> if false to perm then then
  a u core-name? perm or if
    perm a u core-name? 0= and if a u fallback-names om-put drop then
    a u core-eval exit
  then
  rt-head a u repr1 mb+ s"  is used before it is set" mb+ mini-throw 0 ;

: mini-set ( v a u -- ) { v a u }
  a u frame-for { fr }
  fr 0< if rt-head s" '.nonlocal " mb+ a u mb+ s" ' found no enclosing definition of " mb+ a u repr1 mb+ mini-throw then
  \ グローバルは行をまたぐので、綴りは持ち越さない (配列は呼ぶ側で写してあるので、その場で落とす)
  fr GL-FRAME = if v v-arr? if v ma-plain! else v mi-nocap to v then then
  a u fr cells fr-vars + @ om-put v swap ! ;

\ 変数の値の置き場 (無ければ誤り)
: mi-place ( a u -- addr ) { a u }
  a u frame-for { fr }
  fr 0< if rt-head s" '.nonlocal " mb+ a u mb+ s" ' found no enclosing definition of " mb+ a u repr1 mb+ mini-throw then
  a u fr cells fr-vars + @ om-find { sl }
  sl 0= if rt-head a u repr1 mb+ s"  is used before it is set" mb+ mini-throw then
  sl ;
\ 値の複製 (配列は写し、整数・文字列は共有)
: mi-copy ( v -- v' ) dup v-arr? if ma-copy then ;

defer mi-eval ( e -- v )
defer mi-call ( f args n -- ret|0 )

: mini-lookup ( a u -- f ) { a u }
  nframes @ 0> if top-frame cells fr-func + @ else 0 then { fn }
  begin fn 0<> while
    a u fn mf-children om-find ?dup if @ exit then
    fn mf-parent to fn
  repeat
  a u mfuncs om-find ?dup if @ exit then
  rt-head s" no function named " mb+ a u repr1 mb+ mini-throw 0 ;

\ ---- 文字列の道具 ----
lazy-sb mi-sb
: need-strlen ( n -- ) MAX-ARRAY > if rt-head s" string longer than the maximum length 1048576" mb+ mini-throw then ;
: mini-dec-s ( q -- v ) q>dec mi-s ;
: str-concat ( a b -- v )
  text-of 2>r text-of 2r> { aa au ba bu }
  au bu + need-strlen
  mi-sb sb-clear aa au mi-sb sb+ ba bu mi-sb sb+ mi-sb sb$ mi-s ;

\ ---- 二項演算 ----
: q-truth ( q -- f ) q-zero? 0= ;
: q-bool ( f -- v ) if q1 else q0 then mi-int ;

: op-text ( opid -- a u )
  case 1 of s" ||" endof 2 of s" &&" endof 3 of s" ==" endof 4 of s" !=" endof 5 of s" <=" endof 6 of s" >=" endof
    7 of s" <" endof 8 of s" >" endof 9 of s" |" endof 10 of s" ^" endof 11 of s" &" endof 12 of s" <<" endof
    13 of s" >>" endof 14 of s" +" endof 15 of s" -" endof 16 of s" *" endof 17 of s" /" endof 18 of s" %" endof
    19 of s" **" endof drop s" ?" 0 endcase ;

: int-binop ( opid a b -- v ) { opid a b }
  opid case
    14 of a b q+ endof
    15 of a b q- endof
    16 of a b q* endof
    17 of b q-zero? if rt-head s" division by zero" mb+ mini-throw then a b qtruncdiv endof
    18 of b q-zero? if rt-head s" division by zero" mb+ mini-throw then a a b qtruncdiv b q* q- endof
    19 of b q-neg? if rt-head s" negative exponent" mb+ mini-throw then a b qpow endof
    12 of b q-neg? b 256 qn q>= or if q0 else a b q>n qshl then endof
    13 of b q-neg? if q0 else b 256 qn q>= if a q-neg? if q0 qnot else q0 then else a b q>n qsar then then endof
    11 of a b qand endof
    9 of a b qor endof
    10 of a b qxor endof
    7 of a b q< if q1 else q0 then endof
    8 of a b q> if q1 else q0 then endof
    5 of a b q<= if q1 else q0 then endof
    6 of a b q>= if q1 else q0 then endof
    3 of a b q= if q1 else q0 then endof
    4 of a b q= if q0 else q1 then endof
    q0
  endcase
  mi-int ;

: str-repeat-v ( a b -- v ) { a b }
  a v-str? b v-str? and if rt-head s" a string can only be repeated by a number" mb+ mini-throw then
  a v-str? if a b else b a then { t n }
  n s" a repeat count" need-int q>n { cnt }
  cnt 0<= if s" " mi-s exit then
  t v-str { ta tu }
  tu cnt * need-strlen
  mi-sb sb-clear cnt 0 ?do ta tu mi-sb sb+ loop mi-sb sb$ mi-s ;

: str-binop ( opid a b -- v ) { opid a b }        \ 片方でも文字列 (配列は無い)
  opid 14 = if a b str-concat exit then
  opid 16 = if a b str-repeat-v exit then
  rt-head s" an operand of '" mb+ opid op-text mb+ s" ' must be a number, not a string" mb+ mini-throw 0 ;

: mi-truth ( v -- f ) { v }                       \ 条件として読む (0・空の文字列・空の配列が偽)
  v v-arr? if v ma-len 0<> else v v-str? if v v-str nip 0<> else v v-q q-truth then then ;
: mi-equal ( a b -- f ) { a b }                   \ 同じか (種類の違うものは同じにならない。配列は要素ごと)
  a v-kind b v-kind <> if false exit then
  a v-str? if a v-str b v-str str=cs exit then
  a v-arr? 0= if a v-q b v-q q= 0<> exit then
  a ma-len b ma-len <> if false exit then
  a ma-len 0 ?do a i ma-ref b i ma-ref recurse 0= if false unloop exit then loop
  true ;
: v-kname ( v -- a u ) v-kind { k }
  k 2 = if s" an array" else k 1 = if s" a string" else s" a number" then then ;
\ 大小を負・0・正で返す (数は符号つき、文字列はバイト順、配列は要素の辞書式)
: mi-order ( a b -- n ) { a b }
  a v-kind b v-kind <> if rt-head s" cannot order " mb+ a v-kname mb+ s"  against " mb+ b v-kname mb+ mini-throw then
  a v-str? if a v-str b v-str compare exit then
  a v-arr? 0= if a v-q b v-q q< if -1 else a v-q b v-q q> if 1 else 0 then then exit then
  a ma-len b ma-len min 0 ?do
    a i ma-ref b i ma-ref recurse ?dup if unloop exit then
  loop
  a ma-len b ma-len - ;

\ + は連結 (配列でない側は要素 1 つ) (axx.py の MiniInterp._arr_binop() と同じ)
: arr-add ( v r -- ) { v r }
  v v-arr? if v ma-len 0 ?do v i ma-ref r ma-push loop else v r ma-push then ;
: el-count ( v -- n ) dup v-arr? if ma-len else drop 1 then ;
: arr-concat ( a b -- v ) { a b }
  a el-count b el-count + dup need-arrlen mi-arr { r }
  a r arr-add  b r arr-add  r ma-check1 ;
: arr-repeat ( a b -- v ) { a b }
  a v-arr? if a b else b a then { t c }
  c @ 3 and if rt-head s" an array can only be repeated by a number" mb+ mini-throw then
  c v-q q>n 0 max { cnt }
  t ma-len { n }
  n 0= if 0 to cnt then
  n if cnt MAX-ARRAY n / > if MAX-ARRAY 1+ need-arrlen then then
  n cnt * mi-arr { r }
  cnt 0 ?do t r arr-add loop
  r ma-check1 ;
: el-or ( v i -- e ) over v-arr? if ma-ref else drop then ;
\ 値どうしの二項演算 (axx.py の MiniInterp._binval() と同じ)
: binval ( opid a b -- v ) { op a b }
  op 3 = op 4 = or if a b mi-equal { eq }  op 3 = if eq else eq 0= then q-bool exit then
  op 5 >= op 8 <= and if
    a b mi-order { c }
    op 7 = if c 0< else op 5 = if c 0<= else op 8 = if c 0> else c 0>= then then then
    q-bool exit
  then
  a v-arr? b v-arr? or if
    op 14 = if a b arr-concat exit then
    op 16 = if a b arr-repeat exit then
    a v-arr? b v-arr? and if a ma-len b ma-len <> if
      rt-head s" the arrays of '" mb+ op op-text mb+ s" ' have different lengths (" mb+ a ma-len mb-n s"  and " mb+
      b ma-len mb-n s" )" mb+ mini-throw
    then then
    a v-arr? if a else b then ma-len { n }
    n mi-arr { r }
    n 0 ?do op a i el-or b i el-or recurse r ma-push loop
    r exit
  then
  a v-str? b v-str? or if op a b str-binop exit then
  op a v-q b v-q int-binop ;

\ 値を覚えたまま、あとの式 e を評価してよいか (.call を含みうる式なら、変数の配列が書き換わりうる)
: e-pure? ( e -- f ) { e }
  e @ { k }
  k E-VAR <= if true exit then
  k E-INDEX = if e 0 ef @ recurse  e 1 ef @ recurse and exit then
  k E-BIN = if e 1 ef @ recurse  e 2 ef @ recurse and exit then
  k E-LEN = k E-TOSTR = or k E-TOINT = or if e 0 ef @ recurse exit then
  false ;
: mi-hold ( v e -- v' ) { v e }
  v v-arr? if e e-pure? if v else v ma-copy then else v then ;
: binop ( e -- v ) { e }
  e 0 ef @ { opid }
  opid 3 < if                                     \ && と ||
    e 1 ef @ mi-eval mi-truth { l }
    l opid 1 = = if l q-bool exit then
    e 2 ef @ mi-eval mi-truth q-bool exit
  then
  e 1 ef @ mi-eval  e 2 ef @ mi-hold { a }
  e 2 ef @ mi-eval { b }
  opid a b binval ;

\ ---- `.int(文字列)` ----
: str-to-int ( v -- v' ) { v }
  v v-arr? if                                     \ 配列は要素ごと
    v ma-len mi-arr { ra }
    v ma-len 0 ?do v i ma-ref recurse ra ma-push loop ra exit
  then
  v v-str? 0= if v exit then
  v v-str strip-st { t n }
  false { neg } 10 { base }
  n 0> if t c@ 45 = if true to neg t 1+ to t n 1- to n else t c@ 43 = if t 1+ to t n 1- to n then then then
  n 1 > if t c@ 48 = if t 1+ c@ dup 120 = swap 88 = or if 16 to base t 2 + to t n 2 - to n
    else t 1+ c@ dup 98 = swap 66 = or if 2 to base t 2 + to t n 2 - to n then then then then
  n 0= if rt-head s" '.int' cannot read the string as a number" mb+ mini-throw then
  false { alld }  true to alld
  n 0 ?do t i + c@ 95 <> if false to alld then loop
  alld if rt-head s" '.int' cannot read the string as a number" mb+ mini-throw then
  q0 { r }
  n 0 ?do
    t i + c@ { c }
    c 95 = if else
      c digc? if c 48 - else c 128 < c alnc? and if c lc 87 - else -1 then then { d }
      d 0< d base >= or if rt-head s" '.int' cannot read the string as a number" mb+ mini-throw then
      r base 0 q*small+ drop to r  r d qn q+ to r
    then
  loop
  neg if r qneg else r then mi-int ;

\ ---- 添字・切り出し ----
: bound-of ( e dflt -- n ) { e dflt }
  e 0= if dflt exit then
  e mi-eval s" a slice bound" need-int q>n ;
: eval-index ( e -- v ) { e }
  e 0 ef @ mi-eval { base }
  base v-arr? base v-str? or 0= if rt-head s" only an array or a string can be indexed" mb+ mini-throw then
  e 1 ef @ mi-eval s" an index" need-int q>n { idx }
  base v-arr? if
    idx 0< idx base ma-len >= or if q0 mi-int exit then
    base idx ma-ref
  else
    base v-str { ba bu }
    idx 0< idx bu >= or if q0 mi-int exit then
    ba idx + c@ mi-n
  then ;
: eval-slice ( e -- v ) { e }
  e 0 ef @ mi-eval { base }
  base v-arr? base v-str? or 0= if rt-head s" only an array or a string can be sliced" mb+ mini-throw then
  base v-arr? if base ma-len else base v-str nip then { n }
  e 1 ef @ 0 bound-of { lo0 }
  e 2 ef @ n bound-of { hi0 }
  lo0 0 max n min { lo }
  hi0 lo max n min { hi }
  base v-arr? if
    hi lo - mi-arr { r }
    hi lo ?do base i ma-ref r ma-push loop r
  else base v-str drop lo + hi lo - mi-s then ;

: unop ( op v -- v' ) { op v }                    \ 単項 - + ~ (配列は要素ごと)
  v v-arr? if
    v ma-len mi-arr { r }
    v ma-len 0 ?do op v i ma-ref recurse r ma-push loop r exit
  then
  v s" an operand" need-int { q }
  op 45 = if q qneg else op 126 = if q qnot else q then then mi-int ;
: eval-un ( e -- v ) { e }
  e 0 ef @ { op }
  e 1 ef @ mi-eval { v }
  op 33 = if v mi-truth 0= q-bool else op v unop then ;

\ 式の並び p (n 個) の i 番目の値 v を、あとの式のあいだ覚えておく
: hold-rest ( v p i n -- v' ) { v p i0 n }
  v v-arr? 0= if v exit then
  n i0 1+ ?do p i cells + @ e-pure? 0= if v ma-copy unloop exit then loop v ;
: eval-arr ( e -- v ) { e }
  e 0 ef @ { n }  e 1 ef @ { p }
  n mi-arr { r }
  n 0 ?do p i cells + @ mi-eval p i n hold-rest r ma-push loop r ma-check1 ;

\ 引数の並び: 1 つ 3 セル (値、名前つきの引数の名前 a u。位置の引数は 0)
: mi-args ( n -- args ) { n } n 1 max 3 * cells dup mi-alloc { sz a } a sz erase a ;
: arg-slot ( args i -- p ) 3 * cells + ;
: eval-args ( n p -- args ) { n p }
  n mi-args { a }
  n 0 ?do
    p i cells + @ { x }
    x @ E-NAMED = if x 0 ef s@ a i arg-slot cell+ s!  x 2 ef @ to x then
    x mi-eval p i n hold-rest a i arg-slot !
  loop a ;

: eval-call ( e -- v ) { e }
  e 0 ef s@ mini-lookup { f }
  e 2 ef @ e 3 ef @ eval-args { args }
  f args e 2 ef @ mi-call { r }
  r 0= if rt-head s" " mb+ e 0 ef s@ repr1 mb+ s"  returned no value; give it a '.return <expression>'" mb+ mini-throw then
  r ;

\ ---- .str・.echo の形 (配列は [1, "ab", [3]]) ----
variable echo-cur
: echo-str ( a u -- )                            \ NUL を \0 と書く
  { a u } u 0 ?do a i + c@ dup 0= if drop s" \0" echo-cur @ sb+ else echo-cur @ sb-c then loop ;
: echo-item ( v elem -- ) { v el }               \ elem が真なら文字列を " で囲む
  v v-arr? if
    91 echo-cur @ sb-c
    v ma-len 0 ?do
      i if s" , " echo-cur @ sb+ then
      v i ma-ref true recurse
    loop
    93 echo-cur @ sb-c exit
  then
  v v-str? if
    el if 34 echo-cur @ sb-c then  v v-str echo-str  el if 34 echo-cur @ sb-c then
  else v v-q q>dec echo-cur @ sb+ then ;
: echo-value ( v -- ) false echo-item ;
: eval-str ( v -- v' ) { v }
  v v-str? if v exit then
  v v-arr? 0= if v v-q q>dec mi-s exit then
  echo-cur @ { prev }  sb-new { out }  out echo-cur !
  v echo-value  prev echo-cur !
  out sb-len need-strlen
  out sb$ mi-s  out sb-free ;
: chr-add ( v -- ) { v }                         \ .chr(値) の文字列を mi-sb に足す
  v v-arr? if v ma-len 0 ?do v i ma-ref recurse loop exit then
  v v-str? 0= if
    v v-q q-neg? v v-q 255 q-nonneg-gt? or if rt-head s" '.chr' needs a value from 0 to 255" mb+ mini-throw then
  then
  mi-sb sb-len v v-str? if v v-str nip else 1 then + need-strlen
  v v-str? if v v-str mi-sb sb+ else v v-q @ mi-sb sb-c then ;
: bytes-add ( v n be r -- ) { v n be r }         \ .le(値, n)・.be(値, n)
  v v-arr? if v ma-len 0 ?do v i ma-ref n be r recurse loop exit then
  v s" an operand" need-int { q }
  r ma-len n + need-arrlen
  n 0 ?do be if n 1- i - else i then q + c@ mi-n r ma-push loop ;
: eval-bytes ( e -- v ) { e }
  e 0 ef @ mi-eval  e 1 ef @ mi-hold { v }
  e 1 ef @ mi-eval s" a byte count" need-int { nq }
  e 2 ef @ { be }
  nq q-neg? nq 32 q-nonneg-gt? or if
    rt-head s" '" mb+ be if s" .be" else s" .le" then mb+ s" ' needs a byte count from 0 to 32" mb+ mini-throw
  then
  nq @ { n }
  v el-count n * 4 max mi-arr { r }
  v n be r bytes-add  r ;
: captext-has-label? ( a u -- f ) { a u }
  0 { i }
  begin i u < while
    a i + c@ { c }
    c 34 = c 39 = or if
      i 1+ { j }
      begin j u < if a j + c@ c <> else false then while
        a j + c@ 92 = j 1+ u < and if j 1+ to j then j 1+ to j
      repeat
      j 1+ to i
    else c 36 = if
      i 1+ u < if a i 1+ + c@ dup 36 = swap 46 = or else false then if i 2 + to i else i 1+ to i then
    else c 35 = if
      i 1+ to i
      begin i u < if a i + c@ dup alnc? over 95 = or swap 46 = or else false then while i 1+ to i repeat
    else c digc? if
      begin i u < if a i + c@ dup alnc? over 95 = or swap 46 = or else false then while i 1+ to i repeat
    else c lwc? if
      i { j }
      begin j u < if a j + c@ lwc? else false then while j 1+ to j repeat
      a i + j i - 511 min { wa wu }
      j to i
      wa wu lab-find ?dup if
        { sl }
        sl lab-equ? 0= sl lab-rtype 0>= or if true exit then
      else
        wa wu supper numsyms om-find 0= if true exit then
      then
    else i 1+ to i
    then then then then then
  repeat false ;

defer cap-bind? ( a u weak -- f )                \ 綴りが .weak (weak が真) か .global のラベルを含むか (elf6.fs で束ねる)
defer cap-linked? ( a u -- f )                   \ 綴りが、値をリンカが決めるラベルを含むか (elf6.fs で束ねる)
: cap-name ( c -- a u ) { c }                    \ 種類の文字の語
  c 101 = if s" exp" exit then  c 108 = if s" islabel" exit then
  c 103 = if s" isglobal" exit then  c 119 = if s" isweak" exit then  s" islinked" ;
: cap-o? ( a u c -- f ) { a u c }                \ -o のときだけの種類 (k g w)
  o-obj-u @ 0= if false exit then
  c 107 = if a u cap-linked? exit then
  a u c 119 = cap-bind? ;
\ .islabel(値)・.islinked(値)・.isglobal(値)・.isweak(値)・.exp(値) (c は l k g w e の文字): 値が持つ、パターン変数が拾った綴りを調べる
: captext ( v c -- v' ) { v c }
  v v-arr? v v-capped? 0= and if
    v ma-len mi-arr { r }  false { any }
    v ma-len 0 ?do
      v i ma-ref c recurse { x }
      c 101 = if x r ma-push else x v-q q-zero? 0= if true to any then then
    loop
    c 101 = if r else any q-bool then exit
  then
  v v-capped? 0= if
    rt-head s" '." mb+ c cap-name mb+
    s" ' needs a value captured by a pattern variable; pass the variable itself to '.call', not an expression" mb+ mini-throw
  then
  c 101 = if v v-cap mi-s exit then
  v v-cap c 108 = if captext-has-label? else c cap-o? then 0<> q-bool ;

: mi-eval-impl ( e -- v ) { e }
  e @ case
    E-NUM of e 0 ef mi-int endof
    E-STR of e 0 ef s@ mi-s endof
    E-CORE of e 0 ef s@ core-eval endof
    E-VAR of e 0 ef s@ mini-get endof
    E-ARR of e eval-arr endof
    E-CALL of e eval-call endof
    E-LEN of
      e 0 ef @ mi-eval { v }
      v v-arr? v v-str? or 0= if rt-head s" '.len' needs an array or a string" mb+ mini-throw then
      v v-arr? if v ma-len else v v-str nip then mi-n
    endof
    E-TOSTR of
      e 0 ef @ mi-eval eval-str
    endof
    E-CHR of
      e 0 ef @ mi-eval  mi-sb sb-clear chr-add  mi-sb sb$ mi-s
    endof
    E-TOINT of e 0 ef @ mi-eval str-to-int endof
    E-INDEX of e eval-index endof
    E-SLICE of e eval-slice endof
    E-UN of e eval-un endof
    E-BIN of e binop endof
    E-COND of e 0 ef @ mi-eval mi-truth if e 1 ef @ else e 2 ef @ then mi-eval endof
    E-BYTES of e eval-bytes endof
    E-CAPT of e 0 ef @ mi-eval e 1 ef @ captext endof
    E-NAMED of e 2 ef @ mi-eval endof
    rt-head s" bad expression" mb+ mini-throw 0
  endcase ;
bind mi-eval-impl mi-eval

\ ---- 代入 ----
: slice-bound ( e -- n flag ) dup 0= if drop 0 false exit then mi-eval s" a slice bound" need-int q>n true ;
: slice-new-str ( cur val lo hi -- v ) { cur val lo hi }
  cur v-str { ca cu }
  mi-sb sb-clear  ca lo mi-sb sb+  val v-str mi-sb sb+  ca hi + cu hi - mi-sb sb+
  mi-sb sb-len need-strlen  mi-sb sb$ mi-s ;
: slice-new-arr ( cur val lo hi -- v ) { cur val lo hi }
  cur ma-len val ma-len + mi-arr { r }
  lo 0 ?do cur i ma-ref r ma-push loop
  val ma-len 0 ?do val i ma-ref r ma-push loop
  cur ma-len hi ?do cur i ma-ref r ma-push loop
  r ma-len need-arrlen
  r ;
\ 書き換える値の置き場 pl (0 なら変数。無い変数は、添字を評価したあとここで誤りになる)
: mi-target ( pl na nu -- pl' ) { pl na nu }
  pl 0= if na nu mi-place to pl then
  pl @ v-kind 0= if rt-head na nu repr1 mb+ s"  is not an array or a string" mb+ mini-throw then
  pl ;
: store-slice ( val idx pl na nu -- ) { val idx pl na nu }
  idx 0 ef @ slice-bound { lo0 lo-set }
  idx 1 ef @ slice-bound { hi0 hi-set }
  pl 0= { top }
  pl na nu mi-target to pl
  pl @ { cu }
  cu v-arr? if cu ma-len else cu v-str nip then { n }
  lo-set if lo0 0 max n min else 0 then { lo }
  hi-set if hi0 lo max n min else n then { hi }
  cu v-str? if
    val v-str? 0= if rt-head s" a string slice can only be given a string" mb+ mini-throw then
    cu val lo hi slice-new-str pl !
  else
    val v-arr? 0= if rt-head s" an array slice can only be given an array" mb+ mini-throw then
    cu val lo hi slice-new-arr pl !
    top if pl @ ma-check1 drop then
  then ;
: store-byte ( elem idx pl -- ) { elem i pl }
  -1 { b }
  elem v-str? if elem v-str 1 = if c@ to b else drop then then
  elem v-kind 0= if elem v-q q-neg? elem v-q 255 q-nonneg-gt? or 0= if elem v-q @ to b then then
  b 0< if rt-head s" a byte of a string must be a value from 0 to 255 or a one-byte string" mb+ mini-throw then
  pl @ v-str { ca cu }
  mi-sb sb-clear
  ca cu mi-sb sb+
  i cu >= if i 1+ cu - 0 ?do 0 mi-sb sb-c loop then
  mi-sb sb$ { ba bu }
  b ba i + c!
  ba bu mi-s pl ! ;
: store-index ( val idx pl na nu -- ) { val idx-e pl na nu }
  idx-e mi-eval s" an index" need-int { iq }
  iq q-neg? if rt-head s" negative index " mb+ iq q>dec mb+ s"  in assignment" mb+ mini-throw then
  iq q>n { i }
  i MAX-ARRAY >= if rt-head s" array index " mb+ i mb-n s"  exceeds the maximum length 1048576" mb+ mini-throw then
  pl 0= { top }
  pl na nu mi-target to pl
  pl @ v-str? if val i pl store-byte exit then
  pl @ { arr }
  i arr ma-len >= if i 1+ arr ma-len - 0 ?do q0 mi-int arr ma-push loop then
  val arr i ma-set
  top val v-arr? and if arr 1 ma-check drop then ;
: store-at ( val idx pl na nu -- ) { val idx pl na nu }
  val idx pl na nu  idx slice-idx? if store-slice else store-index then ;
\ 名前[i][j]... の最後より前の添字で配列をたどり、書く所の置き場を返す。添字の式の中の .call が変数を
\ 書き換えうるので、添字を 1 つ評価するごとにたどり直す
: store-walk ( pth np na nu -- pl ) { pth np na nu }
  np cells mi-alloc { at }  0 { pl }
  np 0 ?do
    pth i cells + @ mi-eval s" an index" need-int { iq }
    iq q>n at i cells + !
    na nu mi-place to pl
    i 1+ 0 ?do
      pl if
        at i cells + @ { k }
        pl @ v-arr? if k 0< k pl @ ma-len >= or 0= else false then if
          k cells pl @ cell+ @ + to pl
        else 0 to pl then
      then
    loop
    pl if pl @ v-kind 0= else true then if
      rt-head na nu repr1 mb+ s"  has no array or string at index " mb+ iq q>dec mb+ mini-throw
    then
  loop
  pl ;
\ 変数か配列の要素へ代入する (axx.py の MiniInterp._store() と同じ)。pth・np は最後より前の添字
: mini-store ( val idx pth np na nu -- ) { val idx pth np na nu }
  val mi-copy to val
  idx 0= if val na nu mini-set exit then
  np 0= if val idx 0 na nu store-at else
    pth np na nu store-walk { pl }
    val idx pl na nu store-at
    na nu mi-place @ 1 ma-check drop
  then
  na nu mi-place @ { v }
  v v-kind v !                                    \ 書き換えた配列・文字列は綴りを持たない
  na nu frame-for GL-FRAME = v v-arr? and if v ma-plain! then ;

\ ---- 実行 ----
: mi-tick ( -- )
  1 steps +!
  steps @ MAX-STEPS > if
    pass @ 1 = relax-optimistic @ and if
      fallback-names om-used 0 ?do
        i fallback-names om-live? if i fallback-names om-key mini-suspects om-put drop then
      loop
    then
    rt-head s" mini language ran more than 4000000 statements; assuming a runaway loop" mb+ mini-throw
  then
  \ 値の領域は .call ごとに捨てるだけで回収しないので、値を作り続ける長いループは 400 万文より先に
  \ 領域を使い切る。4 分の 3 を超えたら、落ちずにミニ言語の誤りとして報告する (以前は
  \ "mini memory full" で止まった)
  mia-top @ MIA-SIZE 4 / 3 * > if
    0 mia-top !
    rt-head s" mini language ran out of its value memory (" mb+ MIA-SIZE mb-n
    s"  bytes); assuming a runaway loop" mb+ mini-throw
  then ;

: sn-set-pos ( s -- ) sn-pos set-rt ;
defer mi-exec ( s -- )
: mi-block ( b -- ) { b }
  b @ 0 ?do b i 1+ cells + @ mi-exec ctl-m @ 0<> if leave then loop ;

: emit-q ( q -- )
  nout @ MAX-EMIT >= if rt-head s" '.emit' produced more than 1048576 words" mb+ mini-throw then
  mout nout @ QB * + q!  1 nout +! ;
: emit-bytes ( a u -- ) 0 ?do dup i + c@ qn emit-q loop drop ;
: emit-value ( v -- ) { v }                      \ 値を .emit の語の並びにする (配列は入れ子も順に、文字列は 1 バイト 1 ワード)
  v v-arr? if v ma-len 0 ?do v i ma-ref recurse loop exit then
  v v-str? if v v-str emit-bytes else v v-q emit-q then ;
: obj-value ( v -- ) { v }                       \ 同じ並びを objl に足す (返り値・丸ごとのグローバル)
  v v-arr? if v ma-len 0 ?do v i ma-ref recurse loop exit then
  v v-str? if v v-str 0 ?do dup i + c@ obj-byte loop drop else v v-q obj+ then ;

: raise-value ( v -- ) { v }                     \ 番号の誤りを報告する (配列は要素ごと)
  v v-arr? if v ma-len 0 ?do v i ma-ref recurse loop exit then
  v v-str? if rt-head s" '.raise' needs a number, not a string" mb+ mini-throw then
  report? size-mode @ 0= and if
    v v-q q>n { code }
    s" Line " etype line-no @ .en s"  Error code " etype code .en s"  " etype
    code 0>= if code err-text if etype then then
    s" : " etype ecr
    true had-error !
  then ;
: mi-raise ( s -- ) 0 sf @ mi-eval raise-value ;

: mi-echo ( s -- ) { s }
  echo-cur @ { prev }  sb-new { out }  out echo-cur !
  s 0 sf @ { n }  s 1 sf @ { p }
  n 0 ?do
    i if 32 out sb-c then
    p i cells + @ mi-eval echo-value
  loop
  prev echo-cur !
  report? size-mode @ 0= and if out sb$ etype ecr then
  out sb-free ;

\ 引数を割り当てる: 引数 i に渡った args の番号を at の i 番に置く (渡らなければ -1)
\ (axx.py の MiniInterp._bind() と同じ検査・同じ順)
: ba-npos ( args n -- npos ) { args n }           \ 頭にある位置の引数の数
  0 { k }
  begin k n < if args k arg-slot cell+ @ 0= else false then while k 1+ to k repeat k ;
: ba-req ( f -- n ) { f } 0 f mf-np 0 ?do f i mf-pdef drop 0= if 1+ then loop ;
: ba-count ( f n npos -- ) { f n npos }
  f mf-np { np }  f ba-req { req }
  npos np > npos req < npos n = and or 0= if exit then
  rt-head s" " mb+ f mf-name repr1 mb+ s"  takes " mb+
  req np <> if req mb-n s"  to " mb+ then
  np mb-n s"  argument(s), got " mb+ npos mb-n mini-throw ;
: ba-find ( f a u -- k ) { f a u }                \ 名前の引数の番号
  f mf-np 0 ?do f i mf-pname a u str=cs if i unloop exit then loop
  rt-head s" " mb+ f mf-name repr1 mb+ s"  has no parameter " mb+ a u repr1 mb+ mini-throw 0 ;
: bind-args ( f args n -- at ) { f args n }
  f mf-np { np }
  np 1 max cells mi-alloc { at }
  np 0 ?do -1 at i cells + ! loop
  args n ba-npos { npos }
  f n npos ba-count
  n 0 ?do
    i { k }
    i npos >= if
      args i arg-slot cell+ s@ { na nu }
      f na nu ba-find to k
      at k cells + @ 0>= if
        rt-head s" " mb+ f mf-name repr1 mb+ s"  got the argument " mb+ na nu repr1 mb+ s"  twice" mb+ mini-throw
      then
    then
    i at k cells + !
  loop
  np 0 ?do
    at i cells + @ 0< f i mf-pdef drop 0= and if
      rt-head s" " mb+ f mf-name repr1 mb+ s"  needs the argument " mb+ f i mf-pname repr1 mb+ mini-throw
    then
  loop at ;
: bind-defaults ( f at vars -- ) { f at vars }     \ 省いた引数の既定値を、書いた順に、呼ばれた関数の枠で評価する
  f mf-np 0 ?do
    at i cells + @ 0< if
      f mf-file f mf-line set-rt
      f i mf-pexpr ?dup if mi-eval mi-copy else q0 mi-int then
      f i mf-pname vars om-put !
    then
  loop ;
: mi-call-impl ( f args n -- ret|0 ) { f args n }
  nframes @ MI-MAX-DEPTH >= if rt-head s" call nesting deeper than 128; assuming runaway recursion" mb+ mini-throw then
  f args n bind-args { at }
  1 om-new { vars }  1 om-new { nl }
  f mf-np 0 ?do
    at i cells + @ { k }
    k 0>= if args k arg-slot @ mi-copy f i mf-pname vars om-put ! then
  loop
  vars nframes @ cells fr-vars + !  nl nframes @ cells fr-nl + !  f nframes @ cells fr-func + !
  0 nframes @ cells fr-gl + !
  1 nframes +!
  0 mini-ret !  0 ctl-m !
  f at vars bind-defaults
  0 mini-ret !  0 ctl-m !
  f mf-body ?dup if mi-block then
  ctl-m @ 3 = if mini-ret @ else 0 then
  0 ctl-m !
  -1 nframes +!
  nframes @ cells fr-gl + @ ?dup if om-free then
  vars om-free nl om-free ;
bind mi-call-impl mi-call

: mi-call-stmt ( s -- ) { s }
  s 0 sf s@ mini-lookup { f }
  s 2 sf @ s 3 sf @ eval-args { args }
  f args s 2 sf @ mi-call drop ;
: mi-callassign ( s -- ) { s }
  s 3 sf s@ mini-lookup { f }
  s 5 sf @ s 6 sf @ eval-args { args }
  f args s 5 sf @ mi-call { r }
  r 0= if rt-head s" " mb+ s 3 sf s@ repr1 mb+ s"  returned no value; give it a '.return <expression>'" mb+ mini-throw then
  r s 2 sf @ s 7 sf @ s 8 sf @ s 0 sf s@ mini-store ;
: mi-nonlocal ( s -- ) { s }
  s 0 sf @ 0 ?do
    s 1 sf @ i 2 * cells + s@ { na nu }
    na nu top-frame cells fr-vars + @ om-find if
      rt-head na nu repr1 mb+ s"  is already local; '.nonlocal' must come before it is set" mb+ mini-throw
    then
    top-frame cells fr-gl + @ ?dup if na nu rot om-find if
      rt-head na nu repr1 mb+ s"  is already '.global'" mb+ mini-throw
    then then
    na nu top-frame cells fr-nl + @ om-put drop
  loop ;
\ .let で決めたグローバルをこの関数の中で読み書きする (axx.py の MiniInterp.exec の 'global')
: mi-global ( s -- ) { s }
  gl-load
  s 0 sf @ 0 ?do
    s 1 sf @ i 2 * cells + s@ { na nu }
    na nu top-frame cells fr-vars + @ om-find if
      rt-head na nu repr1 mb+ s"  is already local; '.global' must come before it is set" mb+ mini-throw
    then
    na nu top-frame cells fr-nl + @ om-find if
      rt-head na nu repr1 mb+ s"  is already '.nonlocal'" mb+ mini-throw
    then
    na nu gl-work om-find 0= if
      rt-head s" '.global " mb+ na nu mb+ s" ' needs '.let " mb+ na nu mb+ s" =...' in the pattern file" mb+ mini-throw
    then
    top-frame cells fr-gl + @ 0= if 1 om-new top-frame cells fr-gl + ! then
    na nu top-frame cells fr-gl + @ om-put drop
  loop ;

: mi-for-body ( s body-idx -- brk? ) { s bi }
  s bi sf @ mi-block
  ctl-m @ 2 = if 0 ctl-m ! false exit then
  ctl-m @ 1 = if 0 ctl-m ! true exit then
  ctl-m @ 3 = ;
