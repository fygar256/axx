\ match5.fs -- 照合 (続き): .sub の展開と 1 行の照合

decimal

\ .sub の値の並びを 1 つの値に (2 つ以上なら先頭を上位に .bits 幅ずつ詰める)。要素の後ろに残った
\ 文字や欠けた因子は binary_list と同じく誤りにする (axx.py の _sub_value()、caxx.c の pat_sub_value())。誤りがあれば sub-bad を立てる
variable sub-bad
: sub-value ( a u -- q ) { a u } 0 0 { idx el }
  16 QB * ar-alloc { vals }  0 { cnt }
  begin idx u < while
    a idx + c@ 44 = if idx 1+ to idx else
      idx to el  false expr-missing !
      a u idx expr-pat to idx { v }
      s" .sub" a el + idx el - pat-missing if true sub-bad ! then
      cnt 16 < if v vals cnt QB * + q! then
      cnt 1+ to cnt
      idx u < if a idx + c@ 44 = else false then if idx 1+ to idx else
        s" .sub" s" an element" a u idx s" " pat-trailing if true sub-bad ! then  u to idx
      then
    then
  repeat
  cnt 0= if q0 exit then
  cnt 1 = if vals qcopy exit then
  bts @ 0> if bts @ else 8 then { bw }
  q1 bw qshl q1 q- { mask }
  q0 { acc }
  cnt 16 min 0 ?do acc bw qshl vals i QB * + mask qand qor to acc loop
  acc ;

\ サブ表エントリの値を変数に束縛する。値が並び (2 つ以上か、文字列・.call など) なら、その綴りも覚える
\ (sub-expand が使う)。数だけの並びは、式の中では詰めた 1 つの数として読める (axx.py の _sub_bind()、
\ caxx.c の pat_sub_bind())
: names-word? ( a u wa wu -- f ) { a u wa wu } 0 0 { i j }   \ 文字列の外に語 w があるか
  begin i u < while
    a i + c@ 34 = if a u i quoted-span else 0 then { q }
    q if i q + to i else
      i to j
      begin j u < if a j + c@ corec? else false then while j 1+ to j repeat
      a i + j i - wa wu str=cs if true exit then
      i 1+ j max to i
    then
  repeat
  false ;
: sub-bind ( slot a u -- ) { sl a u } 0 true -1 0 { n num inner st }
  begin st u <= while
    a st u split-end { z }
    a st + z st - ws-strip { xa xu }
    xu 0> if
      xa xu varlen-at xu = if xa xu false vslot else -1 then { v }
      v vsub? 0= if -1 to v then
      n if -1 else v then to inner
      n 1+ to n
      xa xu sub-nonnum? if false to num then
      v 0>= if v vsub-num? 0= if false to num then then
    then
    z 1+ to st
  repeat
  inner 0>= if inner vsub@ else 0 0 then { ia iu }
  false sub-bad !
  num if a u sub-value else q0 then { val }
  sl val false exp-float @ vput
  sub-bad @ sl 0< or if exit then
  inner 0>= if ia iu num sl vsub! exit then
  n 1 <= num and if exit then
  a u sl vslot-name names-word? if
    mb-reset s"  error - .sub: the value list " mb+ a u ws-strip repr1 mb+ s"  reads " mb+ sl vslot-name repr1 mb+
    s" , the variable that receives it; use another name." mb+ mb-get diag-e
  else a u num sl vsub! then ;

: apply-binds ( -- )
  nbinds @ 0 ?do
    nbinds @ 1- i - { d }
    bind-va d cells + @ bind-vu d cells + @ true vslot { sl }
    sl bind-ea d cells + @ bind-eu d cells + @ sub-bind
  loop
  nbinds @ 0 ?do
    bind-va i cells + @ bind-vu i cells + @ true vslot { sl }
    sl span-s i cells + @ span-e i cells + @ 0 cap-text
  loop ;

: mk-open ( depth -- a u ) 2 ar-alloc { m } SUB-OPEN m c!  48 + m 1+ c!  m 2 ;
: mk-close ( depth -- a u ) 2 ar-alloc { m } SUB-CLOSE m c!  48 + m 1+ c!  m 2 ;

: match-sub ( a u depth -- flag ) { a u depth } 0 0 0 0 0 0 { st end na nu va vu }
  a u 0 sub-find-ref 0= if
    a u match-text if depth nbinds ! apply-binds true else false then exit
  then
  to vu to va to nu to na to end to st
  na nu subs om-find dup 0= na nu supper freed-subs om-find 0<> or if
    drop
    mb-reset s"  error - !S[" mb+ na nu mb+ s" ]: no sub table named '" mb+ na nu mb+
    s" ' (define it with '.sub " mb+ na nu mb+ s"  ... .endsub')." mb+ mb-get diag-e
    false exit
  then
  @ { arr }
  depth 8 >= if
    s"  error - !S[...]: sub table expansion exceeds maximum depth 8." diag-e false exit
  then
  arr arr-n 2 / 0 ?do
    ar-mark { mk }
    arr i 2 * arr-item item-str { pa pu }
    arr i 2 * 1+ arr-item item-str { xa xu }
    va depth cells bind-va + !  vu depth cells bind-vu + !
    xa depth cells bind-ea + !  xu depth cells bind-eu + !
    a st depth mk-open sconcat pa pu sconcat depth mk-close sconcat a end + u end - sconcat
    depth 1+ recurse if true unloop exit then
    mk ar-release
  loop
  false ;

\ 1 行 (row) のパターン欄 0 とソース (ms-a ms-u) の照合。成功ならスコアは n-expr n-lit n-sym
: match-row ( row -- flag ) rf0 0 match-sub ;

\ ---- 読み込み時の .sub 参照の検査 (axx.py の check_sub_refs) ----
: sub-check-unknown ( ta tu wa wu -- ) { ta tu wa wu }
  0 { from }
  begin ta tu from sub-find-ref while
    { st end na nu va vu }
    na nu subs om-find 0= if
      mb-reset s"  error - !S[" mb+ na nu mb+ s" ] in " mb+ wa wu mb+
      s" : no sub table named '" mb+ na nu mb+ s" ' (define it with '.sub " mb+ na nu mb+
      s"  ... .endsub')." mb+ mb-get diag-e
    then
    end to from
  repeat ;
2 lazy-om subchk-mark
create sub-stk-a 64 cells allot  create sub-stk-u 64 cells allot
: sub-walk ( na nu depth -- ) { na nu depth }
  na nu subchk-mark om-find ?dup if
    @ 2 = if exit then
    mb-reset s"  error - sub table '" mb+ na nu mb+ s" ' is circular (" mb+
    depth 0 ?do sub-stk-a i cells + @ sub-stk-u i cells + @ mb+ s"  -> " mb+ loop
    na nu mb+ s" ); expansion would not terminate." mb+ mb-get diag-e
    exit
  then
  na nu subchk-mark om-put 1 swap !
  depth 63 < if na depth cells sub-stk-a + !  nu depth cells sub-stk-u + ! then
  na nu subs om-find ?dup if
    @ { arr }
    arr arr-n 2 / 0 ?do
      arr i 2 * arr-item item-str { pa pu }
      0 { from }
      begin pa pu from sub-find-ref while
        { st end ra ru va vu }
        ra ru subs om-find if ra ru depth 1+ recurse then
        end to from
      repeat
    loop
  then
  na nu subchk-mark om-put 2 swap ! ;
: check-sub-refs-impl ( -- )
  nrows @ 0 ?do i rf0 trim nip if i rf0 s" pattern" sub-check-unknown then loop
  subs om-used 0 ?do
    i subs om-live? if
      i subs om-key { na nu }
      na nu subs om-find @ { arr }
      mb-reset s" sub table '" mb+ na nu mb+ s" '" mb+ mb-get sdup { wa wu }
      arr arr-n 2 / 0 ?do arr i 2 * arr-item item-str wa wu sub-check-unknown loop
    then
  loop
  subchk-mark om-clear
  subs om-used 0 ?do
    i subs om-live? if i subs om-key 0 sub-walk then
  loop ;
bind check-sub-refs-impl check-sub-refs
