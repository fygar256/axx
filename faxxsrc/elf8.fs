\ elf8.fs -- リロケーションの記録 (ラベル差のグループ)

decimal

variable g-fm variable g-foff variable g-fsh variable g-fbias
: field-load ( rt -- f ) mt-field? if g-fbias ! g-fsh ! g-foff ! g-fm ! true else false then ;
variable g-na  variable g-nu  variable g-abs  variable g-first  variable g-nw  variable g-nb
: scale* ( q -- q' ) e-scale @ qn q* ;
: nbytes ( -- n ) g-nb @ ;

\ ラベル差 hint: terms [0]=n, 項 (sign a u) が cell 5 から
: terms-n ( terms -- n ) @ ;
: term@ ( terms i -- addr ) 3 * 5 + cells + ;
: term-sign ( terms i -- sg ) term@ @ ;
: term-name ( terms i -- a u ) term@ cell+ dup @ swap cell+ @ ;

: first-pos-term ( terms -- a u true | false ) { terms }
  terms terms-n 0 ?do terms i term-sign 0> if terms i term-name true unloop exit then loop false ;
: first-neg-term ( terms -- a u true | false ) { terms }
  terms terms-n 0 ?do terms i term-sign 0< if terms i term-name true unloop exit then loop false ;
: has-dollar-neg? ( terms -- f ) { terms }
  terms terms-n 0 ?do
    terms i term-sign 0< if terms i term-name s" $$" str=cs if true unloop exit then then
  loop false ;
: has-plus? ( terms -- f ) { terms }
  terms terms-n 0 ?do terms i term-sign 0> if true unloop exit then loop false ;
: terms-sum ( terms -- n ) { terms } 0 terms terms-n 0 ?do terms i term-sign + loop ;

\ 現在のセクションの先頭からのワード数 (欄の位置)
: field-pw ( w -- n ) pc @ + e-epc @ - e-cw @ + ;
\ ---- 束の中のリロケーションの位置の決め方 (dirs.fs の vbr。axx.py の _VBundle・_LineRelocs) ----
\ ワード位置 w のスロットの番号 (_VBundle.slot_of())
: vbr-slot ( w -- k ) { w } 0 { k }  vbr-n @ 0 ?do i 0 vbr@ @ w <= if i to k then loop k ;
\ スロット k の命令のワード 0 が置かれるバンドルのワード位置 (ワードにそろわなければ -1。_VBundle.wmap())
: vbr-wmap ( k -- b ) { k }
  k 2 vbr@ @ { wd }  k 1 vbr@ @ { sz }  k 3 vbr@ @ { lo }
  k 4 vbr@ @ 0= wd 0<= or wd sz bts @ * <> or lo bts @ mod 0<> or if -1 exit then
  endian-big @ if vbr-nb @ lo bts @ / - sz - else lo bts @ / then ;
\ 出力ワード w の欄のリロケーションの位置の、行 (束) の頭からのバイト (_LineRelocs._vdelta())。word でスロットが
\ バンドルのワードにそろわなければ診断を出して (quiet なら出さずに) ワード位置のまま
: vbr-delta ( w quiet -- n ) { w qt }
  vbr-on @ 0= if w e-bpw @ * exit then
  w vbr-slot { k }
  vbr-word @ 0= if k 5 vbr@ @ exit then
  k vbr-wmap { b }
  b 0< if
    qt 0= if
      mb-reset s"  error - .vliw::reloc: slot " mb+ k mb-n
      s"  of the bundle does not lie on whole words, so 'word' cannot place a relocation in it." mb+ mb-get diag-e
    then
    w e-bpw @ * exit
  then
  b w + k 0 vbr@ @ - e-bpw @ * ;
\ 出力ワード w の欄のリロケーションのセクションの中のバイト位置 (束の中は vbr-delta)
: sec-bytes ( w -- n ) 0 field-pw e-bpw @ * swap false vbr-delta + ;
\ 出力ワード w の欄の PC 相対の基点の、行 (束) の頭からのワード数 (_LineRelocs._pcw())。ふつうの行と PC の基点
\ offset はリロケーションの位置 (バイトはワードに切り捨て)、bundle は束の頭で 0
: vbr-pcw ( w -- n ) { w }
  vbr-on @ if vbr-pcoff @ 0= if 0 exit then then
  w true vbr-delta { d }
  d 0< if d negate e-bpw @ + 1- e-bpw @ / negate else d e-bpw @ / then ;
\ nw ワードの欄の全部のビット (64 ビットまで)
: vbr-full ( nw -- m ) bts @ * dup 64 >= if drop -1 else 1 swap lshift 1- then ;
\ .vliwreloc の関数があるかと、位置が式の束の REL の大きさを確かめる (axx.py の VLIWProcessor._vbundle() の検査)
: vbr-check-impl ( -- ok )
  VG-RFN vg @ VG-RFN vg cell+ @ { fa fu }
  fu if
    fa fu mfuncs om-find 0= if
      mb-reset s"  error - .vliw::reloc: no function named '" mb+ fa fu mb+ s" '." mb+ mb-get diag-e false exit
    then
  then
  true ;
bind vbr-check-impl vbr-check
\ いま積んだリロケーション (記録の最後) を束の中の決め方に合わせる (_LineRelocs._put()、caxx.c の vb_fix_last())。
\ .vliwreloc の関数で型を (型, スロットの番号) から選び、位置が式の束の REL では、has なら書き戻しの在りか
\ (入れ子の欄の在りかと同じ形。窓の中のマスク wm) を持たせる (記録が入れ子の語の欄なら、その語をスロットの中に
\ 置いたもの)。w は欄の (最初の) ワード位置。欄がスロットをはみ出せば診断を出してそのまま
create vbr-mtmp MBQ allot
: vbr-fix ( w has wm -- ) { w has wm }
  vbr-on @ 0= rl-n @ 0= or if exit then
  rl-n @ 1- rl@ { e }
  w vbr-slot { k }
  vbr-fu @ if
    s" .vliw::reloc" vbr-fa @ vbr-fu @ e 5 cells + @ qn k qn elf-call-func if e 5 cells + ! then
  then
  has 0= vbr-word @ or mt-rela? or if exit then
  e 12 cells + @ { sub }
  w k 0 vbr@ @ - { d }
  sub if sub 0 nest-lv 5 cells + @ else e 10 cells + @ e-bpw @ / 1 max then { nw }
  d 0< d nw + k 1 vbr@ @ > or if
    mb-reset s"  error - .vliw::reloc: a relocated field crosses slot " mb+ k mb-n
    s"  of the bundle, so REL cannot write its addend back." mb+ mb-get diag-e exit
  then
  sub if sub @ else 0 then 1+ { nl }
  nl 9 * 4 + cells allocate throw { ns }
  nl ns !
  ns 0 nest-lv { l0 }
  \ 束の段のマスクは bq (VLIW-MAXBITS まで) で持つ
  q0 l0 q!
  vbr-lm @ if vbr-lm @ k MBQ * + else
    vbr-mtmp MBQ erase  k 2 vbr@ @ 0 ?do vbr-mtmp k 3 vbr@ @ i + bq-set loop
    vbr-mtmp MBQ vbytes-intern
  then l0 7 cells + !  0 l0 8 cells + !
  k 2 vbr@ @ l0 4 cells + !  vbr-nb @ l0 5 cells + !  k 5 vbr@ @ l0 6 cells + !
  sub if
    sub 0 nest-lv  ns 1 nest-lv  sub @ 9 * cells move
    d ns 1 nest-lv 6 cells + !
    sub cell+ @ ns cell+ !  sub 2 cells + @ ns 2 cells + !  sub 3 cells + @ ns 3 cells + !
    sub free throw
  else
    d ns cell+ !  nw ns 2 cells + !  wm ns 3 cells + !
  then
  ns e 12 cells + ! ;

: src-rtype ( sl -- rt|-1 ) ?dup if lab-rtype else -1 then ;
\ 参照 (a u) の型。文の `名前@型名` が先で、無ければラベル sl の型 (axx.py の _ref_rtype())
: ref-src-rtype ( a u sl -- rt|-1 ) { a u sl } a u rrt-find { r } r 0< if sl src-rtype to r then r ;
\ 型を書かない .extern の名前への参照か。文の `名前@型名` があれば違う (axx.py の _ref_untyped())
: ref-untyped? ( a u -- f ) { a u } a u extern-untyped om-find 0<> a u rrt-find 0< and ;

: sec-is-cur? ( sl -- f ) lab-sec e-sa @ e-su @ str=cs ;

\ ラベルの型が幅に合っていればそれを (_psrc の判定)
: pick-src-type ( a u sl -- rt|0 ) { na nu sl }
  na nu sl ref-src-rtype { rs }
  rs 0>= if
    na nu ref-untyped? 0= if
      rs mt-bytes@ { pex }
      pex 0< pex nbytes = or if rs exit then
    then
  then
  0 ;

: debug-warn ( -- ) ;

: diff-pc-case ( terms dcst -- ) { terms dcst }
  terms first-pos-term 0= if exit then { pa pu }
  pa pu lab-find { ple }
  ple 0<> if ple lab-imported? 0= ple sec-is-cur? and else false then if exit then
  0 { prt }
  ple 0<> if pa pu ple pick-src-type to prt then
  0 { pp0 }  0 { pp1 }  false { havep }
  prt 0= if
    nbytes n>s mt-diff om-find ?dup if dup @ to pp0 cell+ @ to pp1 true to havep then
  then
  prt 0= havep 0= and if nbytes reloc-data-pcrel to prt then
  prt 0= havep 0= and if
    opt-debug @ if
      mb-reset s"  warning - no PC-relative relocation type for a " mb+ nbytes mb-n s" -byte reference to '" mb+ pa pu mb+
      s" '; relocation omitted." mb+ mb-get diag-w
    then
    exit
  then
  mt-rela? if g-first @ g-nw @ words-zero then
  g-first @ sec-bytes { psec }
  e-sa @ e-su @ psec pa pu havep if pp0 else prt then dcst scale* nbytes 0 rel-add
  g-first @ true g-nw @ vbr-full vbr-fix
  havep if
    e-sa @ e-su @ psec anchor-at { an anu }
    e-sa @ e-su @ psec an anu pp1 0 nbytes 0 rel-add-n
    g-first @ false 0 vbr-fix
  then ;

\ 同じセクションの 1 つのセクションだけに定義されたラベルの、足し引きが釣り合う差は定数
: diff-const? ( terms -- f ) { terms }
  s" " { fa fu }  true { first }
  terms terms-n 0 ?do
    terms i term-name lab-find { dle }
    dle 0= if false unloop exit then
    dle lab-imported? if false unloop exit then
    dle lab-sec nip 0= if false unloop exit then
    first if dle lab-sec to fu to fa false to first
    else dle lab-sec fa fu str=cs 0= if false unloop exit then then
  loop
  terms terms-sum 0= ;

: diff-pcguess ( terms dcst -- handled? ) { terms dcst }
  terms first-pos-term { pa pu pok }
  terms first-neg-term { ma mu mok }
  pok 0= if false exit then
  mok 0= if false exit then
  ma mu lab-find { mle }
  mle 0= if false exit then
  mle lab-imported? if false exit then
  mle lab-sec nip 0= if false exit then
  mle sec-is-cur? 0= if false exit then
  nbytes n>s mt-diff om-find if false exit then
  e-sa @ e-su @ mle q>n sec-rel-offset-impl 0= if false exit then { mw }
  pa pu lab-find { lle }
  0 { prt }
  lle 0<> if pa pu lle pick-src-type to prt then
  prt 0= if nbytes reloc-data-pcrel to prt then
  prt 0= if
    opt-debug @ if
      mb-reset s"  warning - no PC-relative relocation type for a " mb+ nbytes mb-n s" -byte reference to '" mb+ pa pu mb+
      s" '; relocation omitted." mb+ mb-get diag-w
    then
    true exit
  then
  \ 加数の基点はリンカが引く位置 (束の中は .vliwreloc の PC の基点)
  0 field-pw g-first @ vbr-pcw + { pwo }
  mt-rela? if g-first @ g-nw @ words-zero then
  e-sa @ e-su @ g-first @ sec-bytes pa pu prt
  dcst pwo mw - qn q+ scale* nbytes 0 rel-add
  g-first @ true g-nw @ vbr-full vbr-fix
  true ;

: dexpr-warn ( terms -- ) { terms }
  mb-reset s"  warning - no diff= pair for the difference '" mb+
  terms terms-n 0 ?do
    terms i term-sign 0> if i 0> if 43 mb-c then else 45 mb-c then
    terms i term-name mb+
  loop
  s" '; relocation omitted." mb+ mb-get diag-w ;

: dnb-of ( drt nbytes -- n ) { drt nbytes } drt mt-bytes@ 0 max { b } b 0= if nbytes else b then ;
: dw-off ( dfd? -- n ) if g-foff @ e-bpw @ / exit then 0 ;
: dnb-pick ( drt dfd? -- n ) if nbytes dnb-of exit then drop nbytes ;
: diff-clear-do ( dw nw -- ) g-fm @ words-clear-mask ;
: diff-zero-do ( -- ) g-first @ g-nw @ words-zero ;
\ 差の欄のワード位置と、REL で加数を書き戻す項目の欄のマスク (束の中の書き戻しの在りか。vbr-fix)
variable d-dw  variable d-dm
: diff-term-one ( terms i pass dsec pp0 pp1 dconst dnb dfd? hp dput -- dput' ) { terms i pass dsec pp0 pp1 dconst dnb dfd? hp dput }
  terms i term-sign { sg }
  sg 0> pass 0= = 0= if dput exit then
  q0 { da }  false { first }
  dput 0= sg 0> hp 0= or and if
    sg 0> if dconst else dconst qneg then to da  true to dput  true to first
  then
  e-sa @ e-su @ dsec terms i term-name sg 0> if pp0 else pp1 then da dnb dfd? if g-fm @ else 0 then rel-add
  d-dw @ first d-dm @ vbr-fix
  dput ;
: diff-emit-terms ( terms dsec pp0 pp1 dconst dnb dfd? hp -- ) { terms dsec pp0 pp1 dconst dnb dfd? hp }
  false { dput }
  2 0 do
    terms terms-n 0 ?do
      terms i j dsec pp0 pp1 dconst dnb dfd? hp dput diff-term-one to dput
    loop
  loop ;

: diff-general ( terms drt dfm dcst -- ) { terms drt dfm dcst }
  0 { pp0 }  0 { pp1 }  false { havep }
  false { dfd? }
  drt 0>= if
    drt rtk mt-diff-t om-find ?dup if dup @ to pp0 cell+ @ to pp1 true to havep then
    drt field-load if true to dfd?  dfm if dfm g-fm ! then then
  else
    nbytes n>s mt-diff om-find ?dup if dup @ to pp0 cell+ @ to pp1 true to havep then
  then
  havep 0= if
    opt-debug @ if terms dexpr-warn then
    exit
  then
  q0 { dconst }  0 { dw }  0 { dnb }  0 { nw0 }
  drt 0>= if
    dcst scale* to dconst
    g-first @ dfd? dw-off + to dw
    drt dfd? dnb-pick to dnb
    dfd? mt-rela? and if
      dnb e-bpw @ / 1 max to nw0
      dw nw0 + nobj @ <= if dw nw0 diff-clear-do then
    then
  else
    g-first @ g-nw @ field-raw g-abs @ q- scale* to dconst
    g-first @ to dw  nbytes to dnb
    mt-rela? if diff-zero-do then
  then
  dw sec-bytes { dsec }
  dw d-dw !  dfd? if g-fm @ else dnb e-bpw @ / 1 max vbr-full then d-dm !
  terms dsec pp0 pp1 dconst dnb dfd? terms has-plus? diff-emit-terms ;

: emit-diff-group ( hd -- ) { hd }
  g-first @ nobj @ >= if exit then
  hd hint@ { he }
  he 2 cells + @ { terms }  he 3 cells + @ { drt }  he 4 cells + @ { dfm }  hd hint-q { dcst }
  drt -1 = terms terms-n 2 = and if
    terms first-pos-term if
      2drop
      terms has-dollar-neg? if terms dcst diff-pc-case exit then
    then
  then
  elf-relaxing? 0= if terms diff-const? if exit then then
  drt -1 = terms terms-n 2 = and mt-pcg? and if
    terms dcst diff-pcguess if exit then
  then
  terms drt dfm dcst diff-general ;
