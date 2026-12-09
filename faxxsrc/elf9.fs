\ elf9.fs -- リロケーションの記録 (命令欄・データ欄) と 1 行ぶんの処理

decimal

\ ---- 命令欄の hint (型つき) ----
variable h-rt  variable h-fm0  variable h-pairs  variable h-ib  variable h-iw  variable h-fw
variable h-addq 4 cells allot
variable h-forced
variable h-nest  0 h-nest !         \ 入れ子のバンドルの中の欄の在りか (emit-sub-field が置く。0 は無し)

\ ---- 入れ子のバンドルの中の欄 (axx.py の _nest_apply()、caxx.c の nest_apply()) ----
\ ワード (.bits) n 個のセルの並びを .bits のバイト順の値に読む・値をワード n 個に書く
: nb>q ( a n -- q ) { a n } q0 { v }
  n 0 ?do v bts @ qshl  endian-big @ if a i cells + else a n 1- i - cells + then @ vwm and qun qor to v loop v ;
: q>nb ( q a n -- ) { v a n }
  n 0 ?do v i bts @ * qsar @ vwm and  endian-big @ if a n 1- i - cells + else a i cells + then ! loop ;
\ 書き替え方: na-op が 0 なら欄を 0 に、1 なら na-sv を欄へ詰め、2 なら .elfencode の関数 (na-ea na-eu) を
\ (窓の値, na-val) で呼んだ値にする
variable na-op  create na-sv QB allot  variable na-ea  variable na-eu  create na-val QB allot
\ 段は入れ子の 255 段と、.vliwreloc の式の位置の束の REL で外に足す 1 段まで。段 0 は束のこともあるので
\ VLIW-MAXBITS ワード、深い段は 256 ワードまで
256 256 * cells lazy na-w  256 256 * cells lazy na-i  create na-ib 256 cells allot
VLIW-MAXBITS cells lazy na-w0  VLIW-MAXBITS cells lazy na-i0
create na-win 256 cells allot
\ a の pos から始まる入れ子のバンドルの語の、nest の欄の窓を書き替える。語から段ごとにスロットの命令のバイトを
\ 取り出し (na-take1)、いちばん内の命令の窓を書いて (na-window)、段ごとに詰め戻す (na-put1)。取り出しと詰め戻しは
\ ビットごとに行う。窓のうち命令の外のバイトは 0 として読み、書き戻さない (gforth 0.7.3 の局所の数のため語を分ける)
variable na-a  variable na-pos  variable na-ns  variable na-j  variable na-p
: na-lv ( k -- l ) na-ns @ swap nest-lv ;
: na-wb ( k -- a ) { k } k if k 256 * cells na-w + else na-w0 then ;
: na-ia ( k -- a ) { k } k if k 256 * cells na-i + else na-i0 then ;
: na-ib@ ( k -- n ) cells na-ib + @ ;
\ 段 l のマスクのビット p (束の段の bq があればそちら) と、調べるビットの数
: na-mbit ( l p -- f ) { l p } l 7 cells + @ ?dup if p bq-bit exit then p 256 < if l p q-bit 0<> else false then ;
: na-mlen ( l -- n ) 7 cells + @ if VLIW-MAXBITS else 256 then ;
\ n 個のワード w (.bits のバイト順) の値のビット p を読む・書く
: nw-idx ( n p -- i ) bts @ / { n k } endian-big @ if n 1- k - else k then ;
: nw-bit ( w n p -- f ) { w n p } p bts @ / n >= if false exit then
  w n p nw-idx cells + @ p bts @ mod rshift 1 and 0<> ;
: nw-set ( w n p f -- ) { w n p f } p bts @ / n >= if exit then
  w n p nw-idx cells + { a }  1 p bts @ mod lshift { b }
  f if a @ b or a ! else a @ b invert and a ! then ;
: na-take1 ( k -- ok ) { k }
  k na-lv { l }  l 5 cells + @ { lnb }  l 6 cells + @ { lwo }  l 4 cells + @ { lsw }
  k if 256 else VLIW-MAXBITS then { lim }
  lnb lim > lsw lim > or if false exit then
  k 0= if na-a @ na-pos @ cells + else
    lwo 0< lwo lnb + k 1- na-ib@ > or if false exit then
    k 1- na-ia lwo cells +
  then
  k na-wb lnb cells move
  lsw vwn k cells na-ib + !
  k na-ia k na-ib@ cells erase
  l 8 cells + @ ?dup if
    { ps } lsw 0 ?do
      ps i cells + @ dup 0>= if k na-wb lnb rot nw-bit if k na-ia k na-ib@ i true nw-set then else drop then
    loop true exit
  then
  0 na-j !
  l na-mlen 0 ?do
    na-j @ lsw < if l i na-mbit if
      k na-wb lnb i nw-bit if k na-ia k na-ib@ na-j @ true nw-set then
      1 na-j +!
    then then
  loop
  true ;
: na-window ( -- ok )
  na-ns @ @ 1- { last }
  last na-ia { ins }  last na-ib@ { ibn }
  na-ns @ cell+ @ { d0 }  na-ns @ 2 cells + @ { iw }
  d0 0< d0 ibn >= or iw 1 < or iw 256 > or if false exit then
  iw 0 ?do d0 i + ibn < if ins d0 i + cells + @ else 0 then na-win i cells + ! loop
  na-win iw nb>q { iv }
  na-op @ 2 = if
    s" .elfencode" na-ea @ na-eu @ iv na-val elf-call-func 0= if false exit then
    qn
  else
    iv na-ns @ 3 cells + @ qun qnot qand
    na-op @ 1 = if na-ns @ 3 cells + @ na-sv field-deposit qun qor then
  then
  na-win iw q>nb
  iw 0 ?do d0 i + ibn < if na-win i cells + @ ins d0 i + cells + ! then loop
  true ;
: na-put1 ( k -- ) { k }
  k na-lv { l }  l 5 cells + @ { lnb }  l 4 cells + @ { lsw }
  l 8 cells + @ { ps }
  ps if
    lsw 0 ?do
      ps i cells + @ dup 0>= if na-p !  k na-wb lnb na-p @  k na-ia k na-ib@ i nw-bit  nw-set else drop then
    loop
  else
  0 na-j !
  l na-mlen 0 ?do
    na-j @ lsw < if l i na-mbit if
      i na-p !
      k na-wb lnb na-p @  k na-ia k na-ib@ na-j @ nw-bit  nw-set
      1 na-j +!
    then then
  loop
  then
  k na-wb  k if k 1- na-ia l 6 cells + @ cells + else na-a @ na-pos @ cells + then lnb cells move ;
: nest-apply ( a len pos nest -- ok ) { a len pos ns }
  a na-a !  pos na-pos !  ns na-ns !
  ns @ 1 < pos 0< or if false exit then
  pos 0 na-lv 5 cells + @ + len > if false exit then
  ns @ 0 ?do i na-take1 0= if false unloop exit then loop
  na-window 0= if false exit then
  ns @ 0 ?do ns @ 1- i - na-put1 loop
  true ;
\ 出力の pos 番目のワードから始まる語に nest-apply をかける
VLIW-MAXBITS cells lazy na-buf
: nest-apply-obj ( pos nest -- ok ) { pos ns }
  ns 0 nest-lv 5 cells + @ { nb }
  pos 0< pos nb + nobj @ > or nb VLIW-MAXBITS > or if false exit then
  nb 0 ?do pos i + obj-q @ vwm and na-buf i cells + ! loop
  na-buf nb 0 ns nest-apply 0= if false exit then
  nb 0 ?do na-buf i cells + @ qun pos i + obj-q q! loop true ;

: h-field-mask ( -- m ) h-fm0 @ if h-fm0 @ else g-fm @ then ;

: weak? ( a u -- f ) SA-WEAK sym-attr@ 0<> ;

\ PC 相対の型 rt の欄が出力の w 番目のワードにあるとき、加数に足す「欄の位置 − 行・バンドルの
\ 頭 ($$)」。パターンは $$ から数えるので (axx.py の _LineRelocs._field() の _pcd と同じ)。
\ 束の中では .vliwreloc の PC の基点から (bundle ならリンカもバンドルの頭から数えるので差は無い)。
: pcd-q ( rt w -- q ) { rt w } q0 rt mt-pc? if drop w vbr-pcw qn scale* then ;

\ .elfresolve: 同じセクションの局所ラベルならリロケーションを出さず値を詰める。処理したら true
: hint-resolve ( na nu -- done? ) { na nu }
  mach-table
  mt-resolve om-count 0= if false exit then
  elf-relaxing? if false exit then
  h-rt @ rtk mt-resolve om-find 0= if false exit then
  h-fw @ h-iw @ + nobj @ > if false exit then
  na nu lab-find { rle }
  rle 0= if false exit then
  rle lab-imported? rle lab-equ? or if false exit then
  rle lab-sec nip 0= if false exit then
  rle sec-is-cur? 0= if false exit then
  na nu export-labels om-find if false exit then
  na nu weak? if false exit then
  e-sa @ e-su @ rle q>n sec-rel-offset-impl 0= if rle q>n then { lw }
  0 field-pw h-fw @ vbr-pcw + { pw }
  lw qn pw qn q- scale*  h-addq scale* q+  g-fbias @ qn q+  h-rt @ h-fw @ pcd-q q+ { val }
  val g-fsh @ qsar { sv }
  h-field-mask popcount { nb }
  nb 64 >= if true else
    q1 nb 1- qshl { hi }  hi qneg { lo }
    sv lo q>= sv hi q< and
  then { fits }
  g-fsh @ 0> g-fsh @ 63 < and if
    val g-fsh @ mask-q qand q-zero? 0= if false to fits then
  then
  \ .elfencode の第 3 欄が 1 の型は、収まるかを関数が確かめる
  h-rt @ rtk mt-encode om-find ?dup if 2 cells + @ if true to fits then then
  fits 0= report? and if
    mb-reset s"  error - the reference to '" mb+ na nu mb+ s" ' resolved in its section does not fit the field.  [" mb+ file@ mb+ s" :" mb+ line-no @ mb-n s" ]" mb+
    mb-get diag-e
  then
  \ 入れ子のバンドルの中の欄は、語から取り出した命令の窓の上で書く
  h-nest @ if
    h-rt @ rtk mt-encode om-find ?dup if dstr@ na-eu ! na-ea ! 2 else 1 then na-op !
    sv na-sv q!  val na-val q!
    h-fw @ h-nest @ nest-apply-obj drop  true exit
  then
  \ 命令語を組む
  q0 { iv }
  h-iw @ 0 ?do
    endian-big @ 0= if e-bts @ i * else e-bts @ h-iw @ 1- i - * then { sh }
    h-fw @ i + obj-q e-mask qand sh qshl iv qor to iv
  loop
  h-rt @ rtk mt-encode om-find ?dup if
    dstr@ s" .elfencode" 2swap iv val elf-call-func if qn to iv then
  else
    iv h-field-mask qun qnot qand h-field-mask sv field-deposit qun qor to iv
  then
  h-iw @ 0 ?do
    endian-big @ 0= if e-bts @ i * else e-bts @ h-iw @ 1- i - * then { sh }
    iv sh qsar e-mask qand h-fw @ i + obj-q q!
  loop
  true ;

: hint-pairs ( na nu sec-rel-h -- ) { na nu srh }
  h-pairs @ 0= if exit then
  h-pairs @ @ 0 ?do
    h-pairs @ i 2* 1+ cells + @ { prt }
    h-pairs @ i 2* 2 + cells + @ { poff }
    prt field-load if
      g-fm @ { pmask }  g-fbias @ { pbias }
      prt mt-bytes@ 0 max dup 0= if drop 4 then { pbytes }
      pbytes e-bpw @ / 1 max { pwords }
      g-first @ poff e-bpw @ / + { pw }
      pw pwords + nobj @ <= if
        mt-rela? if pw pwords pmask words-clear-mask then
        prt rtk mt-anchor om-find 0<> { panc }
        panc if e-sa @ e-su @ srh anchor-at else na nu then { sa su2 }
        pw sec-bytes { psp }
        e-sa @ e-su @ psp sa su2 prt
        panc if q0 else h-addq scale* then pbias qn q+
        panc 0= if prt pw pcd-q q+ then
        pbytes 0 rel-add
        pw true pmask vbr-fix
      then
    then
  loop ;

\ 型つきの命令欄。処理を終えたら true。そうでなければ h-forced に型を入れて false
: emit-hint-group ( hi -- done? ) { hi }
  hi hint@ { he }
  he 2 cells + @ h-rt !  he 3 cells + @ h-fm0 !  he 4 cells + @ h-pairs !
  hi hint-q h-addq q!
  g-na @ g-nu @ lab-find { le }
  le src-rtype { srt }
  srt 0>= if g-na @ g-nu @ extern-untyped om-find 0= if srt h-rt ! then then
  h-rt @ field-load 0= if h-rt @ h-forced !  false exit then
  -1 h-forced !
  h-fm0 @ if h-fm0 @ g-fm ! then
  h-rt @ mt-bytes@ dup 0< if drop 4 then h-ib !
  h-ib @ e-bpw @ / 1 max h-iw !
  g-first @ g-foff @ e-bpw @ / + h-fw !
  g-na @ g-nu @ hint-resolve if true exit then
  h-fw @ h-iw @ + nobj @ <= if h-fw @ h-iw @ g-fm @ words-clear-mask then
  h-fw @ sec-bytes { srh }
  e-sa @ e-su @ srh g-na @ g-nu @ h-rt @ h-addq scale* g-fbias @ qn q+ h-rt @ h-fw @ pcd-q q+ h-ib @ h-fm0 @ rel-add
  h-fw @ true g-fm @ vbr-fix
  g-na @ g-nu @ srh hint-pairs
  true ;

\ ---- データ欄 ----
variable d-rtype  variable d-guess
variable d-raw-q 4 cells allot

: ovr@ ( n -- rt|0 ) dup 0 9 within if cells reloctype-override + @ else drop 0 then ;
: v-hint-q ( -- q ) 1 g-first @ hint-find dup 0>= if hint-q else drop q0 then ;

: data-type0 ( -- )
  0 d-rtype !  false d-guess !
  g-na @ g-nu @ lab-find src-rtype
  \ 型を書かない .extern で機種の既定の型が無い (0) ものは、型の無い参照として幅で推測する (axx.py と同じ)
  dup 0= g-na @ g-nu @ extern-untyped om-find 0<> and if drop -1 then { srt }
  nbytes ovr@ { ovr }
  h-forced @ 0>= if h-forced @ d-rtype ! exit then
  srt 0>= ovr 0<> g-na @ g-nu @ extern-untyped om-find 0<> and 0= and if
    srt mt-bytes@ { ex }
    ex 0< ex nbytes = or if srt d-rtype ! exit then
    ovr if ovr else nbytes mt-wg@ then d-rtype !  ovr 0= d-guess !
    exit
  then
  ovr if ovr else nbytes mt-wg@ then d-rtype !  ovr 0= d-guess ! ;
\ .db などの欄は式の値そのものなので、推測の型 (型を書かない .extern の既定の型を含む) は
\ 同じ幅の絶対型にする。.reloctype と型を書いたラベルはそのまま。axx.py と同じ規則。
: data-type ( -- )
  data-type0
  g-first @ ddfield? 0= if exit then
  h-forced @ 0>= if exit then
  nbytes ovr@ if exit then
  g-na @ g-nu @ lab-find src-rtype { srt }
  srt 0>= g-na @ g-nu @ extern-untyped om-find 0= and if exit then
  nbytes false reloc-same-width ?dup if d-rtype !  false d-guess ! then ;

: emit-data-group ( -- )
  data-type
  g-first @ nobj @ >= if exit then
  d-rtype @ 0= if
    \ .db などの行では -d が無くても知らせる (リンクした結果の値が黙って誤るのを避ける)
    opt-debug @ data-line @ or if
      mb-reset s"  warning - no relocation type available for a " mb+ nbytes mb-n s" -byte reference to '" mb+ g-na @ g-nu @ mb+
      s" '; relocation omitted." mb+ mb-get diag-w
    then
    exit
  then
  g-first @ sec-bytes { sec-rel }
  g-first @ g-nw @ field-raw { raw }
  g-abs @ qundef-derived? if exit then
  g-nw @ e-bts @ * { fb }
  g-abs @ { abs }
  d-guess @ d-rtype @ mt-pc? and raw abs q= and if
    nbytes false reloc-same-width ?dup if d-rtype ! then
  then
  raw abs v-hint-q q+ q- { pcgd0 }
  fb 0> fb 64 < and if pcgd0 fb mask-q qand to pcgd0 then
  d-guess @ mt-pcg? and d-rtype @ mt-pc? 0= and pcgd0 q-zero? 0= and if
    nbytes reloc-data-pcrel ?dup if d-rtype ! then
  then
  d-rtype @ rtk mt-unal om-find ?dup if
    @ nbytes 0> sec-rel nbytes mod 0<> and if d-rtype ! else drop then
  then
  \ .elfresolve
  mt-resolve om-count 0<> elf-relaxing? 0= and d-rtype @ rtk mt-resolve om-find 0<> and if
    g-na @ g-nu @ lab-find { r0 }
    r0 0<> if
      r0 lab-imported? r0 lab-equ? or 0=
      r0 lab-sec nip 0<> and  r0 sec-is-cur? and
      g-na @ g-nu @ export-labels om-find 0= and
      g-na @ g-nu @ weak? 0= and if exit then
    then
  then
  q0 { addend }
  d-rtype @ mt-pc? if
    \ 束の中では PC は .vliwreloc の PC の基点 (bundle ならバンドルの頭。axx.py の _LineRelocs._guess() と同じ)
    g-first @ vbr-pcw { pwo }
    e-sa @ e-su @ pc @ pwo + sec-rel-offset-impl 0= if pc @ pwo + then { pw }
    v-hint-q { cst }
    raw abs q- pw qn q+ cst q- { pd }
    fb 0> fb 64 < and if
      pd fb mask-q qand to pd
      pd q1 fb 1- qshl q>= if pd q1 fb qshl q- to pd then
    then
    cst pd q+ scale* to addend
  else
    raw abs q- scale* to addend
  then
  mt-rela? if g-first @ g-nw @ words-zero then
  e-sa @ e-su @ sec-rel g-na @ g-nu @ d-rtype @ addend nbytes 0 rel-add
  g-first @ true g-nw @ vbr-full vbr-fix ;

: emit-group ( -- )
  2 g-first @ hint-find dup 0>= if emit-diff-group exit then drop
  -1 h-forced !
  0 g-first @ hint-find dup 0>= if
    emit-hint-group if exit then
  else drop then
  emit-data-group ;

\ ---- 1 行ぶん ----
create vr MAXREFS cells allot  create vr2 MAXREFS cells allot
variable nvr  variable nvr2

: vr-collect ( -- )
  0 nvr !
  nrefs @ 0 ?do i ref@ ref-widx 0>= if i nvr @ cells vr + ! 1 nvr +! then loop
  nvr @ 1 > if
    nvr @ 1 do
      vr i cells + @ { x }  x ref@ ref-widx { xw }  i { j }
      begin j 0> if vr j 1- cells + @ ref@ ref-widx xw > else false then while
        vr j 1- cells + @ vr j cells + !  j 1- to j
      repeat
      x vr j cells + !
    loop
  then ;
: vr-dedupe ( -- )
  0 nvr2 !
  nvr @ 0 ?do
    vr i cells + @ ref@ { e }
    false { dup? }
    nvr2 @ 0 ?do
      vr2 i cells + @ ref@ { f }
      f ref-widx e ref-widx = if f ref-name e ref-name str=cs if true to dup? leave then then
    loop
    dup? 0= if vr i cells + @ vr2 nvr2 @ cells + !  1 nvr2 +! then
  loop
  \ 同じ語に 2 つ以上 (名前が違う) あれば全部捨てる
  0 nvr !
  nvr2 @ 0 ?do
    vr2 i cells + @ ref@ ref-widx { w }
    0 { cnt }
    nvr2 @ 0 ?do vr2 i cells + @ ref@ ref-widx w = if cnt 1+ to cnt then loop
    cnt 1 = if vr2 i cells + @ vr nvr @ cells + !  1 nvr +! then
  loop ;

: emit-sub-field ( i -- ) { i }
  i subf@ { e }
  e cell+ @ g-na !  e 2 cells + @ g-nu !  e @ g-first !
  e SUBF-NEST + h-nest !
  e 3 cells + @ h-rt !  h-nest @ 3 cells + @ h-fm0 !  e 10 cells + h-pairs !  e 6 cells + h-addq q!
  h-rt @ field-load drop
  0 g-foff !  h-fm0 @ g-fm !
  e 5 cells + @ h-ib !  h-ib @ e-bpw @ / 1 max h-iw !
  g-first @ h-fw !
  g-na @ g-nu @ hint-resolve if 0 h-nest ! exit then
  0 na-op !  h-fw @ h-nest @ nest-apply-obj drop
  h-fw @ sec-bytes { srh }
  \ 記録に持たせる写しは段の数だけ
  h-nest @ @ 9 * 4 + cells { nsz }
  nsz allocate throw { nc }  h-nest @ nc nsz move  nc rl-nest !
  0 h-nest !
  e-sa @ e-su @ srh g-na @ g-nu @ h-rt @ h-addq scale* g-fbias @ qn q+ h-rt @ h-fw @ pcd-q q+ h-ib @ 0 rel-add
  h-fw @ true 0 vbr-fix
  g-na @ g-nu @ srh hint-pairs ;

: elf-emit-relocs-impl ( -- )
  o-obj-u @ 0= pass @ 2 <> or nobj @ 0= or nrefs @ 0= nsubf @ 0= and or if exit then
  bts @ 7 + 8 / 1 max e-bpw !
  bts @ e-bts !
  cur-section intern e-su ! e-sa !
  e-sa @ e-su @ sections om-find ?dup if dup cell+ @ e-cw ! 2 cells + @ e-epc ! else 0 e-cw ! 0 e-epc ! then
  mach-table
  mt-word-unit? if 1 else e-bpw @ then e-scale !
  bts @ mask-q e-mask q!
  vr-collect
  nvr @ if vr-dedupe then
  0 { ix }
  begin ix nvr @ < while
    vr ix cells + @ ref@ { e }
    e ref-name { na nu }  e ref-widx { w0 }
    ix 1+ { j }
    begin j nvr @ < if
      vr j cells + @ ref@ { f }
      f ref-name na nu str=cs f ref-widx w0 j ix - + = and  f ref-widx dbreak? 0= and
    else false then while j 1+ to j repeat
    na g-na !  nu g-nu !  e ref-q g-abs !  w0 g-first !  j ix - g-nw !
    j ix - e-bpw @ * g-nb !
    emit-group
    j to ix
  repeat
  \ 入れ子のバンドルの語の中の型の欄 (sub-relocs-impl が積んだ順。axx.py の _LineRelocs.run() と同じ)
  nsubf @ 0 ?do i emit-sub-field loop ;
bind elf-emit-relocs-impl elf-emit-relocs

\ ---- 並べ替える束 (vliw.fs の vb-reorder) ----
\ ワード位置 w が書いた順の命令 j の範囲 [vsl[j], vsl[j+1]) にあれば、新しい頭 vnew[j] からの位置へ移す
: remap-w ( w n -- w' ) { w n }
  n 0 ?do
    vsl i cells + @ { s0 }
    w s0 >= w vsl i 1+ cells + @ < and if vnew i cells + @ w s0 - + unloop exit then
  loop w ;
\ -o の参照・ヒント・欄の境目・入れ子の欄のワード位置を命令の新しい位置へ付け替え、命令の頭を欄の境目に
\ する (axx.py の VLIWProcessor._reorder())
: trk-remap ( n -- ) { n }
  nrefs @ 0 ?do i ref@ { e } e ref-widx 0>= if e ref-widx n remap-w e 2 cells + ! then loop
  nhints @ 0 ?do i hint@ cell+ { a } a @ n remap-w a ! loop
  ndbreaks @ 0 ?do i cells dbreaks + { a } a @ n remap-w a ! loop
  nddfields @ 0 ?do i cells ddfields + { a } a @ n remap-w a ! loop
  nsubf @ 0 ?do i subf@ { a } a @ n remap-w a ! loop
  n 0 ?do vnew i cells + @ ?dup if dbreak+ then loop ;
bind trk-remap vliw-remap

\ ---- 入れ子のバンドルの副命令の参照を語の中へ移す (axx.py の Assembler._sub_relocs()) ----
\ 段 lv の命令 j のワード d は仮のワード位置 (lv << 20) + (j << 12) + d に積んである (vliw.fs の sb-collect)
MAXREFS REFSZ * lazy srefs     variable nsr
MAXSUBF SUBFSZ * lazy ssubfs   variable nssf             \ 深い段の入れ子が積んだ語の中の欄の写し
variable sr-sw0                                          \ この段の仮のワード位置の始まり (lv << 20)
create sr-dn 16 allot  variable sr-dnu                   \ この段の宣言の名前 (.vliwsub・.vliwsub2 …)
: sr-dname ( -- a u ) sr-dn sr-dnu @ ;
: ssubf@ ( i -- addr ) SUBFSZ * ssubfs + ;
MAXH HSZ * lazy shints         MAXH QB * lazy shintq     variable nsh
create srx MAXREFS cells allot  variable nsrx           \ 並べて重複を除いた srefs の添字
create srx2 MAXREFS cells allot  variable nsrx2
variable sr-err  variable sr-wo  variable sr-nb  variable sr-ib  variable sr-base
variable sr-j  variable sr-d0  variable sr-s
create sr-used QB allot  create sr-nmask QB allot
create sr-ks 64 cells allot  variable sr-nk
: sref@ ( i -- addr ) REFSZ * srefs + ;
: shint@ ( i -- addr ) HSZ * shints + ;
: shint-q ( i -- q ) QB * shintq + ;
: shint-find ( kind w -- i|-1 ) { k w }
  nsh @ 0 ?do i shint@ { e } e @ k = e cell+ @ w = and if i unloop exit then loop -1 ;
: sr-fail ( a u -- ) diag-e  true sr-err ! ;
\ 副命令のワード d の副命令の値の中のシフト量、nw ワードの欄の k 番目のワードの欄の値の中のシフト量
: sr-vsh ( d -- sh ) endian-big @ if sr-ib @ 1- swap - then bts @ * ;
\ スロット s の命令の幅 (マスクの立っているビットの数) から sr-ib (バイト数)・sr-nmask を決める
: sr-slot ( s -- ) VG-SS vgs @ swap QB * + q-popcnt dup vwn sr-ib ! mask-q sr-nmask q! ;
: sr-wsh ( k nw -- sh ) endian-big @ if 1- swap - else drop then bts @ * ;
\ 仮のワード位置の参照・ヒント・欄の境目を取り出す
: sr-take ( -- )
  0 nsr !  0 { keep }
  nrefs @ 0 ?do
    i ref@ { e }
    e ref-widx sr-sw0 @ >= if e nsr @ sref@ REFSZ move  1 nsr +!
    else keep i <> if e keep ref@ REFSZ move then  keep 1+ to keep then
  loop keep nrefs !
  0 nsh !  0 to keep
  nhints @ 0 ?do
    i hint@ { e }
    e cell+ @ sr-sw0 @ >= if
      e nsh @ shint@ HSZ move  i hint-q nsh @ shint-q QB move  1 nsh +!
    else keep i <> if e keep hint@ HSZ move  i hint-q keep hint-q QB move then  keep 1+ to keep then
  loop keep nhints !
  0 to keep
  ndbreaks @ 0 ?do
    i cells dbreaks + @ dup sr-sw0 @ < if keep cells dbreaks + !  keep 1+ to keep else drop then
  loop keep ndbreaks !
  0 to keep
  nddfields @ 0 ?do
    i cells ddfields + @ dup sr-sw0 @ < if keep cells ddfields + !  keep 1+ to keep else drop then
  loop keep nddfields !
  0 nssf !  0 to keep
  nsubf @ 0 ?do
    i subf@ { e }
    e @ sr-sw0 @ >= if e nssf @ ssubf@ SUBFSZ move  1 nssf +!
    else keep i <> if e keep subf@ SUBFSZ move then  keep 1+ to keep then
  loop keep nsubf ! ;
\ ワード位置の順 (等しければ積んだ順) に並べ、同じ (ラベル, ワード) は最初の 1 つ、違うラベルが同じ
\ ワードにあれば捨てる (vr-collect・vr-dedupe と同じ)
: sr-sort ( -- )
  nsr @ 0 ?do i srx i cells + ! loop  nsr @ nsrx !
  nsrx @ 1 > if
    nsrx @ 1 do
      srx i cells + @ { x }  x sref@ ref-widx { xw }  i { j }
      begin j 0> if srx j 1- cells + @ sref@ ref-widx xw > else false then while
        srx j 1- cells + @ srx j cells + !  j 1- to j
      repeat
      x srx j cells + !
    loop
  then ;
: sr-dedupe ( -- )
  0 nsrx2 !
  nsrx @ 0 ?do
    srx i cells + @ sref@ { e }
    false { dup? }
    nsrx2 @ 0 ?do
      srx2 i cells + @ sref@ { f }
      f ref-widx e ref-widx = if f ref-name e ref-name str=cs if true to dup? leave then then
    loop
    dup? 0= if srx i cells + @ srx2 nsrx2 @ cells + !  1 nsrx2 +! then
  loop
  0 nsrx !
  nsrx2 @ 0 ?do
    srx2 i cells + @ sref@ ref-widx { w }
    0 { cnt }
    nsrx2 @ 0 ?do srx2 i cells + @ sref@ ref-widx w = if cnt 1+ to cnt then loop
    cnt 1 = if srx2 i cells + @ srx nsrx @ cells + !  1 nsrx +! then
  loop ;
\ 型の欄 (h-rt・h-fm0 と field-load 済み)。副命令の値のビットに直し、スロットのマスクへ詰めて積む
: sr-64-msg ( -- )
  mb-reset s"  error - VLIW: a field relocation inside a nested bundle (" mb+ sr-dname mb+
  s" ) needs a bundle word of at most 64 bits." mb+ mb-get sr-fail ;
\ 命令のワード d0 から iw ワードの欄のマスク m を、命令の値のビットに直す (はみ出せば偽)
: sr-mask-vm ( m iw d0 -- q f ) { m iw d0 }
  q0 { vm }  true { ok }  0 { sh }  0 { b }  0 { sd }
  iw 0 ?do
    ok if
      i iw sr-wsh to sh
      sh 64 < if m sh rshift 255 and else 0 then to b
      b if
        d0 i + to sd
        sd 0< sd sr-ib @ >= or if false to ok else b qun sd sr-vsh qshl vm qor to vm then
      then
    then
  loop
  ok 0= if vm false exit then
  vm  vm sr-nmask qnot qand q-zero? ;
\ 命令のワード d0 から iw ワードの欄のマスク (q) を、命令の値のビットに直す (はみ出せば偽)
: sr-mask-vmq ( mq iw d0 -- q f ) { m iw d0 }
  q0 { vm }  true { ok }  0 { sh }  0 { b }  0 { sd }
  iw 0 ?do
    ok if
      i iw sr-wsh to sh
      sh 256 < if m sh qsar @ vwm and else 0 then to b
      b if
        d0 i + to sd
        sd 0< sd sr-ib @ >= or if false to ok else b qun sd sr-vsh qshl vm qor to vm then
      then
    then
  loop
  ok 0= if vm false exit then
  vm  vm sr-nmask qnot qand q-zero? ;
\ この段のスロット sr-s の 1 段の欄の在りか (命令の中の窓 d0・iw、窓の中のマスク mk) を sr-nst に作る
create sr-nst NESTSZ allot
: sr-nest1 ( d0 iw mk -- ) { d0 iw mk }
  sr-nst NESTSZ erase  1 sr-nst !  d0 sr-nst cell+ !  iw sr-nst 2 cells + !  mk sr-nst 3 cells + !
  sr-nst 0 nest-lv { l }
  VG-SS vgs @ sr-s @ QB * + { smq }
  smq l q!  smq q-popcnt l 4 cells + !  sr-nb @ l 5 cells + !  0 l 6 cells + ! ;
: sr-beyond ( na nu -- )
  mb-reset s"  error - VLIW: the field of the relocation to '" mb+ mb+
  s" ' goes beyond the instruction in a nested bundle (" mb+ sr-dname mb+ s" )." mb+ mb-get sr-fail ;
\ 深い段の入れ子の語の中の欄を、この段の語の中の欄へ移す (その語はこの段の命令 j の d0 バイト目)。深い段の
\ 追加の再配置 (関数がその語の前に出したワード、つまりこの段の命令 j の中) は、命令 j の中の型の欄として
\ この段の語に付ける (axx.py の Assembler._sub_relocs() と同じ)
: sr-deeper1 ( f -- ) { f }
  0 { d0 }  q0 { vm }  false { ok }  q0 { m }
  f @ sr-sw0 @ - 12 rshift sr-j !  f @ sr-sw0 @ - 4095 and to d0
  0 sr-s !  sidx-n @ 0 ?do vperm i cells + @ sr-j @ = if i sr-s ! then loop
  sr-s @ sr-slot
  f SUBF-MQ + f 5 cells + @ d0 sr-mask-vmq to ok to vm
  ok 0= if f cell+ @ f 2 cells + @ sr-beyond exit then
  VG-SS vgs @ sr-s @ QB * + vm q-deposit to m
  f SUBF-NEST + @ { nlv }
  nlv 255 >= if
    mb-reset s"  error - VLIW: too many levels of nested bundles (" mb+ sr-dname mb+ s" )." mb+ mb-get sr-fail exit
  then
  f SUBF-NEST + sr-nst NESTSZ move
  sr-nst 0 nest-lv  sr-nst 1 nest-lv  nlv 9 * cells move
  d0 sr-nst 1 nest-lv 6 cells + !
  sr-nst 0 nest-lv { l0 }
  VG-SS vgs @ sr-s @ QB * + { smq }
  smq l0 q!  smq q-popcnt l0 4 cells + !  sr-nb @ l0 5 cells + !  0 l0 6 cells + !  0 l0 7 cells + !  0 l0 8 cells + !
  nlv 1+ sr-nst !
  sr-base @ sr-wo @ +  f cell+ @ f 2 cells + @  f 3 cells + @  m  sr-nb @  f 6 cells + 0 sr-nst subf-add
  m sr-used qor sr-used q!
  bts @ 7 + 8 / 1 max { bpw }
  f 10 cells + @ 0 ?do
    f 10 cells + i 2* 1+ cells + @ { prt }  f 10 cells + i 2* 2 + cells + @ { poff }
    prt rtk mt-anchor om-find if
      mb-reset s"  error - VLIW: an extra relocation of .reloc with an .elfanchor type cannot be used inside a nested bundle of the second or deeper level ("
      mb+ sr-dname mb+ s" )." mb+ mb-get sr-fail unloop exit
    then
    prt field-load drop  g-fm @ { pmask }
    poff 0>= if poff bpw / else poff negate bpw + 1- bpw / negate then d0 + { p0 }
    prt mt-bytes@ 0 max dup 0= if drop 4 then bpw / 1 max { piw }
    pmask qun piw p0 sr-mask-vmq { pvm pok }
    pok 0= if f cell+ @ f 2 cells + @ sr-beyond unloop exit then
    VG-SS vgs @ sr-s @ QB * + pvm q-deposit { pm }
    p0 piw pmask sr-nest1
    sr-base @ sr-wo @ +  f cell+ @ f 2 cells + @  prt  pm  sr-nb @  f 6 cells + 0 sr-nst subf-add
    pm sr-used qor sr-used q!
  loop ;
: sr-deeper ( -- )
  nssf @ 0 ?do sr-err @ 0= if i ssubf@ sr-deeper1 then loop ;
\ .reloc の追加の再配置 pp を、語の頭から k − 欄のオフセット の位置に直して sr-px に置く (関数の出力の中に限る)
create sr-px 17 cells allot
: sr-pairs ( na nu pp -- ok ) { na nu pp }
  0 sr-px !
  pp 0= if true exit then
  bts @ 7 + 8 / 1 max { bpw }
  pp @ 0 ?do
    pp i 2* 1+ cells + @ { prt }
    pp i 2* 2 + cells + @ g-foff @ - { xr }
    xr 0>= if xr bpw / else xr negate bpw + 1- bpw / negate then { xo }
    prt mt-bytes@ 0 max dup 0= if drop 4 then bpw / 1 max { xw }
    sr-wo @ xo + 0<  sr-wo @ xo + xw + nobj @ > or if
      mb-reset s"  error - VLIW: the extra relocation of .reloc to '" mb+ na nu mb+
      s" ' inside a nested bundle (" mb+ sr-dname mb+ s" ) must fall on the words that the function '" mb+
      VG-FN vgs VG-FNU vgs @ mb+ s" ' puts before the bundle word." mb+ mb-get sr-fail unloop false exit
    then
    prt sr-px i 2* 1+ cells + !  xo bpw * sr-px i 2* 2 + cells + !
  loop
  pp @ sr-px !  true ;
: sr-field ( na nu hi -- ) { na nu hi }
  h-rt @ mt-bytes@ dup 0< if drop 4 then bts @ 7 + 8 / 1 max / 1 max { iw }
  q0 { vm }  false { bad }
  iw 0 ?do
    i iw sr-wsh { sh }
    sh 64 < if h-field-mask sh rshift vwm and else 0 then { b }
    b if
      sr-d0 @ i + { sd }
      sd 0< sd sr-ib @ >= or if true to bad leave then
      b qun sd sr-vsh qshl vm qor to vm
    then
  loop
  bad if true else vm sr-nmask qnot qand q-zero? 0= then if
    mb-reset s"  error - VLIW: the field of the relocation to '" mb+ na nu mb+
    s" ' goes beyond the instruction in a nested bundle (" mb+ sr-dname mb+ s" )." mb+ mb-get sr-fail exit
  then
  VG-SS vgs @ sr-s @ QB * + vm q-deposit { m }
  na nu hi shint@ 4 cells + @ sr-pairs 0= if exit then
  sr-d0 @ iw h-field-mask sr-nest1
  sr-base @ sr-wo @ +  na nu  h-rt @  m  sr-nb @  hi shint-q  sr-px  sr-nst  subf-add
  m sr-used qor sr-used q! ;
\ 型の無い参照。副命令の 1 ワードが語の 1 バイトにそのまま移るときだけ、そのワード位置へ付け替える
: sr-plain-k ( d -- k ) { d }                \ 移る先の語のバイト (移らなければ -1)
  d sr-ib @ >= if -1 exit then
  vwm qun d sr-vsh qshl { bm }
  bm sr-nmask qnot qand q-zero? 0= if -1 exit then
  VG-SS vgs @ sr-s @ QB * + bm q-deposit { m }
  -1 sr-nb @ 0 ?do m vwm qun i sr-nb @ sr-wsh qshl q= if drop i leave then loop { k }
  k 0>= if m sr-used qor sr-used q! then
  k ;
: sr-hint-copy ( si nw2 kind -- ) { si nw2 k }
  k nw2 hint-add { ni }
  ni 0>= if si shint@ 2 cells + ni hint@ 2 cells + 3 cells move  si shint-q ni hint-q QB move then ;
: sr-plain ( na nu gi nw -- ) { na nu gi nw }
  0 sr-nk !
  nw 0 ?do
    sr-d0 @ i + sr-plain-k { k }
    k 0< if true else sr-nk @ if k sr-ks sr-nk @ 1- cells + @ 1+ <> else false then then if
      mb-reset s"  error - VLIW: the relocation to '" mb+ na nu mb+
      s" ' inside a nested bundle (" mb+ sr-dname mb+ s" ) must take whole bytes of the bundle word, or a field type (.reloc with .elffield)." mb+
      mb-get sr-fail unloop exit
    then
    k sr-ks sr-nk @ cells + !  1 sr-nk +!
  loop
  sr-nk @ 0 ?do
    srx gi i + cells + @ sref@ { e }
    e ref-widx { vw }  sr-base @ sr-wo @ + sr-ks i cells + @ + { nw2 }
    na nu e ref-q nw2 ref-add
    3 0 ?do i vw shint-find dup 0>= if nw2 i sr-hint-copy else drop then loop
  loop
  sr-base @ sr-wo @ + sr-ks @ + dbreak+ ;
: sr-groups ( -- )
  0 { ix }
  begin ix nsrx @ < sr-err @ 0= and while
    srx ix cells + @ sref@ { e }
    e ref-name { na nu }  e ref-widx { w0 }
    ix 1+ { j }
    begin j nsrx @ < if
      srx j cells + @ sref@ { f }
      f ref-name na nu str=cs f ref-widx w0 j ix - + = and
    else false then while j 1+ to j repeat
    w0 sr-sw0 @ - 12 rshift sr-j !  w0 sr-sw0 @ - 4095 and sr-d0 !
    0 sr-s !  sidx-n @ 0 ?do vperm i cells + @ sr-j @ = if i sr-s ! then loop
    sr-s @ sr-slot
    0 w0 shint-find { hi }
    false { fld }
    hi 0>= if 2 w0 shint-find 0< if
      hi shint@ 2 cells + @ h-rt !  hi shint@ 3 cells + @ h-fm0 !
      na nu lab-find src-rtype { srt }
      srt 0>= if na nu extern-untyped om-find 0= if srt h-rt ! then then
      h-rt @ field-load to fld
    then then
    fld if na nu hi sr-field else na nu ix j ix - sr-plain then
    j to ix
  repeat ;
\ ---- 関数が欄のビットを動かしたとき (axx.py の Assembler._sub_probe()、caxx.c の sub_probe()) ----
\ w の sr-used のビットを 1 つずつ変えて関数を呼び (ミニ言語のグローバルは呼ぶ前から)、出力で変わるビットが
\ ちょうど 1 つならそれをそのビットの行き先 (pr-dw のワード・pr-db のビット) とする。この段で積んだ欄
\ (subf の sr-sf0 から) は、欄のビットの行き先を含むワードの並びの頭へ移し、語から欄のビットを拾う位置の並びを
\ 外の段に足す。型の無い参照 (refs の sr-rf0 から) は、語のワードのビットがそのまま出力の 1 ワードへ移るときだけ、
\ そのワードへ付け替える (ヒントと欄の境目も)
variable sr-sf0  variable sr-rf0  variable sr-hk0  variable sr-br0
create pr-dw 256 cells allot  create pr-db 256 cells allot  create pr-pos 256 cells allot
variable pr-b  variable pr-nd  variable pr-x  variable pr-n0  variable pr-ok  variable pr-o0  variable pr-o1
MAXREFS cells lazy pr-from  MAXREFS cells lazy pr-to
: pr-fn-head ( -- ) mb-reset s"  error - VLIW: the function '" mb+ VG-FN vgs VG-FNU vgs @ mb+ s" ' of " mb+ sr-dname mb+ ;
: pr-run ( wq -- ok ) { wq }
  nobj @ pr-n0 !  true pr-ok !
  gl-probe-post  true vsub-quiet !
  VG-SBITS vgs @ 0 ?do
    -1 pr-dw i cells + !  -1 pr-db i cells + !
    pr-ok @ if sr-used i q-bit if
      i pr-b !
      gl-probe-back-pre
      q1 i qshl wq qxor vliw-slot @ vliw-cnt @ 2 vliw-hook
      nobj @ pr-n0 @ - pr-n0 @ = and if
        0 pr-nd !
        pr-n0 @ 0 ?do
          i obj-q @ pr-n0 @ i + obj-q @ xor vwm and pr-x !
          bts @ 0 ?do pr-x @ i rshift 1 and if 1 pr-nd +!  j pr-dw pr-b @ cells + !  i pr-db pr-b @ cells + ! then loop
        loop
      else 2 pr-nd ! then
      pr-n0 @ nobj !
      pr-nd @ 1 <> if
        pr-fn-head s"  must move each bit of a relocated field to one bit of its output (bit " mb+ pr-b @ mb-n
        s"  of the bundle word does not)." mb+ mb-get sr-fail  false pr-ok !
      then
    then then
  loop
  gl-probe-back-post  false vsub-quiet !
  pr-ok @ ;
\ 出力のワード k の、nn ワードの並びの値の中のシフト量
: pr-wbit ( k nn -- sh ) endian-big @ if 1- swap - else drop then bts @ * ;
: pr-field ( e -- ok ) { e }
  -1 pr-o0 !  -1 pr-o1 !
  VG-SBITS vgs @ 0 ?do
    e SUBF-MQ + i q-bit if
      pr-dw i cells + @ pr-x !
      pr-o0 @ 0< pr-x @ pr-o0 @ < or if pr-x @ pr-o0 ! then
      pr-x @ pr-o1 @ > if pr-x @ pr-o1 ! then
    then
  loop
  pr-o0 @ 0< if true exit then
  pr-o1 @ pr-o0 @ - 1+ { nn }
  nn bts @ * 256 > if
    pr-fn-head s"  spreads a relocated field over more than 256 bits of its output." mb+ mb-get sr-fail false exit
  then
  q0 { mq }
  VG-SBITS vgs @ 0 ?do
    -1 pr-pos i cells + !
    e SUBF-MQ + i q-bit if
      pr-dw i cells + @ pr-o0 @ - nn pr-wbit pr-db i cells + @ + dup pr-pos i cells + !
      q1 swap qshl mq qor to mq
    then
  loop
  e SUBF-NEST + { ns }  ns @ { nlv }
  nlv 255 >= if
    mb-reset s"  error - VLIW: too many levels of nested bundles (" mb+ sr-dname mb+ s" )." mb+ mb-get sr-fail false exit
  then
  ns 0 nest-lv ns 1 nest-lv nlv 9 * cells move
  ns 0 nest-lv { l0 }
  q0 l0 q!  VG-SBITS vgs @ l0 4 cells + !  nn l0 5 cells + !  0 l0 6 cells + !  0 l0 7 cells + !
  pr-pos VG-SBITS vgs @ cells vbytes-intern l0 8 cells + !
  nlv 1+ ns !
  bts @ 7 + 8 / 1 max { bpw }
  e 10 cells + @ 0 ?do
    e 10 cells + i 2* 2 + cells + dup @ sr-wo @ pr-o0 @ - bpw * + swap !
  loop
  sr-base @ pr-o0 @ + e !
  mq e SUBF-MQ + q!  mq @ e 4 cells + !  nn e 5 cells + !
  true ;
: pr-refs ( -- ok )
  nrefs @ sr-rf0 @ ?do
    i ref@ ref-widx { pos }
    pos sr-base @ - sr-wo @ - sr-nb @ sr-wsh { sh }
    -1 pr-x !  true pr-nd !
    bts @ 0 ?do
      sh i + pr-b !
      pr-b @ 0< pr-b @ VG-SBITS vgs @ >= or if false pr-nd ! else
        pr-dw pr-b @ cells + @ 0< pr-db pr-b @ cells + @ i <> or if false pr-nd ! else
          pr-x @ 0>= pr-dw pr-b @ cells + @ pr-x @ <> and if false pr-nd ! else pr-dw pr-b @ cells + @ pr-x ! then
        then
      then
    loop
    pr-nd @ 0= pr-x @ 0< or if
      pr-fn-head s"  must move a relocated byte of the bundle word to one word of its output, or use a field type (.reloc with .elffield)."
      mb+ mb-get sr-fail false unloop exit
    then
    pos pr-from i sr-rf0 @ - cells + !  sr-base @ pr-x @ + pr-to i sr-rf0 @ - cells + !
  loop
  nrefs @ sr-rf0 @ - { nmv }
  nhints @ sr-hk0 @ ?do
    nmv 0 ?do pr-from i cells + @ j hint@ cell+ @ = if pr-to i cells + @ j hint@ cell+ ! leave then loop
  loop
  ndbreaks @ sr-br0 @ ?do
    nmv 0 ?do pr-from i cells + @ j cells dbreaks + @ = if pr-to i cells + @ j cells dbreaks + ! leave then loop
  loop
  nmv 0 ?do pr-to i cells + @ sr-rf0 @ i + ref@ 2 cells + ! loop
  true ;
\ どの欄のビットも語のそのビットに出たか (語はそのまま出力の最後の nb ワードにある)
variable pr-same
: pr-ident? ( -- f )
  true
  VG-SBITS vgs @ 0 ?do
    sr-used i q-bit if
      i bts @ / endian-big @ if sr-nb @ 1- swap - then sr-wo @ + pr-dw i cells + @ <>
      i bts @ mod pr-db i cells + @ <> or if drop false leave then
    then
  loop ;
\ pr-same (最後の nb ワードの欄のビットが語と同じ値) なら、どのビットも語のそのビットに出るときは何も動かさない
: sr-probe ( wq -- ok )
  pr-run 0= if false exit then
  pr-same @ if pr-ident? if true exit then then
  nsubf @ sr-sf0 @ ?do i subf@ pr-field 0= if false unloop exit then loop
  pr-refs ;
: sub-relocs-impl ( wq base0 -- ok ) { wq base0 }
  base0 sr-base !  false sr-err !
  sb-lv @ 20 lshift sr-sw0 !
  s" .vliwsub" sr-dn swap move  8 sr-dnu !
  sb-lv @ 1 > if sb-lv @ n>s { da du } da sr-dn 8 + du move  8 du + sr-dnu ! then
  sr-take
  nsr @ 0= nssf @ 0= and if true exit then
  nsubf @ sr-sf0 !  nrefs @ sr-rf0 !  nhints @ sr-hk0 !  ndbreaks @ sr-br0 !
  mach-table
  sr-sort sr-dedupe
  VG-SBITS vgs @ vwn sr-nb !
  \ 語は出力の最後の nb ワードとして積み (関数が欄を動かしたら sr-probe が付け替える)
  nobj @ sr-nb @ - 0 max sr-wo !
  q0 sr-used q!
  sr-groups
  sr-err @ if false exit then
  sr-deeper
  sr-err @ if false exit then
  \ 関数が語を出すときは、欄のビットを 1 つずつ変えて行き先を確かめる。出力の最後の nb ワードの欄のビットが語と
  \ 同じ値でも、関数が差し込んだほかのビットが偶然同じ値なだけのことがある (axx.py の _sub_relocs() と同じ)
  VG-FNU vgs @ sr-used q-zero? 0= and if
    nobj @ sr-nb @ < if false else
      q0 { wout }
      sr-nb @ 0 ?do
        sr-wo @ i + obj-q @ vwm and qun { by }
        endian-big @ 0= if by i bts @ * qshl wout qor to wout else wout bts @ qshl by qor to wout then
      loop
      wout wq qxor sr-used qand q-zero?
    then
    pr-same !
    wq sr-probe exit
  then
  true ;
bind sub-relocs-impl vliw-subrel

\ ---- var / pack のテンプレートの語 (vliw.fs の vliw-emit-var) ----
\ 命令の前に n 語足したぶん、-o の参照・ヒント・欄の境目・入れ子の欄のワード位置をずらす
\ (axx.py の _remap_refs(lambda w: w + n))
: trk-shift-all ( n -- ) { n }
  nrefs @ 0 ?do i ref@ 2 cells + { p } p @ 0>= if n p +! then loop
  nhints @ 0 ?do i hint@ cell+ { p } p @ 0>= if n p +! then loop
  ndbreaks @ 0 ?do n i cells dbreaks + +! loop
  nddfields @ 0 ?do n i cells ddfields + +! loop
  nsubf @ 0 ?do n i subf@ +! loop ;
bind trk-shift-all vliw-shift

\ 仮のワード位置 base から後ろに積んだ -o の参照・ヒント・欄の境目・入れ子の欄を捨てる
\ (axx.py の Assembler._sub_discard())
: trk-subdiscard ( base -- ) { base }
  0 { keep }
  nrefs @ 0 ?do
    i ref@ { e }
    e ref-widx base >= 0= if keep i <> if e keep ref@ REFSZ move then  keep 1+ to keep then
  loop keep nrefs !
  0 to keep
  nhints @ 0 ?do
    i hint@ { e }
    e cell+ @ base >= 0= if keep i <> if e keep hint@ HSZ move  i hint-q keep hint-q QB move then  keep 1+ to keep then
  loop keep nhints !
  0 to keep
  ndbreaks @ 0 ?do
    i cells dbreaks + @ dup base < if keep cells dbreaks + !  keep 1+ to keep else drop then
  loop keep ndbreaks !
  0 to keep
  nddfields @ 0 ?do
    i cells ddfields + @ dup base < if keep cells ddfields + !  keep 1+ to keep else drop then
  loop keep nddfields !
  0 to keep
  nsubf @ 0 ?do
    i subf@ { e }
    e @ base >= 0= if keep i <> if e keep subf@ SUBFSZ move then  keep 1+ to keep then
  loop keep nsubf ! ;
bind trk-subdiscard vliw-subdiscard
