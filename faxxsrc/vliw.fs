\ vliw.fs -- VLIW / EPIC のバンドルの組み立て (VLIWProcessor.vliwprocess)

decimal

MAXOBJ QB * lazy vbuf
variable vbuf-n
VMAXI QB * lazy vidx
variable vidx-n
\ 束の途中の停止 (vstopb の k バイト目が 1 ならスロット k の後ろ)
VMAXI lazy vstopb
create vsl VMAXI 1+ cells allot          \ k 番目のスロットの頭 (vbuf の中の位置。並べ替えの検査に使う)
\ 後で読み込むファイル (elf5.fs) が結ぶ口。op 0: ( -- n ) 今の参照の数、op 1: ( n0 -- f ) n0 番から後に
\ 語に付いた参照があるか、op 2: ( w slot cnt -- ok ) `.vliwsub` の関数を呼んで出したワードを objl に置く
defer vliw-hook ( ... op -- ... )
: vliw-hook-nnv4 case 0 of 0 endof 1 of drop false endof 2 of drop drop drop false endof endcase ;
bind vliw-hook-nnv4 vliw-hook
\ elf9.fs が結ぶ口。vliw-remap: 並べ替えた n 個の命令の -o の参照のワード位置を新しい位置へ付け替える。
\ vliw-subrel: 入れ子のバンドルの副命令の参照を、組んだ語 (wq) の中へ移す (base0 はこのスロットの頭)
defer vliw-remap ( n -- )
: vliw-remap-nnv5 drop ; bind vliw-remap-nnv5 vliw-remap
defer vliw-subrel ( wq base0 -- ok )
: vliw-subrel-nnv6 2drop true ; bind vliw-subrel-nnv6 vliw-subrel
\ vliw-shift: var / pack で命令の前にテンプレートの語を置いたぶん、-o の参照のワード位置を n ずらす
defer vliw-shift ( n -- )
: vliw-shift-nnv7 drop ; bind vliw-shift-nnv7 vliw-shift
\ vliw-subdiscard: 仮のワード位置 base から後ろに積んだ -o の参照・ヒント・欄の境目・入れ子の欄を捨てる
\ (段 lv の入れ子の命令 j のワード d は仮のワード位置 (lv << 20) + (j << 12) + d に積む)
defer vliw-subdiscard ( base -- )
: vliw-subdiscard-nnv8 drop ; bind vliw-subdiscard-nnv8 vliw-subdiscard
\ vbr-check: `.vliwreloc` の関数があるかと、位置が式の束の REL の大きさを確かめる (elf8.fs が結ぶ。だめなら
\ 診断して false)
defer vbr-check ( -- ok )
: vbr-check-nnv9 true ; bind vbr-check-nnv9 vbr-check

: vb-append ( -- )
  nobj @ 0 ?do
    vbuf-n @ MAXOBJ >= abort" VLIW packet too long"
    i obj-q vbuf vbuf-n @ QB * + q!  1 vbuf-n +!
  loop ;
: vidx-add ( q -- ) vidx-n @ VMAXI < if vidx vidx-n @ QB * + q! 1 vidx-n +! else drop then ;
: vb-q ( i -- q ) QB * vbuf + ;
: q-ones ( n -- q ) q1 swap qshl q1 q- ;
\ ワード (.bits のビット数) の数とマスク、NOP のコードの k 番目のワード (コードの下位から)
: vwn ( bits -- n ) bts @ + 1- bts @ / ;
: vwm ( -- m ) bts @ 64 >= if -1 else 1 bts @ lshift 1- then ;
variable vnw-p
: vnopw ( k -- w ) { k }
  0 bts @ 0 ?do
    k bts @ * i + vnw-p !
    vnw-p @ 3 rshift vliw-nopn @ < if vliw-nop vnw-p @ bq-bit if 1 i lshift or then then
  loop ;
\ 埋める NOP のコードの下位 n 個のワードを .bits のバイト順に並べたときの i 番目 (axx.py の VLIWState.nopw())
: vnopw-at ( i n -- w ) endian-big @ if 1- swap - else drop then vnopw ;
variable vnz
\ q の並び a の n 語 (ワード) を .bits のバイト順で 1 つの値 (q) にする
: qw>q ( a n -- q ) { a n }
  q0 { v }
  n 0 ?do
    a i QB * + @ vwm and qun  endian-big @ if n 1- i - else i then bts @ * qshl v qor to v
  loop v ;
\ 値 q を .bits のバイト順のワード n 個にして obj に足す
: q>obj ( q n -- ) { v n }
  n 0 ?do v endian-big @ if n 1- i - else i then bts @ * qsar @ vwm and qun obj+ loop ;

: vliw-skip-sp ( a u i -- i' ) { a u i } begin i u < if a i + c@ spc? else false then while i 1+ to i repeat i ;
: peek-lstrip ( a u i -- c ) { a u i }          \ i 以降の最初の空白でない文字 (なければ 0)
  begin i u < if a i + c@ dup 32 = over 9 = or over 10 = or over 13 = or swap 12 = or else false then while i 1+ to i repeat
  i u < if a i + c@ else 0 then ;

\ 索引の並び ib (n 個の q) と途中の停止 st (n バイトの 0/1。0 なら停止なし) が EPIC の組 k に当たるか
\ (集合なら含まれるか)。axx.py の _epic_match() と同じ
: epic-match-in? ( k ib n st -- f ) { k ib n st }
  vliw-stops-a k cells + @ { es }
  n 0 ?do
    es if es i + c@ else 0 then  st if st i + c@ else 0 then <> if false unloop exit then
  loop
  vliw-idx-a k cells + @ { arr }
  arr 0 ia-num n <> if false exit then
  n 1+ { p }
  n 0 ?do
    arr i 1+ ia-num { c }
    false { hit }
    c 0 ?do arr p i + arr-item item-q epic-idx ib j QB * + epic-idx = if true to hit then loop
    p c + to p
    hit 0= if false unloop exit then
  loop
  true ;
: epic-match? ( k -- f ) vidx vidx-n @ vstopb epic-match-in? ;
: epic-find ( ib n st -- k | -1 ) { ib n st }
  vliw-set @ 0 ?do i ib n st epic-match-in? if i unloop exit then loop -1 ;

\ 当たった組 k の並べ方で、スロット q に置く命令 (書いた順の番号) を vperm に入れる (k が負なら書いた順)。
\ axx.py の _epic_order() と同じ (sort は索引の小さい順、等しければ書いた順)。並べ替えれば真
create vperm VMAXI cells allot
: epic-order ( k ib n -- moved ) { k ib n }
  n 0 ?do i vperm i cells + ! loop
  k 0< if false exit then
  vliw-idx-a k cells + @ { arr }
  arr 0 ia-num { m }  m 1+ { p }
  m 0 ?do arr i 1+ ia-num p + to p loop
  arr p ia-num { kind }
  kind 1 = if
    n 1 ?do
      vperm i cells + @ { t }  i 1- { b }
      begin b 0>= if ib vperm b cells + @ QB * + epic-idx ib t QB * + epic-idx > else false then while
        vperm b cells + @ vperm b 1+ cells + !  b 1- to b
      repeat
      t vperm b 1+ cells + !
    loop
  then
  kind 2 = if n 0 ?do i vperm arr p 1+ i + ia-num cells + ! loop then
  false n 0 ?do vperm i cells + @ i <> if drop true then loop ;

\ 組み立てた res を出力する
: vliw-emit ( res vbits -- ) { res vbits }
  0 { q }
  vbits 8 < if
    pc @ res vbits q-ones qand outbin  1 to q
  else vbits 7 + 8 / { tb }
    endian-big @ 0= if
      tb 0 ?do
        pc @ i + res 255 qn qand outbin
        res 8 qshr to res
        q 1+ to q
      loop
    else
      tb 0 ?do
        pc @ i + res tb 1- i - 8 * qshr 255 qn qand outbin
        q 1+ to q
      loop
    then
  then
  q pc +! ;

\ 埋める NOP を n 個 vbuf に足す (axx.py の VLIWProcessor._vliw_nops() と同じ)。
\ .vliw の NOP の欄が命令なら、それを !!# = first, first+1, ...、!!! = total で
\ パターンから組む。組めないか 1 スロットの長さと違えば偽。
\ vnop-sizes が 0 でなければ k 番目の NOP の長さの並び (.vliwlayout のスロットのバイト数。NOP のバイトはその長さだけ)
variable vnop-sizes  0 vnop-sizes !
: vnop-size ( k -- n ) vnop-sizes @ ?dup if swap cells + @ else drop vliw-instbits @ vwn then ;
: vliw-nops ( n first total -- ok ) { n first total }
  vliw-noptext-n @ 0= if
    n 0 ?do
      i vnop-size vnz !
      vnz @ 0 ?do i vnz @ vnopw-at qun  vbuf vbuf-n @ QB * + q!  1 vbuf-n +! loop
    loop
    true exit
  then
  vliw-cnt @ { sc }  vliw-slot @ { ss }  vliw-pos @ { sp }
  total vliw-cnt !
  true { ok }
  n 0 ?do
    ok if
      first i + vliw-slot !  first i + vliw-pos !
      vliw-noptext vliw-noptext-n @ 0 lineassemble2 { ni nf nidx }
      nf 0= if
        mb-reset s"  error - VLIW: the NOP instruction '" mb+ vliw-noptext vliw-noptext-n @ mb+
        s" ' does not assemble." mb+ mb-get diag-e
        false to ok
      else nobj @ i vnop-size <> if
        mb-reset s"  error - VLIW: the NOP instruction '" mb+ vliw-noptext vliw-noptext-n @ mb+
        s" ' takes " mb+ nobj @ mb-n s"  byte(s) but a slot holds " mb+ i vnop-size mb-n s" ." mb+ mb-get diag-e
        false to ok
      else
        vb-append
      then then
    then
  loop
  sc vliw-cnt !  ss vliw-slot !  sp vliw-pos !
  ok ;

\ バンドルの vbuf-n 語に -o のリロケーションを付ける (axx.py の VLIWProcessor._bundle_relocs())。
\ elf-emit-relocs は行の出力語 (objl) に付けるので、写して付けてから戻す (RELA は欄を 0 にする)。
: vliw-bundle-relocs ( -- )
  vbuf-n @ 0 ?do i vb-q i obj-q q! loop  vbuf-n @ nobj !
  elf-emit-relocs
  nobj @ 0 ?do i obj-q i vb-q q! loop ;

\ var / pack のテンプレートの値 (vb-add-template が vbuf の前か後ろに語のバイトとして置く)
create vtplq QB allot
variable vp-sbase                  \ vliw-build のテンプレートが読む変数の写しの頭
: vb-add-template ( -- )
  vliw-tmplbits @ abs bts @ / { tb }
  vliw-tmplbits @ 0< if
    vbuf vbuf tb QB * + vbuf-n @ QB * move
    tb 0 ?do
      vtplq endian-big @ if tb 1- i - else i then bts @ * qsar @ vwm and qun  vbuf i QB * + q!
    loop
  else
    tb 0 ?do
      vtplq endian-big @ if tb 1- i - else i then bts @ * qsar @ vwm and qun  vbuf vbuf-n @ i + QB * + q!
    loop
  then
  tb vbuf-n +! ;
\ 組み立ての途中の値 (1 語の局所変数を抑えるため。gforth 0.7.3 の局所の領域があふれる)
variable vb-lay  variable vb-at  variable vb-ibyte  variable vb-noi  variable vb-nv  variable vb-vbits
\ 束の形式 (当たった .epic の番号の .vliwlayout か番号のない .vliwlayout): テンプレートのマスク (bq の番地)、
\ スロットのマスクの並び (bq の並びの番地)、その数
variable vb-lt  variable vb-ls  variable vb-nls
\ テンプレートの式を評価する (k が負なら 0)。!!# は vliw-slot のまま読む (入れ子の束のテンプレートの式では外の束の
\ 番号。axx.py の Assembler._subbundle_body() と同じ)
: vb-tpl-eval ( k sbase -- q ) { k sb }
  \ テンプレートの式では !!@ も 0。読んでも組み直しの印は立てない
  vliw-pos @ { pos0 }  vliw-pos-used @ { used0 }  0 vliw-pos !
  undef-flag @ { prior }  false undef-flag !
  \ 写しの積み場の sb 番から後ろが書いた順の命令ごとの変数の写しで、式の 変数[k] が読む
  sb tpl-base !  nsnap @ sb - tpl-n !
  k 0< if s" 0" else vliw-pat-a k cells + @ vliw-pat-u k cells + @ then { ta tu }
  false expr-missing !
  ta tu 0 expr-pat { ti }
  -1 tpl-n !
  pos0 vliw-pos !  used0 vliw-pos-used !
  ta tu vliw-trim nip if
    s" .epic" ta tu pat-missing 0= if s" .epic" s" the template" ta tu ti s" " pat-trailing drop then
  then
  undef-flag @ report? and if true had-error ! then
  prior undef-flag @ or undef-flag ! ;
\ 束のテンプレートの式を評価する (k が負なら 0)。テンプレートの式では !!# は 0 (axx.py と同じ)
: vb-template ( k sbase -- q )  0 vliw-slot !  vb-tpl-eval ;
\ .vliwlayout のスロット k の幅 (マスクの立っているビットの数)・バイト数 ((幅 + 7) ÷ 8)・頭の位置 (vb-loffs の
\ noi 番目が全体)
create vb-lwidth VLIW-MAXMASK cells allot  create vb-lsize VLIW-MAXMASK cells allot
create vb-loffs VLIW-MAXMASK 1+ cells allot
: vb-layout-ok? ( -- f )
  vb-lay @ 0= if true exit then
  vb-nls @ 0 ?do
    vb-ls @ i MBQ * + bq-popcnt vliw-instbits @ > if
      mb-reset s"  error - .vliwlayout: a slot mask must have 1 to "
      mb+ vliw-instbits @ mb-n s"  bits set (the instruction bits)." mb+ mb-get diag-e false unloop exit
    then
  loop
  0 vb-loffs !
  vb-nls @ 0 ?do
    vb-ls @ i MBQ * + bq-popcnt dup vb-lwidth i cells + !
    vwn dup vb-lsize i cells + !
    vb-loffs i cells + @ + vb-loffs i 1+ cells + !
  loop true ;
: vb-on-loff? ( n -- f ) { n } vb-noi @ 1+ 0 ?do vb-loffs i cells + @ n = if true unloop exit then loop false ;
\ !!@ を読んだ命令があり、並べ方で順が変わったか。そうなら vposmap に書いた順 -> 並べた後の位置を入れて真
variable vp-la  variable vp-lu      \ 組み直す行 (vliw-build が使う)
: vb-repos? ( k -- f ) { k }
  vliw-pos-used @ vlv-used @ or 0= vposmap-n @ 0>= or k 0< or if false exit then
  vidx-n @ vliw-ninst @ = if k vidx vidx-n @ epic-order else false then 0= if false exit then
  vliw-ninst @ 0 ?do i vposmap vperm i cells + @ cells + ! loop  vliw-ninst @ vposmap-n !
  true ;
\ 並べた後の位置で束を組み直す。ミニ言語のグローバルと -o の参照は行の頭の状態へ戻し、先頭のスロット
\ から組み直す (axx.py の VLIWProcessor._repos())
: vliw-repos ( la lu -- vflag ) { la lu }
  gl-line-back
  nsnap @ opv-base !
  0 vliw-slot !  vposmap @ vliw-pos !
  0 true elf-slot-begin
  la lu 0 lineassemble-slot { ni nf nidx }
  elf-slot-end
  nf 0= if false exit then
  la lu ni nf nidx vliw-process ;
\ 並べ方 (EPIC の第 3 欄): k 番目に置く命令。2 スロット以上の命令はまとまりで動く。-o のパス 2 では、
\ 参照のワード位置を命令の新しい位置へ付け替え、命令の頭を欄の境目にする (axx.py の VLIWProcessor._reorder())
create vnew VMAXI 1+ cells allot          \ 書いた順の命令 j を置く新しい頭 (vbuf の中)
variable vb-moved                    \ 並べ替えたか (並べ替えたら i 番目に置いた命令は vperm の i 番目)
: vb-reorder ( k -- ok ) { k }
  false vb-moved !
  vidx-n @ vliw-ninst @ = if k vidx vidx-n @ epic-order else false then 0= if true exit then
  true vb-moved !
  0 { o }
  vliw-ninst @ 0 ?do
    vperm i cells + @ { j }
    o vnew j cells + !
    vsl j 1+ cells + @ vsl j cells + @ - o + to o
  loop
  pass @ 2 = o-obj-u @ 0<> and if vliw-ninst @ vliw-remap then
  vbuf-n @ QB * allocate throw { tb }
  vbuf tb vbuf-n @ QB * move
  vliw-ninst @ 0 ?do
    vsl i cells + @ { s0 }
    tb s0 QB * +  vbuf vnew i cells + @ QB * +  vsl i 1+ cells + @ s0 - QB * move
  loop
  tb free throw  true ;
\ 埋める NOP を足す (入りきらなければエラーにして切る)。vb-nv に語の数
: vb-fill ( -- ok )
  vb-lay @ if vb-loffs vb-noi @ cells + @ else vb-ibyte @ vb-noi @ * then { target }
  vbuf-n @ vb-nv !
  vb-nv @ target > if
    mb-reset s"  error - VLIW: the packet's instructions take " mb+ vb-nv @ mb-n s"  byte(s) but its slots hold only " mb+ target mb-n s" ." mb+ mb-get diag-e
    target vb-nv !  true exit
  then
  vb-lay @ if
    \ 命令はスロットの境目で始まり境目で終わる (幅の違うスロットのため)
    0 { end }
    vliw-ninst @ 0 ?do
      vb-moved @ if vperm i cells + @ else i then { j }
      vsl j 1+ cells + @ vsl j cells + @ - { ln }
      end ln + to end
      end vb-on-loff? 0= if
        mb-reset s"  error - VLIW: an instruction of " mb+ ln mb-n
        s"  byte(s) does not end on a slot boundary of the .vliwlayout bundle." mb+ mb-get diag-e false unloop exit
      then
    loop
    0 { s0 }  vb-noi @ 1+ 0 ?do vb-loffs i cells + @ vb-nv @ = if i to s0 leave then loop
    vb-lsize s0 cells + vnop-sizes !
    vb-noi @ s0 - vliw-ninst @ vliw-ninst @ vb-noi @ + s0 - vliw-nops
    0 vnop-sizes !
    0= if false exit then
    vbuf-n @ vb-nv !  true exit
  then
  target vb-nv @ - { deficit }
  deficit vb-ibyte @ / { fulls }
  fulls vliw-ninst @ vliw-ninst @ fulls + vliw-nops 0= if false exit then
  vbuf-n @ vb-nv !
  deficit vb-ibyte @ mod vnz !
  vnz @ 0 ?do
    i vnz @ vnopw-at qun  vbuf vb-nv @ QB * + q!  1 vb-nv +!
  loop
  true ;
\ 束のリロケーションの位置の決め方を作る (axx.py の VLIWProcessor._vbundle()、caxx.c の vliw_bundle_new())。
\ vbr-n・vbr-nb・vbr-lm とスロットごとの欄 (vbr@ の 0〜4) を入れてから呼ぶ。.vliwreloc が無ければ auto なら
\ 欄のワード位置、偽ならバンドルの番地 + スロットの番号 (PC 相対はバンドルの頭から)。宣言の位置が式なら、
\ スロットごとに !!@ (と !!#) をスロットの番号にして評価する。作れなければ診断を出して false
: vbr-make ( auto -- ok ) { au }
  VG-HASR vg @ 0= if
    au vbr-word !  au vbr-pcoff !  0 vbr-fu !
    vbr-n @ 0 ?do i i 5 vbr@ ! loop
    true exit
  then
  vbr-check 0= if false exit then
  VG-RWORD vg @ vbr-word !  VG-RPCOFF vg @ vbr-pcoff !
  VG-RFN vg @ vbr-fa !  VG-RFN vg cell+ @ vbr-fu !
  vbr-word @ 0= if
    vliw-pos @ { p0 }  vliw-pos-used @ { u0 }  vliw-slot @ { s0 }
    undef-flag @ { prior }  false undef-flag !
    false { bad }
    vbr-n @ 0 ?do
      i vliw-pos !  i vliw-slot !
      false expr-missing !
      VG-RPOS vg @ VG-RPOS vg cell+ @ 0 expr-pat { ri } q>n i 5 vbr@ !
      i 0= if
        s" .vliwreloc" VG-RPOS vg @ VG-RPOS vg cell+ @ pat-missing
        dup 0= if drop s" .vliwreloc" s" the position" VG-RPOS vg @ VG-RPOS vg cell+ @ ri s" " pat-trailing then
        if true to bad leave then
      then
    loop
    p0 vliw-pos !  u0 vliw-pos-used !  s0 vliw-slot !
    undef-flag @ report? and if true had-error ! then
    prior undef-flag @ or undef-flag !
    bad if false exit then
  then
  true ;
\ 決め方 vbr を効かせて vbuf の vbuf-n 語にリロケーションを付ける
: vbr-relocs ( auto -- )
  vbr-make if true vbr-on !  vliw-bundle-relocs  false vbr-on ! then ;
\ .vliwlayout のマスク m のいちばん下のビットと、立っているビットが続いているか
: vb-mask-lo ( m -- lo contig ) { m }
  0 { lb }  begin lb VLIW-MAXBITS < if m lb bq-bit 0= else false then while lb 1+ to lb repeat
  m bq-popcnt { pc }  true { ct }
  pc 0 ?do m lb i + bq-bit 0= if false to ct leave then loop
  lb ct ;
\ リロケーションの位置は `.vliwreloc` の決め方 (vbr-make)。宣言が無ければ、スロットがソースの順にバイト単位で
\ 並ぶ形 (テンプレートが無く、命令のビット数がワードの倍数で、バンドルに余りが無く、スロット 0 が上位ならビッグ
\ エンディアン、下位ならリトルエンディアン) は欄のワード位置、ほかの形 (.vliwlayout の束も) は IA-64 の psABI と
\ 同じくバンドルの番地 + スロットの番号で、PC 相対の欄はバンドルの頭から数える (axx.py の vliwprocess() と同じ)
: vb-relocs ( -- )
  pass @ 2 = o-obj-u @ 0<> and if elf-has-refs? else false then 0= if exit then
  vb-noi @ 1 max vbr-alloc  vb-noi @ vbr-n !  vb-vbits @ vwn vbr-nb !
  vb-lay @ if vb-ls @ else 0 then vbr-lm !
  vb-noi @ 0 ?do
    vb-lay @ if
      vb-loffs i cells + @ i 0 vbr@ !  vb-lsize i cells + @ i 1 vbr@ !  vb-lwidth i cells + @ i 2 vbr@ !
      vb-ls @ i MBQ * + vb-mask-lo i 4 vbr@ ! i 3 vbr@ !
    else
      i vb-ibyte @ * i 0 vbr@ !  vb-ibyte @ i 1 vbr@ !  vliw-instbits @ i 2 vbr@ !  true i 4 vbr@ !
      vliw-instbits @ vliw-lowfirst @ if i else vb-noi @ 1- i - then * vliw-tmplbits @ 0 max + i 3 vbr@ !
    then
  loop
  vb-nv @ vbuf-n !
  vb-lay @ 0= vliw-tmplbits @ 0= and vliw-instbits @ bts @ mod 0= and vb-vbits @ vb-noi @ vliw-instbits @ * = and
  endian-big @ 0= vliw-lowfirst @ 0<> = and vbr-relocs ;
\ 束はビットの並び (1 ビット 1 バイト) で組む (式の幅 256 ビットに縛られない。axx.py の vliwprocess() と同じ値)
variable vbB  variable vbN  variable vb-nw
create vb-sbits 8200 allot          \ スロットの値のビット (幅は 8192 まで)
: vbb! ( p -- ) dup 0>= over vbN @ < and if vbB @ + 1 swap c! else drop then ;
\ スロット j の値を vb-sbits に (幅 wj)
: vb-slot-bits ( j -- wj ) { j }
  vb-lay @ if vb-lwidth j cells + @ else vliw-instbits @ then { wj }
  vb-lay @ if vb-loffs j cells + @ else j vb-ibyte @ * then { c0 }
  vb-lay @ if vb-lsize j cells + @ else vb-ibyte @ then { jb }
  vb-sbits wj 1+ erase
  jb 0 ?do
    c0 i + vb-nv @ < if c0 i + vb-q @ vwm and else 0 then { sw }
    endian-big @ if jb 1- i - else i then bts @ * { sbase }
    bts @ 0 ?do
      sbase i + wj < if sw i rshift 1 and if 1 vb-sbits sbase + i + c! then then
    loop
  loop
  wj ;
\ スロットとテンプレートをビットの並びへ置く
: vb-place-slot ( j -- ) { j }
  j vb-slot-bits { wj }
  vb-lay @ if
    vb-ls @ j MBQ * + { m }  0 { k }
    VLIW-MAXBITS 0 ?do
      k wj < if m i bq-bit if
        i vb-vbits @ < if vb-sbits k + c@ if i vbb! then then  k 1+ to k
      then then
    loop
  else
    vliw-lowfirst @ if vliw-instbits @ j * else vliw-instbits @ vb-noi @ 1- j - * then
    vliw-tmplbits @ 0> if vb-at @ + then { pbase }
    wj 0 ?do vb-sbits i + c@ if pbase i + vbb! then loop
  then ;
: vb-compose ( templ -- ) { templ }
  vb-vbits @ bts @ < if 1 else vb-vbits @ vwn then vb-nw !
  vb-nw @ bts @ * vb-vbits @ + 512 + vbN !
  vbN @ allocate throw vbB !  vbB @ vbN @ erase
  vb-noi @ 0 ?do i vb-place-slot loop
  vb-lay @ if
    0 { tk }
    VLIW-MAXBITS 0 ?do vb-lt @ i bq-bit if tk 256 < if templ tk q-bit if i vbb! then then tk 1+ to tk then loop
  else
    vliw-tmplbits @ 0< if vb-vbits @ vb-at @ - else 0 then { tbase }
    vb-at @ 256 min 0 ?do templ i q-bit if tbase i + vbb! then loop
  then ;
\ ビットの並びを .bits のワードにして出す
: vb-emit-bits ( -- )
  vb-vbits @ bts @ < if vbN @ vb-vbits @ ?do 0 vbB @ i + c! loop then
  vb-nw @ 0 ?do
    endian-big @ vb-vbits @ bts @ >= and if vb-nw @ 1- i - else i then bts @ * { ebase }
    0 bts @ 0 ?do vbB @ ebase + i + c@ if 1 i lshift or then loop { ew }
    pc @ i + ew qun outbin
  loop
  vb-nw @ pc +!
  vbB @ free throw ;
\ k はテンプレートの組 (負ならテンプレート 0・書いた順)。`.vliwlayout` があれば、テンプレートとスロットを
\ その欄へ下から詰める (axx.py の vliwprocess() と同じ)
: vliw-build ( k -- ok ) { k }
  vliw-bits @ abs vb-vbits !
  \ 束の形式: 当たった .epic の番号の .vliwlayout (0 なら番号のない .vliwlayout、無ければ .vliw の並び)
  VG-HASL vg @ vb-lay !  VG-LT vg @ vb-lt !  VG-LS vg @ vb-ls !  VG-NLS vg @ vb-nls !
  vb-lay @ if VG-LBITS vg @ if VG-LBITS vg @ vb-vbits ! then then
  k 0>= if k cells vliw-num-a + @ else 0 then { num }
  num if
    num vg-layout { lt }
    lt 0= if mb-reset s"  error - VLIW: no .vliwlayout numbered " mb+ num mb-n s" ." mb+ mb-get diag-e false exit then
    true vb-lay !  lt 3 cells + @ vb-lt !  lt 4 cells + @ vb-ls !  lt 2 cells + @ vb-nls !
    vliw-bits @ abs vb-vbits !  lt cell+ @ if lt cell+ @ vb-vbits ! then
  then
  \ 形式のマスクは束のビット数の中 (外のビットを黙って捨てない。axx.py の vliwprocess())
  vb-lay @ if vb-lt @ vb-ls @ vb-nls @ vm-bitlen vb-vbits @ > else false then if
    s"  error - .vliwlayout: a mask has bits beyond the bundle bits." diag-e false exit
  then
  vb-lay @ if vb-lt @ bq-popcnt else vliw-tmplbits @ abs then vb-at !
  k vp-sbase @ vb-template vb-at @ q-ones qand { templ }
  vliw-instbits @ vwn vb-ibyte !
  vb-lay @ if vb-nls @ else vb-vbits @ vb-at @ - vliw-instbits @ / then vb-noi !
  vb-layout-ok? 0= if false exit then
  k vb-repos? if vp-la @ vp-lu @ vliw-repos exit then
  k vb-reorder 0= if false exit then
  vb-noi @ 0<= if
    mb-reset s"  error - .vliw: vliwtemplatebits (" mb+ vliw-tmplbits @ mb-n s" ) leaves no room for instruction slots in a " mb+
    vb-vbits @ mb-n s" -bit packet (vliwinstbits=" mb+ vliw-instbits @ mb-n s" )." mb+ mb-get diag-e false exit
  then
  vb-fill 0= if false exit then
  vb-relocs
  templ vb-compose vb-emit-bits true ;

: vliw-empty-slot ( -- ) s"  error - VLIW: empty slot in the packet (nothing before or after a '!!')." diag-e ;

\ 埋めた後ろへ、今の番地 old で定義したばかりのラベル a u を移す。
: vliw-move-label ( a u old -- ) { a u old }
  a u lab-find dup 0= if drop exit then { sl }
  sl old qn q= 0= if exit then
  sl lab-sec cur-section str=cs 0= if exit then
  pc @ qn sl q! ;

\ var / pack の組み方でバンドルを書き出す (axx.py の VLIWProcessor._vliw_emit_var() と同じ)。
\ 命令はソースの順に低い番地から並べ、埋めない。pack では、バンドルが今のフェッチ
\ パケット (.vliw のバンドルのビット数) の境目をまたぐなら、残りを NOP で埋め (NOP の
\ !!# は 0 から、!!! は NOP の数)、今の番地で定義したばかりのラベルを埋めた後ろへ
\ 移し、バンドルを次のフェッチパケットの頭で組み直す。
: vliw-emit-var ( la lu -- ok ) { la lu }
  vbuf-n @ { nv }
  \ 大きさは .bits のワードで数える
  vliw-bits @ bts @ mod vliw-instbits @ bts @ mod or if
    mb-reset s"  error - .vliw: the var and pack modes need vliwbits and vliwinstbits that are multiples of the word bits ("
    mb+ bts @ mb-n s" )." mb+ mb-get diag-e false exit
  then
  vliw-bits @ bts @ / { fp }
  nv fp > if
    mb-reset s"  error - VLIW: the packet's instructions take " mb+ nv mb-n s"  byte(s) but its slots hold only " mb+ fp mb-n s" ." mb+ mb-get diag-e
    fp to nv
  then
  pc @ fp mod { off }
  vliw-mode @ 2 = off 0<> and off nv + fp > and if
    fp off - vliw-instbits @ bts @ / /mod { rem full }
    0 vbuf-n !
    rem 0 ?do
      i rem vnopw-at qun  vbuf vbuf-n @ QB * + q!  1 vbuf-n +!
    loop
    gl-line-back                     \ 組み直すバンドルと埋める NOP はバンドルの前のグローバルから
    full 0 full vliw-nops 0= if false exit then
    pc @ { old }
    vbuf-n @ 0 ?do old i + i vb-q outbin loop
    old vbuf-n @ + pc !
    vliw-pend-set @ if vliw-pend-pc @ old = if vliw-pend-sa @ vliw-pend-su @ cur-section str=cs else false then else false then if
      vliw-pend-n @ 0 ?do vliw-pend i 2* cells + s@ old vliw-move-label loop
      pc @ vliw-pend-pc !
    then
    0 vliw-slot !  vposmap-n @ 0> if vposmap @ else 0 then vliw-pos !
    0 true elf-slot-begin
    la lu 0 lineassemble-slot { ni nf nidx }
    elf-slot-end
    nf 0= if false exit then
    la lu ni nf nidx vliw-process exit
  then
  \ 命令の前にテンプレートの語を置いたぶん、参照のワード位置をずらす (axx.py の _vliw_emit_var())
  vliw-tmplbits @ 0< pass @ 2 = and o-obj-u @ 0<> and if vliw-tmplbits @ negate bts @ / vliw-shift then
  nv vbuf-n !
  VG-HASR vg @ pass @ 2 = and o-obj-u @ 0<> and if elf-has-refs? else false then if
    \ .vliwreloc の決め方: スロットは命令 (並べ替えた後の順)、バンドルは書き出すワードの並び
    \ (axx.py の _vliw_emit_var())
    vliw-ninst @ { n }
    n 1 max vbr-alloc  n vbr-n !  nv vbr-nb !  0 vbr-lm !
    vliw-tmplbits @ 0< if vliw-tmplbits @ negate bts @ / else 0 then { o0 }
    n 0 ?do
      vb-moved @ if vperm i cells + @ else i then { j }
      vsl j 1+ cells + @ vsl j cells + @ - { z }
      vb-moved @ if vnew j cells + @ else vsl j cells + @ then o0 + { o }
      o i 0 vbr@ !  z i 1 vbr@ !  z bts @ * i 2 vbr@ !  true i 4 vbr@ !
      endian-big @ if nv o - z - else o then bts @ * i 3 vbr@ !
    loop
    true vbr-relocs
  else
    vliw-bundle-relocs
  then
  nv 0 ?do pc @ i + i vb-q outbin loop
  nv pc +!
  true ;

: no-sub-msg ( -- ) s"  error - '!!&' joins the instructions of a nested bundle, but the pattern file has no .vliwsub." diag-e ;
: vsl-mark ( k -- ) vbuf-n @ swap cells vsl + ! ;    \ k 番目のスロットの頭

: vliw-process-impl ( la lu idxs flag idx -- vflag ) { la lu idxs flag idx }
  \ 書いた順の命令ごとの、組んだ直後の変数の写し (テンプレートの式の 変数[k] が読む)
  nsnap @ { sbase }  vsnap-push  sbase opv-base !
  0 vbuf-n !  0 vidx-n !
  0 vsl-mark  vb-append  idxs vidx-add
  0 vliw-stop !  1 { ns }       \ ns は次の命令の番号 (!!#)
  vstopb VMAXI erase            \ 束の途中の停止 (`!!!!` の後ろに命令か `!!` が続く)
  begin
    la lu idx vliw-skip-sp to idx
    idx lu < if la idx + c@ VLIW-STOP-C = else false then if
      idx 1+ to idx  1 vliw-stop !  true
    else idx lu < if la idx + c@ VLIW-SEP-C = vliw-stop @ 0<> or else false then if
      vliw-stop @ if
        ns 1- VMAXI < if 1 vstopb ns 1- + c! then
        0 vliw-stop !
      then
      la idx + c@ VLIW-SEP-C = if idx 1+ to idx then
      la lu idx peek-lstrip { pk }
      pk 0= pk VLIW-SEP-C = or pk VLIW-STOP-C = or pk VLIW-SUB-C = or if vliw-empty-slot false exit then
      pk 46 = if dir-slot-msg diag-e false exit then
      ns vliw-slot !  vposmap-n @ ns > if vposmap ns cells + @ else ns then vliw-pos !
      vbuf-n @ false elf-slot-begin
      la lu idx lineassemble-slot { ni nf nidx }
      elf-slot-end
      nf 0= if false exit then
      nidx to idx
      ns VMAXI 1- < if ns vsl-mark then
      ns 1+ to ns
      vb-append  ni vidx-add  vsnap-push
      true
    else idx lu < if la idx + c@ VLIW-SUB-C = else false then if
      no-sub-msg false exit
    else false then then then
  0= until
  ns VMAXI < if ns vsl-mark then
  ns vliw-ninst !
  opv-on @ opv-fwd @ and opv-full @ 0< and if
    \ 命令の式がまだ組んでいない命令の 変数[k] を読んだ: 1 回目の写しを読んで束を組み直す (ミニ言語の
    \ グローバルと -o の参照は行の頭の状態へ戻す。axx.py の vliwprocess() と同じ)
    sbase opv-full !  nsnap @ opv-base !
    gl-line-back
    0 vliw-slot !  vposmap-n @ 0> if vposmap @ else 0 then vliw-pos !
    0 true elf-slot-begin
    la lu 0 lineassemble-slot { ni2 nf2 nidx2 }
    elf-slot-end
    nf2 0= if false exit then
    la lu ni2 nf2 nidx2 vliw-process exit
  then
  vliw-mode @ if
    false vb-moved !
    \ テンプレートがあれば EPIC を引いて値と並べ方を決め、テンプレートの語を命令の前 (負) か後ろ (正)
    \ に置く (axx.py の vliwprocess() と同じ)
    vliw-tmplbits @ if
      vidx vidx-n @ vstopb epic-find { k }
      k 0< if s"  error - No vliw instruction-set defined." diag-e false exit then
      k cells vliw-num-a + @ if
        s"  error - VLIW: the .vliwlayout number of .epic works only in the fixed mode and in nested bundles." diag-e
        false exit
      then
      k sbase vb-template vtplq q!
      k vb-repos? if la lu vliw-repos exit then
      k vb-reorder drop
      vliw-tmplbits @ abs bts @ mod if
        mb-reset s"  error - .vliw: the var and pack modes need vliwtemplatebits that is a multiple of the word bits ("
        mb+ bts @ mb-n s" )." mb+ mb-get diag-e false exit
      then
      vb-add-template
    then
    la lu vliw-emit-var exit
  then
  vliw-instbits @ 0= if s"  error - vliwinstbits is zero; cannot compute instruction slots." diag-e false exit then
  la vp-la !  lu vp-lu !
  sbase vp-sbase !
  \ テンプレートが無ければ EPIC の表を引かず、テンプレート 0・書いた順で組む (表は消さない)
  vliw-tmplbits @ 0<> VG-HASL vg @ if VG-LT vg @ bq-zero? 0= else false then or VG-NLAYS vg @ 0> or if
    vidx vidx-n @ vstopb epic-find { k }
    k 0< if s"  error - No vliw instruction-set defined." diag-e false exit then
    k vliw-build
  else
    -1 vliw-build
  then ;
bind vliw-process-impl vliw-process

\ ---- 入れ子のバンドル (.vliwsub・.vliwsub2 〜 .vliwsub255) ----
\ 段 lv ごとに置き場を持つ (深い段の入れ子は、浅い段の命令を組む途中で組むので、同じ置き場を使えない)。
\ sb-lv がいま組んでいる段で、下の語はその段の置き場を指す
256 constant SBLV
variable sb-lv  0 sb-lv !
\ 段ごとの置き場は、その段を初めて組むときに確保する (段は 255 まで)
0 constant SBO-BUF
SBO-BUF MAXOBJ QB * + constant SBO-BUFN
SBO-BUFN 1 cells + constant SBO-IDX
SBO-IDX VMAXI QB * + constant SBO-IDXN
SBO-IDXN 1 cells + constant SBO-SSL
SBO-SSL VMAXI 1+ cells + constant SBO-OK
SBO-OK 1 cells + constant SBO-K
SBO-K 1 cells + constant SBO-BASE0
SBO-BASE0 1 cells + constant SBO-SBASE
SBO-SBASE 1 cells + constant SBO-ORG
SBO-ORG 1 cells + constant SBO-W
SBO-W QB + constant SBO-POSMAP
SBO-POSMAP VMAXI cells + constant SBO-PMN
SBO-PMN 1 cells + constant SBOSZ
create sblv-tab SBLV cells allot  sblv-tab SBLV cells erase
: sbblk ( -- a )
  sb-lv @ cells sblv-tab + dup @ ?dup if nip exit then
  SBOSZ allocate throw dup SBOSZ erase  dup rot ! ;
: sbuf ( -- a ) sbblk SBO-BUF + ;
: sbuf-n ( -- a ) sbblk SBO-BUFN + ;
: sidx ( -- a ) sbblk SBO-IDX + ;
: sidx-n ( -- a ) sbblk SBO-IDXN + ;
: ssl ( -- a ) sbblk SBO-SSL + ;                     \ k 番目の命令の頭
: sb-ok ( -- a ) sbblk SBO-OK + ;
: sb-k ( -- a ) sbblk SBO-K + ;
: sb-base0 ( -- a ) sbblk SBO-BASE0 + ;
: sb-sbase ( -- a ) sbblk SBO-SBASE + ;
: sb-org ( -- a ) sbblk SBO-ORG + ;                   \ 入れ子の前の写しの積み場の頭
: sb-w ( -- a ) sbblk SBO-W + ;                       \ 組んだ語 (関数を呼ぶ間も保つ)
: sb-posmap ( -- a ) sbblk SBO-POSMAP + ;
: sb-pmn ( -- a ) sbblk SBO-PMN + ;                   \ posmap の数 (負なら無し)
\ いま組んでいる段の宣言の欄 (off は VG-SN などの 1 段目の欄の位置)。1 段目は VG-SN などの欄そのもの、
\ 2 段目からは段ごとの置き場 (subd@) の中。パターンの照合のたびにディレクティブの行を処理し直すので、
\ 宣言を 1 段目の欄へ写して使うことはできない
\ 当たった .epic の番号の .vliwlayout のマスクを使う段の、宣言の写し (SUBDSZ。sbo-on が真の段だけ。
\ sb-layout が作り、vgs が読む)
create sbo-on SBLV cells allot  sbo-on SBLV cells erase
SBLV SUBDSZ * lazy sbo-blk
: vgs ( off -- a )
  sb-lv @ cells sbo-on + @ if
    sb-lv @ SUBDSZ * sbo-blk + swap  dup VG-ST >= if VG-ST - SUBDA + else VG-HASS - then + exit
  then
  sb-lv @ 2 < if vg exit then
  sb-lv @ subd@ swap  dup VG-ST >= if VG-ST - SUBDA + else VG-HASS - then + ;

\ idx から始まるスロットが `!!&` で結んだ入れ子のバンドルか
: slot-has-sub? ( a u idx -- f ) { a u idx }
  u idx ?do
    a i + c@ vliw-sep? if false unloop exit then
    a i + c@ VLIW-SUB-C = if true unloop exit then
  loop false ;
\ j から続く入れ子の区切りの印の数 (`!!&` なら 1、`!!&&` なら 2 …)
: sub-run ( a u j -- n ) { a u j } j { k }
  begin k u < if a k + c@ VLIW-SUB-C = else false then while k 1+ to k repeat
  k j - ;
\ idx から始まる段 lv の入れ子のバンドルの命令の数 (段 lv の区切りの数 + 1。axx.py の _sub_count())
: sub-count ( a u idx lv -- n ) { a u idx lv }
  1 { n }  idx { j }
  begin j u < if a j + c@ dup VLIW-SEP-C <> swap VLIW-STOP-C <> and else false then while
    a j + c@ VLIW-SUB-C = if
      a u j sub-run { r }
      r lv < if n exit then
      r lv = if n 1+ to n then
      j r + to j
    else j 1+ to j then
  repeat n ;

: sb-trk? ( -- f ) pass @ 2 = o-obj-u @ 0<> and ;
defer nest-unit ( a u idx lv -- idxs flag idx' )
\ 段 lv の入れ子のバンドルの命令 (段 lv + 1 の単位) を 1 つずつ組んで sbuf に積む。返り値は次の位置。
\ -o のパス 2 では、書いた順 j 番目の命令の参照を仮のワード位置 (lv << 20) + (j << 12) から積み、語を
\ 組んだ後で語の中へ移す (vliw-subrel)。!!@ は sb-posmap があればその位置、無ければ書いた順の番号。
\ axx.py の Assembler._sub_collect() と同じ
: sb-collect ( a u idx lv -- idx' ) { a u idx lv }
  vsub-on @ { prev }  true vsub-on !  true sb-ok !
  trk-base @ sb-base0 !
  nsnap @ sb-sbase !                \ 書いた順の命令ごとの変数の写しの頭
  0 sbuf-n !  0 sidx-n !
  begin
    a u idx vliw-skip-sp { j }
    j u >= if true else a j + c@ vliw-brk? then if
      vliw-empty-slot  j to idx  false sb-ok !  true
    else a j + c@ 46 = if
      \ 入れ子の命令のディレクティブ (`ad !!& .org 6`) は、組む (実行する) 前にエラー (axx.py と同じ)
      dir-slot-msg diag-e  j to idx  false sb-ok !  true
    else
      lv 20 lshift sidx-n @ 12 lshift + false elf-slot-begin
      sb-pmn @ 0>= sidx-n @ sb-pmn @ < and if sb-posmap sidx-n @ cells + @ else sidx-n @ then vliw-pos !
      sidx-n @ lv cells vlv-slot + !  vliw-pos @ lv cells vlv-pos + !
      \ 入れ子の命令の頭でもディレクティブの状態を行の頭と同じに戻す
      line-dir-reset  vliw-pre
      a u j lv 1+ nest-unit { ni nf nidx }
      lv sb-lv !
      nidx to idx
      nf 0= if false sb-ok ! true else
        sidx-n @ VMAXI < if sbuf-n @ ssl sidx-n @ cells + !  ni sidx sidx-n @ QB * + q!  1 sidx-n +! then
        vsnap-push
        nobj @ 0 ?do
          sbuf-n @ MAXOBJ >= abort" nested bundle too long"
          i obj-q sbuf sbuf-n @ QB * + q!  1 sbuf-n +!
        loop
        a u idx vliw-skip-sp to j
        a u j sub-run lv = if j lv + to idx false else j to idx true then
      then
    then then
  until
  prev vsub-on !
  sb-trk? if sb-base0 @ trk-base !  -1 trk-widx ! then
  sbuf-n @ ssl sidx-n @ cells + !
  idx ;
\ いま組んでいる段のスロット s の幅 (マスクの立っているビットの数) とバイト数
: sb-swidth ( s -- n ) VG-SS vgs @ swap QB * + q-popcnt ;
: sb-ssize ( s -- n ) sb-swidth vwn ;
\ この段の宣言の名前 (.vliwsub・.vliwsub2 …) を mb に足す
: sb-dname+ ( -- ) s" .vliwsub" mb+  sb-lv @ 1 > if sb-lv @ mb-n then ;
\ 当たった .epic の番号の .vliwlayout のマスクを、この段の .vliwsub のマスクの代わりに使う (束のビット数を書いて
\ いればそのビット数)。この段の宣言を写してマスクとビット数を替え、vgs がそれを読むようにする (axx.py の
\ Assembler._subbundle() と同じ検査)
: sb-layout ( -- )
  false sb-lv @ cells sbo-on + !
  sb-k @ cells vliw-num-a + @ { num }
  num 0= if exit then
  num vg-layout { ly }
  ly 0= if mb-reset s"  error - VLIW: no .vliwlayout numbered " mb+ num mb-n s" ." mb+ mb-get diag-e false sb-ok ! exit then
  ly cell+ @ ?dup 0= if VG-SBITS vgs @ then { lb }
  ly 3 cells + @ ly 4 cells + @ ly 2 cells + @ vm-bitlen { hi }
  lb 256 > hi lb > or if
    mb-reset s"  error - VLIW: the .vliwlayout numbered " mb+ num mb-n s"  does not fit a nested bundle of " mb+ sb-dname+
    s"  (at most 256 bits and the masks within the bits)." mb+ mb-get diag-e false sb-ok ! exit
  then
  ly 2 cells + @ 0 ?do
    ly 4 cells + @ i MBQ * + bq-popcnt VG-SN vgs @ > if
      mb-reset s"  error - VLIW: a slot mask of the .vliwlayout numbered " mb+ num mb-n s"  must have 1 to " mb+
      VG-SN vgs @ mb-n s"  bits set (the instruction bits of " mb+ sb-dname+ s" )." mb+ mb-get diag-e false sb-ok ! unloop exit
    then
  loop
  sb-lv @ SUBDSZ * sbo-blk + { d }
  sb-lv @ 2 < if d sub-save else sb-lv @ subd@ d SUBDSZ move then
  lb d VG-SBITS VG-HASS - + !
  ly 2 cells + @ d VG-NSM VG-HASS - + !
  ly 3 cells + @ bq>q d SUBDA + q!
  ly 2 cells + @ 0 ?do ly 4 cells + @ i MBQ * + bq>q vm-sq i QB * + q! loop
  vm-sq ly 2 cells + @ vmask-intern d SUBDA + QB + !
  true sb-lv @ cells sbo-on + ! ;
: sb-check ( -- )
  sb-ok @ if
    sidx sidx-n @ 0 epic-find sb-k !
    sb-k @ 0< if s"  error - No vliw instruction-set defined." diag-e false sb-ok ! then
  then
  \ 命令の error_patterns が成り立った (診断を出して語が空) なら、重ねて出さない
  sb-ok @ had-error @ and if
    sidx-n @ 0 ?do ssl i 1+ cells + @ ssl i cells + @ = if false sb-ok ! then loop
  then
  sb-ok @ if sb-layout then
  sb-ok @ if
    \ スロット q の命令はそのマスクの幅の (幅 + 7) ÷ 8 バイト
    sb-k @ sidx sidx-n @ epic-order drop
    sidx-n @ VG-NSM vgs @ > { bad }
    true { same }
    VG-NSM vgs @ 0 ?do i sb-ssize 0 sb-ssize <> if false to same then loop
    bad 0= if
      sidx-n @ 0 ?do
        vperm i cells + @ { pj }
        ssl pj 1+ cells + @ ssl pj cells + @ - i sb-ssize <> if true to bad then
      loop
    then
    bad if
      same if
        mb-reset s"  error - VLIW: a nested bundle holds at most " mb+ VG-NSM vgs @ mb-n s"  instruction(s) of " mb+
        VG-SN vgs @ mb-n s"  bits each." mb+ mb-get diag-e
      else
        mb-reset s"  error - VLIW: a nested bundle holds at most " mb+ VG-NSM vgs @ mb-n
        s"  instruction(s), each of the bytes of its slot (" mb+
        VG-NSM vgs @ 0 ?do i if s" , " mb+ then i sb-ssize mb-n loop
        s" )." mb+ mb-get diag-e
      then
      false sb-ok !
    then
  then ;
\ 入れ子の命令 j (sbuf の中) をスロット s に置くときの値 (s のマスクの幅だけ)
: sb-val ( j s -- q ) { j s }
  ssl j cells + @ { st }  s sb-swidth { sw }
  sbuf st QB * + sw vwn qw>q sw q-ones qand ;
\ 命令を集めて EPIC を引き、並べ方を vperm に決める。!!@ を読む命令があり順が変わったら、並べた後の位置で
\ 集め直す (ミニ言語のグローバルと -o の参照もこの入れ子の前へ戻す)。返り値は次の位置
: sb-gather ( a u idx lv -- idx' ) { a u idx lv }
  vliw-pos @ { pos0 }  vliw-pos-used @ { used0 }
  -1 sb-pmn !
  lv gl-sub-mark
  nsnap @ { sbase0 }
  idx { idx0 }
  \ 入れ子の中の命令の式の 変数[k] はこの入れ子の命令を読む (外の束の文脈は後で戻す)
  opv-on @ opv-base @ opv-full @ opv-fwd @ opv-n @ { o-on o-base o-full o-fwd o-n }
  true opv-on !  -1 opv-full !  false opv-fwd !  a u idx0 lv sub-count opv-n !
  sbase0 { sbc }
  begin
    sbc nsnap !  sbc opv-base !
    false vliw-pos-used !  false lv cells vlv-used + !
    a u idx0 lv sb-collect to idx
    opv-fwd @ opv-full @ 0< and sb-ok @ and if
      \ まだ組んでいない命令の 変数[k] を読んだ: 1 回目の写しを読んで組み直す
      sbc opv-full !  nsnap @ to sbc
      sb-trk? if lv 20 lshift vliw-subdiscard then
      lv gl-sub-back
      false
    else
    sb-check
    sb-ok @ if
      sb-k @ sidx sidx-n @ epic-order vliw-pos-used @ lv cells vlv-used + @ or and sb-pmn @ 0< and if
        sidx-n @ 0 ?do i sb-posmap vperm i cells + @ cells + ! loop  sidx-n @ sb-pmn !
        sb-trk? if lv 20 lshift vliw-subdiscard then
        lv gl-sub-back
        false
      else true then
    else true then
    then
  until
  pos0 vliw-pos !  used0 vliw-pos-used !
  o-on opv-on !  o-base opv-base !  o-full opv-full !  o-fwd opv-fwd !  o-n opv-n !
  sbase0 sb-org !
  idx ;
\ 段 lv の区切りで結んだ命令を、その段の .vliwsub の入れ子のバンドルとして 1 語に組む (axx.py の
\ Assembler._subbundle())。命令は索引 (第 4 欄) を持つパターン行だけで組み (深い段の入れ子は索引 0 の 1 つの
\ 命令)、索引の並びで EPIC を引いてテンプレートと並べ方を決め、スロットのマスクとテンプレートのマスクへ
\ 詰める。関数があれば (値, !!#, !!!) で呼び、出したワードを objl に返す。返り値は lineassemble2 と同じ形
\ (インデックスは 0)。sb-lv とその段の宣言 (VG-HASS などの欄) は subbundle-impl が用意する
: sb-body ( a u idx lv -- idxs flag idx' ) { a u idx lv }
  a u idx lv sb-gather to idx
  sb-ok @ 0= if q0 false idx exit then
  \ テンプレートの式の !!# は外の束のこのスロットの番号のまま (axx.py と同じ。vb-tpl-eval は 0 にしない)
  vliw-slot @ { ss }
  0 lv cells vlv-slot + !  0 lv cells vlv-pos + !
  sb-k @ sb-sbase @ vb-tpl-eval VG-ST vgs q-popcnt q-ones qand VG-ST vgs swap q-deposit { w }
  sb-org @ nsnap !
  ss vliw-slot !
  sidx-n @ 0 ?do
    VG-SS vgs @ i QB * + vperm i cells + @ i sb-val q-deposit w qor to w
  loop
  0 nobj !
  w sb-w q!
  VG-FNU vgs @ 0= if
    w VG-SBITS vgs @ vwn q>obj
    sb-trk? if sb-w sb-base0 @ vliw-subrel else true then
    q0 swap idx exit
  then
  sb-trk? if gl-probe-pre then
  w vliw-slot @ vliw-cnt @ 2 vliw-hook
  dup sb-trk? and if drop sb-w sb-base0 @ vliw-subrel then
  q0 swap idx ;
: subbundle ( a u idx lv -- idxs flag idx' ) { a u idx lv }
  lv sub-has? 0= if
    mb-reset s"  error - '" mb+ lv sub-sep-text mb+
    s" ' joins the instructions of a nested bundle of level " mb+ lv mb-n
    s" , but the pattern file has no .vliwsub" mb+ lv mb-n s" ." mb+ mb-get diag-e
    q0 false idx exit
  then
  sb-lv @ { plv }
  lv sb-lv !
  \ 組む間、段 lv の命令の数・番号・位置を !!!(n)・!!#(n)・!!@(n) のために覚える
  vlv-cur @ { cur0 }
  cur0 0= if vliw-pos @ vpos-outer ! then
  lv vlv-cur !  true lv cells vlv-on + !
  a u idx lv sub-count lv cells vlv-cnt + !
  0 lv cells vlv-slot + !  0 lv cells vlv-pos + !
  a u idx lv sb-body { ri rf rx }
  false lv cells vlv-on + !  false lv cells vlv-used + !  cur0 vlv-cur !
  false lv cells sbo-on + !
  plv sb-lv !
  ri rf rx ;
\ idx から始まる段 lv の単位を組む (axx.py の Assembler._nest())。段 lv の区切り (& が lv 個) で結んだものは
\ 段 lv の入れ子のバンドル。無ければ、深い段の区切りがあれば段 lv + 1 の単位、それも無ければ命令 1 つ。
\ 深い段ほど強く結ぶ
: nest-unit-impl ( a u idx lv -- idxs flag idx' ) { a u idx lv }
  false { deeper }  idx { j }
  begin j u < if a j + c@ vliw-sep? 0= else false then while
    a j + c@ VLIW-SUB-C = if
      a u j sub-run { r }
      r lv < if u to j else
        r lv = if a u idx lv subbundle exit then
        true to deeper  j r + to j
      then
    else j 1+ to j then
  repeat
  deeper if a u idx lv 1+ recurse exit then
  a u idx lineassemble2 ;
bind nest-unit-impl nest-unit

: lineassemble-slot-impl ( a u idx -- idxs flag idx' ) { a u idx }
  \ スロットの頭でディレクティブの状態を行の頭と同じに戻す (line-dir-reset)
  line-dir-reset
  vliw-pre
  VG-HASS vg @ if a u idx slot-has-sub? else false then if a u idx 1 nest-unit exit then
  a u idx lineassemble2 ;
bind lineassemble-slot-impl lineassemble-slot
