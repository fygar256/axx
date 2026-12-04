\ vliw.fs -- VLIW / EPIC のバンドルの組み立て (VLIWProcessor.vliwprocess)

decimal

MAXOBJ QB * lazy vbuf
variable vbuf-n
64 QB * lazy vidx
variable vidx-n
variable vstops                    \ 束の途中の停止 (ビット k がスロット k の後ろ)
create vsl 65 cells allot          \ k 番目のスロットの頭 (vbuf の中の位置。並べ替えの検査に使う)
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
\ 入れ子のバンドルの副命令の参照を仮に積むワード位置 (バンドルのワード位置より十分大きい)。
\ 副命令 j のワード d は SUB-WIDX + (j << 12) + d (axx.py の Assembler._SUB_WIDX と同じ)
1048576 constant SUB-WIDX

: vb-append ( -- )
  nobj @ 0 ?do
    vbuf-n @ MAXOBJ >= abort" VLIW packet too long"
    i obj-q vbuf vbuf-n @ QB * + q!  1 vbuf-n +!
  loop ;
: vidx-add ( q -- ) vidx-n @ 64 < if vidx vidx-n @ QB * + q! 1 vidx-n +! else drop then ;
: vb-q ( i -- q ) QB * vbuf + ;
: q-ones ( n -- q ) q1 swap qshl q1 q- ;

: vliw-skip-sp ( a u i -- i' ) { a u i } begin i u < if a i + c@ spc? else false then while i 1+ to i repeat i ;
: peek-lstrip ( a u i -- c ) { a u i }          \ i 以降の最初の空白でない文字 (なければ 0)
  begin i u < if a i + c@ dup 32 = over 9 = or over 10 = or over 13 = or swap 12 = or else false then while i 1+ to i repeat
  i u < if a i + c@ else 0 then ;

\ 索引の並び ib (n 個の q) と途中の停止 st が EPIC の組 k に当たるか (集合なら含まれるか)。
\ axx.py の _epic_match() と同じ
: epic-match-in? ( k ib n st -- f ) { k ib n st }
  vliw-stops-a k cells + @ st <> if false exit then
  vliw-idx-a k cells + @ { arr }
  arr 0 ia-num n <> if false exit then
  n 1+ { p }
  n 0 ?do
    arr i 1+ ia-num { c }
    false { hit }
    c 0 ?do arr p i + arr-item item-q ib j QB * + q= if true to hit then loop
    p c + to p
    hit 0= if false unloop exit then
  loop
  true ;
: epic-match? ( k -- f ) vidx vidx-n @ vstops @ epic-match-in? ;
: epic-find ( ib n st -- k | -1 ) { ib n st }
  vliw-set @ 0 ?do i ib n st epic-match-in? if i unloop exit then loop -1 ;

\ 当たった組 k の並べ方で、スロット q に置く命令 (書いた順の番号) を vperm に入れる (k が負なら書いた順)。
\ axx.py の _epic_order() と同じ (sort は索引の小さい順、等しければ書いた順)。並べ替えれば真
create vperm 64 cells allot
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
      begin b 0>= if ib vperm b cells + @ QB * + q>n ib t QB * + q>n > else false then while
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
: vliw-nops ( n first total -- ok ) { n first total }
  vliw-noptext-n @ 0= if
    n 0 ?do
      vliw-nopn @ 0 ?do vliw-nop i + c@ qn  vbuf vbuf-n @ QB * + q!  1 vbuf-n +! loop
    loop
    true exit
  then
  vliw-instbits @ 7 + 8 / { ibyte }
  vliw-cnt @ { sc }  vliw-slot @ { ss }
  total vliw-cnt !
  true { ok }
  n 0 ?do
    ok if
      first i + vliw-slot !
      vliw-noptext vliw-noptext-n @ 0 lineassemble2 { ni nf nidx }
      nf 0= if
        mb-reset s"  error - VLIW: the NOP instruction '" mb+ vliw-noptext vliw-noptext-n @ mb+
        s" ' does not assemble." mb+ mb-get diag-e
        false to ok
      else nobj @ ibyte <> if
        mb-reset s"  error - VLIW: the NOP instruction '" mb+ vliw-noptext vliw-noptext-n @ mb+
        s" ' takes " mb+ nobj @ mb-n s"  byte(s) but a slot holds " mb+ ibyte mb-n s" ." mb+ mb-get diag-e
        false to ok
      else
        vb-append
      then then
    then
  loop
  sc vliw-cnt !  ss vliw-slot !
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
  vliw-tmplbits @ abs 8 / { tb }
  vliw-tmplbits @ 0< if
    vbuf vbuf tb QB * + vbuf-n @ QB * move
    tb 0 ?do
      vtplq endian-big @ if tb 1- i - else i then 8 * qsar 255 qn qand  vbuf i QB * + q!
    loop
  else
    tb 0 ?do
      vtplq endian-big @ if tb 1- i - else i then 8 * qsar 255 qn qand  vbuf vbuf-n @ i + QB * + q!
    loop
  then
  tb vbuf-n +! ;
\ 組み立ての途中の値 (1 語の局所変数を抑えるため。gforth 0.7.3 の局所の領域があふれる)
variable vb-lay  variable vb-at  variable vb-ibyte  variable vb-noi  variable vb-nv  variable vb-vbits
\ テンプレートの式を評価する (k が負なら 0)。テンプレートの式では !!# は 0 (axx.py と同じ)
: vb-template ( k sbase -- q ) { k sb }
  0 vliw-slot !
  undef-flag @ { prior }  false undef-flag !
  \ 写しの積み場の sb 番から後ろが書いた順の命令ごとの変数の写しで、式の 変数[k] が読む
  sb tpl-base !  nsnap @ sb - tpl-n !
  k 0< if s" 0" else vliw-pat-a k cells + @ vliw-pat-u k cells + @ then 0 expr-pat drop
  -1 tpl-n !
  undef-flag @ report? and if true had-error ! then
  prior undef-flag @ or undef-flag ! ;
: vb-layout-ok? ( -- f )
  vb-lay @ 0= if true exit then
  VG-NLS vg @ 0 ?do
    VG-LS vg i QB * + q-popcnt vliw-instbits @ <> if
      mb-reset s"  error - .vliwlayout: a slot mask must have as many bits set as the instruction bits ("
      mb+ vliw-instbits @ mb-n s" )." mb+ mb-get diag-e false unloop exit
    then
  loop true ;
\ 並べ方 (EPIC の第 3 欄): k 番目に置く命令。2 スロット以上の命令はまとまりで動く。-o のパス 2 では、
\ 参照のワード位置を命令の新しい位置へ付け替え、命令の頭を欄の境目にする (axx.py の VLIWProcessor._reorder())
create vnew 65 cells allot          \ 書いた順の命令 j を置く新しい頭 (vbuf の中)
: vb-reorder ( k -- ok ) { k }
  vidx-n @ vliw-ninst @ = if k vidx vidx-n @ epic-order else false then 0= if true exit then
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
  vb-ibyte @ vb-noi @ * { target }
  vbuf-n @ vb-nv !
  vb-nv @ target > if
    mb-reset s"  error - VLIW: the packet's instructions take " mb+ vb-nv @ mb-n s"  byte(s) but its slots hold only " mb+ target mb-n s" ." mb+ mb-get diag-e
    target vb-nv !  true exit
  then
  target vb-nv @ - { deficit }
  deficit vb-ibyte @ / { fulls }
  fulls vliw-ninst @ vliw-ninst @ fulls + vliw-nops 0= if false exit then
  vbuf-n @ vb-nv !
  deficit vb-ibyte @ mod 0 ?do
    i vliw-nopn @ < if vliw-nop i + c@ else 0 then qn  vbuf vb-nv @ QB * + q!  1 vb-nv +!
  loop
  true ;
\ スロットがソースの順にバイト単位で並ぶ形 (テンプレートが無く、命令のビット数が 8 の倍数で、
\ バンドルに余りが無く、スロット 0 が上位ならビッグエンディアン、下位ならリトルエンディアン) は、
\ ワード位置のままリロケーションを付ける。ほかの形は IA-64 の psABI と同じく、位置をバンドルの
\ 番地 + スロットの番号にし、PC 相対の欄はバンドルの頭から数える (axx.py の vliwprocess() と同じ)
: vb-relocs ( -- )
  pass @ 2 = o-obj-u @ 0<> and if elf-has-refs? else false then 0= if exit then
  \ `.vliwlayout` の束は欄が飛び飛びなので、いつもバンドルの番地 + スロットの番号
  vb-lay @ 0= vliw-tmplbits @ 0= and vliw-instbits @ 8 mod 0= and vb-vbits @ vb-noi @ vliw-instbits @ * = and
  endian-big @ 0= vliw-lowfirst @ 0<> = and if
    vb-nv @ vbuf-n !  vliw-bundle-relocs
  else
    vb-ibyte @ vliw-slotb !  vb-nv @ vbuf-n !  vliw-bundle-relocs  0 vliw-slotb !
  then ;
\ スロット j の命令の値 (ibyte 語から)
: vb-slot-val ( j -- q ) { j }
  q0 { vv }  j vb-ibyte @ * { c0 }
  endian-big @ 0= if
    vb-ibyte @ 0 ?do
      c0 i + vb-nv @ < if c0 i + vb-q @ 255 and qn i 8 * qshl vv qor to vv then
    loop
  else
    vb-ibyte @ 0 ?do
      vv 8 qshl to vv
      c0 i + vb-nv @ < if c0 i + vb-q @ 255 and qn vv qor to vv then
    loop
  then
  vv vliw-instbits @ q-ones qand ;
: vb-pack ( -- r )
  q0 { r }
  vb-noi @ 0 ?do
    vb-lay @ if
      VG-LS vg i QB * + i vb-slot-val q-deposit r qor to r
    else vliw-lowfirst @ if
      i vb-slot-val vliw-instbits @ i * qshl r qor to r
    else
      r vliw-instbits @ qshl i vb-slot-val qor to r
    then then
  loop
  r vb-vbits @ q-ones qand ;
\ k はテンプレートの組 (負ならテンプレート 0・書いた順)。`.vliwlayout` があれば、テンプレートとスロットを
\ その欄へ下から詰める (axx.py の vliwprocess() と同じ)
: vliw-build ( k -- ok ) { k }
  vliw-bits @ abs vb-vbits !
  VG-HASL vg @ vb-lay !
  vb-lay @ if VG-LT vg q-popcnt else vliw-tmplbits @ abs then vb-at !
  k vp-sbase @ vb-template vb-at @ q-ones qand { templ }
  vliw-instbits @ 7 + 8 / vb-ibyte !
  vb-lay @ if VG-NLS vg @ else vb-vbits @ vb-at @ - vliw-instbits @ / then vb-noi !
  vb-layout-ok? 0= if false exit then
  k vb-reorder 0= if false exit then
  vb-noi @ 0<= if
    mb-reset s"  error - .vliw: vliwtemplatebits (" mb+ vliw-tmplbits @ mb-n s" ) leaves no room for instruction slots in a " mb+
    vb-vbits @ mb-n s" -bit packet (vliwinstbits=" mb+ vliw-instbits @ mb-n s" )." mb+ mb-get diag-e false exit
  then
  vb-fill 0= if false exit then
  vb-relocs
  vb-pack { r }
  vb-lay @ if
    VG-LT vg templ q-deposit r qor
  else vliw-tmplbits @ 0< if
    templ vb-vbits @ vliw-tmplbits @ abs - qshl r qor
  else
    r vliw-tmplbits @ qshl templ qor
  then then
  vb-vbits @ vliw-emit true ;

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
  vliw-bits @ 8 / { fp }
  nv fp > if
    mb-reset s"  error - VLIW: the packet's instructions take " mb+ nv mb-n s"  byte(s) but its slots hold only " mb+ fp mb-n s" ." mb+ mb-get diag-e
    fp to nv
  then
  pc @ fp mod { off }
  vliw-mode @ 2 = off 0<> and off nv + fp > and if
    fp off - vliw-instbits @ 8 / /mod { rem full }
    0 vbuf-n !
    rem 0 ?do
      i vliw-nopn @ < if vliw-nop i + c@ else 0 then qn  vbuf vbuf-n @ QB * + q!  1 vbuf-n +!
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
    0 vliw-slot !
    0 true elf-slot-begin
    la lu 0 lineassemble-slot { ni nf nidx }
    elf-slot-end
    nf 0= if false exit then
    la lu ni nf nidx vliw-process exit
  then
  \ 命令の前にテンプレートの語を置いたぶん、参照のワード位置をずらす (axx.py の _vliw_emit_var())
  vliw-tmplbits @ 0< pass @ 2 = and o-obj-u @ 0<> and if vliw-tmplbits @ negate 8 / vliw-shift then
  nv vbuf-n !  vliw-bundle-relocs
  nv 0 ?do pc @ i + i vb-q outbin loop
  nv pc +!
  true ;

: no-sub-msg ( -- ) s"  error - '!!&' joins the instructions of a nested bundle, but the pattern file has no .vliwsub." diag-e ;
: vsl-mark ( k -- ) vbuf-n @ swap cells vsl + ! ;    \ k 番目のスロットの頭

: vliw-process-impl ( la lu idxs flag idx -- vflag ) { la lu idxs flag idx }
  \ 書いた順の命令ごとの、組んだ直後の変数の写し (テンプレートの式の 変数[k] が読む)
  nsnap @ { sbase }  vsnap-push
  0 vbuf-n !  0 vidx-n !
  0 vsl-mark  vb-append  idxs vidx-add
  0 vliw-stop !  1 { ns }       \ ns は次の命令の番号 (!!#)
  0 vstops !                    \ 束の途中の停止 (`!!!!` の後ろに命令か `!!` が続く)
  begin
    la lu idx vliw-skip-sp to idx
    idx lu < if la idx + c@ VLIW-STOP-C = else false then if
      idx 1+ to idx  1 vliw-stop !  true
    else idx lu < if la idx + c@ VLIW-SEP-C = vliw-stop @ 0<> or else false then if
      vliw-stop @ if
        ns 1- 31 < if 1 ns 1- lshift vstops @ or vstops ! then
        0 vliw-stop !
      then
      la idx + c@ VLIW-SEP-C = if idx 1+ to idx then
      la lu idx peek-lstrip { pk }
      pk 0= pk VLIW-SEP-C = or pk VLIW-STOP-C = or pk VLIW-SUB-C = or if vliw-empty-slot false exit then
      pk 46 = if
        s"  error - directives (e.g. .section/.endsection/.INCLUDE) are not allowed inside VLIW slots (the packet's PC has not advanced yet at this point in the packet)." diag-e
        false exit
      then
      ns vliw-slot !
      vbuf-n @ false elf-slot-begin
      la lu idx lineassemble-slot { ni nf nidx }
      elf-slot-end
      nf 0= if false exit then
      nidx to idx
      ns 63 < if ns vsl-mark then
      ns 1+ to ns
      vb-append  ni vidx-add  vsnap-push
      true
    else idx lu < if la idx + c@ VLIW-SUB-C = else false then if
      no-sub-msg false exit
    else false then then then
  0= until
  ns 64 < if ns vsl-mark then
  ns vliw-ninst !
  vliw-mode @ if
    \ テンプレートがあれば EPIC を引いて値と並べ方を決め、テンプレートの語を命令の前 (負) か後ろ (正)
    \ に置く (axx.py の vliwprocess() と同じ)
    vliw-tmplbits @ if
      vidx vidx-n @ vstops @ epic-find { k }
      k 0< if s"  error - No vliw instruction-set defined." diag-e false exit then
      k sbase vb-template vtplq q!
      k vb-reorder drop
      vb-add-template
    then
    la lu vliw-emit-var exit
  then
  vliw-instbits @ 0= if s"  error - vliwinstbits is zero; cannot compute instruction slots." diag-e false exit then
  sbase vp-sbase !
  \ テンプレートが無ければ EPIC の表を引かず、テンプレート 0・書いた順で組む (表は消さない)
  vliw-tmplbits @ 0<> VG-HASL vg @ if VG-LT vg q-zero? 0= else false then or if
    vidx vidx-n @ vstops @ epic-find { k }
    k 0< if s"  error - No vliw instruction-set defined." diag-e false exit then
    k vliw-build
  else
    -1 vliw-build
  then ;
bind vliw-process-impl vliw-process

\ ---- 入れ子のバンドル (.vliwsub) ----
MAXOBJ QB * lazy sbuf
variable sbuf-n
create sidx 64 QB * allot
variable sidx-n
create ssl 65 cells allot          \ 入れ子の k 番目の命令の頭 (sbuf の中)

\ idx から始まるスロットが `!!&` で結んだ入れ子のバンドルか
: slot-has-sub? ( a u idx -- f ) { a u idx }
  u idx ?do
    a i + c@ vliw-sep? if false unloop exit then
    a i + c@ VLIW-SUB-C = if true unloop exit then
  loop false ;

\ `!!&` で結んだ命令を `.vliwsub` の入れ子のバンドルとして 1 語に組む (axx.py の _subbundle())。
\ 命令は索引 (第 4 欄) を持つパターン行だけで組み、索引の並びで EPIC を引いてテンプレートと並べ方を
\ 決め、スロットのマスクとテンプレートのマスクへ詰める。関数があれば (値, !!#, !!!) で呼び、出した
\ ワードを objl に返す。返り値は lineassemble2 と同じ形 (インデックスは 0)
variable sb-ok  variable sb-k  variable sb-base0  variable sb-sbase
create sb-w QB allot                \ 組んだ語 (関数を呼ぶ間も保つ)
: sb-trk? ( -- f ) pass @ 2 = o-obj-u @ 0<> and ;
\ `!!&` で結んだ命令を 1 つずつ組んで sbuf に積む。返り値は次の位置。-o のパス 2 では、副命令 j の参照を
\ 仮のワード位置 SUB-WIDX + (j << 12) から積み、語を組んだ後で語の中へ移す (vliw-subrel)
: sb-collect ( a u idx -- idx' ) { a u idx }
  true vsub-on !  true sb-ok !
  trk-base @ sb-base0 !
  nsnap @ sb-sbase !                \ 書いた順の副命令ごとの変数の写しの頭
  begin
    a u idx vliw-skip-sp { j }
    j u >= if true else a j + c@ vliw-brk? then if
      vliw-empty-slot  j to idx  false sb-ok !  true
    else
      SUB-WIDX sidx-n @ 12 lshift + false elf-slot-begin
      a u j lineassemble2 { ni nf nidx }
      nidx to idx
      nf 0= if false sb-ok ! true else
        sidx-n @ 64 < if sbuf-n @ ssl sidx-n @ cells + !  ni sidx sidx-n @ QB * + q!  1 sidx-n +! then
        vsnap-push
        nobj @ 0 ?do
          sbuf-n @ MAXOBJ >= abort" nested bundle too long"
          i obj-q sbuf sbuf-n @ QB * + q!  1 sbuf-n +!
        loop
        a u idx vliw-skip-sp to j
        j u < if a j + c@ VLIW-SUB-C = else false then if j 1+ to idx false else j to idx true then
      then
    then
  until
  false vsub-on !
  sb-trk? if sb-base0 @ trk-base !  -1 trk-widx ! then
  sbuf-n @ ssl sidx-n @ cells + !
  idx ;
: sb-check ( -- )
  sb-ok @ if
    sidx sidx-n @ 0 epic-find sb-k !
    sb-k @ 0< if s"  error - No vliw instruction-set defined." diag-e false sb-ok ! then
  then
  \ 副命令の error_patterns が成り立った (診断を出して語が空) なら、重ねて出さない
  sb-ok @ had-error @ and if
    sidx-n @ 0 ?do ssl i 1+ cells + @ ssl i cells + @ = if false sb-ok ! then loop
  then
  sb-ok @ if
    VG-SN vg @ 7 + 8 / { ibyte }
    sidx-n @ VG-NSM vg @ > { bad }
    sidx-n @ 0 ?do ssl i 1+ cells + @ ssl i cells + @ - ibyte <> if true to bad then loop
    bad if
      mb-reset s"  error - VLIW: a nested bundle holds at most " mb+ VG-NSM vg @ mb-n s"  instruction(s) of " mb+
      VG-SN vg @ mb-n s"  bits each." mb+ mb-get diag-e
      false sb-ok !
    then
  then ;
\ 入れ子の命令 j (sbuf の中) の値
: sb-val ( j -- q ) { j }
  q0 { vv }  ssl j cells + @ { st }  VG-SN vg @ 7 + 8 / { ibyte }
  endian-big @ 0= if
    ibyte 0 ?do sbuf st i + QB * + @ 255 and qn i 8 * qshl vv qor to vv loop
  else
    ibyte 0 ?do vv 8 qshl sbuf st i + QB * + @ 255 and qn qor to vv loop
  then
  vv VG-SN vg @ q-ones qand ;
\ `!!&` で結んだ命令を `.vliwsub` の入れ子のバンドルとして 1 語に組む (axx.py の _subbundle())。
\ 命令は索引 (第 4 欄) を持つパターン行だけで組み、索引の並びで EPIC を引いてテンプレートと並べ方を
\ 決め、スロットのマスクとテンプレートのマスクへ詰める。関数があれば (値, !!#, !!!) で呼び、出した
\ ワードを objl に返す。返り値は lineassemble2 と同じ形 (インデックスは 0)
: subbundle ( a u idx -- idxs flag idx' ) { a u idx }
  0 sbuf-n !  0 sidx-n !
  a u idx sb-collect to idx
  sb-check
  sb-ok @ 0= if q0 false idx exit then
  sb-k @ sidx sidx-n @ epic-order drop
  \ テンプレートの式の !!# はこのスロットの番号のまま (axx.py と同じ。vb-template は 0 にするので戻す)
  vliw-slot @ { ss }
  sb-k @ sb-sbase @ vb-template VG-ST vg q-popcnt q-ones qand VG-ST vg swap q-deposit { w }
  sb-sbase @ nsnap !
  ss vliw-slot !
  sidx-n @ 0 ?do
    VG-SS vg i QB * + vperm i cells + @ sb-val q-deposit w qor to w
  loop
  0 nobj !
  w sb-w q!
  VG-FNU vg @ 0= if
    VG-SBITS vg @ 7 + 8 / { nb }
    nb 0 ?do
      endian-big @ if w nb 1- i - 8 * qshr else w i 8 * qshr then 255 qn qand obj+
    loop
    sb-trk? if sb-w sb-base0 @ vliw-subrel else true then
    q0 swap idx exit
  then
  w vliw-slot @ vliw-cnt @ 2 vliw-hook
  dup sb-trk? and if drop sb-w sb-base0 @ vliw-subrel then
  q0 swap idx ;

: lineassemble-slot-impl ( a u idx -- idxs flag idx' ) { a u idx }
  VG-HASS vg @ if a u idx slot-has-sub? else false then if a u idx subbundle exit then
  a u idx lineassemble2 ;
bind lineassemble-slot-impl lineassemble-slot
