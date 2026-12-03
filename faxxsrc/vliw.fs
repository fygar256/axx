\ vliw.fs -- VLIW / EPIC のバンドルの組み立て (VLIWProcessor.vliwprocess)

decimal

MAXOBJ QB * lazy vbuf
variable vbuf-n
64 QB * lazy vidx
variable vidx-n
variable vstops                    \ 束の途中の停止 (ビット k がスロット k の後ろ)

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

\ idxlst と EPIC の組の添字列が同じか
: epic-match? ( k -- f ) { k }
  vliw-stops-a k cells + @ vstops @ <> if false exit then
  vliw-idx-a k cells + @ { arr }
  arr arr-n vidx-n @ <> if false exit then
  vidx-n @ 0 ?do arr i arr-item item-q vidx i QB * + q= 0= if false unloop exit then loop
  true ;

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

: vliw-build ( k -- ok ) { k }
  vliw-bits @ abs { vbits }
  vliw-instbits @ q-ones { im }
  vliw-tmplbits @ abs q-ones { tm }
  vbits q-ones { pm }
  0 vliw-slot !                  \ テンプレートの式では !!# は 0 (axx.py と同じ)
  undef-flag @ { prior }  false undef-flag !
  vliw-pat-a k cells + @ vliw-pat-u k cells + @ 0 expr-pat drop
  undef-flag @ report? and if true had-error ! then
  prior undef-flag @ or undef-flag !
  tm qand { templ }
  vliw-instbits @ 7 + 8 / { ibyte }
  vbits vliw-tmplbits @ abs - vliw-instbits @ / { noi }
  noi 0<= if
    mb-reset s"  error - .vliw: vliwtemplatebits (" mb+ vliw-tmplbits @ mb-n s" ) leaves no room for instruction slots in a " mb+
    vbits mb-n s" -bit packet (vliwinstbits=" mb+ vliw-instbits @ mb-n s" )." mb+ mb-get diag-e false exit
  then
  ibyte noi * { target }
  vbuf-n @ { nv }
  nv target > if
    mb-reset s"  error - VLIW: the packet's instructions take " mb+ nv mb-n s"  byte(s) but its slots hold only " mb+ target mb-n s" ." mb+ mb-get diag-e
    target to nv
  else
    target nv - { deficit }
    deficit ibyte / { fulls }  deficit ibyte mod { rem }
    fulls vliw-ninst @ vliw-ninst @ fulls + vliw-nops 0= if false exit then
    vbuf-n @ to nv
    rem 0> if
      rem 0 ?do
        i vliw-nopn @ < if vliw-nop i + c@ else 0 then qn  vbuf nv QB * + q!  nv 1+ to nv
      loop
    then
  then
  \ スロットがソースの順にバイト単位で並ぶ形 (ビッグエンディアンでテンプレートが無く、
  \ 命令のビット数が 8 の倍数で、バンドルに余りが無い) だけ、ワード位置のままリロケーションを付けられる
  \ スロットがソースの順にバイト単位で並ぶ形 (テンプレートが無く、命令のビット数が 8 の倍数で、
  \ バンドルに余りが無く、スロット 0 が上位ならビッグエンディアン、下位ならリトルエンディアン) は、
  \ ワード位置のままリロケーションを付ける。ほかの形は IA-64 の psABI と同じく、位置をバンドルの
  \ 番地 + スロットの番号にし、PC 相対の欄はバンドルの頭から数える (axx.py の vliwprocess() と同じ)
  pass @ 2 = o-obj-u @ 0<> and if elf-has-refs? else false then if
    vliw-tmplbits @ 0= vliw-instbits @ 8 mod 0= and vbits noi vliw-instbits @ * = and
    endian-big @ 0= vliw-lowfirst @ 0<> = and if
      nv vbuf-n !  vliw-bundle-relocs
    else
      ibyte vliw-slotb !  nv vbuf-n !  vliw-bundle-relocs  0 vliw-slotb !
    then
  then
  0 { cnt } 0 { r }  q0 to r
  noi 0 ?do
    q0 { vv }
    endian-big @ 0= if
      ibyte 0 ?do
        cnt nv < if cnt vb-q @ 255 and qn i 8 * qshl vv qor to vv then
        cnt 1+ to cnt
      loop
    else
      ibyte 0 ?do
        vv 8 qshl to vv
        cnt nv < if cnt vb-q @ 255 and qn vv qor to vv then
        cnt 1+ to cnt
      loop
    then
    vliw-lowfirst @ if
      vv im qand vliw-instbits @ i * qshl r qor to r
    else
      r vliw-instbits @ qshl vv im qand qor to r
    then
  loop
  r pm qand to r
  vliw-tmplbits @ 0< if
    templ vbits vliw-tmplbits @ abs - qshl r qor
  else
    r vliw-tmplbits @ qshl templ qor
  then { res }
  res vbits vliw-emit true ;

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
    la lu 0 lineassemble2 { ni nf nidx }
    elf-slot-end
    nf 0= if false exit then
    la lu ni nf nidx vliw-process exit
  then
  nv vbuf-n !  vliw-bundle-relocs
  nv 0 ?do pc @ i + i vb-q outbin loop
  nv pc +!
  true ;

: vliw-process-impl ( la lu idxs flag idx -- vflag ) { la lu idxs flag idx }
  0 vbuf-n !  0 vidx-n !
  vb-append  idxs vidx-add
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
      pk 0= pk VLIW-SEP-C = or pk VLIW-STOP-C = or if vliw-empty-slot false exit then
      pk 46 = if
        s"  error - directives (e.g. .section/.endsection/.INCLUDE) are not allowed inside VLIW slots (the packet's PC has not advanced yet at this point in the packet)." diag-e
        false exit
      then
      ns vliw-slot !
      vbuf-n @ false elf-slot-begin
      la lu idx lineassemble2 { ni nf nidx }
      elf-slot-end
      nf 0= if false exit then
      ns 1+ to ns
      nidx to idx
      vb-append  ni vidx-add
      true
    else false then then
  0= until
  vliw-mode @ if la lu vliw-emit-var exit then
  ns vliw-ninst !
  vliw-tmplbits @ 0= if
    1 arr-new { ia } q0 ia 0 arr-item item-num!
    ia vliw-idx-a !  s" 0" hdup vliw-pat-u ! vliw-pat-a !  1 vliw-set !
  then
  vliw-instbits @ 0= if s"  error - vliwinstbits is zero; cannot compute instruction slots." diag-e false exit then
  false { done }  false { ok }
  vliw-set @ 0 ?do
    done 0= if
      i epic-match? vliw-tmplbits @ 0= or if
        i vliw-build to ok  true to done
      then
    then
  loop
  done 0= if s"  error - No vliw instruction-set defined." diag-e false exit then
  ok ;
bind vliw-process-impl vliw-process
