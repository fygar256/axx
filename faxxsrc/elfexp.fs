\ elfexp.fs -- 性質を並べて書ける ELF 宣言 (.elf・.elftype・.elfsection・.elfcfi) を、読み込みのときに
\ 1 項目 1 行の宣言へ開く。axx.py の _elf_expand_row()、caxx.c の elf_expand_row() と同じ規則である。

decimal

\ ---- 開く前の行 (6 欄) と、行の書き出し ----
create xf-tab 12 cells allot
: xf ( i -- a u ) 2* cells xf-tab + s@ ;
: xf-src ( i n -- k ) { i n }                     \ store-row と同じ欄の詰め方
  i { k }
  n 1 = i 0> and if -1 to k then
  n 2 = i 1 = and if -1 to k then
  n 2 = i 2 = and if 1 to k then
  n 2 = i 2 > and if -1 to k then
  k ;
: xf-load ( -- ) nflds @ { n }
  6 0 do
    i n xf-src { k }
    k 0< if 0 0 else k fld@ then sdup i 2* cells xf-tab + s!
  loop ;
: xp-clear ( -- ) 6 nflds !  6 0 do 0 0 i fld! loop ;
: xp1 ( da du a u -- ) { da du a u } xp-clear da du 0 fld! a u 1 fld! store-row ;
: xp2 ( da du a u b v -- ) { da du a u b v }
  xp-clear da du 0 fld! a u 1 fld! b v 2 fld! store-row ;
: xp3 ( da du a u b v c w -- ) { da du a u b v c w }
  xp-clear da du 0 fld! a u 1 fld! b v 2 fld! c w 3 fld! store-row ;

\ ---- 性質の並び: [綴り 名前 値 値の有無] ----
7 cells constant XTSZ
16384 constant XTMAX
XTMAX XTSZ * lazy eat-tab
variable eat-n
: eat-ent ( i -- e ) XTSZ * eat-tab + ;
: eat-tok ( i -- a u ) eat-ent s@ ;
: eat-key ( i -- a u ) eat-ent 2 cells + s@ ;
: eat-val ( i -- a u ) eat-ent 4 cells + s@ ;
: eat-val? ( i -- f ) eat-ent 6 cells + @ ;
: eat-unq ( a u -- a' u' ) { a u }                 \ 値全体を囲む " を外す
  u 2 >= if
    a c@ 34 =  a u 1- + c@ 34 = and if a 1+ to a  u 2 - to u then
  then
  a u ;
: eat-add ( a u -- ) { a u }
  eat-n @ XTMAX >= abort" too many attributes"
  eat-n @ eat-ent { e }
  a u 61 find-ch { q }
  a u e s!
  a q slower e 2 cells + s!
  q u < if
    a q 1+ + u q - 1- eat-unq e 4 cells + s!  true e 6 cells + !
  else
    0 0 e 4 cells + s!  false e 6 cells + !
  then
  1 eat-n +! ;
: eat-end ( a u k -- k' ) { a u k } false { q }    \ 語の終わり (" の中の空白では切らない)
  begin k u < if q a k + c@ spc? 0= or else false then while
    a k + c@ 34 = if q 0= to q then
    k 1+ to k
  repeat
  k ;
: eat-read ( a u -- ) { a u } 0 0 { k st }
  begin
    begin k u < if a k + c@ spc? else false then while k 1+ to k repeat
    k u <
  while
    k to st
    a u k eat-end to k
    a st + k st - eat-add
  repeat ;
: eat-read-from ( n -- ) { n }  0 eat-n !  6 n ?do i xf eat-read loop ;
: eat-is? ( i a u -- f ) rot eat-key str=cs ;       \ 名前が a u か
: eat-eq? ( i a u -- f ) { i a u } i eat-val? i a u eat-is? and ;
: eat-flag? ( i a u -- f ) { i a u } i eat-val? 0= i a u eat-is? and ;
: eat-find ( a u -- i | -1 ) { a u } -1 { r }      \ `名前=値` の最後のもの
  eat-n @ 0 ?do i a u eat-eq? if i to r then loop r ;
: eat-given? ( a u -- f ) eat-find 0>= ;
: eat-get ( a u -- va vu ) eat-find { r } r 0< if 0 0 else r eat-val then ;
: eat-any-flag? ( a u -- f ) { a u } false { r }
  eat-n @ 0 ?do i a u eat-flag? if true to r then loop r ;
: eat-bad ( i da du -- ) { i da du } s" .elf" da du i eat-tok xp2 ;
: eat-word? ( i la lu -- f ) { i la lu } i eat-key { ka ku }
  ku 0= if false else ka ku la lu word-in? then ;
\ `値` を最初のカンマで 2 つに分けて `.elf<名前>::<f1>::<前>::<後ろ>` を書く
: xp-pair ( da du fa fu va vu -- ) { da du fa fu va vu }
  va vu 44 find-ch { c }
  c vu < if da du fa fu va c va c 1+ + vu c - 1- xp3 else da du fa fu va vu 0 0 xp3 then ;
: eat-digit ( i pa pu -- n ) { i pa pu } i eat-key { ka ku } 0 { n }   \ data4 / diff8 の数字 (無ければ 0)
  ku 5 = if
    ka 4 pa pu str=cs if ka 4 + c@ 49 57 within if ka 4 + c@ 48 - to n then then
  then n ;

\ ---- .elf ----
create xd-tab 18 cells allot                      \ 幅 -> data= の型の綴り
: xd! ( a u w -- ) 2* cells xd-tab + s! ;
: xd@ ( w -- a u ) 2* cells xd-tab + s@ ;
: eat-commas ( i -- n ) eat-val { a u } 0 { n } u 0 ?do a i + c@ 44 = if n 1+ to n then loop n ;
: xp-width ( a u w -- ) { a u w } s" .elf::data" w n>s sdup a u xp2  a u w xd! ;
: xp-data ( i -- ) eat-val { a u } 1 { w } 0 { c }
  begin
    a u 44 find-ch to c
    c 0> if a c w xp-width then
    c u <
  while
    a c 1+ + to a  u c - 1- to u  w 2* to w
  repeat ;
variable xe-done
: xe-try ( f -- f' ) xe-done @ 0= and dup if true xe-done ! then ;   \ まだ当たっていなければ採る
: xe-machine1 ( i -- ) { i }
  false xe-done !
  i s" machine" eat-eq? xe-try if s" .elf::machine" i eat-val s" name" eat-get xp2 then
  i s" name" eat-eq? s" machine" eat-given? and xe-try drop
  i eat-val? i s" class rela builtin pcguess relax unit rinfo extern dwarf" eat-word? and xe-try if
    s" .elf::" i eat-key sconcat i eat-val xp1 then
  i eat-val? i s" type flags version entry osabi abiversion" eat-word? and xe-try if
    s" .elf::header" i eat-key i eat-val xp2 then
  i s" data" eat-eq? if i eat-commas 3 <= else false then xe-try if i xp-data then
  i s" data" eat-digit { w }
  i eat-val? w 0> and xe-try if i eat-val w xp-width then
  i s" diff" eat-digit to w
  i eat-val? w 0> and xe-try if s" .elf::diff" w n>s sdup i eat-val xp-pair then
  xe-done @ 0= if i s" .elf" eat-bad then ;
: xe-default ( ta tu -- ) { ta tu }
  tu 0= if exit then
  ta tu s" 0" str=cs if exit then
  s" extern" eat-given? 0= if s" .elf::extern" ta tu xp1 then
  s" dwarf" eat-given? 0= if s" .elf::dwarf" ta tu xp1 then ;
: xe-machine ( -- )
  9 0 do 0 0 i xd! loop
  1 eat-read-from
  eat-n @ 0 ?do i xe-machine1 loop
  \ class= と同じ行にその幅のデータの型があれば、外部参照と DWARF の既定の型にもなる
  s" class" eat-get { ca cu }
  ca cu s" 32" str=cs if 4 xd@ xe-default then
  ca cu s" 64" str=cs if 8 xd@ xe-default then ;

\ ---- .elftype ----
: xe-type1 ( i n -- ) { i n }
  false xe-done !
  i s" resolve" eat-flag? xe-try if s" .elftype::resolve" 1 xf xp1 then
  i s" anchor" eat-flag? xe-try if s" .elftype::anchor" 1 xf xp1 then
  i s" pc" eat-flag? n 2 > and xe-try drop
  i eat-val? i s" encode diff extra" eat-word? and xe-try if
    s" .elftype::" i eat-key sconcat 1 xf i eat-val xp-pair then
  i s" unaligned" eat-eq? xe-try if s" .elftype::unaligned" 1 xf i eat-val xp2 then
  i s" mask" eat-eq? xe-try drop
  i eat-val? i s" offset shift bias" eat-word? and s" mask" eat-given? and xe-try drop
  xe-done @ 0= if i s" .elftype" eat-bad then ;
: xe-type ( n -- ) { n }
  n eat-read-from
  n 2 > if
    xp-clear
    s" .elftype" 0 fld!  1 xf 1 fld!  2 xf 2 fld!
    n 3 > if 3 xf 3 fld! then
    n 4 > if 4 xf 4 fld! then
    s" pc" eat-any-flag? if s" 1" 4 fld! then
    store-row
  then
  s" mask" eat-given? if
    xp-clear
    s" .elftype::mask" 0 fld!  1 xf 1 fld!  s" mask" eat-get 2 fld!
    s" offset" eat-get 3 fld!  s" shift" eat-get 4 fld!  s" bias" eat-get 5 fld!
    store-row
  then
  eat-n @ 0 ?do i n xe-type1 loop ;

\ ---- .elfsection ----
: xe-sec1 ( ka ku k n -- ) { ka ku k n }          \ 欄 k: 名前=値 があればそれ、無ければ書いた欄
  ka ku eat-given? if ka ku eat-get k fld! else
    k n < if k xf k fld! then
  then ;
: xe-section ( n -- ) { n }
  n eat-read-from
  xp-clear
  s" .elfsection" 0 fld!  1 xf 1 fld!
  s" flags" 2 n xe-sec1  s" type" 3 n xe-sec1  s" align" 4 n xe-sec1  s" entsize" 5 n xe-sec1
  2 fld@ nip 3 fld@ nip or 4 fld@ nip or 5 fld@ nip or if store-row then
  s" link" eat-given? s" info" eat-given? or if
    s" .elfsection::link" 1 xf s" link" eat-get s" info" eat-get xp3 then
  eat-n @ 0 ?do
    i eat-val? i s" flags type align entsize link info" eat-word? and 0= if i s" .elfsection" eat-bad then
  loop ;

\ ---- .elfcfi ----
: xe-reg ( -- )
  2 eat-read-from
  eat-n @ 0 ?do
    i eat-val? if s" .elfcfi::reg" i eat-key i eat-val xp2 else i s" .elfcfi" eat-bad then
  loop ;

: xe-field ( -- n ) 6 { n }                       \ 性質の並びが始まる欄 (無ければ 6)
  6 2 do
    n 6 = if
      i xf lstrip { a u }
      u 0> if a c@ dup lowc? swap capc? or if i to n then then
    then
  loop n ;
: xv-level ( a u -- n ) { a u }                    \ 1〜255 の 10 進 (先頭に 0 の無い数)。だめなら 0
  u 0= u 3 > or if 0 exit then
  a c@ 48 = if 0 exit then
  0 u 0 ?do
    a i + c@ 48 58 within if 10 * a i + c@ 48 - + else drop 1000 leave then
  loop
  dup 255 > if drop 0 then ;
\ 古い宣言の名前か。パターンファイルに書くと、知らない宣言として誤りになる (表に無い名前の行はふつうのパターンになる)
: old-decl? ( da du -- f ) { da du }
  du 0= if false exit then
  \ いまは .elf・.elftype・.elfsection・.elfcfi の性質で書く
  da du s" .elfmachine .elfclass .elfrela .elfwidth .elfextern .elfdwarf .elfheader .elfpcguess .elfrelax .elfbuiltin .elfrinfo" word-in? if true exit then
  da du s" .elfunit .elffield .elfanchor .elfresolve .elfextra .elfdiff .elfencode .elfunaligned .elflink .elfcfiinit .elfcfireg" word-in? if true exit then
  \ いまは .vliw の slots=・format=・reloc=・nest= で書く
  da du s" .vliwlayout .vliwreloc .vliwsub" word-in? if true exit then
  du 9 < if false exit then
  da 8 s" .vliwsub" str=cs 0= if false exit then
  da 8 + du 8 - xv-level 2 >= ;
: xp-junk ( k0 n -- a u ) { k0 n }                 \ 欄 k0..n-1 の空でない最初の綴り (無ければ 0 0)
  0 0 { a u }
  n k0 > if n k0 ?do u 0= if i xf trim to u to a then loop then
  a u ;

\ ---- .vliw ----
\ `.vliw::<名前>=<値> ...` を束の大きさ (.vliw)・欄 (slots=)・入れ子 (nest=1〜)・リロケーション
\ (reloc=) の内部の行に開く。axx.py の _vliw_expand_row() と同じ規則である。
: eat-get-or ( ka ku da du -- va vu ) { ka ku da du } ka ku eat-find { r } r 0< if da du else r eat-val then ;
: xv-keys ( -- a u )
  s" nest" eat-given? if s" nest bits insn template slots func" exit then
  s" format" eat-given? if s" format bits template slots" exit then
  s" bits insn template side nop mode first slots reloc pc reltype" ;
: xv-check ( lv -- ) { lv }
  eat-n @ 0 ?do
    i eat-val? i xv-keys eat-word? and { ok }
    i s" nest" eat-is? lv 0= and if false to ok then
    i s" pc reltype" eat-word? s" reloc" eat-get nip 0= and if false to ok then
    ok 0= if i s" .vliw" eat-bad then
  loop ;
: xv-nest ( lv -- ) { lv }
  lv 0= if exit then
  xp-clear
  s" .vliw::nest=" lv n>s sconcat 0 fld!
  s" bits" eat-get 1 fld!  s" insn" eat-get 2 fld!  s" template" s" 0" eat-get-or 3 fld!
  s" slots" eat-get 4 fld!  s" func" eat-get 5 fld!
  store-row ;
: xv-format ( -- )
  xp-clear
  s" .vliw::slots" 0 fld!  s" template" s" 0" eat-get-or 1 fld!  s" slots" eat-get 2 fld!
  s" format" eat-get 3 fld!  s" bits" eat-get 4 fld!
  store-row ;
: xv-nop ( -- a u )                                 \ 引用符は「命令で埋める」の印なので残す
  s" nop" eat-find { r }
  r 0< if s" 0" else r eat-tok { ta tu } ta 4 + tu 4 - then ;
: xv-main? ( -- f )                                 \ 束の大きさの行を出すか
  eat-n @ 0=
  s" bits" eat-given? or  s" insn" eat-given? or  s" nop" eat-given? or  s" mode" eat-given? or
  s" first" eat-given? or  s" side" eat-given? or
  s" template" eat-given? s" slots" eat-given? 0= and or ;
: xv-main ( -- )
  xp-clear
  s" .vliw" 0 fld!  s" bits" eat-get 1 fld!  s" insn" eat-get 2 fld!
  s" slots" eat-given? if s" 0" else s" template" s" 0" eat-get-or then 3 fld!
  xv-nop 4 fld!
  s" mode" s" fixed" eat-get-or s" ," sconcat s" first" s" high" eat-get-or sconcat
  s" ," sconcat s" side" s" right" eat-get-or sconcat 5 fld!
  store-row ;
: xe-vliw ( -- )
  1 eat-read-from
  s" nest" eat-given? if s" nest" eat-get xv-level else 1 then { lv }
  lv xv-check
  s" nest" eat-given? if lv xv-nest exit then
  s" format" eat-given? if xv-format exit then
  xv-main? if xv-main then
  s" slots" eat-given? if s" .vliw::slots" s" template" s" 0" eat-get-or s" slots" eat-get xp2 then
  s" reloc" eat-given? if s" .vliw::reloc" s" reloc" eat-get s" pc" eat-get s" reltype" eat-get xp3 then ;

\ ---- .epic ----
\ 索引の名前 (`.epic::<名前>=<索引>,...`) -> 値 (番地 長さ)。axx.py の _epic_subst()・_epic_expand_row() と同じ。
2 lazy-om xn-names
lazy-sb xn-b
variable xn-depth
: xn-word? ( c -- f ) { c } c capc? c lowc? or c 48 58 within or c 95 = or ;
: xn-len ( a u k -- n ) { a u k }                   \ k から始まる名前の長さ (無ければ 0)
  a k + c@ capc? 0= if 0 exit then
  k 0> if
    a k + 1- c@ { p }
    p xn-word? p 35 = or p 36 = or p 64 = or p 33 = or p 46 = or p 39 = or if 0 exit then
  then
  k { e }
  begin e u < if a e + c@ xn-word? else false then while e 1+ to e repeat
  e k - ;
: xn-add ( a u -- ) { a u }                         \ 名前 1 つを値で足す
  a u xn-names om-find { s }
  s 0= if a u xn-b sb+ exit then
  xn-depth @ 0= if s" {" xn-b sb+ then
  s s@ xn-b sb+
  xn-depth @ 0= if s" }" xn-b sb+ then ;
: xn-subst ( a u depth -- a' u' ) xn-depth ! { a u }
  xn-b sb-clear
  0 { k }
  begin k u < while
    a u k xn-len { l }
    l if a k + l xn-add  k l + to k else
      a k + c@ 123 = if 1 xn-depth +! then
      a k + c@ 125 = if -1 xn-depth +! then
      a k + 1 xn-b sb+
      k 1+ to k
    then
  repeat
  xn-b sb$ sdup ;
: xn-def ( i -- ) { i }
  i eat-tok { ta tu }
  tu if ta tu 0 xn-len else 0 then { l }
  l 0> i eat-val nip 0> and  l tu < if ta l + c@ 61 = else false then and if
    i eat-val 1 xn-subst hdup ta l xn-names om-put s!
  else i s" .epic" eat-bad then ;
: xe-epic ( -- )
  1 xf nip 0= if
    2 eat-read-from
    eat-n @ 0 ?do i xn-def loop
    exit
  then
  3 eat-read-from
  eat-n @ 0 ?do
    i eat-val? i s" order format" eat-word? and 0= if i s" .epic" eat-bad then
  loop
  xp-clear
  s" .epic" 0 fld!  1 xf 0 xn-subst 1 fld!  2 xf 2 fld!
  s" order" eat-get 3 fld!  s" format" eat-get 4 fld!
  store-row ;
: store-elf ( -- )
  xf-load
  0 xf { da du }
  da du s" .elf" str=cs if xe-machine exit then
  da du s" .vliw" str=cs if xe-vliw exit then
  da du s" .epic" str=cs if xe-epic exit then
  da du old-decl? if s" .elf" da du 0 0 s" 1" xp3 exit then
  da du s" .elfcfi" str=cs if
    1 xf trim slower { sa su }
    sa su s" init" str=cs if s" .elfcfi::init" 2 xf xp1 exit then
    sa su s" reg" str=cs if xe-reg exit then
  then
  da du s" .elftype" str=cs da du s" .elfsection" str=cs or 1 xf nip 0<> and if
    xe-field { n }
    \ .elftype の幅の後ろと .elfsection の名前の後ろは性質だけ。ほかの欄は誤り
    da du s" .elftype" str=cs if 4 else 2 then n xp-junk { ja ju }
    ju 0> if s" .elf" da du ja ju xp2 exit then
    n 6 < if
      da du s" .elftype" str=cs if n xe-type then
      da du s" .elfsection" str=cs if n xe-section then
      exit
    then
  then
  store-row ;
bind store-elf store-pat-row
