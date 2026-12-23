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
: xp-width ( a u w -- ) { a u w } s" .elfwidth" w n>s sdup a u xp2  a u w xd! ;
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
  i s" machine" eat-eq? xe-try if s" .elfmachine" i eat-val s" name" eat-get xp2 then
  i s" name" eat-eq? s" machine" eat-given? and xe-try drop
  i eat-val? i s" class rela builtin pcguess relax unit rinfo extern dwarf" eat-word? and xe-try if
    s" .elf" i eat-key sconcat i eat-val xp1 then
  i eat-val? i s" type flags version entry osabi abiversion" eat-word? and xe-try if
    s" .elfheader" i eat-key i eat-val xp2 then
  i s" data" eat-eq? if i eat-commas 3 <= else false then xe-try if i xp-data then
  i s" data" eat-digit { w }
  i eat-val? w 0> and xe-try if i eat-val w xp-width then
  i s" diff" eat-digit to w
  i eat-val? w 0> and xe-try if s" .elfdiff" w n>s sdup i eat-val xp-pair then
  xe-done @ 0= if i s" .elf" eat-bad then ;
: xe-default ( ta tu -- ) { ta tu }
  tu 0= if exit then
  ta tu s" 0" str=cs if exit then
  s" extern" eat-given? 0= if s" .elfextern" ta tu xp1 then
  s" dwarf" eat-given? 0= if s" .elfdwarf" ta tu xp1 then ;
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
  i s" resolve" eat-flag? xe-try if s" .elfresolve" 1 xf xp1 then
  i s" anchor" eat-flag? xe-try if s" .elfanchor" 1 xf xp1 then
  i s" pc" eat-flag? n 2 > and xe-try drop
  i eat-val? i s" encode diff extra" eat-word? and xe-try if
    s" .elf" i eat-key sconcat 1 xf i eat-val xp-pair then
  i s" unaligned" eat-eq? xe-try if s" .elfunaligned" 1 xf i eat-val xp2 then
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
    s" .elffield" 0 fld!  1 xf 1 fld!  s" mask" eat-get 2 fld!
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
    s" .elflink" 1 xf s" link" eat-get s" info" eat-get xp3 then
  eat-n @ 0 ?do
    i eat-val? i s" flags type align entsize link info" eat-word? and 0= if i s" .elfsection" eat-bad then
  loop ;

\ ---- .elfcfi ----
: xe-reg ( -- )
  2 eat-read-from
  eat-n @ 0 ?do
    i eat-val? if s" .elfcfireg" i eat-key i eat-val xp2 else i s" .elfcfi" eat-bad then
  loop ;

: xe-field ( -- n ) 6 { n }                       \ 性質の並びが始まる欄 (無ければ 6)
  6 2 do
    n 6 = if
      i xf lstrip { a u }
      u 0> if a c@ dup lowc? swap capc? or if i to n then then
    then
  loop n ;
: xp-removed? ( da du -- ha hu ) { da du }          \ もう書けない宣言の代わりの書き方 (無ければ 0 0)
  da du s" .elfmachine" str=cs if s" .elf::machine=" exit then
  da du s" .elfclass" str=cs if s" .elf::class=" exit then
  da du s" .elfrela" str=cs if s" .elf::rela=" exit then
  da du s" .elfwidth" str=cs if s" .elf::data=" exit then
  da du s" .elfextern" str=cs if s" .elf::extern=" exit then
  da du s" .elfdwarf" str=cs if s" .elf::dwarf=" exit then
  da du s" .elfheader" str=cs if s" .elf::flags=" exit then
  da du s" .elfpcguess" str=cs if s" .elf::pcguess=" exit then
  da du s" .elfrelax" str=cs if s" .elf::relax=" exit then
  da du s" .elfbuiltin" str=cs if s" .elf::builtin=" exit then
  da du s" .elfrinfo" str=cs if s" .elf::rinfo=" exit then
  da du s" .elfunit" str=cs if s" .elf::unit=" exit then
  da du s" .elffield" str=cs if s" .elftype::<type>::mask=" exit then
  da du s" .elfanchor" str=cs if s" .elftype::<type>::anchor" exit then
  da du s" .elfresolve" str=cs if s" .elftype::<type>::resolve" exit then
  da du s" .elfextra" str=cs if s" .elftype::<type>::extra=" exit then
  da du s" .elfdiff" str=cs if s" .elftype::<type>::diff=" exit then
  da du s" .elfencode" str=cs if s" .elftype::<type>::encode=" exit then
  da du s" .elfunaligned" str=cs if s" .elftype::<type>::unaligned=" exit then
  da du s" .elflink" str=cs if s" .elfsection::<name>::link=" exit then
  da du s" .elfcfiinit" str=cs if s" .elfcfi::init::" exit then
  da du s" .elfcfireg" str=cs if s" .elfcfi::reg::" exit then
  0 0 ;
: xp-old ( da du ha hu -- ) { da du ha hu } s" .elf" da du ha hu s" 1" xp3 ;
: xp-num? ( k -- f ) xf lstrip nip 0> ;
: xp-secnum? ( n -- f ) { n } false { r } n 2 ?do i xp-num? if true to r then loop r ;
: store-elf ( -- )
  xf-load
  0 xf { da du }
  da du s" .elf" str=cs if xe-machine exit then
  da du xp-removed? { ha hu }
  hu 0> if da du ha hu xp-old exit then
  da du s" .elfcfi" str=cs if
    1 xf trim slower { sa su }
    sa su s" init" str=cs if s" .elfcfiinit" 2 xf xp1 exit then
    sa su s" reg" str=cs if xe-reg exit then
  then
  da du s" .elftype" str=cs da du s" .elfsection" str=cs or 1 xf nip 0<> and if
    xe-field { n }
    \ 数の欄だけの書き方も、もう書けない
    da du s" .elftype" str=cs n 4 > and 4 xp-num? and if da du s" pc" xp-old exit then
    da du s" .elfsection" str=cs n xp-secnum? and if da du s" flags= type= align= entsize=" xp-old exit then
    n 6 < if
      da du s" .elftype" str=cs if n xe-type then
      da du s" .elfsection" str=cs if n xe-section then
      exit
    then
  then
  store-row ;
bind store-elf store-pat-row
