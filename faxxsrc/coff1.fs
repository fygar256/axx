\ coff1.fs -- COFF の宣言 (.coff・.cofftype・.coffsection・.coffsymbol) を読む。axx.py の coff_processing()・
\ cofftype_processing()・_coffsection_put()・_coffsymbol_put()、caxx.c の dir_coff() などと同じ規則である。

decimal

\ 行の表は 名前 -> [中身][書いた綴り a u]。パターンファイルの宣言は行を読むたびに通るので、綴りが同じなら何もしない
2 lazy-om co-decl                           \ .coff: 性質 -> 数か (a u)
3 lazy-om co-types                          \ .cofftype: 型の名前 -> 記録 (CT-*)
3 lazy-om co-secs   3 lazy-om co-secs-src   \ .coffsection: 名前 -> 性質の表。パターンファイルとソース
3 lazy-om co-syms   3 lazy-om co-syms-src   \ .coffsymbol
3 lazy-om co-secs-bi                        \ 組み込みの行 (co-builtin-rows)

: co-same? ( ka ku ta tu om -- f ) { ka ku ta tu om }
  ka ku om om-find { sl }
  sl if sl cell+ dstr@ ta tu str=cs else false then ;
: co-store ( v ka ku ta tu om -- ) { v ka ku ta tu om }
  ka ku om om-put { sl }  v sl !
  ta tu intern { ia iu }  ia sl cell+ !  iu sl 2 cells + ! ;

variable co-at                              \ 組み立てている行の性質の表
: co-n! ( n ka ku -- ) co-at @ om-put ! ;
: co-s! ( a u ka ku -- ) { a u ka ku }
  a u intern { ia iu }
  ka ku co-at @ om-put { sl }  ia sl !  iu sl cell+ ! ;

: co-eat ( a u -- ) 0 eat-n ! eat-read ;
: co-mb ( da du -- ) mb-reset s"  error - " mb+ mb+ s" : " mb+ ;
: co-bad ( ix da du -- ) { ix da du }
  da du co-mb s" unknown or misplaced attribute '" mb+ ix eat-tok mb+ s" '." mb+ mb-get diag-e ;
\ 数の性質を読む (整列は 2 の冪)
: co-num ( ix da du lo hi -- n ok ) { ix da du lo hi }
  ix eat-val  da du s"  " sconcat ix eat-key sconcat  lo hi elf-num { n ok }
  ok 0= if 0 false exit then
  ix s" align filealign" eat-word?  n n 1- and 0<> and if
    da du co-mb s" alignment must be a power of two up to 8192, got '" mb+ n mb-n s" '." mb+ mb-get diag-e
    0 false exit
  then
  n true ;
: co-val? ( ix -- f ) { ix } ix eat-val? if ix eat-val nip 0> else false then ;   \ 空でない値があるか

\ ---- .coff ----
: co-range ( ix -- lo hi true | false ) { ix }
  ix s" machine flags" eat-word? if 0 65535 true exit then
  ix s" time" eat-word? if 0 4294967295 true exit then
  ix s" align filealign" eat-word? if 1 8192 true exit then
  ix s" builtin bigobj aligncomm" eat-word? if 0 1 true exit then
  ix s" weak" eat-word? if 1 4 true exit then
  false ;
: co-endian? ( ix -- f ) { ix }
  ix s" endian" eat-is? 0= if false exit then
  ix eat-val slower { va vu }
  va vu s" little" str=cs va vu s" big" str=cs or ;
: co-attr-n ( ix lo hi -- ) { ix lo hi }
  ix s" .coff" lo hi co-num { n ok }
  ok 0= if exit then
  ix eat-key co-decl om-find { sl }
  sl if sl @ n = if exit then then
  n ix eat-key co-decl om-put !  elf-gen+ ;
\ 16 進 2 桁のバイトと (br なら) 4 バイトの `{...}` の並びか
: co-hex-len ( a u br -- n ) { a u br }           \ 先頭の 1 つの長さ (読めなければ 0)
  a c@ 123 = br and if
    1 { k }
    begin k u < if a k + c@ dup 123 <> swap 125 <> and else false then while k 1+ to k repeat
    k 1 > k u < and if a k + c@ 125 = if k 1+ exit then then
    0 exit
  then
  u 2 < if 0 exit then
  a c@ xdig? a 1+ c@ xdig? and if 2 exit then
  0 ;
: co-hex? ( a u br -- f ) { a u br }
  begin u 0> while
    a u br co-hex-len { n }
    n 0= if false exit then
    a n + to a  u n - to u
  repeat
  true ;
\ その綴りを、`{...}` の中のほかは小文字にしたもの
: co-hex-low ( a u -- a' u' ) { a u }
  u 1+ ar-alloc { d }  a d u move
  false { br }
  u 0 ?do
    d i + c@ { ch }
    ch 123 = if true to br then
    ch 125 = if false to br then
    br 0= ch 65 >= and ch 90 <= and if ch 32 + d i + c! then
  loop
  d u ;
: co-bad-hex ( va vu da du ka ku -- ) { va vu da du ka ku }
  da du co-mb ka ku mb+ s"  must be pairs of hexadecimal digits, got '" mb+ va vu mb+ s" '." mb+ mb-get diag-e ;
: co-attr1 ( ix -- ) { ix }
  ix eat-val? if
    ix co-range if { lo hi } ix lo hi co-attr-n exit then
  then
  ix co-val? ix s" opthdr" eat-is? and if
    ix eat-val { ha hu }
    ha hu false co-hex? 0= if ha hu s" .coff" s" opthdr" co-bad-hex exit then
    ha hu co-hex-low  ix eat-key co-decl om-put  dstr exit
  then
  ix co-val?  ix s" prefix secrel file weakname" eat-word?  ix co-endian? or and 0= if ix s" .coff" co-bad exit then
  ix eat-val { va vu }
  ix s" secrel endian" eat-word? if va vu slower to vu to va then
  va vu  ix eat-key co-decl om-put  dstr ;
: de-coff ( row -- ) { r }
  0 eat-n !
  6 1 do r i rf eat-read loop
  eat-n @ 0 ?do i co-attr1 loop ;

: co-n@ ( ka ku def -- n ) { ka ku def } ka ku co-decl om-find { sl } sl if sl @ else def then ;
: co-s@ ( ka ku -- a u ) co-decl om-find { sl } sl if sl dstr@ else s" " then ;
: co-has? ( ka ku -- f ) co-decl om-find 0<> ;

\ ---- .cofftype ----
0 constant CT-NUM   1 constant CT-WIDTH  2 constant CT-ADD   3 constant CT-MASK  4 constant CT-SHIFT
5 constant CT-ENC   7 constant CT-NOADD  8 constant CT-PAIR  9 constant CT-PFN  11 constant CT-INDEX
12 constant CT-OFF                                \ 再配置の位置の欄を、値を書く欄の位置からずらす数
13 constant CTSZ
: ct@ ( rec k -- n ) cells + @ ;
: ct! ( n rec k -- ) cells + ! ;
: ct-s@ ( rec k -- a u ) cells + dstr@ ;
: ct-s! ( a u rec k -- ) { a u rec k } a u intern { ia iu } ia rec k ct! iu rec k 1+ ct! ;
: co-type-range ( ix mk -- k lo hi true | false ) { ix mk }
  ix s" width" eat-word? if CT-WIDTH 1 8 true exit then
  ix s" add" eat-word? if CT-ADD -2147483647 2147483647 true exit then
  ix s" offset" eat-word? if CT-OFF -2147483647 2147483647 true exit then
  ix s" mask" eat-word? if CT-MASK 1 -1 true exit then
  ix s" shift" eat-word? mk and if CT-SHIFT 0 63 true exit then
  false ;
: co-type-pair ( ix rec -- ok ) { ix rec }
  ix eat-val { va vu }
  va vu 44 find-ch { c }
  va c s" .cofftype pair" 0 65535 elf-num { n ok }
  n rec CT-PAIR ct!
  c vu < if va c 1+ + vu c - 1- rec CT-PFN ct-s! then
  ok ;
: co-type-attr ( ix rec xf mk -- ok ) { ix rec ixf mk }
  ix s" index" eat-flag? if true rec CT-INDEX ct! true exit then
  ix s" noadd" eat-flag? ixf 0= and if true rec CT-NOADD ct! true exit then
  ix co-val? ix s" encode" eat-is? and if ix eat-val rec CT-ENC ct-s! true exit then
  ix co-val? ix s" pair" eat-is? and ixf 0= and if ix rec co-type-pair exit then
  ix eat-val?  ix s" offset" eat-is? ixf and 0= and if
    ix mk co-type-range if
      { k lo hi }
      ix s" .cofftype" lo hi co-num { n ok }
      n rec k ct!
      ok exit
    then
  then
  ix s" .cofftype" co-bad false ;
: de-cofftype ( row -- ) { r }
  r 1 rf strip-st slower { na nu }
  nu 0= if s"  error - .cofftype: type name is not specified." diag-e exit then
  r 2 rf strip-st { va vu }
  vu 0= if s" .cofftype" co-mb s" type number is not specified ('" mb+ na nu mb+ s" ')." mb+ mb-get diag-e exit then
  va vu s"  " sconcat r 3 rf sconcat { ta tu }
  na nu ta tu co-types co-same? if exit then
  va vu s" .cofftype" 0 65535 elf-num { n ok }
  ok 0= if exit then
  CTSZ cells allocate throw { rec }  rec CTSZ cells erase
  n rec CT-NUM ct!  -1 rec CT-PAIR ct!
  r 3 rf co-eat
  s" index" eat-any-flag? { ixf }  s" mask" eat-given? { mk }
  eat-n @ 0 ?do i rec ixf mk co-type-attr 0= if unloop exit then loop
  rec na nu ta tu co-types co-store  elf-gen+ ;

\ ---- .coffsection ----
: co-select ( a u -- n ) { a u }                  \ 選び方の番号 (無ければ 0)
  a u s" noduplicates" str=cs if 1 exit then
  a u s" any" str=cs if 2 exit then
  a u s" same_size" str=cs if 3 exit then
  a u s" exact" str=cs if 4 exit then
  a u s" largest" str=cs if 6 exit then
  a u s" newest" str=cs if 7 exit then
  0 ;
: co-sec-attr ( ix cm -- ok ) { ix cm }
  ix eat-val? ix s" flags set clear align vaddr vsize checksum symclass" eat-word? and if
    0 4294967295 { lo hi }
    ix s" align" eat-is? if 8192 to hi then
    ix s" symclass" eat-is? if 255 to hi then
    ix s" .coffsection" lo hi co-num { n ok }
    ok if n ix eat-key co-n! then
    ok exit
  then
  ix co-val? { ne }
  ix s" select" eat-is? ne and cm and if
    ix eat-val slower co-select { n }
    n if n ix eat-key co-n! true exit then
    ix s" .coffsection" co-bad false exit
  then
  ix s" comdat name" eat-word?  ix s" assoc" eat-is? cm 0= and or  ne and 0= if
    ix s" .coffsection" co-bad false exit
  then
  ix eat-val ix eat-key co-s! true ;
: co-sec-put ( na nu ta tu om -- ) { na nu ta tu om }
  na nu slower to nu to na
  nu 0= if s"  error - .coffsection: section name is not specified." diag-e exit then
  na nu ta tu om co-same? if exit then
  ta tu co-eat
  false { cm }
  eat-n @ 0 ?do i co-val? i s" comdat" eat-is? and if true to cm then loop
  2 om-new co-at !
  eat-n @ 0 ?do i cm co-sec-attr 0= if unloop exit then loop
  co-at @ na nu ta tu om co-store ;

\ 組み込みの行。整列は、表の形で連結されるセクションに詰め物を入れないため
: co-builtin-rows ( -- om )
  co-secs-bi om-count 0= if
    s" .drectve" s" flags=0xa00 align=1" co-secs-bi co-sec-put
    s" .debug*" s" set=0x02000000 align=1" co-secs-bi co-sec-put
    s" .idata*" s" set=0x80000000 align=4" co-secs-bi co-sec-put
    s" .tls*" s" set=0x80000000" co-secs-bi co-sec-put
    s" .pdata*" s" align=4" co-secs-bi co-sec-put
    s" .xdata*" s" align=4" co-secs-bi co-sec-put
    s" .crt$*" s" align=8" co-secs-bi co-sec-put
  then
  co-secs-bi ;

\ ---- .coffsymbol ----
: co-sym-range ( ix hv -- lo hi true | false ) { ix hv }
  ix s" class" eat-word? if 0 255 true exit then
  ix s" type" eat-word? if 0 65535 true exit then
  ix s" section" eat-word? hv and if -2 0 true exit then
  ix s" weak" eat-word? hv 0= and if 1 4 true exit then
  ix s" omit" eat-word? hv 0= and if 0 1 true exit then
  false ;
: co-sym-attr ( ix hv -- ok ) { ix hv }
  ix eat-val? if
    ix hv co-sym-range if
      { lo hi }
      ix s" .coffsymbol" lo hi co-num { n ok }
      ok if n ix eat-key co-n! then
      ok exit
    then
  then
  ix co-val? { ne }
  ix s" aux" eat-is? ne and if
    ix eat-val { va vu }
    va vu true co-hex? if va vu co-hex-low ix eat-key co-s! true exit then
    va vu s" .coffsymbol" s" aux" co-bad-hex
    false exit
  then
  ix s" name" eat-is?  ix s" default" eat-is? hv 0= and  or ne and 0= if ix s" .coffsymbol" co-bad false exit then
  ix eat-val ix eat-key co-s! true ;
\ `= 値` を読み、残りの綴りを返す
: co-sym-value ( ta tu -- ra ru ok ) { ta tu }
  1 { b }
  begin b tu < if ta b + c@ spc? else false then while b 1+ to b repeat
  b { e }
  begin e tu < if ta e + c@ spc? 0= else false then while e 1+ to e repeat
  ta b + e b - s" .coffsymbol" -2147483648 4294967295 elf-num { n ok }
  ok if n s" value" co-n! then
  ta e + tu e - ok ;
: co-sym-put ( na nu ta tu om -- ) { na nu ta tu om }
  nu 0= if s"  error - .coffsymbol: symbol name is not specified." diag-e exit then
  ta tu trim to tu to ta
  tu if na nu ta tu om co-same? if exit then then
  tu 0= if s" .coffsymbol" co-mb s" no attribute is given to '" mb+ na nu mb+ s" '." mb+ mb-get diag-e exit then
  2 om-new co-at !
  ta c@ 61 = { hv }
  ta tu { ra ru }
  hv if
    na nu 1- + c@ 42 = if
      s" .coffsymbol" co-mb s" a value cannot be given to '" mb+ na nu mb+ s" '." mb+ mb-get diag-e exit
    then
    ta tu co-sym-value { ok }
    to ru to ra
    ok 0= if exit then
  then
  ra ru co-eat
  eat-n @ 0 ?do i hv co-sym-attr 0= if unloop exit then loop
  co-at @ na nu ta tu om co-store ;

\ ---- 振り分け ----
: dir-coff-impl ( row -- ) { r }
  r 0 rf slower { ka ku }
  ka ku s" .coff" str=cs if r de-coff exit then
  ka ku s" .cofftype" str=cs if r de-cofftype exit then
  ka ku s" .coffsection" str=cs if r 1 rf strip-st r 2 rf co-secs co-sec-put exit then
  ka ku s" .coffsymbol" str=cs if r 1 rf strip-st r 2 rf co-syms co-sym-put exit then ;
bind dir-coff-impl dir-coff

\ ソースの `.coffsection`・`.coffsymbol`。書き方は同じで、パターンファイルの行に勝つ
: co-src-dir ( a u sym? -- ) { a u sm }
  report? 0= if exit then
  a u trim { ta tu }
  0 { k }
  begin k tu < if ta k + c@ spc? 0= else false then while k 1+ to k repeat
  ta k ta k + tu k -
  sm if co-syms-src co-sym-put else co-secs-src co-sec-put then ;
