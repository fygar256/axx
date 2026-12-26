\ elf4.fs -- .elf* 宣言の登録と検査、--elfdesc、ミニ言語の関数呼び出し

decimal

\ ---- ミニ言語の関数 (encode= / rinfo=) ----
\ 数を返せば ( n true )、だめなら診断して false
: elf-call-func ( dname-a du fname-a fu q1 q2 -- n true | false ) { da du fa fu q1 q2 }
  fa fu mfuncs om-find ?dup 0= if false exit then
  @ { fn }
  0 mia-top !
  2 mi-args { args }
  q1 mi-int args !  q2 mi-int args 1 arg-slot !
  fn args 2 ['] mini-run catch dup X-MINI = if
    2drop 2drop mb-reset s"  error - " mb+ da du mb+ s" : " mb+ merr-buf merr-u @ mb+ mb-get diag-e false exit
  then
  throw
  { ret }
  ret 0= if
    mb-reset s"  error - " mb+ da du mb+ s" : function '" mb+ fa fu mb+ s" ' must return a number." mb+ mb-get diag-e false exit
  then
  ret v-arr? ret v-str? or if
    mb-reset s"  error - " mb+ da du mb+ s" : function '" mb+ fa fu mb+ s" ' must return a number." mb+ mb-get diag-e false exit
  then
  ret v-q q>n true ;

\ ---- 検査 (check_elfdecls) ----
: warn-ut ( t-a t-u dname-a du -- )
  mb-reset s"  warning - " mb+ mb+ s" : unknown relocation type '" mb+ mb+ s" ' for " mb+ mt-name mb+ s" ; ignored." mb+ mb-get diag-w ;
: chk-type ( t-a t-u dname-a du -- ) { ta tu da du }
  ta tu decl-type if drop else ta tu da du warn-ut then ;
: chk-fn ( dname-a du fname-a fu -- ) { da du fa fu }
  fa fu mfuncs om-find ?dup if
    @ mf-np 2 <> if
      mb-reset s"  error - " mb+ da du mb+ s" : function '" mb+ fa fu mb+ s" ' must take 2 arguments." mb+ mb-get diag-e
    then
  else
    mb-reset s"  error - " mb+ da du mb+ s" : no function named '" mb+ fa fu mb+ s" '." mb+ mb-get diag-e
  then ;

: check-elfdecls ( -- )
  o-obj-u @ 0= if exit then
  mach-table
  d-width sort-om-num { wa wn }
  wn 0 ?do wa i cells + @ d-width om-val dstr@ s" .elf data" chk-type loop
  wa free throw
  d-extern-u @ if d-extern-a @ d-extern-u @ s" .elf extern" chk-type then
  d-dwarf-u @ if d-dwarf-a @ d-dwarf-u @ s" .elf dwarf" chk-type then
  d-field om-used 0 ?do i d-field om-live? if i d-field om-key s" .elftype mask" chk-type then loop
  d-extra om-used 0 ?do
    i d-extra om-live? if
      i d-extra om-key s" .elftype extra" chk-type
      i d-extra om-val @ { co }
      co om-used 0 ?do i co om-live? if i co om-key s" .elftype extra" chk-type then loop
    then
  loop
  d-diff sort-om-num { da dn }
  dn 0 ?do
    da i cells + @ d-diff om-val { sl }
    sl dstr@ s" .elf diff" chk-type  sl 2 cells + dstr@ s" .elf diff" chk-type
  loop
  da free throw
  d-diff-t om-used 0 ?do
    i d-diff-t om-live? if
      i d-diff-t om-key s" .elftype diff" chk-type
      i d-diff-t om-val { sl }
      sl dstr@ s" .elftype diff" chk-type  sl 2 cells + dstr@ s" .elftype diff" chk-type
    then
  loop
  d-unaligned om-used 0 ?do
    i d-unaligned om-live? if
      i d-unaligned om-key s" .elftype unaligned" chk-type
      i d-unaligned om-val dstr@ s" .elftype unaligned" chk-type
    then
  loop
  d-encode om-used 0 ?do
    i d-encode om-live? if i d-encode om-key s" .elftype encode" chk-type then
  loop
  d-encode om-used 0 ?do
    i d-encode om-live? if s" .elftype encode" i d-encode om-val dstr@ chk-fn then
  loop
  d-rinfo-u @ if s" .elf rinfo" d-rinfo-a @ d-rinfo-u @ chk-fn then ;

: register-elfdecls-impl ( -- )
  nrows @ 0 ?do
    i rkind @ 30 = if i 0 dir-elf then
  loop
  check-elfdecls ;
bind register-elfdecls-impl register-elfdecls

\ ---- --elfdesc ----
: hexs ( u -- a u ) base @ >r hex 0 <# #s #> r> base ! 2dup slower 2swap 2drop ;
: ou ( a u -- ) type ;
: tname ( rt -- a u ) { rt }
  rt mt-rev@ { na nu }
  nu if na nu slower reloc-named-t if rt = else false then else false then
  if na nu else rt n>s then ;
: dnl ( -- ) 10 emit ;
variable dsep                                    \ 0 なら次の性質は頭の綴り、ほかは空白のあと
variable dlead-a  variable dlead-u
: dlead! ( a u -- ) dlead-u ! dlead-a !  0 dsep ! ;
: dsp ( -- ) dsep @ if s"  " ou then  dsep @ 0= if dlead-a @ dlead-u @ ou then  1 dsep +! ;
: dval ( a u -- ) { a u }                        \ 空白のある値は " で囲む
  a u 32 has-ch? { q }
  q if 34 emit then  a u ou  q if 34 emit then ;
: dnz ( n a u -- ) { n a u } n if a u ou n n>s ou then ;
\ 型 rt の性質を並べる。順は axx.py の elf_desc_text() の attrs()
: desc-at-field ( rt -- ) rtk mt-field om-find { sl }
  sl if
    dsp s" mask=0x" ou sl @ hexs ou
    sl cell+ @ s"  offset=" dnz  sl 2 cells + @ s"  shift=" dnz  sl 3 cells + @ s"  bias=" dnz
  then ;
: desc-at-pair ( rt -- ) rtk mt-diff-t om-find { sl }
  sl if dsp s" diff=" ou sl @ tname ou s" ," ou sl cell+ @ tname ou then ;
: desc-at-extra ( rt -- ) rtk mt-extra om-find { sl }
  sl if
    sl @ { l }
    l ml-n 0 ?do dsp s" extra=" ou l i ml-crt tname ou l i ml-sym if s" ,1" ou then loop
  then ;
: desc-at-encode ( rt -- ) rtk mt-encode om-find { sl }
  sl if dsp s" encode=" ou sl dstr@ ou sl 2 cells + @ if s" ,1" ou then then ;
: desc-attrs ( rt -- ) { rt }
  rt desc-at-field
  rt rtk mt-resolve om-find if dsp s" resolve" ou then
  rt rtk mt-anchor om-find if dsp s" anchor" ou then
  rt rtk mt-unal om-find { sl }
  sl if dsp s" unaligned=" ou sl @ tname ou then
  rt desc-at-pair  rt desc-at-extra  rt desc-at-encode ;
: desc-type1 ( na nu rt -- ) { na nu rt }
  rt mt-bytes@ 0 max { w }
  s" .elftype " ou na nu ou s"  = " ou rt n>s ou
  w if s"  width=" ou w n>s ou then
  s"  " dlead!
  rt mt-pc? if dsp s" pc" ou then
  \ 同じ番号の別名には、幅と PC 相対だけを書く
  rt tname na nu str=cs if rt desc-attrs then
  dnl ;
: desc-types ( -- )
  mt-named om-used 0 ?do
    i mt-named om-live? if i mt-named om-key i mt-named om-val @ desc-type1 then
  loop ;
\ 名前の無い型の性質は番号で書く (番号の小さい順)
1 lazy-om desc-rts
: desc-collect ( om -- ) { om }
  om om-used 0 ?do i om om-live? if i om om-key desc-rts om-put drop then loop ;
: desc-nameless ( -- )
  desc-rts om-clear
  mt-field desc-collect  mt-resolve desc-collect  mt-anchor desc-collect  mt-unal desc-collect
  mt-diff-t desc-collect  mt-extra desc-collect  mt-encode desc-collect
  desc-rts sort-om-num { ar n }
  n 0 ?do
    ar i cells + @ desc-rts om-key sdup { ka ku }
    ka ku parse-int0 drop { rt }
    rt tname ka ku str=cs if
      s" .elftype " ka ku sconcat s"  " sconcat dlead!
      rt desc-attrs
      dsep @ if dnl then
    then
  loop ar free throw ;
: desc-main ( -- )
  s" .elf builtin=0 machine=" ou elf-machine @ n>s ou
  mt-name { na nu }
  na nu mb-reset s" machine " mb+ elf-machine @ mb-n mb-get str=cs 0= nu 0<> and if s"  name=" ou na nu dval then
  s"  class=" ou mt-class@ 2 = 32 and 32 + n>s ou
  s"  rela=" ou mt-rela? 1 and n>s ou
  s"  pcguess=" ou mt-pcg? 1 and n>s ou
  d-relax @ 0>= if s"  relax=" ou d-relax @ n>s ou then
  s"  unit=" ou mt-word-unit? { wu }
  wu if s" word" ou then  wu 0= if s" byte" ou then
  mt-rinfo-u @ if s"  rinfo=" ou mt-rinfo-a @ mt-rinfo-u @ ou then
  dnl
  s" .elf " ou
  9 1 ?do
    i mt-wg@ { rt }
    rt if s" data" ou i n>s ou s" =" ou rt tname ou s"  " ou then
  loop
  s" extern=" ou mt-extern tname ou s"  dwarf=" ou mt-dwarf@ tname ou dnl ;
: desc-diff ( -- )
  mt-diff sort-om-num { ar n }
  s" .elf " dlead!
  n 0 ?do
    ar i cells + @ { ix }
    dsp s" diff" ou ix mt-diff om-key ou s" =" ou ix mt-diff om-val @ tname ou s" ," ou ix mt-diff om-val cell+ @ tname ou
  loop ar free throw
  dsep @ if dnl then ;
: desc-hdr1 ( a u -- ) { a u }
  a u d-hdr om-find { sl }
  sl if dsp a u ou s" =0x" ou sl @ hexs ou then ;
: desc-hdr ( -- )
  s" .elf " dlead!
  s" type" desc-hdr1  s" flags" desc-hdr1  s" version" desc-hdr1
  s" entry" desc-hdr1  s" osabi" desc-hdr1  s" abiversion" desc-hdr1
  dsep @ if dnl then ;
: desc-cfi ( -- )
  d-cfi? @ if
    s" .elfcfi ra=" ou d-cfi-ra @ n>s ou s"  code=" ou d-cfi-ca @ n>s ou s"  data=" ou d-cfi-da @ n>s ou
    d-cfi-pad @ if s"  pad=" ou d-cfi-pad @ n>s ou then dnl
  then
  d-cfiinit om-used 0 ?do i d-cfiinit om-live? if s" .elfcfi init " ou i d-cfiinit om-key ou dnl then loop
  d-cfireg sort-om { ar n }
  s" .elfcfi reg " dlead!
  n 0 ?do
    ar i cells + @ { ix }
    dsp ix d-cfireg om-key ou s" =" ou ix d-cfireg om-val @ n>s ou
  loop ar free throw
  dsep @ if dnl then ;
\ セクションの属性と結び (link= / info=) を、名前の順に 1 行ずつ
1 lazy-om desc-sns
: desc-snames ( om -- ) { om }
  om om-used 0 ?do i om om-live? if i om om-key desc-sns om-put drop then loop ;
: desc-opt ( n a u -- ) { n a u } n 0>= if a u ou n n>s ou then ;
: desc-sec1 ( na nu -- ) { na nu }
  s" .elfsection " na nu sconcat s"  " sconcat dlead!
  na nu d-sec om-find { sl }
  sl if
    dsp s" flags=0x" ou sl @ hexs ou
    sl cell+ @ s"  type=" desc-opt  sl 2 cells + @ s"  align=" desc-opt  sl 3 cells + @ s"  entsize=" desc-opt
  then
  na nu d-link om-find { lk }
  lk if
    dsp s" link=" ou lk dstr@ dval
    lk 2 cells + dstr@ { ia iu }
    iu if s"  info=" ou ia iu dval then
  then
  dnl ;
: desc-sec ( -- )
  desc-sns om-clear  d-sec desc-snames  d-link desc-snames
  desc-sns sort-om { ar n }
  n 0 ?do ar i cells + @ desc-sns om-key desc-sec1 loop
  ar free throw ;
: desc-group ( -- )
  d-group om-used 0 ?do
    i d-group om-live? if
      i d-group om-val { sl }
      s" .elfgroup " ou sl dstr@ ou s"  sig=" ou sl 2 cells + dstr@ ou s"  flags=0x" ou sl 4 cells + @ hexs ou
      s"  members=" ou sl 5 cells + dstr@ ou dnl
    then
  loop ;
: elf-desc-impl ( -- )
  mach-table
  desc-main desc-diff desc-hdr desc-types desc-nameless desc-cfi desc-sec desc-group ;
bind elf-desc-impl elf-desc-out

\ ---- オプション (-m -f --osabi) ----
: elf-options-impl ( -- ok )
  o-fmt @ 64 = if 2 elf-class-cli ! else o-fmt @ 32 = if 1 elf-class-cli ! then then
  o-osabi-a @ o-osabi-u @ slower s" freebsd" str=cs if 9 else 0 then elf-osabi-v !
  o-machine? @ 0= if true exit then
  o-machine @ 0 65535 within 0= if
    mb-reset s"  error - -m/--machine value " mb+ o-machine @ mb-n
    s"  is out of range (an ELF e_machine number is 0..65535)." mb+ mb-get diag-wf false exit
  then
  o-machine @ elf-machine !  true elf-mach-cli !
  o-machine @ base-known? 0= o-obj-u @ 0<> and if
    known-sb sb-clear base-list
    mb-reset s"  warning - -m/--machine value " mb+ o-machine @ mb-n
    s"  is not one of the machines axx has built-in relocation numbering for (" mb+ known-sb sb$ mb+
    s" ); relocation types must come from the pattern file (.elftype / .elf data= / extern=). References whose type is not declared get no relocation entry, rather than a guessed (and wrong) one." mb+
    mb-get diag-wf
  then
  true ;
bind elf-options-impl apply-elf-options
