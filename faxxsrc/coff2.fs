\ coff2.fs -- COFF オブジェクトの書き出し (1): 宣言の行の引き方、セクションの属性、再配置と加数。
\ axx.py の _coff_*()、caxx.c の coff_*() と同じ規則である。

decimal

variable co-big                             \ bigobj の形か
variable co-be                              \ .coff endian=big
variable co-base                            \ ソースのセクションの数 (この後ろに -g と CFI のセクションを足す)
create cs-nb MAXSEC cells allot             \ セクション i の中身を書かないか (CNT_UNINITIALIZED_DATA だけ)
: hput ( v n sb -- ) co-be @ if put-be else put-le then ;
: h8 ( v sb -- ) 1 swap hput ;
: h16 ( v sb -- ) 2 swap hput ;
: h32 ( v sb -- ) 4 swap hput ;

: cof-mb ( -- ) mb-reset s"  error - COFF: " mb+ ;

\ ---- 名前に当たる行を、強い順に ----
\ ソースの行、パターンファイルの行、組み込みの行の順で、その中は完全な名前、長い接頭辞の順。
\ [0]=性質の表 [1][2]=行の `*` に当たった綴り (`*` の無い行なら 0) [3]=組み込みか [4]=強さ
5 cells constant RWSZ
256 constant MAXRW
create rw-tab MAXRW RWSZ * allot
variable rw-n  variable rw-from
: rw@ ( n -- e ) RWSZ * rw-tab + ;
: rw-add ( at ra ru bi sc -- ) { at ra ru bi sc }
  rw-n @ MAXRW >= if exit then
  rw-n @ { j }
  begin j rw-from @ > if j 1- rw@ 4 cells + @ sc < else false then while
    j 1- rw@ j rw@ RWSZ move  j 1- to j
  repeat
  j rw@ { e }
  at e !  ra e cell+ !  ru e 2 cells + !  bi e 3 cells + !  sc e 4 cells + !
  1 rw-n +! ;
\ 表 om の行 1 つ (名前 pa pu、性質 at) が name に当たれば足す。ka ku は比べるための綴り
: rw-try ( na nu ka ku pa pu at bi -- ) { na nu ka ku pa pu at bi }
  pu 0> if pa pu 1- + c@ 42 = else false then { st }
  st if
    ka ku pa pu 1- starts? if at na pu 1- + nu pu - 1+ bi pu rw-add then exit
  then
  ka ku pa pu str=cs if at 0 0 bi pu 2 + rw-add then ;
: rw-hits ( na nu ka ku bi om -- ) { na nu ka ku bi om }
  rw-n @ rw-from !
  om om-used 0 ?do
    i om om-live? if na nu ka ku i om om-key i om om-val @ bi rw-try then
  loop ;
variable sr-a  variable sr-u                \ いま並べてある行のシンボルの名前 (セクションの行なら 0)
: sec-rows ( na nu -- ) { na nu }
  0 sr-a !  0 rw-n !
  na nu slower { ka ku }
  na nu ka ku false co-secs-src rw-hits
  na nu ka ku false co-secs rw-hits
  s" builtin" 1 co-n@ if na nu ka ku true co-builtin-rows rw-hits then ;
: sym-rows ( na nu -- ) { na nu }
  sr-a @ if sr-a @ sr-u @ na nu str=cs if exit then then
  0 rw-n !
  na nu na nu false co-syms-src rw-hits
  na nu na nu false co-syms rw-hits
  na nu intern sr-u ! sr-a ! ;
\ 性質 ka ku を持つ、いちばん強い行
: rw-get ( ka ku -- slot e true | false ) { ka ku }
  rw-n @ 0 ?do
    ka ku i rw@ @ om-find { sl }
    sl if sl i rw@ true unloop exit then
  loop false ;

lazy-sb stb
: co-replace ( a u ra ru -- a' u' ) { a u ra ru }        \ `*` を ra ru に置き換える
  stb sb-clear
  u 0 ?do a i + c@ { c } c 42 = if ra ru stb sb+ else c stb sb-c then loop
  stb sb$ sdup ;
: co-star ( a u e -- a' u' ) { a u e } e cell+ @ if a u e cell+ @ e 2 cells + @ co-replace else a u then ;

\ シンボルの性質 (key を持つ、いちばん強い行の値)
: sat-n ( na nu ka ku def -- n ) { def }
  2swap sym-rows rw-get if drop @ else def then ;
: sat-s ( na nu ka ku -- a u )
  2swap sym-rows rw-get if { sl e } sl dstr@ e co-star else s" " then ;
: co-outname ( na nu ext -- a u ) { na nu ext }          \ シンボルの書き出す名前
  na nu s" name" sat-s { oa ou }
  ou if oa ou exit then
  ext if s" prefix" co-s@ na nu sconcat else na nu then ;
: co-secname ( n -- a u ) cs-name { na nu }              \ セクションの書き出す名前
  na nu sec-rows
  s" name" rw-get if { sl e } sl dstr@ e co-star { oa ou } ou if oa ou exit then then
  na nu ;

\ ---- Characteristics (整列を含む) ----
: bitlen1 ( n -- k ) bitlen ;
: sec-chars0 ( n -- fl ) { n }                           \ .elfsection の flags と type から
  n cells cs-fl + @ { f }
  1073741824 { fl }
  n cells cs-ty + @ 8 = if 128 else f 4 and if 32 else 64 then then fl or to fl
  f 4 and if fl 536870912 or to fl then
  f 1 and if fl 2147483648 or to fl then
  f 2 and 0= if fl 33554432 or to fl then
  fl ;
: sec-chars1 ( n fl -- fl' ) { n fl }                    \ flags= set= clear= のある最も強い行
  rw-n @ 0 ?do
    i rw@ { e }  e @ { at }
    s" flags" at om-find { f1 }  s" set" at om-find { f2 }  s" clear" at om-find { f3 }
    f1 f2 or f3 or if
      f1 if f1 @ to fl then
      e 3 cells + @ 0=  n cs-name slower d-sec om-find 0= or if
        f3 if fl f3 @ invert and to fl then
        f2 if fl f2 @ or to fl then
      then
      leave
    then
  loop fl ;
: co-secval ( n ka ku def -- v ) { n ka ku def }          \ セクションの数の性質
  n cs-name sec-rows
  ka ku rw-get if drop @ else def then ;
: sec-chars ( n -- fl ) { n }
  n cs-name sec-rows
  n n sec-chars0 sec-chars1 { fl }
  \ 整列: 宣言の行、`flags=` の中の整列の欄、`.elfsection`、組み込みの行、`.coff align=` の順
  -1 { al }
  s" align" rw-get if { sl e } e 3 cells + @ 0= if sl @ to al then then
  al 0= if fl 15728640 invert and exit then              \ align=0 は整列の欄を書かない
  al 0< fl 15728640 and 0<> and if fl exit then
  al 0< if n cells cs-al + @ to al then
  al 0< if s" align" rw-get if drop @ to al then then
  al 0< if s" align" 16 co-n@ to al then
  al 1 max to al
  al al 1- and 0<> al 8192 > or if
    cof-mb s" section '" mb+ n cs-name mb+ s" ' has alignment " mb+ al mb-n
    s" ; it must be a power of two up to 8192." mb+ mb-get diag-e
    fl exit
  then
  fl 15728640 invert and  al bitlen1 20 lshift or ;

\ ---- 加数を欄へ ----
variable cp-e                               \ 項目 (xr@)
variable cp-d  variable cp-w                \ .cofftype の記録と幅
variable cp-first
variable cp-ok  variable cp-has             \ 収まったか、欄の元の値を読んだか
variable cp-bits
create cp-v QB allot  create cp-old QB allot
: cp@ ( k -- n ) cells cp-e @ + @ ;
: cp-ns ( -- nest|0 ) 12 cp@ ;
: cp-where ( -- a u )
  cp-e @ @ 1- cs-name s" +0x" sconcat 2 cp@ hexs sconcat ;
: cp-dname ( a u -- a' u' ) s"  (" sconcat cp-where sconcat s" )" sconcat ;
: cp-rname ( -- a u ) 5 cp@ mt-rev@ { a u } u if a u else 5 cp@ n>s sdup then ;
: cp-mask ( -- m )                          \ 欄のマスク (無ければ 0)
  cp-d @ CT-MASK ct@ { m }
  m 0= if 0 exit then
  cp-ns if cp-ns 3 cells + @ exit then
  11 cp@ { fm }
  fm if fm exit then
  m ;
: cp-and-ok ( f -- ) 0= if false cp-ok ! then ;
\ 欄の値 iv に加数を入れた値。encode= の関数が失敗したら false
: cp-field ( iv -- r true | false )
  cp-old q!  true cp-has !
  cp-d @ CT-ENC ct-s@ nip if
    s" .cofftype encode" cp-dname cp-d @ CT-ENC ct-s@ cp-old cp-v elf-call-func if qn true else false then exit
  then
  cp-mask { m }
  m if
    cp-d @ CT-SHIFT ct@ { sh }  m popcount { n }
    cp-v sh qsar qcopy { v }
    cp-v @ 1 sh lshift 1- and 0= cp-and-ok
    v q1 n 1- qshl qneg q>= cp-and-ok
    v q1 n qshl q< cp-and-ok
    cp-old m qun qnot qand  m v field-deposit qun qor true exit
  then
  cp-bits @ { b }
  cp-v q1 b 1- qshl qneg q>= cp-and-ok
  5 cp@ mt-pc? if b 1- to b then
  cp-v q1 b qshl q< cp-and-ok
  cp-v qcopy true ;
: cp-nest-fn ( iv -- r ok ) cp-field if cp-ok @ else q0 false then ;
bind cp-nest-fn nest-fn

\ 入れ子のバンドルの中の欄 (rel-patch-nest と同じ語の読み書き)
: cp-nest-patch ( -- ok )
  cp-ns 0 nest-lv 5 cells + @ { nnb }
  2 cp@ cp-ns 0 nest-lv 6 cells + @ - { o0 }
  cp-e @ @ { sidx }
  o0 0< o0 nnb e-bpw @ * + sidx sec-len > or nnb VLIW-MAXBITS > or if false exit then
  3 na-op !
  sidx sec-base o0 + { na0 }
  nnb 0 ?do na0 i e-bpw @ * + rp-word@ e-mask @ and na-buf i cells + ! loop
  na-buf nnb 0 cp-ns nest-apply 0= if false exit then
  nnb 0 ?do na-buf i cells + @ na0 i e-bpw @ * + rp-word! loop
  true ;
: cp-out-of-sec ( -- )
  cof-mb cp-where mb+ s" : relocation is outside the section." mb+ mb-get diag-e ;
\ ふつうの欄。対象のワードの並びとして読み書きする (nb がワードで割り切れなければバイトの並び)
: cp-plain-patch ( nb -- ok ) { nb }
  e-bpw @ e-bts @ { bpw0 bts0 }
  nb bpw0 mod if 1 e-bpw ! 8 e-bts ! 255 qun e-mask q! then
  nb e-bpw @ / { nw }
  nw e-bts @ * cp-bits !
  cp-e @ @ sec-base 2 cp@ + { a }
  a nw rp-iv-read cp-field { fok }
  fok if cp-ok @ if a nw rp-iv-write else drop then then
  bpw0 e-bpw !  bts0 e-bts !  bts0 mask-q e-mask q!
  fok ;
: cp-symname ( -- a u ) 3 cp@ -1 = if 4 cp@ 1- cs-name else 3 cp@ 4 cp@ then ;

variable cp-pair  variable cp-pv            \ 対の再配置の型 (-1 は無し) と値
\ 項目 e の加数 (に add を足した値) を `.cofftype` のとおりに欄へ書き、COFF の型を返す。first が偽
\ (同じ位置の 2 つ目からの項目) なら、欄には書かない
: co-patch ( e first add -- type true | false ) { e first add }
  e cp-e !  first cp-first !
  5 cp@ rtk mt-coff om-find { md }
  md 0= 4 cp@ 0= or if
    cof-mb cp-where mb+ s" : relocation type '" mb+ cp-rname mb+
    s" ' has no COFF equivalent; declare it with .cofftype." mb+ mb-get diag-e false exit
  then
  md @ cp-d !
  md cell+ @ { nb }                         \ 幅の宣言が無ければ、参照の幅
  nb 0= if 10 cp@ dup 1 9 within 0= if drop 4 then to nb then
  first cp-ns 0= and if nb else 0 then { need }
  2 cp@ 0<  2 cp@ need + e @ sec-len > or if cp-out-of-sec false exit then
  e 6 cells + add qn q+ { aq }
  aq cp-d @ CT-ADD ct@ qn q+ cp-v q!
  aq qcopy to aq
  cp-d @ CT-NOADD ct@ 0<> aq q-zero? 0= and 0= cp-ok !
  false cp-has !
  first if
    cp-ns if
      cp-nest-patch 0= if
        cp-ok @ if cp-has @ 0= if cp-out-of-sec then false exit then
      then
    else
      nb cp-plain-patch 0= if false exit then
    then
  then
  cp-ok @ 0= if
    cof-mb cp-where mb+ s" : addend " mb+ aq q>dec mb+ s"  of '" mb+ cp-rname mb+ s" ' against '" mb+ cp-symname mb+
    s" ' does not fit the field." mb+ mb-get diag-e false exit
  then
  cp-d @ CT-PAIR ct@ cp-pair !
  cp-pair @ 0>= if
    aq q>n { pv }
    cp-d @ CT-PFN ct-s@ nip if
      s" .cofftype pair" cp-dname cp-d @ CT-PFN ct-s@ cp-has @ if cp-old else q0 then aq elf-call-func
      0= if false exit then
      to pv
    then
    pv 4294967295 and cp-pv !
  then
  cp-d @ CT-NUM ct@ true ;

\ ---- 再配置の並び ----
\ [0]=位置 [1]=シンボルの種類 (0 名前、1 セクションの番号、2 値) [2][3]=名前か番号・値 [4]=型
5 cells constant CRSZ
variable cr-n  variable cr-cap  variable cr-base
create cr-from MAXSEC cells allot  create cr-cnt MAXSEC cells allot     \ セクションごとの始まりと数
: cr@ ( n -- e ) CRSZ * cr-base @ + ;
: cr-add ( off kd a u ty -- ) { off kd a u ty }
  cr-n @ cr-cap @ >= if cr-cap @ 2* cr-cap !  cr-base @ cr-cap @ CRSZ * resize throw cr-base ! then
  cr-n @ cr@ { e }
  off e !  kd e cell+ !  a e 2 cells + !  u e 3 cells + !  ty e 4 cells + !
  1 cr-n +! ;
\ `index` の型の項目。番号が決まってから書く: [0]=項目の番号 [1]=first
variable ci-cnt  variable ci-cap  variable ci-tab
: co-rel-init ( -- )
  256 cr-cap !  cr-cap @ CRSZ * allocate throw cr-base !  0 cr-n !
  64 ci-cap !  ci-cap @ 2* cells allocate throw ci-tab !  0 ci-cnt ! ;
: ci-add ( n first -- ) { n first }
  ci-cnt @ ci-cap @ >= if ci-cap @ 2* ci-cap !  ci-tab @ ci-cap @ 2* cells resize throw ci-tab ! then
  n ci-tab @ ci-cnt @ 2* cells + !  first ci-tab @ ci-cnt @ 2* 1+ cells + !
  1 ci-cnt +! ;
: cr-sym ( -- kd a u ) 3 cp@ -1 = if 1 4 cp@ 0 else 0 3 cp@ 4 cp@ then ;   \ 項目のシンボル
variable cr-va                              \ いまのセクションの vaddr=
\ いまの項目の、型の記録 rec の位置の欄 (vaddr= の番地から数え、offset= だけずらす)。外なら false
: co-rel-at ( rec -- at true | false ) { rec }
  2 cp@ rec CT-OFF ct@ + { at }
  at 0< at cp-e @ @ sec-len > or if cp-out-of-sec false exit then
  at cr-va @ + 4294967295 and true ;
: co-rel-extras ( -- )                      \ `extra=` は COFF の型があるものだけを添える
  5 cp@ rtk mt-extra om-find { sl }
  sl 0= if exit then
  sl @ { l }
  l ml-n 0 ?do
    l i ml-crt rtk mt-coff om-find { md }
    md if
      md @ co-rel-at if l i ml-sym if cr-sym else 2 0 0 then  md @ CT-NUM ct@ cr-add then
    then
  loop ;
: co-rel1 ( n first -- ) { n first }        \ 項目 n
  n xr@ { e }
  e 5 cells + @ rtk mt-coff om-find { md }
  md if md @ CT-INDEX ct@ 0<> else false then e 4 cells + @ 0<> and if n first ci-add exit then
  e first 0 co-patch 0= if exit then { ty }
  cp-d @ co-rel-at 0= if exit then { at }
  at cr-sym ty cr-add
  cp-pair @ 0>= if at 2 cp-pv @ 0 cp-pair @ cr-add then
  co-rel-extras ;
variable cr-prev
: co-relocs ( n -- ) { n }                  \ セクション n (0 から)
  cr-n @ n cells cr-from + !
  n s" vaddr" 0 co-secval cr-va !
  false { any }
  xr-n @ 0 ?do
    i xr@ @ n 1+ = if
      n cells cs-nb + @ if
        cof-mb s" section '" mb+ n cs-name mb+ s" ' has no contents but has relocations." mb+ mb-get diag-e leave
      then
      \ 同じ位置に続く項目 (`diff=` の対) は、最初の項目だけが欄へ書く
      i xr@ 2 cells + @ { off }
      i xr@ 12 cells + @ 0<>  any 0= or  off cr-prev @ <> or { first }
      off cr-prev !  true to any
      i first co-rel1
    then
  loop
  cr-n @ n cells cr-from + @ - n cells cr-cnt + ! ;

\ ---- -g の .debug_* と .cfi_* の .eh_frame ----
\ dflt は宣言の無いときの整列 (-1 は無し)。返り値はセクションの番号 (1 から)
: co-sec-add ( na nu sb dflt -- k ) { na nu sb dflt }
  ncs @ MAXSEC >= if cof-mb s" too many sections." mb+ mb-get diag-e ncs @ exit then
  na nu section-attrs
  na nu slower d-sec om-find 0= if
    dflt 0> if 2 else 0 then sa-fl !  1 sa-ty !  dflt sa-al !
  then
  sa-al @ 0< if dflt sa-al ! then
  ncs @ { k }
  na k cells cs-na + !  nu k cells cs-nu + !  0 k cells cs-bs + !
  sb k cells cs-data + !  sb bb-len k cells cs-sz + !
  sa-fl @ k cells cs-fl + !  sa-ty @ k cells cs-ty + !  sa-al @ k cells cs-al + !  0 k cells cs-es + !
  1 ncs +!  ncs @ ;
: co-dbg-rel ( k off tgt rt ad nb -- ) { k off tgt rt ad nb } k off -1 tgt rt ad qn nb 0 xr-add ;
: co-dwarf ( -- )
  dw-build 0= if exit then
  s" .debug_abbrev" dw-sb-abbrev @ -1 co-sec-add { ka }
  s" .debug_info" dw-sb-info @ -1 co-sec-add { ki }
  s" .debug_line" dw-sb-line @ -1 co-sec-add { kl }
  \ secrel= があれば、ほかのオブジェクトの表と連結されても指せるように、略号と行表の位置も再配置にする
  s" secrel" co-s@ { ta tu }
  tu if ta tu decl-type else false then if
    { rt }
    ki 6 ka rt 0 4 co-dbg-rel
    ki dw-stmt-at @ kl rt 0 4 co-dbg-rel
  then
  dwi-n @ 0 ?do
    ki dwi-at @ i cells + @ dwi-si @ i cells + @ dwi-rt @ i cells + @ dwi-ad @ i cells + @ dw-asz @ co-dbg-rel
  loop
  dwl-n @ 0 ?do
    kl dwl-at @ i cells + @ dwl-si @ i cells + @ dwl-rt @ i cells + @ dwl-ad @ i cells + @ dw-asz @ co-dbg-rel
  loop ;

1 lazy-om co-names                          \ ラベルと大域の名前
variable co-names-arr  variable co-names-n  \ 名前順
: co-collect ( -- )
  co-names om-clear
  labels om-used 0 ?do i labels om-live? if i labels om-key co-names om-put drop then loop
  export-labels om-used 0 ?do i export-labels om-live? if i export-labels om-key co-names om-put drop then loop
  co-names sort-om co-names-n ! co-names-arr ! ;
: co-name@ ( n -- a u ) cells co-names-arr @ + @ co-names om-key ;
: co-ehframe ( -- )
  cfi-cur @ if s"  error - .cfi_startproc without .cfi_endproc." diag-e then
  cfi-head @ 0= if exit then
  cfi-relax? if
    2drop cof-mb s" .cfi_* is not supported on a machine with linker relaxation." mb+ mb-get diag-e exit
  then
  symidx om-clear
  co-names-n @ 0 ?do co-base @ 1+ i + i co-name@ symidx om-put ! loop
  build-eh-frame
  w-64 @ if 8 else 4 then { al }
  d-cfi? @ if d-cfi-pad @ if d-cfi-pad @ to al then then
  s" .eh_frame" eh-sb @ al co-sec-add { k }
  er-n @ 0 ?do
    er-si i cells + @ { si }
    k er-at i cells + @
    si co-base @ <= if -1 si else si co-base @ - 1- co-name@ intern then
    er-rt i cells + @  er-ad i cells + @ qn  0 0 xr-add
  loop ;

\ `.coff aligncomm=1`: `.comm` の整列を、リンカへの指示 `-aligncomm:"名前",<2 の何乗>` で .drectve に書く
: co-aligncomm ( -- )
  bb-new { t }
  co-names-n @ 0 ?do
    i co-name@ { na nu }
    na nu SA-ALIGN sym-attr@ { al }
    na nu SA-COMMON sym-attr@ 0<> al 1 > and if
      \ 頭の空白は文字で足す (ccforth の s\" は頭の空白を落とす)
      32 t sb-c  s\" -aligncomm:\"" t sb+  na nu true co-outname t sb+  s\" \"," t sb+  al bitlen1 1- t sb-n
    then
  loop
  t bb-len 0= if exit then
  s" .drectve" cs-find-ci { k }
  k 0< if
    ncs @ to k
    s" .drectve" bb-new -1 co-sec-add drop
    s" .drectve" section-attrs
    sa-fl @ k cells cs-fl + !  sa-ty @ k cells cs-ty + !  sa-al @ k cells cs-al + !
  then
  k cells cs-data + @ { sb }
  t sb$ sb sb+
  sb bb-len k cells cs-sz + ! ;
