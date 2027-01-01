\ coff3.fs -- COFF オブジェクトの書き出し (2): COMDAT、シンボル表、配置とファイル。
\ axx.py の _coff_comdats()・_coff_symbols()・_coff_write()、caxx.c の coff_comdats() などと同じ規則である。

decimal

\ ---- ラベルの場所 ----
\ ワード番地 wpc のあるセクションの番号 (1 から。無ければ 0) と中のバイト位置。境目にあるときのため
\ セクション sa su を先に見る (axx.py の _locate())
: co-locate ( wpc sa su -- k off ) { wpc sa su }
  su if
    sa su cs-find { ix }
    ix 0>= ix co-base @ < and if sa su wpc addr>woff if e-bpw @ * ix 1+ swap exit then then
  then
  co-base @ 0 ?do
    i cs-name wpc addr>woff if e-bpw @ * i 1+ swap unloop exit then
  loop
  0 0 ;
\ ラベルのあるセクションの番号 (無ければ 0)
: co-symsec ( na nu -- k ) { na nu }
  na nu lab-find { lb }
  lb 0= if 0 exit then
  lb lab-imported? if 0 exit then
  na nu export-labels om-find { le }
  le 0= if lb to le then
  le qundef-derived? if 0 exit then
  le 6 cells + @ 0<> lb lab-rtype 0< and if 0 exit then
  na nu SA-COMMON sym-attr@ if 0 exit then
  le q>n le 4 cells + s@ co-locate drop ;

\ ---- COMDAT ----
\ セクション n (1 から) の選び方 (0 は COMDAT でない)、代表のシンボル (長さ 0 は無し)、代表のセクション
create cm-sel MAXSEC 1+ cells allot   create cm-sa MAXSEC 1+ cells allot
create cm-su MAXSEC 1+ cells allot    create cm-lead MAXSEC 1+ cells allot
create cm-late MAXSEC 1+ cells allot                     \ `接頭辞*` の行の assoc= の相手 (0 は無し)
: cm! ( k sel a u lead -- ) { k sel a u ld }
  sel k cells cm-sel + !  a k cells cm-sa + !  u k cells cm-su + !  ld k cells cm-lead + ! ;
: cm-sig ( k -- a u ) dup cells cm-sa + @ swap cells cm-su + @ ;

create cg-mem 256 cells allot   variable cg-n            \ いまのグループのメンバーの番号
: cg-has? ( k -- f ) { k } false cg-n @ 0 ?do i cells cg-mem + @ k = if drop true leave then loop ;
: cg-member ( xa xu gn gnu -- ) { xa xu gn gnu }
  xa xu cs-find-ci 1+ { k }
  k 0= if
    mb-reset s"  warning - .elfgroup: member section '" mb+ xa xu mb+ s" ' of group '" mb+ gn gnu mb+
    s" ' is not in the output; ignored." mb+ mb-get diag-w exit
  then
  k cg-has? 0= cg-n @ 256 < and if k cg-n @ cells cg-mem + !  1 cg-n +! then ;
: cg-one ( sl -- ) { sl }                                \ .elfgroup の COMDAT は、署名のあるセクションが代表
  sl dstr@ { gn gnu }
  sl 4 cells + @ 1 and 0= if
    mb-reset s"  warning - COFF: .elfgroup '" mb+ gn gnu mb+ s" ' is not a COMDAT group; not written." mb+ mb-get diag-w exit
  then
  0 cg-n !
  sl 5 cells + dstr@ { ma mu }
  0 { st }
  mu 1+ 0 ?do
    i mu = if true else ma i + c@ 44 = then if ma st + i st - gn gnu cg-member  i 1+ to st then
  loop
  cg-n @ 0= if
    mb-reset s"  warning - .elfgroup: group '" mb+ gn gnu mb+ s" ' has no member in the output; not written." mb+ mb-get diag-w exit
  then
  sl 2 cells + dstr@ { sg sgu }
  sg sgu co-symsec { ld }
  ld cg-has? 0= if cg-mem @ to ld then
  cg-n @ 0 ?do
    i cells cg-mem + @ { k }
    k ld = if k 2 sg sgu 0 cm! else k 5 0 0 ld cm! then
  loop ;
: cm-row ( k -- ) { k }                                  \ .coffsection の comdat= か assoc= のある最も強い行
  k 1- cs-name { na nu }
  na nu sec-rows
  -1 { ix }
  rw-n @ 0 ?do
    s" comdat" i rw@ @ om-find  s" assoc" i rw@ @ om-find or if i to ix leave then
  loop
  ix 0< if exit then
  ix rw@ { e }  e @ { at }  e cell+ @ 0<> { star }
  s" comdat" at om-find { sl }
  sl if
    s" select" at om-find { ss }
    ss if ss @ else 2 then { sel }
    sl dstr@ e co-star { sg sgu }
    star if sg sgu co-symsec k <> if exit then then
    k sel sg sgu intern 0 cm! exit
  then
  s" assoc" at om-find dstr@ e co-star { ta tu }
  ta tu cs-find-ci 1+ { ld }
  star if ld k cells cm-late + ! exit then
  ld 0= ld k = or if
    cof-mb s" section '" mb+ na nu mb+ s" ' is associated with '" mb+ ta tu mb+
    s" ', which is not another section of the output." mb+ mb-get diag-e exit
  then
  k 5 0 0 ld cm! ;
1 lazy-om co-leads                                       \ 代表のシンボル
: co-comdats ( -- )
  cm-sel MAXSEC 1+ cells erase  cm-late MAXSEC 1+ cells erase  co-leads om-clear
  d-group om-used 0 ?do i d-group om-live? if i d-group om-val cg-one then loop
  ncs @ 1+ 1 ?do i cm-row loop
  \ 相手が COMDAT のものだけ (相手の判定は、ここで足す前の状態で行う)
  ncs @ 1+ 1 ?do
    i cells cm-late + @ { ld }
    ld 0<> ld i <> and if ld cells cm-sel + @ 0= if 0 i cells cm-late + ! then else 0 i cells cm-late + ! then
  loop
  ncs @ 1+ 1 ?do i cells cm-late + @ { ld }  ld if i 5 0 0 ld cm! then loop
  ncs @ 1+ 1 ?do
    i cells cm-sel + @ 0<>  i cells cm-sel + @ 5 <> and if
      i cm-sig { sg sgu }
      sg sgu co-leads om-find 0<>  sg sgu co-symsec i <> or if
        cof-mb s" COMDAT symbol '" mb+ sg sgu mb+ s" ' is not defined in section '" mb+ i 1- cs-name mb+ s" '." mb+ mb-get diag-e
      then
      sg sgu co-leads om-put drop
    then
  loop ;

\ ---- シンボル表と文字列表 ----
variable cs-syms  variable cs-strs                       \ 中身 (sb)
variable rsz                                             \ レコードの大きさ (18、bigobj は 20)
variable co-sec0                                         \ セクション 1 のシンボルの番号 (k は co-sec0 + 2(k-1))
create cs-crc MAXSEC 1+ cells allot                      \ CheckSum の位置 (0 は無し)
: co-long ( a u -- off ) { a u } cs-strs @ bb-len  a u cs-strs @ put-cstr ;
: pad8 ( u sb -- ) { u sb } 8 u - 0 max sb put-zero ;
variable ca-aux-a  variable ca-aux-u
: co-aux! ( a u -- ) ca-aux-u ! ca-aux-a ! ;             \ 次の co-add の補助レコード
: co-add ( na nu val sec typ cls -- n ) { na nu val sec typ cls }
  cs-syms @ { sb }
  sb bb-len rsz @ / { n }
  ca-aux-u @ rsz @ + 1- rsz @ / { naux }
  naux 255 > if
    cof-mb s" symbol '" mb+ na nu mb+ s" ' has more than 255 auxiliary records." mb+ mb-get diag-e
    255 to naux
  then
  nu 8 <= if na nu sb put-bytes nu sb pad8 else 0 sb h32 na nu co-long sb h32 then
  val sb h32
  co-big @ if sec sb h32 else sec sb h16 then
  typ sb h16  cls sb h8  naux sb h8
  ca-aux-u @ naux rsz @ * min { m }
  ca-aux-a @ m sb put-bytes
  naux rsz @ * m - sb put-zero
  0 0 co-aux!
  n ;
\ 補助レコードの `{...}`: [0]=cs-syms の中の位置 [1][2]=中の綴り [3][4]=シンボルの名前
variable fx-n  variable fx-cap  variable fx-tab
: fx@ ( n -- e ) 5 cells * fx-tab @ + ;
: fx-init ( -- ) 16 fx-cap !  fx-cap @ 5 cells * allocate throw fx-tab !  0 fx-n ! ;
: fx-add ( at ra ru na nu -- ) { at ra ru na nu }
  fx-n @ fx-cap @ >= if fx-cap @ 2* fx-cap !  fx-tab @ fx-cap @ 5 cells * resize throw fx-tab ! then
  fx-n @ fx@ { e }
  at e !  ra ru intern e 2 cells + ! e cell+ !  na nu intern e 4 cells + ! e 3 cells + !
  1 fx-n +! ;
\ 補助レコードの綴りをバイト列に。`{...}` の 4 バイトは 0 にして、次に足すシンボル na nu のものとして残す
: co-unhex ( na nu a u -- a' u' ) { na nu a u }
  u 2* 4 + ar-alloc { d }
  0 { m }
  begin u 0> while
    a u true co-hex-len { k }
    a c@ 123 = if
      cs-syms @ bb-len rsz @ / 1+ rsz @ * m +  a 1+ k 2 -  na nu fx-add
      d m + 4 erase  m 4 + to m
    else
      a c@ hexv 16 * a 1+ c@ hexv + d m + c!  m 1+ to m
    then
    a k + to a  u k - to u
  repeat
  d m ;
\ ソースのシンボル。`.coffsymbol` の性質が勝つ。補助レコードの既定は co-aux! で渡す
: co-put ( na nu ext val sec cls -- n ) { na nu ext val sec cls }
  na nu SA-TYPE sym-attr@ 2 = na nu SA-COMMON sym-attr@ 0= and 32 and { typ }
  na nu s" aux" sat-s { xa xu }
  xu if na nu xa xu co-unhex co-aux! then
  na nu s" type" typ sat-n to typ
  na nu s" class" cls sat-n to cls
  na nu ext co-outname val sec typ cls co-add { n }
  n na nu symidx om-put !
  n ;
\ 値とセクションの番号。出せない値なら false。sl は [0..3]=値 [4,5]=セクション [6]=.equ
: co-value ( na nu sl glob -- val sec true | false ) { na nu sl glob }
  na nu lab-find { lb }
  lb if lb lab-rtype else -1 then { rt }
  sl 6 cells + @ 0<> rt 0< and if
    sl 2147483648 qn qneg q>=  sl 4294967295 qun q<= and if sl q>n -1 true exit then
    glob if cof-mb s" absolute symbol '" mb+ na nu mb+ s" ' does not fit 32 bits." mb+ mb-get diag-e then
    false exit
  then
  sl q>n sl 4 cells + s@ co-locate { k off }
  k 0= if cof-mb s" symbol '" mb+ na nu mb+ s" ' is outside every section." mb+ mb-get diag-e false exit then
  off e-bpw @ / sym-bpw * k true ;

\ 弱いシンボル: [0][1]=名前 [2]=値 [3]=セクション (既定の置き換え先の本体。無ければ 0 と -1) [4]=本体があるか
5 cells constant WKSZ
variable wk-n  variable wk-tab
: wk@ ( n -- e ) WKSZ * wk-tab @ + ;
: wk-add ( na nu val sec def -- ) { na nu val sec df }
  wk-n @ wk@ { e }
  na e !  nu e cell+ !  val e 2 cells + !  sec e 3 cells + !  df e 4 cells + !  1 wk-n +! ;
variable uq-a  variable uq-u                             \ このファイルの大域シンボルの名前 (前に . を付けたもの)
: uq-set ( na nu -- ) { na nu }
  uq-a @ 0= if s" ." na nu true co-outname sconcat intern uq-u ! uq-a ! then ;
: co-common ( na nu -- ) { na nu }
  na nu true na nu SA-SIZE sym-attr@ sym-bpw * 0 2 co-put drop ;
: co-lead? ( na nu -- f ) co-leads om-find 0<> ;
: co-exported? ( na nu -- f ) export-labels om-find 0<> ;

variable lo-arr  variable lo-n                           \ 名前順のラベル
variable gl-arr  variable gl-n                           \ 名前順の大域の名前
: co-lead1 ( na nu sl ext -- ) { na nu sl ext }          \ COMDAT の代表を先に置く
  na nu co-lead? 0= if exit then
  na nu sl ext co-value if { val sec } na nu ext val sec ext if 2 else 3 then co-put drop then ;
: co-syms-lead ( -- )
  lo-n @ 0 ?do
    lo-arr @ i cells + @ { ix }
    ix labels om-key co-exported? 0= if ix labels om-key ix labels om-val false co-lead1 then
  loop
  gl-n @ 0 ?do
    gl-arr @ i cells + @ { ix }
    ix export-labels om-val qundef-derived? 0= if ix export-labels om-key ix export-labels om-val true co-lead1 then
  loop ;
1 lazy-om co-refs                                        \ 再配置の相手のシンボル
: co-refs-init ( -- )
  co-refs om-clear
  cr-n @ 0 ?do i cr@ { e } e cell+ @ 0= if e 2 cells + @ e 3 cells + @ co-refs om-put drop then loop
  ci-cnt @ 0 ?do
    i 2* cells ci-tab @ + @ xr@ { e }
    e 3 cells + @ -1 <> if e 3 cells + @ e 4 cells + @ co-refs om-put drop then
  loop ;
: co-omit? ( na nu -- f ) { na nu }                      \ omit=1 で、再配置から参照されないか
  na nu s" omit" 0 sat-n 0= if false exit then
  na nu co-refs om-find 0= ;
: co-local1 ( na nu sl -- ) { na nu sl }
  na nu co-exported? sl lab-imported? or na nu co-lead? or if exit then
  na nu SA-COMMON sym-attr@ if na nu co-common exit then
  na nu sl false co-value 0= if exit then { val sec }
  na nu SA-WEAK sym-attr@ if na nu val sec true wk-add exit then
  na nu co-omit? if exit then
  na nu false val sec 3 co-put drop ;
: co-anchors ( -- )
  an-n @ 0 ?do
    i cells an-sa + @ i cells an-su + @ cs-find { sx }
    sx 0>= sx co-base @ < and if
      i cells an-na + @ i cells an-nu + @ { na nu }
      na nu i cells an-off + @ e-bpw @ / sym-bpw * sx 1+ 0 3 co-add  na nu symidx om-put !
    then
  loop ;
: co-extern1 ( na nu sl -- ) { na nu sl }
  na nu co-exported? sl lab-imported? 0= or if exit then
  na nu SA-COMMON sym-attr@ if na nu co-common exit then
  na nu SA-WEAK sym-attr@ if na nu 0 -1 false wk-add else na nu true 0 0 2 co-put drop then ;
: co-global1 ( na nu sl -- ) { na nu sl }
  sl qundef-derived? if exit then
  na nu co-lead? if na nu uq-set exit then
  na nu SA-COMMON sym-attr@ if na nu co-common exit then
  na nu sl true co-value 0= if exit then { val sec }
  na nu SA-WEAK sym-attr@ if na nu val sec true wk-add exit then
  na nu uq-set
  na nu true val sec 2 co-put drop ;

\ 弱いシンボル。本体 (無ければ値 0 の絶対シンボル) を `.weak.<名前>.default<大域の名前>` として置き、弱い外部
\ シンボルの補助レコードから指す。本体が無く default= があれば、そのシンボルを指す
create wk-aux 16 allot
variable wk-sb
variable wl-n  variable wl-tab                           \ 番号をあとで書くもの: 名前、default=、位置
: wl@ ( n -- e ) 5 cells * wl-tab @ + ;
: co-weakname ( na nu -- a u ) { na nu }                 \ 本体のシンボルの名前
  na nu true co-outname { oa ou }
  s" weakname" co-s@ { wa wu }
  wu if wa wu oa ou co-replace exit then
  s" .weak." oa ou sconcat s" .default" sconcat uq-a @ if uq-a @ uq-u @ sconcat then ;
: co-weak1 ( e -- ) { e }
  e @ e cell+ @ { na nu }
  na nu s" default" sat-s { ta tu }
  tu if e 4 cells + @ if
    cof-mb s" weak symbol '" mb+ na nu mb+ s" ' is defined here, so it cannot have default=." mb+ mb-get diag-e
  then then
  0 { d }
  tu 0= if
    na nu s" type" na nu SA-TYPE sym-attr@ 2 = 32 and sat-n { typ }
    na nu co-weakname
    e 2 cells + @ e 3 cells + @ typ 2 co-add to d
  then
  bb-new { ab }
  d ab h32
  na nu s" weak" s" weak" 3 co-n@ sat-n ab h32  10 ab put-zero
  ab sb$ co-aux!
  na nu true 0 0 105 co-put { n }
  tu if na nu s" aux" sat-s nip 0= if
    wl-n @ wl@ { t }
    na t !  nu t cell+ !  ta tu intern t 3 cells + ! t 2 cells + !
    n 1+ rsz @ * t 4 cells + !
    1 wl-n +!
  then then ;
: co-patch32 ( v off sb -- ) { v off sb }                \ sb の off に 4 バイトを書く
  sb sb$ drop off + { a }
  4 0 ?do v co-be @ if 3 i - else i then 8 * rshift 255 and a i + c! loop ;
: co-later ( -- )
  wl-n @ 0 ?do
    i wl@ { t }
    t 2 cells + @ t 3 cells + @ symidx om-find { sl }
    sl if sl @ t 4 cells + @ cs-syms @ co-patch32 else
      cof-mb s" the default '" mb+ t 2 cells + @ t 3 cells + @ mb+ s" ' of weak symbol '" mb+ t @ t cell+ @ mb+
      s" ' is not in the symbol table." mb+ mb-get diag-e
    then
  loop ;

\ 長いセクション名は文字列表に置く。7 桁に入らない位置は `//` と 64 進 6 桁で書く
create sn-tab MAXSEC 8 * allot                           \ 8 バイトの名前
create sn-a MAXSEC cells allot  create sn-u MAXSEC cells allot
: b64ch ( n -- c ) { n }
  s" ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" drop n + c@ ;
: sn-long ( na nu -- a u ) co-long { off }
  off 9999999 <= if s" /" off n>s sconcat exit then
  8 ar-alloc { d }
  47 d c!  47 d 1+ c!
  6 0 do off 5 i - 6 * rshift 63 and b64ch d 2 + i + c! loop
  d 8 ;
: co-secnames ( -- )
  ncs @ 0 ?do
    i co-secname intern { na nu }
    na i cells sn-a + !  nu i cells sn-u + !
    nu 8 > if na nu sn-long else na nu then { a u }
    i 8 * sn-tab + { d }
    d 8 erase  a d u move
  loop ;

: base-name ( a u -- a' u' ) { a u }
  u { k }
  begin k 0> if a k 1- + c@ 47 <> else false then while k 1- to k repeat
  a k + u k - ;
1 lazy-om co-absidx                                      \ 値を書いた .coffsymbol のシンボル -> 番号
: co-abs1 ( na nu at -- ) { na nu at }                   \ 値を書いた .coffsymbol のシンボル
  s" value" at om-find { vl }
  vl 0= if exit then
  na nu labels om-find 0<> na nu co-exported? or if
    cof-mb s" symbol '" mb+ na nu mb+ s" ' has a value in .coffsymbol and is also in the source." mb+ mb-get diag-e
  then
  s" aux" at om-find { sl }
  sl if na nu sl dstr@ co-unhex co-aux! then
  s" name" at om-find { s0 }
  s" section" at om-find { s1 }  s" type" at om-find { s2 }  s" class" at om-find { s3 }
  s0 if s0 dstr@ else na nu then  vl @  s1 if s1 @ else -1 then  s2 if s2 @ else 0 then  s3 if s3 @ else 3 then co-add
  na nu co-absidx om-put ! ;
\ パターンファイルの行、ソースの行の順。同じ名前はソースの行が、パターンファイルの行の位置で勝つ
: co-abs-syms ( -- )
  co-syms om-used 0 ?do
    i co-syms om-live? if
      i co-syms om-key co-syms-src om-find { sl }
      i co-syms om-key  sl if sl @ else i co-syms om-val @ then co-abs1
    then
  loop
  co-syms-src om-used 0 ?do
    i co-syms-src om-live? if
      i co-syms-src om-key co-syms om-find 0= if i co-syms-src om-key i co-syms-src om-val @ co-abs1 then
    then
  loop ;
: co-sec-syms ( -- )                                     \ セクションのシンボルと補助レコード
  cs-syms @ bb-len rsz @ / co-sec0 !
  ncs @ 1+ 1 ?do
    bb-new { ab }
    i 1- cells cs-sz + @ ab h32
    i 1- s" checksum" -1 co-secval { ck }
    i 1- cells cr-cnt + @ 65535 min ab h16  0 ab h16  ck 0 max ab h32
    i cells cm-sel + @ { sel }
    sel if i cells cm-lead + @ else 0 then { ld }
    ld ab h16  sel ab h8  0 ab h8  ld 16 rshift ab h16
    ab sb$ co-aux!
    i 1- cells sn-a + @ i 1- cells sn-u + @ 0 i 0  i 1- s" symclass" 3 co-secval  co-add { n }
    0 i cells cs-crc + !
    sel 0<> ck 0< and if i 1- cells cs-nb + @ 0= if n 1+ rsz @ * 8 + i cells cs-crc + ! then then
    ab sb-free
  loop ;
\ 補助レコードの `{...}` に、シンボルの番号か、同じセクションの 2 つのラベルの差 (バイト) を書く
: co-labval ( na nu -- n ) { na nu }
  na nu export-labels om-find { le }
  le 0= if na nu lab-find to le then
  le q>n ;
: fx-mb ( e -- ) { e }
  cof-mb s" aux of symbol '" mb+ e 3 cells + @ e 4 cells + @ mb+ s" ': '" mb+ e cell+ @ e 2 cells + @ mb+ ;
: fx-diff ( e mi -- n true | false ) { e mi }
  e cell+ @ mi { aa au }
  e cell+ @ mi + 1+ e 2 cells + @ mi - 1- { ba bu }
  aa au co-symsec { ka }
  ka 0<> ka ba bu co-symsec = and 0= if
    e fx-mb s" ' is not the difference of two labels of one section." mb+ mb-get diag-e false exit
  then
  aa au co-labval ba bu co-labval - e-bpw @ * true ;
: fx-index ( e -- n true | false ) { e }
  e cell+ @ e 2 cells + @ { ra ru }
  ra ru symidx om-find { sl }
  sl 0= if ra ru co-absidx om-find to sl then
  sl if sl @ true exit then
  ra ru cs-find-ci { k }
  k 0>= if k 2* co-sec0 @ + true exit then
  e fx-mb s" ' is not in the symbol table." mb+ mb-get diag-e false ;
: co-fixups ( -- )
  fx-n @ 0 ?do
    i fx@ { e }
    e cell+ @ e 2 cells + @ { ra ru }
    ra ru 45 find-ch { mi }
    mi ru < if e mi fx-diff else e fx-index then
    if { v }
      e @ 4 + cs-syms @ bb-len <= if v e @ cs-syms @ co-patch32 then
    then
  loop ;
: co-symbols ( -- )
  fx-init  co-absidx om-clear  co-refs-init
  bb-new cs-syms !  bb-new cs-strs !  4 cs-strs @ put-zero
  co-big @ if 20 else 18 then rsz !
  symidx om-clear  0 sr-a !  0 0 co-aux!
  0 wk-n !  co-names-n @ 1+ WKSZ * allocate throw wk-tab !
  0 wl-n !  co-names-n @ 1+ 5 cells * allocate throw wl-tab !
  0 uq-a !
  co-secnames
  s" file" co-s@ { fa fu }
  fu if
    o-src? @ if o-src-a @ o-src-u @ base-name else s" (stdin)" then { ba bu }
    fa fu ba bu co-replace co-aux!
    s" .file" 0 -2 0 103 co-add drop
  then
  co-abs-syms
  co-sec-syms
  labels sort-om lo-n ! lo-arr !
  export-labels sort-om gl-n ! gl-arr !
  co-syms-lead
  lo-n @ 0 ?do lo-arr @ i cells + @ { ix } ix labels om-key ix labels om-val co-local1 loop
  co-anchors
  lo-n @ 0 ?do lo-arr @ i cells + @ { ix } ix labels om-key ix labels om-val co-extern1 loop
  gl-n @ 0 ?do gl-arr @ i cells + @ { ix } ix export-labels om-key ix export-labels om-val co-global1 loop
  wk-n @ 0 ?do i wk@ co-weak1 loop
  co-later  co-fixups
  cs-strs @ bb-len 0 cs-strs @ co-patch32 ;

\ ---- 番号の決まったあと ----
: co-symidx ( kd a u -- n ) { kd a u }
  kd 2 = if a exit then
  kd 1 = if a 1- 2* co-sec0 @ + exit then
  a u symidx om-find { sl }  sl if sl @ else 0 then ;
: co-chk-sym ( a u -- ) { a u }
  a u symidx om-find if exit then
  cof-mb s" relocation against '" mb+ a u mb+ s" ', which is not in the symbol table." mb+ mb-get diag-e ;
: ci@ ( n -- xr first ) 2* cells ci-tab @ + { p } p @ xr@ p cell+ @ ;
: co-chk-syms ( -- )
  cr-n @ 0 ?do i cr@ { e } e cell+ @ 0= if e 2 cells + @ e 3 cells + @ co-chk-sym then loop
  ci-cnt @ 0 ?do i ci@ drop { e } e 3 cells + @ -1 <> if e 3 cells + @ e 4 cells + @ co-chk-sym then loop ;
: co-indexes ( -- )                                      \ `index` の型の欄に、番号 (に加数を足した値) を書く
  ci-cnt @ 0 ?do
    i ci@ { e first }
    e 3 cells + @ -1 = if 1 e 4 cells + @ 0 else 0 e 3 cells + @ e 4 cells + @ then co-symidx { n }
    e first n co-patch if drop then
  loop ;
\ 初期値 0・最後の反転なしの CRC-32 (COMDAT の CheckSum)
: co-crc ( a u -- v ) { a u }
  0 u 0 ?do
    a i + c@ xor
    8 0 do dup 1 and if 1 rshift 3988292384 xor else 1 rshift then loop
  loop ;
: co-crcs ( -- )
  ncs @ 1+ 1 ?do
    i cells cs-crc + @ { at }
    at if i 1- cells cs-data + @ sb$ co-crc at cs-syms @ co-patch32 then
  loop ;

\ ---- 配置とファイル ----
create co-chars MAXSEC cells allot                       \ Characteristics
variable co-hs  variable co-bd                           \ セクションヘッダの並びと、その後ろの中身
variable co-pos0                                         \ co-bd の始まりのファイルの中の位置
: co-pos ( -- n ) co-pos0 @ co-bd @ bb-len + ;
variable co-opt-a  variable co-opt-u                     \ .coff opthdr= のバイト列
: co-falign ( -- ) co-pos negate s" filealign" 4 co-n@ 1- and co-bd @ put-zero ;
: co-rel-out ( off n ty -- ) { off n ty } off co-bd @ h32 n co-bd @ h32 ty co-bd @ h16 ;
: co-body1 ( n -- ) { n }
  0 0 { dptr rptr }
  n cells co-chars + @ { fl }
  n cells cs-sz + @ { sz }
  sz 0<> n cells cs-nb + @ 0= and if
    co-falign  co-pos to dptr  n cells cs-data + @ sb$ co-bd @ put-bytes
  then
  n cells cr-cnt + @ { nr }
  nr { nr16 }
  nr if
    co-falign  co-pos to rptr
    nr 65535 >= if
      \ 数が 16 ビットに入らないときは、先頭の項目に本当の数 (自分を含む) を置く
      fl 16777216 or to fl  65535 to nr16
      nr 1+ 0 0 co-rel-out
    then
    n cells cr-from + @ { from }
    nr 0 ?do
      from i + cr@ { e }
      e @  e cell+ @ e 2 cells + @ e 3 cells + @ co-symidx  e 4 cells + @ co-rel-out
    loop
  then
  n 8 * sn-tab + 8 co-hs @ put-bytes
  n s" vsize" 0 co-secval co-hs @ h32  n s" vaddr" 0 co-secval co-hs @ h32  sz co-hs @ h32  dptr co-hs @ h32  rptr co-hs @ h32  0 co-hs @ h32
  nr16 co-hs @ h16  0 co-hs @ h16  fl co-hs @ h32 ;
: co-header ( out symptr -- ) { out sp }
  cs-syms @ bb-len rsz @ / { ns }
  s" machine" 0 co-n@ { mac }  s" time" 0 co-n@ { tm }
  co-big @ if
    0 out h16  65535 out h16  2 out h16  mac out h16  tm out h32
    0 0 s" c7a1bad1eebaa94baf20faf66aa4dcb8" co-unhex out put-bytes
    4 out put-zero  s" flags" 0 co-n@ out h32  8 out put-zero  ncs @ out h32  sp out h32  ns out h32
  else
    mac out h16  ncs @ out h16  tm out h32  sp out h32  ns out h32  co-opt-u @ out h16  s" flags" 0 co-n@ out h16
  then ;
: co-nonzero? ( a u -- f ) { a u } false u 0 ?do a i + c@ if drop true leave then loop ;
: co-sections ( -- )                                     \ 属性と再配置
  ncs @ 0 ?do
    i sec-chars { fl }
    \ 中身を書かないのは、中身の種類が CNT_UNINITIALIZED_DATA だけのセクション
    fl 224 and 128 = i cells cs-nb + !
    i cells cs-nb + @ i cells cs-ty + @ 8 <> and if
      i cells cs-data + @ sb$ co-nonzero? if
        cof-mb s" section '" mb+ i cs-name mb+ s" ' is declared uninitialized but has contents." mb+ mb-get diag-e
      then
    then
    i co-relocs
    i 1+ cells cm-sel + @ if fl 4096 or to fl then       \ LNK_COMDAT
    fl i cells co-chars + !
  loop ;

: co-write ( -- )                                        \ xr-* と cs-* ができたあとで呼ぶ
  s" machine" co-has? 0= if
    cof-mb s" the pattern file does not declare a COFF machine (.coff machine=)." mb+ mb-get diag-e exit
  then
  ncs @ co-base !  0 G !
  s" endian" co-s@ s" big" str=cs co-be !
  1 mt-rela !                                            \ -g と CFI は加数を項目に置いて組む (欄へは co-patch が書く)
  0 sr-a !
  co-collect
  co-dwarf  co-ehframe
  s" aligncomm" 0 co-n@ if co-aligncomm then
  s" bigobj" 0 co-n@ 0<> co-big !
  0 co-opt-u !
  s" opthdr" co-s@ nip if
    bb-new cs-syms !  18 rsz !
    0 0 s" opthdr" co-s@ co-unhex co-opt-u ! co-opt-a !
  then
  co-opt-u @ 0<> co-big @ and co-opt-u @ 65535 > or if
    cof-mb s" the optional header does not fit (at most 65535 bytes, and none with bigobj)." mb+ mb-get diag-e exit
  then
  co-comdats
  co-rel-init
  co-sections
  co-symbols
  co-chk-syms
  had-error @ 0= if co-indexes then
  co-crcs
  had-error @ if exit then
  bb-new co-hs !  bb-new co-bd !
  co-big @ if 56 else 20 then co-opt-u @ + ncs @ 40 * + co-pos0 !
  ncs @ 0 ?do i co-body1 loop
  co-falign
  bb-new { out }
  out co-pos co-header
  co-opt-u @ if co-opt-a @ co-opt-u @ out put-bytes then
  co-hs @ sb$ out put-bytes  co-bd @ sb$ out put-bytes
  cs-syms @ sb$ out put-bytes  cs-strs @ sb$ out put-bytes
  o-obj-a @ o-obj-u @ w/o create-file ?dup if
    { ior } drop
    mb-reset s"  error - cannot create COFF output file '" mb+ o-obj-a @ o-obj-u @ mb+ s" ': " mb+
    o-obj-a @ o-obj-u @ 2dup ior io-errno mb-oserr mb-get diag-e exit
  then
  { fid }
  out sb$ fid write-file throw
  fid close-file throw
  mb-reset s" coff: wrote " mb+ o-obj-a @ o-obj-u @ mb+ s"  (" mb+ ncs @ mb-n s"  section(s), " mb+ cr-n @ mb-n
  s"  relocation(s), " mb+ symidx om-count mb-n s"  symbol(s))" mb+ mb-get etype ecr ;
