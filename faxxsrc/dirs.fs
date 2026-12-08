\ dirs.fs -- パターン側ディレクティブ (DirectiveProcessor の ELF 以外)

decimal

\ ---- 状態 ----
variable padding-v     \ 整数 (符号つき 64 ビットで足りる範囲を超えたら下位語)
variable bts           8 bts !
variable endian-big    false endian-big !
variable align-v       16 align-v !
variable passthru      variable eol-on    variable textmode
\ テキスト置換モードで `!L` の式を読んでいる間だけ立つ印。このとき未定義ラベルは
\ 値 0 として続けるので、label-value-impl は `Label undefined` を出さない (3.18 節)。
\ axx.py の _textmode_lcap、caxx.c の textmode_lcap と同じ。
variable textmode-lcap  false textmode-lcap !
1 lazy-om chkmap              \ 変数 -> arr (許すシンボル、'' は省略可の印)
3 lazy-om enumdefs            \ 変数 -> [names arr][expr a][expr u]
1 lazy-om vartabs             \ 変数 -> om (名前 -> q)  (.unordered の .map)
1 lazy-om freed-subs
0 constant pad-init
variable unordered-on

\ VLIW の状態
variable vliw-bits  variable vliw-instbits  variable vliw-tmplbits  variable vliw-flag
variable vliw-nopn                     \ NOP のバイト数
create vliw-nop 1024 allot
variable vliw-mode                     \ .vliw の組み方 (0 fixed / 1 var / 2 pack)
create vliw-noptext 256 allot          \ 埋める NOP をパターンで組むときの命令
variable vliw-noptext-n                \ その長さ (0 なら NOP のバイトで埋める)
variable vliw-ninst                    \ fixed のバンドルの命令の数 (埋める NOP の !!# の始まり)
defer vliw-normalize ( a u -- a' u' )  \ normalize-ws (line1.fs で結ぶ)
variable vliw-set                      \ EPIC の組の個数
4096 constant VLIW-SET-MAX
create vliw-idx-a VLIW-SET-MAX cells allot      \ 各組の添字リスト (arr ポインタ)
create vliw-pat-a VLIW-SET-MAX cells allot
create vliw-pat-u VLIW-SET-MAX cells allot
create vliw-stops-a VLIW-SET-MAX cells allot    \ 各組の束の途中の停止 (ビット k がスロット k の後ろ)
create vliw-num-a VLIW-SET-MAX cells allot      \ 各組の束の形式の番号 (番号つきの .vliwlayout。0 なら既定)
variable vliw-lowfirst                 \ スロット 0 を下位に置くか (命令のビット数を負に書いたとき)
\ いま -o のリロケーションを付けている束の、位置の決め方 (axx.py の _VBundle、caxx.c の VBundle)。vbr-on が 0 なら
\ 束の外か、決め方がふつうの行と同じ束 (var・pack の既定)。vbr-n 個のスロットの、命令のワード (参照のワード位置の
\ 並びの中) の頭・数、バンドルの値の中の幅・いちばん下のビット・続いているか、束の番地からのバイト (位置が式の
\ とき) は vbr@ の 0〜5。vbr-nb はバンドルのワード数、vbr-word は位置が欄の本当のワード位置か、vbr-pcoff は
\ PC 相対の基点が r_offset か、vbr-lm は .vliwlayout のマスクの並び (bq の並び) か 0、vbr-fa vbr-fu は型を選ぶ関数
variable vbr-on  0 vbr-on !  variable vbr-n  variable vbr-nb  variable vbr-word  variable vbr-pcoff
variable vbr-lm  variable vbr-fa  variable vbr-fu  0 vbr-fu !
variable vbr-a  0 vbr-a !  variable vbr-cap  0 vbr-cap !
: vbr@ ( k i -- a ) swap 6 * + cells vbr-a @ + ;
: vbr-alloc ( n -- ) { n }
  n vbr-cap @ > if
    vbr-a @ ?dup if free throw then
    n 6 * cells allocate throw vbr-a !  n vbr-cap !
  then ;
\ `.vliwlayout` (fixed のバンドルの欄の置き場所) と `.vliwsub` (入れ子のバンドル) の宣言。
\ 写しを 1 回の move で取れるように 1 つの領域に並べる (caxx.c の VliwGeo)。
256 constant VLIW-MAXMASK          \ スロットのマスクの数の上限
\ 束のビット数の上限。.vliw の NOP と .vliwlayout のマスクは、数をそのまま書けばこの幅まで書ける (axx.py の
\ VLIW_MAXBITS)。bq はこの幅までのマスク (MBQ バイト、ビット p はバイト p/8 のビット p mod 8。axx.py では int)
8192 constant VLIW-MAXBITS
VLIW-MAXBITS 8 / constant MBQ
: bq-bit ( a p -- f ) { a p }
  p 0< p VLIW-MAXBITS >= or if false exit then
  a p 3 rshift + c@ p 7 and rshift 1 and 0<> ;
: bq-set ( a p -- ) { a p }
  p 0< p VLIW-MAXBITS >= or if exit then
  a p 3 rshift + dup c@ 1 p 7 and lshift or swap c! ;
: byte-popcnt ( c -- n ) 0 8 0 ?do over i rshift 1 and + loop nip ;
: bq-popcnt ( a -- n ) { a } 0 MBQ 0 ?do a i + c@ byte-popcnt + loop ;
: bq-zero? ( a -- f ) { a } true MBQ 0 ?do a i + c@ if drop false leave then loop ;
: bq-overlap? ( a b -- f ) { a b } false MBQ 0 ?do a i + c@ b i + c@ and if drop true leave then loop ;
: bq-or! ( a b -- ) { a b } MBQ 0 ?do a i + c@ b i + c@ or a i + c! loop ;          \ a |= b
\ 立っているいちばん上のビットの位置 + 1 (0 なら 0。Python の int.bit_length())
: bq-bitlen ( a -- n ) { a } 0 VLIW-MAXBITS 0 ?do a i bq-bit if drop i 1+ then loop ;
\ 番号つきの .vliwlayout (束の形式。.epic の番号が選ぶ) の 1 項目: [番号][束のビット数 (0 なら既定)]
\ [スロットのマスクの数][テンプレートのマスク (bq の番地)][スロットのマスクの並び (bq の並びの番地)]
5 cells constant LAYSZ
0 constant VG-HASL                 \ 番号のない .vliwlayout があるか
1 cells constant VG-NLS            \ スロットのマスクの数
2 cells constant VG-HASS           \ .vliwsub があるか
3 cells constant VG-SBITS          \ 入れ子のバンドルのビット数
4 cells constant VG-SN             \ その命令のビット数
5 cells constant VG-NSM            \ そのスロットのマスクの数
6 cells constant VG-FNU            \ 語を出す関数の名前の長さ (0 なら値のバイト)
8 cells constant VG-FN             \ 関数の名前 (128 バイト)
VG-FN 128 + constant VG-LT         \ テンプレートのマスク (bq の番地。vbytes-intern の表)
VG-LT 1 cells + constant VG-LS     \ スロットのマスクの並び (bq の並びの番地。vbytes-intern の表)
VG-LS 1 cells + constant VG-ST     \ 入れ子のテンプレートのマスク
VG-ST QB + constant VG-SS          \ 入れ子のスロットのマスクの並び (q の並びの番地)
VG-SS 1 cells + constant VG-SUBN   \ 2 段目〜の入れ子の宣言の表の番地 (SUBDSZ ずつ。2 段目が頭。vbytes-intern の表)
VG-SUBN 1 cells + constant VG-NSUBD  \ その表の段の数
VG-NSUBD 1 cells + constant VG-HASR  \ .vliwreloc があるか (axx.py の VLIWState の reloc)
VG-HASR 1 cells + constant VG-RWORD  \ 位置が word か
VG-RWORD 1 cells + constant VG-RPCOFF  \ PC の基点が offset か
VG-RPCOFF 1 cells + constant VG-RPOS   \ 位置の式の綴り (a u。intern の表)
VG-RPOS 2 cells + constant VG-RFN      \ 型を選ぶ関数の名前 (a u。intern の表)
VG-RFN 2 cells + constant VG-LBITS     \ 番号のない .vliwlayout の束のビット数 (0 なら .vliw のビット数)
VG-LBITS 1 cells + constant VG-LAYS    \ 番号つきの .vliwlayout の表 (LAYSZ ずつ番号の順。vbytes-intern の表)
VG-LAYS 1 cells + constant VG-NLAYS    \ その数
VG-LT VG-HASS - constant SUBDA                 \ 1 つの段の宣言の前半 (VG-HASS 〜 VG-FN の終わり)
VG-SUBN VG-ST - constant SUBDB                 \ 後半 (VG-ST 〜 VG-SS の終わり)
SUBDA SUBDB + constant SUBDSZ
VG-NLAYS 1 cells + constant VGSZ
create vgeo VGSZ allot  vgeo VGSZ erase
\ スロットのマスクの並びを、同じ中身のものは 1 つにまとめた表に置き、その番地を返す (宣言は照合のたびに
\ 処理し直すので、写しには番地だけを持つ。caxx.c の vliw_mask_intern())
4096 constant VMI-MAX
create vmi-tab VMI-MAX 2* cells allot  variable vmi-n  0 vmi-n !
\ n バイトの並び src を、同じ中身のものは 1 つにまとめた表に置き、その番地を返す (段の宣言の表)
create vbi-tab VMI-MAX 2* cells allot  variable vbi-n  0 vbi-n !
: vbytes-intern ( src n -- a ) { src n }
  vbi-n @ 0 ?do
    vbi-tab i 2* cells + @ { ea }
    vbi-tab i 2* 1+ cells + @ n = if ea n src n compare 0= if ea unloop exit then then
  loop
  n 1 max allocate throw { na }
  src na n move
  vbi-n @ VMI-MAX < if na vbi-tab vbi-n @ 2* cells + !  n vbi-tab vbi-n @ 2* 1+ cells + !  1 vbi-n +! then
  na ;
: vmask-intern ( src n -- a ) { src n }
  vmi-n @ 0 ?do
    vmi-tab i 2* cells + @ { ea }
    vmi-tab i 2* 1+ cells + @ n = if ea n QB * src n QB * compare 0= if ea unloop exit then then
  loop
  n QB * 1 max allocate throw { na }
  src na n QB * move
  vmi-n @ VMI-MAX < if na vmi-tab vmi-n @ 2* cells + !  n vmi-tab vmi-n @ 2* 1+ cells + !  1 vmi-n +! then
  na ;
: vg ( off -- a ) vgeo + ;
\ 段 lv (2〜9) の宣言の置き場。1 段目は VG-HASS などの欄そのもの。入れ子の段 lv を組む間は、その段の
\ 宣言をこの欄へ写して使う (sub-load)
create subd-none SUBDSZ allot  subd-none SUBDSZ erase     \ 宣言の無い段
: subd@ ( lv -- a ) 2 - dup 0>= over VG-NSUBD vg @ < and if SUBDSZ * VG-SUBN vg @ + else drop subd-none then ;
: sub-save ( dst -- ) { d } VG-HASS vg d SUBDA move  VG-ST vg d SUBDA + SUBDB move ;
: sub-load ( src -- ) { s } s VG-HASS vg SUBDA move  s SUBDA + VG-ST vg SUBDB move ;
: sub-has? ( lv -- f ) dup 1 = if drop VG-HASS vg @ exit then dup 2 < over 255 > or if drop false exit then subd@ @ ;
\ 番号 num の束の形式 (番号つきの .vliwlayout の項目の番地。無ければ 0)
: vg-layout ( num -- a|0 ) { num }
  VG-NLAYS vg @ 0 ?do VG-LAYS vg @ i LAYSZ * + dup @ num = if unloop exit then drop loop 0 ;
variable vsub-on                    \ 入れ子のバンドルの中の命令を組んでいるか

\ エラー文言
2 lazy-om errtab               \ 10 進の番号 -> (a u) を値に持つ (value[0]=a [1]=u)
: errtab-init ( -- )
  errtab om-clear ;
: err-set ( code a u -- ) { c a u } c n>s errtab om-put a u hdup rot s! ;
: err-init ( -- )
  errtab-init
  1 s" Invalid syntax." err-set
  2 s" Address out of range." err-set
  3 s" Value out of range." err-set
  5 s" Register out of range." err-set
  6 s" Port number out of range." err-set ;
' err-init drop

: dir-var ( a u -- a' u' true | false )               \ 変数名 (小文字にして返す)
  trim 2dup var-name? 0= if 2drop false exit then slower 2dup varnames om-put drop true ;

\ 要素リストを展開する (elem_list_expand)。'' は省略可の印。
: count-ch ( a u c -- n ) { a u c } 0 u 0 ?do a i + c@ c = if 1+ then loop ;
: elem-total ( a u -- n ) { a u }                       \ 配列の展開後の項目数の上限
  a u 44 count-ch 2 +  { tot }  0 { st }
  u 1+ 0 ?do
    i u = a i + c@ 44 = or if
      a st + i st - trim supper asym-get ?dup if arr-n tot + to tot then
      i 1+ to st
    then
  loop tot ;
: elem-list-expand ( a u -- l ) { a u }
  a u elem-total lst-new { out }
  0 { st }
  u 1+ 0 ?do
    i u = a i + c@ 44 = or if
      a st + i st - trim supper { ta tu }
      ta tu s" " str=cs ta tu s\" \"\"" str=cs or ta tu s" ''" str=cs or if
        s" " out lst-add-str
      else
        ta tu asym-get ?dup if
          { arr } arr arr-n 0 ?do
            arr i arr-item item-kind 1 = if arr i arr-item item-str supper out lst-add-str
            else arr i arr-item item-q q>dec out lst-add-str then
          loop
        else ta tu out lst-add-str then
      then
      i 1+ to st
    then
  loop
  out ;

: omit-list-from-names ( l -- arr ) { l }               \ '' は 1 つだけ残す
  l lst-n 1+ lst-new { r }  false { sawo }
  l lst-n 0 ?do
    l i lst-item item-str { a u }
    u 0= if sawo 0= if s" " r lst-add-str true to sawo then
    else a u r lst-add-str then
  loop
  r arr-from-list ;

: chk-get ( a u -- arr|0 ) chkmap om-find ?dup if @ else 0 then ;
: chk-set ( a u arr -- ) { a u arr } a u chkmap om-put dup @ arr-free arr swap ! ;
: chk-del ( a u -- ) chkmap om-find ?dup if dup @ arr-free 0 swap ! then ;
: chk-clear-all ( -- ) chkmap om-used 0 ?do
    i chkmap om-live? if i chkmap om-val dup @ arr-free 0 swap ! then loop chkmap om-clear ;
: chk-del2 ( a u -- ) 2dup chk-del chkmap om-del ;

\ ---- .setsym ----
variable sym-target                    \ 数値シンボルの書き込み先 (numsyms か patsyms)
: sym-store-num ( ka ku q -- ) { ka ku q } ka ku sym-target @ om-put q swap q! ;

: exec-setsym ( row -- ) { r }
  r 1 rf trim { f1a f1u }  r 2 rf { f2a f2u }
  f1u if f1a f1u supper f2a f2u else
    f2u if f2a f2u trim supper 0 0 else
      s"  error - .setsym directive requires at least a symbol name" diag-e exit
    then
  then
  { ka ku va vu }
  \ ( 値欄 ) は va vu。f1u == 0 の場合 va vu は空
  va vu lstrip { la lu }
  lu 0> if la c@ 34 = else false then if
    ka ku la lu tmpl-inner ssym-set exit
  then
  lu 0> if la c@ 91 = else false then if
    ka ku la lu arr-items-from-text arr-from-list asym-set exit
  then
  ka ku la lu symbol-copy-from-name if exit then
  ka ku va vu symbol-set-from-text if exit then
  vu 0> if va vu 0 expr-pat drop else 0 qn then
  ka ku rot sym-store-num ;
