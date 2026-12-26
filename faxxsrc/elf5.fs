\ elf5.fs -- -o のラベル参照の追跡 (label_refs_seen / var_to_label / insn_reloc_hint)

decimal


\ ---- .reloc の宣言 (変数名 -> rtype mask pairs) ----
3 lazy-om rcon
1 lazy-om reloc-badname

\ ---- 参照の記録 ----
8 cells constant REFSZ
16384 constant MAXREFS
MAXREFS REFSZ * lazy refs
variable nrefs
: ref@ ( i -- addr ) REFSZ * refs + ;
\ 参照: [0]=name-a [1]=name-u [2]=widx [3]=未使用 [4..7]=q
: ref-add ( a u q widx -- ) { a u q w }
  nrefs @ MAXREFS >= if exit then
  nrefs @ ref@ { e }
  a u intern e cell+ ! e !
  w e 2 cells + !
  q e 4 cells + q!
  1 nrefs +! ;
: ref-name ( e -- a u ) dup @ swap cell+ @ ;
: ref-widx ( e -- w ) 2 cells + @ ;
: ref-q ( e -- q ) 4 cells + ;

\ ---- 文の `名前@型名` (参照ごとの型。axx.py の ElfState.ref_rtypes) ----
\ 追加だけの表で、行の頭で空にし、試行の巻き戻しは個数で行う。その文のその名前への参照に、
\ ラベルの型より先に効く
4096 constant MAXRRT
create rrt-a MAXRRT cells allot  create rrt-u MAXRRT cells allot  create rrt-t MAXRRT cells allot
variable nrrt  0 nrrt !
: rrt-find ( a u -- rt|-1 ) { a u } -1 { r }
  nrrt @ 0 ?do i cells rrt-a + @ i cells rrt-u + @ a u str=cs if i cells rrt-t + @ to r leave then loop r ;
: rrt-push ( a u rt -- ) { a u rt }
  nrrt @ MAXRRT >= if exit then
  a u intern nrrt @ cells rrt-u + !  nrrt @ cells rrt-a + !
  rt nrrt @ cells rrt-t + !  1 nrrt +! ;
: rts-c? ( c -- f ) dup 95 = over digc? or over 65 91 within or swap 97 123 within or ;
\ ラベル (a u) の直後の `@型名` を読む。`@` の前後に空白が無く、型名が -m の機種の名前表か
\ .elftype の名前のときだけ。パターンが式の変数の直後に `@` を書いていれば (`!a@!b`・`!v@L`) 読まない
\ (その `@` はパターンの文字。match2.fs の at-follows?)。-o の追跡中なら、この文のその名前への参照の型として覚える
\ (axx.py の ExpressionEvaluator._ref_type_suffix() と同じ)
: ref-type-suffix-impl ( a u -- ) { wa wu }
  ref-sfx-off @ cur 64 <> or if exit then
  1 { j }
  begin j ch rts-c? while j 1+ to j repeat
  j 1 = if exit then
  ex-a @ ep @ + 1+ j 1- { na nu }
  na nu reloc-named { rt }
  rt 0< if exit then
  j adv
  trk-on @ 0= if exit then
  wa wu rrt-find { old }
  old 0>= old rt <> and if
    mb-reset s"  error - '" mb+ wa wu mb+ s" ' has two relocation types in one statement ('@" mb+
    old mt-rev@ mb+ s" ' and '@" mb+ na nu mb+ s" ')." mb+ mb-get diag-e exit
  then
  old 0< if wa wu rt rrt-push then ;
bind ref-type-suffix-impl ref-type-suffix

\ ---- 入れ子のバンドルの語の中の型の欄 (axx.py の ElfState.sub_fields) ----
\ [0]=語のワード位置 [1]=name-a [2]=name-u [3]=型 [4]=語の中のマスク [5]=語のバイト数 [6..9]=加数 q
\ [10..26]=追加の再配置 (pairs と同じ形: 個数、型と語の頭からの位置の対) [27..30]=語の中のマスク (q)
\ [31..97]=欄の在りか (NESTSZ。elf9.fs の nest-apply が使う)
\ 入れ子のバンドルの中の欄の在りか (axx.py の _Nest、caxx.c の ElfNest): [0]=段の数 [1]=d0 [2]=iw
\ [3]=窓の中の欄のマスク、段 k は 4 + 8k セルから [0..3]=スロットのマスク (q) [4]=幅 [5]=語のバイト数
\ [6]=親の段の命令の中の語の位置 (いちばん外は、リロケーションの位置から語の頭までのバイト) [7]=束の段のマスク
\ (bq の番地。0 なら [0..3] の q) [8]=語から拾う位置の並び (幅 [4] 個のセル。-1 は拾わない。関数が欄を動かした
\ 段。0 ならマスク)。段は外から順
4 255 9 * + cells constant NESTSZ       \ 入れ子の欄は 255 段まで (vbr-fix が外に足す 1 段は別に確保する)
: nest-lv ( nest k -- a ) 9 * 4 + cells + ;
31 cells NESTSZ + constant SUBFSZ
27 cells constant SUBF-MQ
31 cells constant SUBF-NEST
256 constant MAXSUBF
MAXSUBF SUBFSZ * lazy subfs
variable nsubf  0 nsubf !
: subf@ ( i -- addr ) SUBFSZ * subfs + ;
: subf-add ( w a u rt maskq nb q p nest -- ) { w a u rt m nb q p ns }
  nsubf @ MAXSUBF >= if exit then
  nsubf @ subf@ { e }
  w e !  a u intern e 2 cells + ! e cell+ !  rt e 3 cells + !  m @ e 4 cells + !  nb e 5 cells + !
  m e SUBF-MQ + q!  ns e SUBF-NEST + NESTSZ move
  q e 6 cells + q!
  p if p e 10 cells + p @ 2* 1+ cells move else 0 e 10 cells + ! then
  1 nsubf +! ;

\ ---- ヒント ----
8 cells constant HSZ
4096 constant MAXH
MAXH HSZ * lazy hints
variable nhints
: hint@ ( i -- addr ) HSZ * hints + ;
\ [0]=kind (0 型つき / 1 'v' / 2 'd') [1]=widx [2]=a1 [3]=a2 [4]=a3 [5..]=q は別領域に
\ q は 4 セル必要なので 2 つの表に分ける
MAXH QB * lazy hintq
: hint-find ( kind widx -- idx|-1 ) { k w }
  nhints @ 0 ?do
    i hint@ { e }
    e @ k = e cell+ @ w = and if i unloop exit then
  loop -1 ;
\ setdefault。追加できたら添字、既にあれば -1
: hint-add ( kind widx -- idx|-1 ) { k w }
  k w hint-find 0>= if -1 exit then
  nhints @ MAXH >= if -1 exit then
  nhints @ { n }  n hint@ { e }
  k e !  w e cell+ !  0 e 2 cells + !  0 e 3 cells + !  0 e 4 cells + !
  n QB * hintq + QB erase
  1 nhints +!  n ;
: hint-q ( idx -- q ) QB * hintq + ;

\ ---- var_to_label ----
\ kind: 0 なし / 1 (name, value) / 2 リスト / 3 ラベル差 / 4 曖昧 (None)
create v2l-kind NVARS cells allot
create v2l-ptr  NVARS cells allot
: v2l-clear ( -- ) v2l-kind nvslots @ cells erase  v2l-ptr nvslots @ cells erase ;
\ 写し: [個数][kind * NVARS][ptr * NVARS]。写すのは名前のある変数だけで、写したあとに名前のついた
\ 変数は、戻すときに 0 (なし) にする
NVARS 2 * 1+ cells constant V2LSZ
: v2l-out ( dst -- ) { d }
  nvslots @ { cnt }
  cnt d !
  v2l-kind d cell+ cnt cells move
  v2l-ptr d cell+ NVARS cells + cnt cells move ;
: v2l-in ( src -- ) { s }
  s @ { cnt }
  s cell+ v2l-kind cnt cells move
  s cell+ NVARS cells + v2l-ptr cnt cells move
  nvslots @ cnt - { more }
  more 0> if
    cnt cells v2l-kind + more cells erase
    cnt cells v2l-ptr + more cells erase
  then ;

\ 単一: [0]=a [1]=u [2..5]=q
: sg-new ( a u q -- p ) { a u q }
  6 cells ar-alloc { p }
  a u intern p cell+ ! p !
  q p 2 cells + q!  p ;
: sg-name ( p -- a u ) dup @ swap cell+ @ ;
: sg-q ( p -- q ) 2 cells + ;
\ リスト: [0]=n, 各項 6 セル
: ls-n ( p -- n ) @ ;
: ls-ent ( p i -- e ) 6 * 1+ cells + ;
: ls-new2 ( sg1 a u q -- p ) { s1 a u q }
  1 6 2 * + cells ar-alloc { p }
  2 p !
  s1 p 0 ls-ent 6 cells move
  a u intern p 1 ls-ent cell+ ! p 1 ls-ent !
  q p 1 ls-ent 2 cells + q!  p ;
: ls-append ( p a u q -- p' ) { p a u q }
  p ls-n { n }
  1 n 1+ 6 * + cells ar-alloc { r }
  n 1+ r !
  p cell+ r cell+ n 6 * cells move
  a u intern r n ls-ent cell+ ! r n ls-ent !
  q r n ls-ent 2 cells + q!  r ;

\ 取り込み中の変数 slot に 2 つ目以降のラベルが見えたとき
: v2l-second ( slot a u q -- ) { sl a u q }
  d-diff om-count 0> d-diff-t om-count 0> or mt-pcg? or 0= if 4 sl cells v2l-kind + ! exit then
  sl cells v2l-kind + @ case
    1 of sl cells v2l-ptr + @ a u q ls-new2 sl cells v2l-ptr + !  2 sl cells v2l-kind + ! endof
    2 of sl cells v2l-ptr + @ a u q ls-append sl cells v2l-ptr + ! endof
    4 sl cells v2l-kind + !
  endcase ;

\ ---- ラベルの読み ----
: trk-note-label ( a u q -- ) { a u q }
  trk-on @ 0= if exit then
  undef-flag @ if exit then
  a u lab-find ?dup if
    dup lab-equ? if lab-rtype 0>= 0= if exit then else drop then
  then
  trk-cap @ 0>= if
    trk-cap @ { sl }
    sl cells v2l-kind + @ 0= if
      a u q sg-new sl cells v2l-ptr + !  1 sl cells v2l-kind + !
    else sl a u q v2l-second then
  else trk-widx @ 0>= if a u q trk-widx @ ref-add then then ;
bind trk-note-label elf-note-label

\ ---- 変数の読み ----
: rcon-for ( slot -- sl|0 ) vslot-name rcon om-find ;
: rc-rt ( sl -- rt ) @ ;
: rc-mask ( sl -- m ) cell+ @ ;
: rc-pairs ( sl -- p ) 2 cells + @ ;

: note-var-diff ( slot x p -- ) { sl x p }
  p @ { nt } p 1 cells + { tot }
  \ p: [0]=nterms [1..4]=total q [5..]=項 (sign, a, u)
  \ 最初の足す項 (無ければ最初の項) の名前
  p 5 cells + 1 cells + @ p 5 cells + 2 cells + @ { ka ku }
  nt 0 ?do
    p 5 cells + i 3 * cells + { t }
    t @ 0> if t cell+ @ t 2 cells + @ to ku to ka leave then
  loop
  ka ku tot trk-widx @ ref-add
  x qundef-derived? if q0 else x tot q- then { cst }
  2 trk-widx @ hint-add { hi }
  hi 0>= if
    hi hint@ { e }
    p e 2 cells + !
    sl rcon-for ?dup if dup rc-rt e 3 cells + ! rc-mask else -1 e 3 cells + ! 0 then e 4 cells + !
    cst hi hint-q q!
  then ;

: trk-note-var ( slot x -- ) { sl x }
  trk-on @ 0= trk-widx @ 0< or if exit then
  sl 0< if exit then
  sl cells v2l-kind + @ case
    3 of sl x sl cells v2l-ptr + @ note-var-diff endof
    1 of
      sl cells v2l-ptr + @ { p }
      p sg-name p sg-q trk-widx @ ref-add
      x qundef-derived? 0= if
        1 trk-widx @ hint-add { hi }
        hi 0>= if x p sg-q q- hi hint-q q! then
        sl rcon-for ?dup if
          { rc }
          0 trk-widx @ hint-add { hj }
          hj 0>= if
            hj hint@ { e }
            rc rc-rt e 2 cells + !  rc rc-mask e 3 cells + !  rc rc-pairs e 4 cells + !
            x p sg-q q- hj hint-q q!
          then
        then
      then
    endof
  endcase ;
bind trk-note-var elf-note-var

\ 1 つの変数スロットの「取り込んだラベル」を消す (.db などが値ごとに使う)
: trk-v2l-slot-clear ( slot -- ) { sl } 0 sl cells v2l-kind + !  0 sl cells v2l-ptr + ! ;
bind trk-v2l-slot-clear v2l-slot-clear
: trk-v2l-slot-kind ( slot -- k ) cells v2l-kind + @ ;
bind trk-v2l-slot-kind v2l-slot-kind

\ ---- ラベル差 (_elf_diff_resolve) ----
64 constant DRMAX
create dr-ka DRMAX cells allot  create dr-ku DRMAX cells allot       \ 鍵 (大文字)
create dr-na DRMAX cells allot  create dr-nu DRMAX cells allot       \ 元の綴り
create dr-q  DRMAX QB * allot
create dr-cf DRMAX cells allot  create dr-seen DRMAX cells allot
create dr-ord DRMAX cells allot
create dr-stk 64 cells allot
variable dr-n  variable dr-nord

: diff-word? ( c -- f ) dup alnc? over 95 = or over 46 = or swap 36 = or ;

: dr-find ( a u -- idx|-1 ) { a u }
  dr-n @ 0 ?do i cells dr-ka + @ i cells dr-ku + @ a u str=cs if i unloop exit then loop -1 ;

\ pend: n 個の 6 セル項 (a u q4) の並び
: dr-load ( pend n -- ok ) { pend n }
  n DRMAX > if false exit then
  0 dr-n !
  n 0 ?do
    pend i 6 * cells + { e }
    e ref-name supper { ka ku }
    ka ku dr-find 0>= if false unloop exit then
    ka i cells dr-ka + !  ku i cells dr-ku + !
    e @ i cells dr-na + !  e cell+ @ i cells dr-nu + !
    e 2 cells + i QB * dr-q + q!
    0 i cells dr-cf + !  0 i cells dr-seen + !
    1 dr-n +!
  loop
  0 dr-nord !
  true ;

: dr-run ( ta tu -- p|0 ) { ta tu }
  1 dr-stk !  0 { sp }  1 { sign }  true { expect }  0 { ci }
  begin ci tu < while
    ta ci + c@ { c }
    c 32 = c 9 = or c 0= or if ci 1+ to ci else
    c 43 = c 45 = or if
      c 45 = if -1 else 1 then { sg }
      expect if sign sg * to sign else sg to sign true to expect then
      ci 1+ to ci
    else c 40 = if
      expect 0= sp 62 > or if 0 exit then
      dr-stk sp cells + @ sign * dr-stk sp 1+ cells + !  sp 1+ to sp  1 to sign
      ci 1+ to ci
    else c 41 = if
      sp 0= expect or if 0 exit then
      sp 1- to sp  ci 1+ to ci
    else c diff-word? c 39 = or if
      expect 0= if 0 exit then
      ci { j }
      c 39 = if
        ci 1+ { k }
        begin k tu < if ta k + c@ 39 <> else false then while k 1+ to k repeat
        k tu >= if 0 exit then
        k 1+ to j
      else
        begin j tu < if ta j + c@ diff-word? else false then while j 1+ to j repeat
        ta ci + j ci - supper dr-find { ix }
        ix 0>= if
          ix cells dr-seen + @ 0= if
            1 ix cells dr-seen + !  0 ix cells dr-cf + !
            ix dr-nord @ cells dr-ord + !  1 dr-nord +!
          then
          ix cells dr-cf + @ dr-stk sp cells + @ sign * + ix cells dr-cf + !
        then
      then
      false to expect  1 to sign  j to ci
    else 0 exit
    then then then then then
  repeat
  sp 0<> expect or if 0 exit then
  dr-nord @ dr-n @ <> if 0 exit then
  dr-nord @ 0 ?do
    dr-ord i cells + @ cells dr-cf + @ abs 1 <> if 0 unloop exit then
  loop
  \ 結果: [0]=nt [1..4]=total [5..]=項
  dr-nord @ 3 * 5 + cells ar-alloc { p }
  dr-nord @ p !
  q0 { tot }
  dr-nord @ 0 ?do
    dr-ord i cells + @ { ix }
    ix cells dr-cf + @ { cf }
    cf p 5 cells + i 3 * cells + !
    ix cells dr-na + @ p 5 cells + i 3 * cells + cell+ !
    ix cells dr-nu + @ p 5 cells + i 3 * cells + 2 cells + !
    cf qn ix QB * dr-q + q* tot q+ to tot
  loop
  tot p 1 cells + q!
  p ;

\ 変数 slot の取り込みが終わったところ
: v2l-finish ( slot ta tu -- ) { sl ta tu }
  trk-on @ 0= if exit then
  sl 0< if exit then
  sl cells v2l-kind + @ { kd }
  kd 2 = if
    sl cells v2l-ptr + @ { lp }
    lp cell+ lp ls-n dr-load if ta tu dr-run else 0 then ?dup if
      sl cells v2l-ptr + !  3 sl cells v2l-kind + !
    else 4 sl cells v2l-kind + ! then
    exit
  then
  kd 1 = if
    sl cells v2l-ptr + @ { sp }
    sl rcon-for 0= mt-pcg? and if
      12 cells ar-alloc { two }
      sp two 6 cells move
      s" $$" intern two 6 cells + cell+ ! two 6 cells + !
      loc-counter two 6 cells + 2 cells + q!
      two 2 dr-load if
        ta tu dr-run ?dup if
          { r }
          r @ 2 = if
            r 5 cells + @ { s0 }  r 8 cells + @ { s1 }
            r 5 cells + 1 cells + @ r 5 cells + 2 cells + @ { a0 u0 }
            r 8 cells + 1 cells + @ r 8 cells + 2 cells + @ { a1 u1 }
            sp sg-name { na nu }
            s0 -1 = if a0 u0 s" $$" str=cs s1 1 = and a1 u1 na nu str=cs and else false then
            s0 1 = if a0 u0 na nu str=cs s1 -1 = and a1 u1 s" $$" str=cs and or then
            if
              r sl cells v2l-ptr + !  3 sl cells v2l-kind + !  exit
            then
          then
        then
      then
    then
    sp 1 dr-load if
      ta tu dr-run ?dup if
        { r }
        r 5 cells + @ 0< if
          d-diff om-count 0> d-diff-t om-count 0> or if
            r sl cells v2l-ptr + !  3 sl cells v2l-kind + !
          else 4 sl cells v2l-kind + ! then
        then
      then
    then
  then ;
bind v2l-finish elf-cap-finish

\ ---- 行の始め・終わり ----
: trk-line-begin ( -- )
  pass @ 2 = o-obj-u @ 0<> and if
    true trk-on !  0 nrefs !  -1 trk-widx !  -1 trk-cap !  0 nhints !  v2l-clear  0 ndbreaks !  0 nddfields !
    0 nsubf !  0 nrrt !
  then ;
: trk-line-end ( -- ) false trk-on ! ;
bind trk-line-begin elf-line-begin
bind trk-line-end elf-line-end

\ -o のパス 2 で、次の VLIW のスロットの参照をバンドルの中のワード位置 base から積む。
\ full なら行の頭と同じに、積んだ参照も捨てる (axx.py の VLIWProcessor._track_slot() と同じ)。
: trk-slot-begin ( base full -- ) { base full }
  pass @ 2 = o-obj-u @ 0<> and 0= if exit then
  full if 0 nrefs !  0 nhints !  0 ndbreaks !  0 nddfields !  0 nsubf !  0 nrrt ! then
  true trk-on !  -1 trk-widx !  -1 trk-cap !  v2l-clear  base trk-base !
  \ 前のスロットの欄と、同じラベルを読むこのスロットの欄を 1 つにまとめない
  base if base dbreak+ then ;
: trk-slot-end ( -- ) false trk-on !  0 trk-base ! ;
: trk-has-refs? ( -- f ) false nrefs @ 0 ?do i ref@ ref-widx 0>= if drop true leave then loop  nsubf @ 0> or ;
bind trk-slot-begin elf-slot-begin
bind trk-slot-end elf-slot-end
bind trk-has-refs? elf-has-refs?

\ ---- vliw.fs の vliw-hook ----
: refs-since? ( n0 -- f ) { n0 } false nrefs @ n0 max n0 ?do i ref@ ref-widx 0>= if drop true leave then loop ;
\ `nest=` の関数を (値, !!#, !!!) で呼び、出したワードと返り値を objl に積む (axx.py の _subbundle())
variable vsub-quiet  false vsub-quiet !       \ 真なら関数の誤りの診断を出さない (sr-probe の試し)
: vsub-call ( w slot cnt -- ok ) { w sl cn }
  VG-FN vgs VG-FNU vgs @ { fa fu }
  fa fu mfuncs om-find ?dup 0= if
    mb-reset s"  error - " mb+ sb-dname+ s" : no function named '" mb+ fa fu mb+ s" '." mb+ mb-get diag-e false exit
  then
  @ { fn }
  0 mia-top !
  3 cells mi-alloc { args }
  w mi-int args !  sl qn mi-int args cell+ !  cn qn mi-int args 2 cells + !
  fn args 3 ['] mini-run catch dup X-MINI = if
    drop vsub-quiet @ if false exit then
    mb-reset s"  error - " mb+ merr-buf merr-u @ mb+ mb-get diag-e false exit
  then
  throw
  { ret }
  nout @ 0 ?do mout i QB * + obj+ loop
  ret if
    ret v-arr? if
      ret ma-len 0 ?do
        ret i ma-ref { el }
        el v-str? if el v-str 0 ?do dup i + c@ obj-byte loop drop else el v-q obj+ then
      loop
    else ret v-str? if ret v-str 0 ?do dup i + c@ obj-byte loop drop else ret v-q obj+ then then
  then
  true ;
: vliw-hook-impl ( ... op -- ... )
  case
    0 of nrefs @ endof
    1 of refs-since? endof
    2 of vsub-call endof
  endcase ;
bind vliw-hook-impl vliw-hook

\ ---- 保存と復元 (候補の試行、[[ ]] の組合せ) ----
16 constant TFRAMES
create fr-nrefs TFRAMES cells allot
create fr-nhints TFRAMES cells allot
create fr-nrrt TFRAMES cells allot
TFRAMES V2LSZ * lazy fr-v2l
variable nfr
: trk-push-i ( -- )
  trk-on @ 0= if exit then
  nfr @ TFRAMES >= if exit then
  nrefs @ nfr @ cells fr-nrefs + !  nhints @ nfr @ cells fr-nhints + !  nrrt @ nfr @ cells fr-nrrt + !
  nfr @ V2LSZ * fr-v2l + v2l-out
  1 nfr +! ;
bind trk-push-i trk-push
: trk-top-restore-i ( -- )
  trk-on @ 0= if exit then
  nfr @ 0= if exit then
  nfr @ 1- { f }
  f cells fr-nrefs + @ nrefs !  f cells fr-nhints + @ nhints !  f cells fr-nrrt + @ nrrt !
  f V2LSZ * fr-v2l + v2l-in ;
bind trk-top-restore-i trk-top-restore
: trk-pop-i ( -- ) trk-on @ 0= if exit then nfr @ 0> if -1 nfr +! then ;
bind trk-pop-i trk-pop

\ ---- 最良の候補の写し ----
MAXREFS REFSZ * lazy best-refs
variable best-nrefs  variable best-base-r
MAXH HSZ * lazy best-hints
MAXH QB * lazy best-hintq
variable best-nhints  variable best-base-h
create best-v2l V2LSZ allot  0 best-v2l !
variable cand-nr  variable cand-nh  variable cand-nrr
create best-rrt-a MAXRRT cells allot  create best-rrt-u MAXRRT cells allot  create best-rrt-t MAXRRT cells allot
variable best-nrrt  variable best-base-rr
create cand-v2l V2LSZ allot  0 cand-v2l !
: trk-cand-begin-i ( -- )
  trk-on @ 0= if exit then
  nrefs @ cand-nr !  nhints @ cand-nh !  nrrt @ cand-nrr !
  cand-v2l v2l-out ;
bind trk-cand-begin-i trk-cand-begin
: trk-cand-best-i ( -- )
  trk-on @ 0= if exit then
  cand-nr @ best-base-r !  nrefs @ cand-nr @ - best-nrefs !
  best-nrefs @ 0 > if cand-nr @ ref@ best-refs best-nrefs @ REFSZ * move then
  cand-nrr @ best-base-rr !  nrrt @ cand-nrr @ - best-nrrt !
  best-nrrt @ 0> if
    cand-nrr @ cells rrt-a + best-rrt-a best-nrrt @ cells move
    cand-nrr @ cells rrt-u + best-rrt-u best-nrrt @ cells move
    cand-nrr @ cells rrt-t + best-rrt-t best-nrrt @ cells move
  then
  cand-nh @ best-base-h !  nhints @ cand-nh @ - best-nhints !
  best-nhints @ 0> if
    cand-nh @ hint@ best-hints best-nhints @ HSZ * move
    cand-nh @ hint-q best-hintq best-nhints @ QB * move
  then
  best-v2l v2l-out ;
bind trk-cand-best-i trk-cand-best
: trk-cand-restore-i ( -- )
  trk-on @ 0= if exit then
  cand-nr @ nrefs !  cand-nh @ nhints !  cand-nrr @ nrrt !
  cand-v2l v2l-in ;
bind trk-cand-restore-i trk-cand-restore
: trk-best-install-i ( -- )
  trk-on @ 0= if exit then
  best-base-r @ nrefs !
  best-nrefs @ 0> if best-refs nrefs @ ref@ best-nrefs @ REFSZ * move  best-nrefs @ nrefs +! then
  best-base-rr @ nrrt !
  best-nrrt @ 0> if
    best-rrt-a nrrt @ cells rrt-a + best-nrrt @ cells move
    best-rrt-u nrrt @ cells rrt-u + best-nrrt @ cells move
    best-rrt-t nrrt @ cells rrt-t + best-nrrt @ cells move
    best-nrrt @ nrrt +!
  then
  best-base-h @ nhints !
  best-nhints @ 0> if
    best-hints nhints @ hint@ best-nhints @ HSZ * move
    best-hintq nhints @ hint-q best-nhints @ QB * move
    best-nhints @ nhints +!
  then
  best-v2l v2l-in ;
bind trk-best-install-i trk-best-install

\ 誤り条件の事前評価 (pass1-probe) の前後
variable probe-nr  variable probe-nh  variable probe-widx
: trk-probe-begin-i ( -- ) nrefs @ probe-nr !  nhints @ probe-nh !  trk-widx @ probe-widx ! ;
bind trk-probe-begin-i trk-probe-begin
: trk-probe-end-i ( -- ) probe-nr @ nrefs !  probe-nh @ nhints !  probe-widx @ trk-widx ! ;
bind trk-probe-end-i trk-probe-end

\ ---- 出力語ごと ----
: trk-word-begin ( -- ) nobj @ trk-base @ + trk-widx ! ;
: trk-word-drop ( -- )                                 \ その語の参照を捨てる
  nrefs @ 0 ?do i ref@ ref-widx trk-widx @ = if -2 i ref@ 2 cells + ! then loop ;
: trk-call-drop-i ( w -- ) { w }
  nrefs @ 0 ?do i ref@ ref-widx w = if -2 i ref@ 2 cells + ! then loop
  nhints @ 0 ?do
    i hint@ { e }
    e cell+ @ w = e @ 2 <> and if -2 e cell+ ! then
  loop ;
bind trk-call-drop-i elf-call-drop
bind trk-word-begin elf-word-begin
bind trk-word-drop elf-word-drop

: trk-shift-refs ( n -- ) { n }
  nrefs @ 0 ?do i ref@ 2 cells + { p } p @ 0>= if n p +! then loop ;
bind trk-shift-refs elf-shift-refs
