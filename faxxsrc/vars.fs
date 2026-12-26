\ vars.fs -- パターン変数の束縛 (caxx.c の PatVar / var_slot)
\
\ 名前は小文字で正規化して番号 (slot) を振る。値・未定義印・浮動小数点印・
\ 写し取った綴りを slot ごとに持つ。束縛はパターン 1 行 (1 候補) ごとに消す。

decimal

2048 constant NVARS
2 lazy-om vname-map            \ 名前 -> slot (value[0])
1 lazy-om varnames            \ 使われた変数名 (.exp の検査用)
create vname-a NVARS cells allot       \ slot -> 名前
create vname-u NVARS cells allot
variable nvslots

create vq    NVARS QB * allot
create vund  NVARS cells allot
create vflt  NVARS cells allot
create vset  NVARS cells allot         \ この候補で束縛されたか
create vta   NVARS cells allot         \ 写し取った綴り
create vtu   NVARS cells allot
create vtouch NVARS cells allot        \ 触った slot の一覧
\ .sub の値の並びを受けた変数の、並びの綴り (無ければ番地 0) と、並びが数だけか (caxx.c の PatVar の sub・sub_num)
create vsuba NVARS cells allot   create vsubu NVARS cells allot   create vsubn NVARS cells allot
variable sub-any  false sub-any !      \ 並びを受けた変数が一度でもあったか
variable ntouch

create sq    NVARS QB * allot          \ 最良候補の写し
create sund  NVARS cells allot
create sflt  NVARS cells allot
create sset  NVARS cells allot
create sta   NVARS cells allot
create stu   NVARS cells allot
create ssuba NVARS cells allot   create ssubu NVARS cells allot   create ssubn NVARS cells allot
create stouch NVARS cells allot
variable nstouch

: var-name? ( a u -- f ) { a u }                \ 小文字にして: [a-z][a-z0-9_]*
  u 0= if false exit then
  a c@ lc lowc? 0= if false exit then
  u 1 ?do a i + c@ lc dup lowc? over digc? or swap 95 = or 0= if false unloop exit then loop
  true ;

: vslot ( a u create? -- slot|-1 ) { a u cr }
  a u var-name? 0= if -1 exit then
  a u slower { la lu }
  la lu vname-map om-find ?dup if @ exit then
  cr 0= if -1 exit then
  la lu varnames om-put drop
  nvslots @ NVARS >= if
    s"  error - too many pattern variable names (maximum 2048)." etype ecr -1 exit
  then
  la lu vname-map om-put nvslots @ swap !
  la lu hdup nvslots @ cells vname-u + !  nvslots @ cells vname-a + !
  nvslots @  1 nvslots +! ;
: vslot-name ( slot -- a u ) dup cells vname-a + @ swap cells vname-u + @ ;

: vtouched ( slot -- ) { sl }
  sl cells vset + @ 0= if
    true sl cells vset + !
    sl ntouch @ cells vtouch + !  1 ntouch +!
  then ;
: vars-reset ( -- )
  ntouch @ 0 ?do
    i cells vtouch + @ { sl }
    false sl cells vset + !  false sl cells vund + !  false sl cells vflt + !
    0 sl cells vta + !  0 sl cells vtu + !  0 sl cells vsuba + !
    sl QB * vq + QB erase
  loop
  0 ntouch ! ;
: var-bound? ( slot -- f ) cells vset + @ ;

\ 値を書く。is-float は書いた時点の式のモード。
: vput ( slot q undef? float? -- ) { sl q un fl }
  sl 0< if exit then
  sl vtouched
  q sl QB * vq + QB move
  un sl cells vund + !  fl sl cells vflt + !  0 sl cells vsuba + ! ;
: vsub! ( a u one? slot -- ) { a u nm sl }       \ .sub の値の綴りを覚える (値を書いたあとに)。one は数 1 つか
  a sl cells vsuba + !  u sl cells vsubu + !  nm sl cells vsubn + !  true sub-any ! ;
: vsub? ( slot -- f ) dup 0< if drop false exit then cells vsuba + @ 0<> ;
: vsub@ ( slot -- a u ) dup cells vsuba + @ swap cells vsubu + @ ;
: vsub-num? ( slot -- f ) cells vsubn + @ ;
: vput-text ( slot a u -- ) { sl a u }
  sl 0< if exit then
  sl vtouched
  a sl cells vta + !  u sl cells vtu + ! ;
: vtext ( slot -- a u ) { sl } sl 0< if 0 0 exit then sl cells vta + @ sl cells vtu + @ ;
: vval ( slot -- q ) dup 0< if drop q0 exit then QB * vq + ;
: vundef? ( slot -- f ) dup 0< if drop false exit then cells vund + @ ;
: vfloat? ( slot -- f ) dup 0< if drop false exit then cells vflt + @ ;

\ 最良候補の保存・復元
: vsave ( -- )
  ntouch @ nstouch !
  ntouch @ 0 ?do
    i cells vtouch + @ { sl }
    sl i cells stouch + !
    sl QB * vq + sl QB * sq + QB move
    sl cells vund + @ sl cells sund + !
    sl cells vflt + @ sl cells sflt + !
    sl cells vta + @ sl cells sta + !
    sl cells vtu + @ sl cells stu + !
    sl cells vsuba + @ sl cells ssuba + !  sl cells vsubu + @ sl cells ssubu + !  sl cells vsubn + @ sl cells ssubn + !
  loop ;
: vrestore ( -- )
  vars-reset
  nstouch @ 0 ?do
    i cells stouch + @ { sl }
    sl vtouched
    sl QB * sq + sl QB * vq + QB move
    sl cells sund + @ sl cells vund + !
    sl cells sflt + @ sl cells vflt + !
    sl cells sta + @ sl cells vta + !
    sl cells stu + @ sl cells vtu + !
    sl cells ssuba + @ sl cells vsuba + !  sl cells ssubu + @ sl cells vsubu + !  sl cells ssubn + @ sl cells vsubn + !
  loop ;

\ -o の追跡の状態 (照合から参照するのでここに置く)
variable trk-on     false trk-on !
variable trk-widx   -1 trk-widx !
variable trk-base   0 trk-base !         \ VLIW のスロットの頭のバンドルの中のワード位置 (trk-widx に足す)
variable trk-cap    -1 trk-cap !
defer elf-cap-finish ( slot a u -- )               \ 変数の取り込みが終わったところ
: elf-cap-finish-nn66 2drop drop ; bind elf-cap-finish-nn66 elf-cap-finish
defer trk-push ( -- )
: trk-push-nn67 ; bind trk-push-nn67 trk-push
defer trk-top-restore ( -- )
: trk-top-restore-nn68 ; bind trk-top-restore-nn68 trk-top-restore
defer trk-pop ( -- )
: trk-pop-nn69 ; bind trk-pop-nn69 trk-pop
defer trk-cand-begin ( -- )
: trk-cand-begin-nn70 ; bind trk-cand-begin-nn70 trk-cand-begin
defer trk-cand-best ( -- )
: trk-cand-best-nn71 ; bind trk-cand-best-nn71 trk-cand-best
defer trk-cand-restore ( -- )
: trk-cand-restore-nn72 ; bind trk-cand-restore-nn72 trk-cand-restore
defer trk-best-install ( -- )
: trk-best-install-nn73 ; bind trk-best-install-nn73 trk-best-install
defer trk-probe-begin ( -- )
: trk-probe-begin-nn74 ; bind trk-probe-begin-nn74 trk-probe-begin
defer trk-probe-end ( -- )
: trk-probe-end-nn75 ; bind trk-probe-end-nn75 trk-probe-end
defer elf-call-drop ( w -- )
: elf-call-drop-nn76 drop ; bind elf-call-drop-nn76 elf-call-drop

\ ---- VLIW のテンプレートの式の 変数[k] のための、命令ごとの変数の写し (caxx.c の vars_snap_push) ----
\ 値・未定義印・浮動小数点印を写す。行ごとに空にし、入れ子と pack の組み直しはその上に積む。tpl-n が
\ 0 以上の間 (テンプレートの式を評価している間) だけ、式の 変数[k] が tpl-base + k 番の写しを読む
NVARS QB * NVARS 5 * 1+ cells + constant SNAPSZ     \ 最後のセルは写した個数
512 constant MAXSNAP
MAXSNAP SNAPSZ * lazy vsnaps
variable nsnap  0 nsnap !
variable tpl-base  0 tpl-base !
variable tpl-n  -1 tpl-n !
\ 束の中の命令の式の 変数[k] (axx.py の VLIWState.opv_*): opv-on は束 (入れ子ならその入れ子) を組んでいるか、
\ opv-base はいま組んでいる回の写しの頭、opv-full は組み直しのときの 1 回目の写しの頭 (負なら無し)、opv-fwd は
\ まだ組んでいない命令を読んだか、opv-n は束の命令の数
variable opv-on  variable opv-base  variable opv-full  -1 opv-full !  variable opv-fwd  variable opv-n
SNAPSZ lazy vswap
: snap@ ( i -- addr ) SNAPSZ * vsnaps + ;
\ 写すのは名前のある変数だけ。写したあとに名前のついた変数は、戻すときに束縛の無い状態にする
: snap-out ( dst -- ) { d }                \ いまの束縛を d へ写す
  nvslots @ { cnt }
  cnt d SNAPSZ + 1 cells - !
  vq d cnt QB * move
  vund d NVARS QB * + cnt cells move
  vflt d NVARS QB * + NVARS cells + cnt cells move
  d NVARS QB * + NVARS 2* cells + to d
  vsuba d cnt cells move  vsubu d NVARS cells + cnt cells move  vsubn d NVARS 2* cells + cnt cells move ;
: snap-in ( src -- ) { s }                 \ s の写しをいまの束縛へ戻す
  s SNAPSZ + 1 cells - @ { cnt }
  s vq cnt QB * move
  s NVARS QB * + vund cnt cells move
  s NVARS QB * + NVARS cells + vflt cnt cells move
  s NVARS QB * + NVARS 2* cells + to s
  s vsuba cnt cells move  s NVARS cells + vsubu cnt cells move  s NVARS 2* cells + vsubn cnt cells move
  nvslots @ cnt - { more }
  more 0> if
    cnt QB * vq + more QB * erase
    cnt cells vund + more cells erase
    cnt cells vflt + more cells erase
    cnt cells vsuba + more cells erase
  then ;
: vsnap-push ( -- ) nsnap @ MAXSNAP >= if exit then  nsnap @ snap@ snap-out  1 nsnap +! ;
