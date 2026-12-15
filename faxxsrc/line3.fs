\ line3.fs -- ソース 1 行の処理 (lineassemble / lineassemble0) とファイルの読み込み (fileassemble)

decimal

variable gen-debug
variable vliw-flag-dummy

defer vliw-process ( la lu idxs flag idx -- vflag )      \ `!!` で区切った VLIW パケット
: vliw-process-nn31 2drop 2drop drop false ; bind vliw-process-nn31 vliw-process
defer lineassemble-slot ( a u idx -- idxs flag idx )     \ 1 スロット (`!!&` なら入れ子のバンドル。vliw.fs)
bind lineassemble2 lineassemble-slot
defer elf-line-begin ( -- )                              \ -o のパス 2 の追跡の起点
: elf-line-begin-nn32 ; bind elf-line-begin-nn32 elf-line-begin
defer elf-line-end ( -- )
: elf-line-end-nn33 ; bind elf-line-end-nn33 elf-line-end
defer elf-slot-begin ( base full -- )                    \ VLIW のスロットの追跡の起点
: elf-slot-begin-nnv1 2drop ; bind elf-slot-begin-nnv1 elf-slot-begin
defer elf-slot-end ( -- )
: elf-slot-end-nnv2 ; bind elf-slot-end-nnv2 elf-slot-end
defer elf-has-refs? ( -- f )                              \ 語に付いた参照を積んだか
: elf-has-refs-nnv3 false ; bind elf-has-refs-nnv3 elf-has-refs?
defer elf-emit-relocs ( -- )                             \ 行の出力語に対するリロケーション
: elf-emit-relocs-nn34 ; bind elf-emit-relocs-nn34 elf-emit-relocs
defer elf-shift-refs ( n -- )                            \ 先頭に n 語足したときの参照位置の補正
: elf-shift-refs-nn35 drop ; bind elf-shift-refs-nn35 elf-shift-refs
defer line-map-add ( -- )                                \ -g の行表
: line-map-add-nn36 ; bind line-map-add-nn36 line-map-add
defer macro-expand ( tab n fa fu -- tab' n' )
: macro-expand-nn37 2drop ; bind macro-expand-nn37 macro-expand
defer macro-reset-pass ( -- )
: macro-reset-pass-nn38 ; bind macro-reset-pass-nn38 macro-reset-pass

: nsym-reset ( -- ) nsym-dirty @ if patsyms numsyms om-copy false nsym-dirty ! then ;

\ 命令の数 (!!!)。空白だけの区切りの間 (束の途中の停止 `!!!! !!`) は数えない
: vliw-parts ( a u -- n ) { a u } 0 false { n inpart }
  u 0 ?do
    a i + c@ vliw-sep? if false to inpart else
      a i + c@ 32 <> inpart 0= and if n 1+ to n true to inpart then
    then
  loop n ;

: empty-slot-msg ( -- a u ) s"  error - VLIW: empty slot in the packet (nothing before or after a '!!')." ;
: no-vliw-msg ( -- a u ) s"  error - '!!' separates VLIW slots, but the pattern file has no .vliw." ;
: dir-slot-msg ( -- a u )
  s"  error - directives (e.g. .section/.endsection/.INCLUDE) are not allowed inside VLIW slots (the packet's PC has not advanced yet at this point in the packet)." ;

: lead-ws ( a u -- n ) { a u } 0 { k }
  begin k u < if a k + c@ dup 32 = swap 9 = or else false then while k 1+ to k repeat k ;

: lstrip-tab ( a u -- a' u' ) begin dup 0> if over c@ dup 32 = swap 9 = or else false then while 1 /string repeat ;

: lstrip-sp ( a u -- a' u' ) begin dup 0> if over c@ 32 = else false then while 1 /string repeat ;
: first-vliw? ( a u -- f ) lstrip-tab dup 0> if drop c@ vliw-sep? else 2drop false then ;
: first-brk? ( a u -- f ) lstrip-tab dup 0> if drop c@ vliw-brk? else 2drop false then ;
: first-sub? ( a u -- f ) lstrip-tab dup 0> if drop c@ VLIW-SUB-C = else 2drop false then ;
\ 束の先頭のスロットのディレクティブか (`.org 6 !! ad ...`。. で始まり、スロットの後ろに区切りが続く)
: dir-slot? ( a u -- f )
  2dup lstrip-tab dup 0> if drop c@ 46 = else 2drop false then
  if dup >r 0 p-eon nip nip r> < else 2drop false then ;

: textmode-label? ( -- f )
  textmode @ 0= if false exit then
  label-text sb-len 0= if false exit then
  vliw-flag @ if false exit then
  asmtext-set @ nobj @ 0= or ;
: textmode-comment? ( -- f )
  textmode @ 0= if false exit then
  comment-text sb-len 0= if false exit then
  vliw-flag @ if false exit then
  asmtext-set @ nobj @ 0= or ;

: add-label-text ( -- )
  label-text sb$ sdup { la lu }
  asmtext sb$ sdup { ta tu }
  asmtext-set @ 0= if 0 to tu then
  tu 0> if la lu s"  " sconcat to lu to la then
  la lu obj-prepend
  la lu ta tu sconcat asm-text!
  lu elf-shift-refs ;
: add-comment-text ( -- )
  comment-text sb$ sdup { ca cu }
  asmtext-set @ if asmtext sb$ sdup else 0 0 then { ta tu }
  tu 0> if s"  " ca cu sconcat else ca cu then { sa su }
  sa su text-words
  ta tu sa su sconcat asm-text! ;
: add-indent-text ( -- )
  indent-text sb$ sdup { ia iu }
  ia iu obj-prepend
  ia iu asmtext sb$ sconcat asm-text!
  iu elf-shift-refs ;


: emit-words ( -- ) nobj @ 0 ?do pc @ i + i obj-q outbin loop nobj @ pc +! ;

\ 行の頭 (束ならスロットと入れ子の命令の頭も) で、照合の走査が処理したディレクティブの状態 (.check・.reloc・
\ .enum・.free とパターンファイルのシンボル) を戻す (axx.py の Assembler._line_dir_reset())。束の 2 つ目以降の
\ スロットも 1 行と同じく、前のスロットを照合したときの宣言を持ち越さない
: line-dir-reset ( -- )
  chk-clear-all  enumdefs om-clear  freed-subs om-clear
  lineclear-extra
  nsym-reset ;
\ ---- `::` で並べた文 (axx.py の StringUtils.split_statements()) ----
\ k から空白とタブを飛ばした語 a' u' と、その後ろの位置 k'
: stmt-word ( a u k -- k' a' u' ) { a u k }
  begin k u < if a k + c@ spc? else false then while k 1+ to k repeat
  k { wb }
  begin k u < if a k + c@ spc? 0= else false then while k 1+ to k repeat
  k a wb + k wb - ;
\ 文の頭に来ると `::` を自分の書式に使う指令か。頭の語が `:` で終わればラベルとして次の語を見る
\ (axx.py の StringUtils._stmt_rest_dir() と同じ)
: stmt-rest-dir? ( a u -- f ) { a u }
  a u 0 stmt-word { wk wa wu }
  wu 1 > if wa wu + 1- c@ 58 = else false then if a u wk stmt-word to wu to wa drop then
  wa wu s" .EXTERN" str=ci  wa wu s" .GLOBAL" str=ci or  wa wu s" .EXPORT" str=ci or
  wa wu s" .TYPE" str=ci or  wa wu s" .SIZE" str=ci or  wa wu s" .OTHER" str=ci or
  wa wu s" .COMM" str=ci or  wa wu s" .EQU" str=ci or ;
\ a の b..e が空白とタブだけか
: span-blank? ( a b e -- f ) { a b e }
  true e b ?do a i + c@ spc? 0= if drop false leave then loop ;
\ 行を `::` で並べた文に割る。割るのは "..."・文字定数 ('c' '\c')・\ のエスケープの外で、`;`
\ コメントより前の `::` だけ。文の頭と終わりの位置を sbs・ses (u 2/ 1+ セル) に入れ、中身のある
\ 文の数を返す。2 つ目からの文は頭の空白を落とす。`::` を書式に使う指令で始まる文は行末まで
: split-stmts ( a u sbs ses -- n ) { a u sbs ses }
  0 0 0 false false { cnt s k inq stop }
  a u stmt-rest-dir? { rest }
  begin k u < rest 0= and stop 0= and while
    a k + c@ { c }  1 { stp }
    c 92 = k 1+ u < and if 2 to stp
    else inq if c 34 = if false to inq then
    else c 34 = if true to inq
    else c 39 = if
      k 3 + u < if a k 1+ + c@ 92 = a k 3 + + c@ 39 = and else false then if 4 to stp then
      stp 1 = k 2 + u < and if a k 2 + + c@ 39 = if 3 to stp then then
    else c 59 = if true to stop
    else c 58 = k 1+ u < and if a k 1+ + c@ 58 = else false then if
      s sbs cnt cells + !  k ses cnt cells + !  cnt 1+ to cnt
      k 2 + to s
      begin s u < if a s + c@ spc? else false then while s 1+ to s repeat
      s k - to stp
      a s + u s - stmt-rest-dir? to rest
    then then then then then then
    stop 0= if k stp + to k then
  repeat
  s sbs cnt cells + !  u ses cnt cells + !  cnt 1+ to cnt
  0 { kk }
  cnt 0 ?do
    a sbs i cells + @ ses i cells + @ span-blank? 0= if
      sbs i cells + @ sbs kk cells + !  ses i cells + @ ses kk cells + !  kk 1+ to kk
    then
  loop kk ;
\ `::` で並べた 2 つ目からの文の .textmode の字下げ (行の頭の空白)。-1 なら文の頭の空白。
\ lineassemble が読んだら戻す (文の .include の先の行に持ち越さない)
variable stmt-ind-a  variable stmt-ind-u  -1 stmt-ind-u !

defer lineassemble-rest ( la lu -- flag )
: lineassemble ( a u -- flag ) { a u }
  a u lead-ws a { ik ia }
  stmt-ind-u @ { siu }  -1 stmt-ind-u !
  siu 0< 0= if stmt-ind-a @ to ia siu to ik then
  indent-text sb-clear
  textmode @ if ia ik 511 min indent-text sb+ then
  a u normalize-ws split-comment { ca cu ma mu }
  comment-text sb-clear
  textmode @ if ma mu comment-text sb+ then
  cu 0= comment-text sb-len 0= and if false exit then
  ca cu has-badsub? if
    report? if s"  error - a nested bundle separator is written '!!&' (level 1) or '!!&(n)' (level n, 1 to 255)." diag-e then
    false exit
  then
  ca cu { la lu }
  \ 行ごとの表の初期化
  line-dir-reset
  label-text sb-clear
  la lu label-proc to lu to la
  \ #>名前 の先読み: ラベルを除いて空でない行を数え、組み終えたらグローバルの値を積む
  false { lon }
  la-nn @ if lu 0 ?do la i + c@ dup 32 <> swap 9 <> and if true to lon leave then loop then
  lon if la-count @ la-line ! then
  la lu lineassemble-rest { lf }
  lon if la-record then
  lf ;
\ lineassemble のラベルの後ろ (!! の分解・テキスト置換モード・-o のリロケーション)
: lineassemble-rest-impl ( la lu -- flag ) { la lu }
  \ 束の先頭のスロットのディレクティブ (`.org 6 !! ad ...`) も、2 つ目以降のスロットと同じくエラー。組むと
  \ ディレクティブを実行してしまうので、組む前に見る (axx.py の _lineassemble_rest() と同じ)
  la lu dir-slot? if dir-slot-msg diag-e false exit then
  la lu vliw-parts vliw-cnt !  0 vliw-slot !
  0 vliw-pos !  false vliw-pos-used !  -1 vposmap-n !  vlv-reset
  0 nsnap !
  \ 束の中の命令の式の 変数[k] の文脈 (行に !! か !!!! があれば束)
  false lu 0 ?do la i + c@ dup 254 = swap 255 = or if drop true leave then loop opv-on !
  0 opv-base !  -1 opv-full !  false opv-fwd !  vliw-cnt @ opv-n !
  elf-line-begin
  gl-line-mark                       \ pack で組み直すときにグローバルをバンドルの前の値へ戻す
  la lu 0 lineassemble-slot { idxs flag idx }
  elf-line-end  false sec-frame !
  flag 0= if
    la lu first-brk? report? and if empty-slot-msg diag-e then
    false exit
  then
  textmode-label? if add-label-text then
  textmode-comment? if add-comment-text then
  textmode @ indent-text sb-len 0<> and vliw-flag @ 0= and asmtext-set @ and asmtext sb-len 0<> and
  if add-indent-text then
  eol-on @ nobj @ 0<> and vliw-flag @ 0= and data-line @ 0= and if 10 obj-byte then
  \ `.vliw` の無いパターンで `!!` が続く行は、後ろを捨てずにエラーにする
  idx lu < if
    la idx + lu idx - lstrip-sp first-vliw? vliw-flag @ 0= and if
      report? if no-vliw-msg diag-e then
      false exit
    then
    \ `.vliwsub` の無いパターンで `!!&` が続く行もエラー (axx.py の lineassemble() と同じ)
    la idx + lu idx - lstrip-sp first-sub? if
      report? if s"  error - '!!&' joins the instructions of a nested bundle, but the pattern file has no .vliwsub." diag-e then
      false exit
    then
  then
  vliw-flag @ 0= if true else idx lu >= if true else la idx + c@ vliw-sep? 0= then then
  if
    nobj @ { of }
    elf-emit-relocs
    gen-debug @ pass @ 2 = and of 0> and if line-map-add then
    emit-words
    true
  else
    la lu idxs flag idx vliw-process
  then ;
bind lineassemble-rest-impl lineassemble-rest

\ 1 文を処理する。sa su は -v の一覧に出す綴り。診断の重複の抑止は文ごと (axx.py の _statement0())
: statement0 ( ca cu sa su -- flag ) { ca cu sa su }
  seen-reset
  pass @ 2 = verbose @ and pass @ 0= or { show }
  show if
    listing-open @ if cr then
    pc @ 16 hexw  32 emit
    file@ type 32 emit line-no @ 0 .r 32 emit sa su type s"  //" type
    true listing-open !
  then
  asmtext-clear
  ca cu lineassemble { f }
  \ .textmode の -V は、-b に書いたバイト列をそのまま標準出力に出す（.emit の分も）。
  text-bytes sb-len if text-bytes sb$ type  text-bytes sb-clear then
  asmtext-set @ pass @ 2 = pass @ 0= or and if
    show if 32 emit asmdisp sb$ type
    else text-output @ textmode @ 0= and if asmtext sb$ type cr then then
  then
  asmtext-clear
  show listing-open @ and if cr then
  show if false listing-open ! then
  f ;

\ 1 行を処理する外枠。`::` で並べた文は 1 つずつ組む (行番号は同じ。axx.py の lineassemble0())
: lineassemble0 ( a u -- flag ) { a u }
  ar-mark { amk }
  a u { ra ru } 0 { k }
  ru 1+ ar-alloc { cl } 0 to k
  ru 0 ?do ra i + c@ dup 10 <> over 13 <> and if cl k + c! k 1+ to k else drop then loop
  cl k { ca cu }
  true { f }
  ca cu s" ::" search nip nip 0= if
    ca cu ca cu statement0 to f
  else
    cu 2/ 1+ cells { nb }
    nb ar-alloc nb ar-alloc { sbs ses }
    ca cu sbs ses split-stmts { n }
    n 2 < if
      s" "  n if 2drop ca sbs @ + ses @ sbs @ - then
      ca cu statement0 to f
    else
      n 0 ?do
        i if ca stmt-ind-a !  ca cu lead-ws stmt-ind-u ! then
        ca sbs i cells + @ + ses i cells + @ sbs i cells + @ -
        2dup statement0 f and to f
        -1 stmt-ind-u !
      loop
    then
  then
  1 line-no +!
  amk ar-release
  f ;

\ ---- ファイルの読み込み ----
variable fn-depth
create fn-stack-a 128 cells allot   create fn-stack-u 128 cells allot
create ln-stack 128 cells allot
create cwdbuf 4096 allot
lazy-sb ap-b
: abspath ( a u -- a' u' ) { a u }
  u 0= if a u exit then
  a u s" stdin" str=cs if a u exit then
  ap-b sb-clear
  a c@ 47 <> if cwdbuf 4096 get-dir ap-b sb+  s" /" ap-b sb+ then
  a u ap-b sb+
  \ . と .. と // を畳む
  ap-b sb$ { pa pu }
  pu 2 + ar-alloc { out } 0 { o } 0 { k }
  begin k pu < while
    k { st }
    begin k pu < if pa k + c@ 47 <> else false then while k 1+ to k repeat
    pa st + k st - { sa su }
    su 0= su 1 = sa c@ 46 = and or if
    else su 2 = sa c@ 46 = and sa 1+ c@ 46 = and if
      begin o 0> if out o 1- + c@ 47 <> else false then while o 1- to o repeat
      o 0> if o 1- to o then
      begin o 0> if out o 1- + c@ 47 <> else false then while o 1- to o repeat
      o 0> if o 1- to o then
    else
      47 out o + c! o 1+ to o
      sa out o + su move  o su + to o
    then then
    k 1+ to k
  repeat
  o 0= if 47 out c! 1 to o then
  out o ;

: fn-depth-max 100 ;

: slurp-stdin ( -- a u ) 0 0 { buf n }
  4096 allocate throw to buf
  begin buf n + 4096 stdin-read throw dup 0> while
    n + to n
    buf n 4096 + resize throw to buf
  repeat drop
  buf n ;

variable stdin-cache-a  variable stdin-cache-u  variable stdin-cached

defer asm-file-hook ( -- )
: asm-file-hook-nn39 ; bind asm-file-hook-nn39 asm-file-hook

: read-source ( fa fu -- tab n ok ) { fa fu }
  fa fu s" stdin" str=cs if
    stdin-cached @ 0= if slurp-stdin stdin-cache-u ! stdin-cache-a ! true stdin-cached ! then
    stdin-cache-a @ stdin-cache-u @
  else
    fa fu file-status nip if
      mb-reset s"  error - cannot open source file '" mb+ fa fu mb+ s" ': [Errno 2] No such file or directory: '" mb+ fa fu mb+ s" '" mb+ mb-get diag-e
      0 0 false exit
    then
    fa fu slurp-file
  then
  { da du }
  da du fa fu text-lines true ;

\ 表の i 番目に、i より後ろで最初にコードのある行が !! で始まるかを入れる (解放は呼び手)
: vliw-next-tab ( tab n -- arr ) { tab n }
  n 1+ cells allocate throw false 0 0 { vn vl vi vk }
  n 0 ?do
    n 1- i - to vi
    vl vn vi cells + !
    tab vi tl@ vliw-lead to vk
    vk 0>= if vk 1 = to vl then
  loop
  vn ;

: fileassemble ( a u -- ) { fa fu }
  fn-depth @ 0= if macro-reset-pass then
  fn-depth @ fn-depth-max >= if
    mb-reset s"  error - .INCLUDE nesting depth exceeds 100: '" mb+ fa fu mb+ s" '" mb+ mb-get diag-e exit
  then
  fa fu abspath { aa au }
  fn-depth @ 0 ?do
    i cells fn-stack-a + @ i cells fn-stack-u + @ abspath aa au str=cs if
      mb-reset s"  error - circular .INCLUDE detected: '" mb+ fa fu mb+ s" ' is already being assembled." mb+ mb-get diag-e
      unloop exit
    then
  loop
  file@ { cfa cfu }  line-no @ { cln }
  fa fu hdup fn-depth @ cells fn-stack-u + ! fn-depth @ cells fn-stack-a + !
  1 fn-depth +!
  fa fu read-source if
    { tab n }
    fa fu file!  1 line-no !
    tab n fa fu macro-expand { t2 n2 }
    n2 1+ cells allocate throw { pcs }
    fa fu mline-pcs-cur om-put { psl }  pcs psl !  n2 psl cell+ !
    \ 行末の !! で続く VLIW のパケットと、次のコードのある行が !! で始まる行は、パケットの
    \ 最後の行まで (ファイルの最後で途切れたら最後の行まで) つないで組む。つないだぶんは
    \ 空行にし、行番号を保つ
    0 0 0 0 0 0 { pa pu ja ta tu vc }
    t2 n2 vliw-next-tab { vn }
    n2 0 ?do
      pc @ pcs i cells + !
      t2 i tl-file file!
      t2 i tl-ln line-no !
      t2 i tl@ to tu to ta
      pa if
        pu tu + 1+ allocate throw to ja
        pa ja pu move  32 ja pu + c!  ta ja pu + 1+ tu move
        pa free throw  0 to pa
        ja to ta  pu tu + 1+ to tu
      then
      i 1+ n2 < if
        ta tu vn i cells + @ vliw-cut to vc
        vc 0>= if
          vc allocate throw to pa  ta pa vc move  vc to pu
          s" " to tu to ta
        then
      then
      ta tu lineassemble0 drop
      ja if ja free throw  0 to ja then
    loop
    vn free throw
  else 2drop then
  -1 fn-depth +!
  cfa cfu file!  cln line-no ! ;

\ ---- .include ----
: dirname-len ( a u -- n ) begin dup 0> while 2dup + 1- c@ 47 = if nip exit then 1- repeat nip ;
: do-asm-include ( l2a l2u -- ) { l2a l2u }
  l2a l2u get-string { sa su }
  su 0= if
    l2a l2u trim { ra ru }
    ru 0> if
      ra ru 0 p-spc drop { fa fu }
      fu 0> if
        mb-reset s"  warning - .INCLUDE filename not quoted: " mb+ fa fu repr1 mb+ s" . Please use double quotes." mb+ mb-get diag-w
        fa fu to su to sa
      else
        mb-reset s"  error - .INCLUDE directive has no filename: " mb+ l2a l2u repr1 mb+ mb-get diag-e exit
      then
    else
      mb-reset s"  error - .INCLUDE directive has no filename: " mb+ l2a l2u repr1 mb+ mb-get diag-e exit
    then
  then
  sa su s" stdin" str=cs 0= sa c@ 47 <> and if
    file@ { cfa cfu }
    cfu 0<> if cfa cfu s" (stdin)" str=cs 0= else false then if
      cfa cfu abspath dirname-len { dl }
      cfa cfu abspath drop dl sa su sconcat to su to sa
    then
  then
  sa su fileassemble ;
bind do-asm-include asm-include
