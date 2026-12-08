\ line1.fs -- ソース 1 行の文字列処理とラベル

decimal

\ ミニ言語のグローバル (.let / .global) の写しと戻し。mini4.fs の gl-hook-impl が結ぶ。axx.py の
\ _begin_pass()・lineassemble()・_assemble_best()・_vliw_emit_var()・_interactive() と同じ所で使う。
\ 番号: 1 パスの頭で .let の値へ  2 バンドルの前の値を覚える  3 pack で組み直すときにその値へ
\       4 1 行の評価の前の値を覚える  5 その値へ  6 対話モードで行の前の値を覚える
\       7 行頭の !! のために残す  8 残した値へ  9 .let の初期値を評価する
defer gl-hook ( n -- )
: gl-hook-nn80 drop ; bind gl-hook-nn80 gl-hook
: gl-pass-reset 1 gl-hook ;  : gl-line-mark 2 gl-hook ;  : gl-line-back 3 gl-hook ;
: gl-best-mark 4 gl-hook ;   : gl-best-back 5 gl-hook ;
: gl-iv-mark 6 gl-hook ;     : gl-iv-keep 7 gl-hook ;    : gl-iv-back 8 gl-hook ;
: eval-lets 9 gl-hook ;
\ 入れ子のバンドルの段 lv の前の値を写す・戻す (`!!@` で組み直すとき)
: gl-sub-mark ( lv -- ) 10 gl-hook ;  : gl-sub-back ( lv -- ) 11 gl-hook ;
\ 入れ子のバンドルの関数を呼ぶ前と後のグローバル (sr-probe が呼び直すため)
: gl-probe-pre 12 gl-hook ;  : gl-probe-post 13 gl-hook ;  : gl-probe-back-pre 14 gl-hook ;  : gl-probe-back-post 15 gl-hook ;
\ #>名前 の先読み: パターンファイルから名前を集める・行を組み終えたグローバルの値を積む (パスの頭の数え直しは 1 番)
: la-scan 16 gl-hook ;  : la-record 17 gl-hook ;
defer la-hash ( -- h )                 \ 収束を確かめるための、このパスの先読みの値のハッシュ
: la-hash-nn83 0 ; bind la-hash-nn83 la-hash

254 constant VLIW-SEP-C
255 constant VLIW-STOP-C
249 constant VLIW-SUB-C            \ `!!&`: 入れ子のバンドル (.vliwsub) の中の命令の区切り
248 constant VLIW-BADSUB-C         \ 書き方の誤った `!!&` (`!!&&`、`!!&(0)` など)。行を組む前にエラーにする

\ 文字定数 'c' の終わり (skip_squote_literal)
: skip-squote ( a u i -- j ) { a u i } 0 0 0 { j k dg }
  i 1+ to j
  j u < if
    a j + c@ 92 = j 1+ u < and if
      a j 1+ + c@ uc 88 = if
        j 2 + to k
        begin k u < dg 2 < and if a k + c@ xdig? else false then while k 1+ to k dg 1+ to dg repeat
        k u < if a k + c@ 39 = if k 1+ exit then then
      else
        j 2 + u < if a j 2 + + c@ 39 = if j 3 + exit then then
      then
    else
      j 1+ u < if
        a j 1+ + c@ 39 = a j + c@ 128 < and if j 2 + exit then
        a j 1+ + c@ 39 = a j + c@ 128 >= a j + c@ 255 <= and and if j 2 + exit then
      then
    then
  then
  i 1+ ;

lazy-sb nws-b
: normalize-ws ( a u -- a' u' ) { a u } 0 false false { k inq inws }
  nws-b sb-clear
  begin k u < while
    inq if
      a k + c@ 92 = k 1+ u < and if
        a k + c@ nws-b sb-c  a k 1+ + c@ nws-b sb-c  k 2 + to k
      else
        a k + c@ dup nws-b sb-c  34 = if false to inq then
        k 1+ to k
      then
    else
      a k + c@ 92 = k 1+ u < and if
        a k + c@ nws-b sb-c  a k 1+ + c@ nws-b sb-c  false to inws  k 2 + to k
      else
        a k + c@ 34 = if
          true to inq  false to inws  34 nws-b sb-c  k 1+ to k
        else
          a k + c@ 39 = if
            a u k skip-squote { j }
            a k + j k - nws-b sb+
            false to inws  j to k
          else
            a k + c@ ws? if
              inws 0= if 32 nws-b sb-c  true to inws then
            else
              a k + c@ nws-b sb-c  false to inws
            then
            k 1+ to k
          then
        then
      then
    then
  repeat
  nws-b sb$ ;

lazy-sb cmt-b
\ 行に書き方の誤った `!!&` の印があるか
: has-badsub? ( a u -- f ) false -rot bounds ?do i c@ VLIW-BADSUB-C = or loop ;
\ `!!&` の直後 p からの段の書き方を読む (axx.py の StringUtils.sub_level())。誤った書き方なら段は 0。
\ `(` 数字の並び `)` が続けば n 段目 (10 進、先頭に 0 なし、1〜255)、ほかは 1 段目で `(` も命令の側。
\ `&` が続く (古い `!!&&`) か段が範囲の外なら 0
: sub-level ( a u p -- lv p' ) { a u p } 0 0 { j d }
  p u < if a p + c@ 38 = else false then if
    begin p u < if a p + c@ 38 = else false then while p 1+ to p repeat
    0 p exit
  then
  p 1+ to j
  p u < if a p + c@ 40 = else false then if
    begin j u < if a j + c@ dup 48 >= swap 57 <= and else false then while j 1+ to j repeat
  then
  p u < if a p + c@ 40 = else false then  j p 1+ > and
  j u < if a j + c@ 41 = else false then and 0= if 1 p exit then
  a p 1+ + c@ 48 =  j p - 1- 3 > or if 0 j 1+ exit then
  a p 1+ + j p - 1- bounds ?do d 10 * i c@ 48 - + to d loop
  d 255 > if 0 else d then j 1+ ;
: rstrip-ws ( a u -- a' u' ) begin dup 0> while 2dup + 1- c@ ws? while 1- repeat then ;
\ コードと `;` コメントに割る (split_comment_asm)。文字列と文字定数の外では \c は
\ 任意の 1 文字 c そのもの (\; \! \\ も)。\ と空白・\ とタブは ESC-SPACE-C / ESC-TAB-C、
\ !!!! と !! は VLIW-STOP-C / VLIW-SEP-C にする。split-quiet が真なら閉じていない文字列を
\ 警告しない。`;` の位置 (無ければ -1) を split-cpos に残す (vliw-cut の下調べ)
variable split-quiet  false split-quiet !
variable split-cpos
: split-comment ( a u -- ca cu ma mu ) { a u } 0 false -1 { k inq cpos }
  cmt-b sb-clear
  begin k u < cpos 0< and while
    a k + c@ { c }
    c 92 = inq and k 1+ u < and if
      c cmt-b sb-c  a k 1+ + c@ cmt-b sb-c  k 2 + to k
    else
      c 92 = inq 0= and k 1+ u < and if
        \ else を使わない (ccforth は `dup 32 = if drop 定数 else ... then` を取り違える)
        a k 1+ + c@ dup 32 = if drop ESC-SPACE-C then dup 9 = if drop ESC-TAB-C then
        cmt-b sb-c  k 2 + to k
      else
        c 34 = if
          inq 0= to inq  34 cmt-b sb-c  k 1+ to k
        else
          c 39 = inq 0= and if
            a u k skip-squote { j }
            a k + j k - cmt-b sb+
            j to k
          else
            c 59 = inq 0= and if k to cpos
            else
              inq 0= if a u k 33 33 at2? a u k 2 + 33 33 at2? and else false then if
                VLIW-STOP-C cmt-b sb-c k 4 + to k
              else
                inq 0= if a u k 33 33 at2? else false then if
                  k 2 + u < if a k 2 + + c@ 38 = else false then if
                    \ `!!&` が 1 段目、`!!&(n)` が n 段目。段の数だけ印を並べる (axx.py と同じ)
                    a u k 3 + sub-level to k
                    dup 0= if drop VLIW-BADSUB-C cmt-b sb-c else 0 ?do VLIW-SUB-C cmt-b sb-c loop then
                  else
                    VLIW-SEP-C cmt-b sb-c k 2 + to k
                  then
                else c cmt-b sb-c  k 1+ to k then
              then
            then
          then
        then
      then
    then
  repeat
  cpos split-cpos !
  cpos 0< inq and split-quiet @ 0= and if
    mb-reset s"  warning - unterminated string literal in line: " mb+ a u repr1 mb+ mb-get diag-w
  then
  cmt-b sb$ cpos 0>= if rstrip else rstrip-ws then sdup
  cpos 0>= if a cpos + u cpos - rstrip-ws sdup else s" " then ;

\ 行が VLIW のパケットの途中で次の行へ続くか (vliw_continued)。コードが !! で終わる行は
\ 続く。nl (次のコードのある行が !! で始まる) が真なら、コードのある行も続く (!!!! で
\ 終わる行は続かない)。続くなら `;` コメントを除いた行の頭の長さを、続かなければ -1
: vliw-cut ( a u nl -- n ) { a u nl } ar-mark -1 false { m r c }
  true split-quiet !  a u split-comment 2drop rstrip-ws { ca cu }  false split-quiet !
  cu 0> if
    ca cu + 1- c@ dup VLIW-SEP-C = swap VLIW-SUB-C = or to c
    nl if ca cu + 1- c@ VLIW-STOP-C <> if true to c then then
  then
  c if split-cpos @ to r  r 0< if u to r then then
  m ar-release r ;

\ 行のコードが !! で始まれば 1、ほかのコードなら 0、コードが無ければ -1 (vliw_lead)。
\ !!!! で始まる行は !! で始まる行ではない
: vliw-lead ( a u -- n ) { a u } 0 0 { k r }
  begin k u < if a k + c@ ws? else false then while k 1+ to k repeat
  k u >= if -1 exit then
  a k + c@ 59 = if -1 exit then
  a u k 33 33 at2? if
    1 to r
    a u k 2 + 33 33 at2? if 0 to r then
  then
  r ;

\ ---- テキスト置換モードの断片 ----
lazy-sb label-text
lazy-sb comment-text
lazy-sb indent-text

\ 空白で区切った最初の語 (get_param_to_spc) と残り (get_param_to_eon)
: param-spc ( a u -- ra ru ta tu ) lstrip { a u } 0 { k }
  begin k u < if a k + c@ 32 <> else false then while k 1+ to k repeat
  a k + u k -  a k ;

\ ---- label: と label: .equ ----
defer equ-reloc-named ( a u -- n )
defer equ-machine-no ( -- n )
defer equ-sort-om ( om -- arr n )
: equ-sec-warn ( na nu -- ) { na nu }
  equ-secs equ-sort-om { arr n }
  mb-reset s"  warning - .EQU '" mb+ na nu mb+
  s" ': expression combines labels from multiple sections (" mb+
  n 0 ?do
    i 0> if s" , " mb+ then
    arr i cells + @ equ-secs om-key mb+
  loop
  s" ) without an explicit ::reloctype; the resulting constant assumes a specific section layout and will NOT be relocated by the linker." mb+
  mb-get diag-w
  arr free drop ;
: do-equ ( na nu ra ru -- ) { na nu ra ru }
  ra ru trim { ea eu }
  -1 { rt }
  ea eu s" ::" search if
    { pa pu }
    pa 2 + pu 2 - trim slower { ta tu }
    ea pa ea - trim to eu to ea
    ta tu equ-reloc-named to rt
    rt -1 = if
      mb-reset s"  warning - unknown reloctype '" mb+ ta tu mb+ s" ' in .EQU for machine " mb+ equ-machine-no mb-n mb-get diag-w
    then
  else 2drop then
  false undef-flag !
  size-mode @ { sm }
  pass @ 1 = if true size-mode ! then
  rt -1 = { track }
  track if equ-secs om-clear true equ-track ! then
  ea eu 0 expr-asm { v pe }
  sm size-mode !
  false equ-track !
  track equ-secs om-used 0> and if
    0 { cnt } equ-secs om-used 0 ?do i equ-secs om-live? if cnt 1+ to cnt then loop
    cnt 1 > report? and if na nu equ-sec-warn then
  then
  undef-flag @ if
    mb-reset s"  error - .EQU '" mb+ na nu mb+ s" ': expression contains undefined label." mb+ mb-get diag-e
  then
  ea eu pe mb-reset s" .EQU '" mb+ na nu mb+ s" '" mb+ mb-get sdup dir-rest-error drop
  na nu v cur-section 1 rt lab-put drop ;

bind normalize-ws vliw-normalize

\ 今の番地で定義したばかりのラベル (.vliw の pack で埋めたとき、埋めた後ろへ移す)。
\ 番地かセクションが変われば前の分は捨てる (axx.py の label_processing() と同じ)。
1024 constant VPEND-MAX
create vliw-pend VPEND-MAX 2* cells allot
variable vliw-pend-n  variable vliw-pend-set  variable vliw-pend-pc
variable vliw-pend-sa  variable vliw-pend-su
: vliw-pend-clear ( -- ) 0 vliw-pend-n !  false vliw-pend-set ! ;
: vliw-pend-here? ( -- f )
  vliw-pend-set @ 0= if false exit then
  vliw-pend-pc @ pc @ <> if false exit then
  vliw-pend-sa @ vliw-pend-su @ cur-section str=cs ;
: vliw-pend-note ( a u -- ) { a u }
  vliw-pend-here? 0= if
    vliw-pend-clear  true vliw-pend-set !  pc @ vliw-pend-pc !
    cur-section intern vliw-pend-su ! vliw-pend-sa !
  then
  vliw-pend-n @ VPEND-MAX < if
    a u intern vliw-pend vliw-pend-n @ 2* cells + s!  1 vliw-pend-n +!
  then ;

: label-proc ( a u -- ra ru ) { a u } 0 0 0 { k nl lend }
  u 0= if a u exit then
  a c@ 46 = a c@ digc? 0= a c@ lwc? and or 0= if a u exit then
  1 to k
  begin k u < if a k + c@ lwc? else false then while k 1+ to k repeat
  k to nl
  k u < if a k + c@ 58 = else false then 0= if a u exit then
  k 1+ u < if a k 1+ + c@ 61 = else false then if a u exit then
  \ : の直後が行末・空白・コメントのときだけラベル (r1:0 = ... はラベルでない。axx.py と同じ)
  k 1+ u < if a k 1+ + c@ { c2 } c2 32 <> c2 9 <> and c2 59 <> and if a u exit then then
  nl 1+ to lend
  a lend + u lend - param-spc { ra ru ta tu }
  ta tu s" .EQU" str=ci if
    a nl ra ru do-equ
    textmode @ if
      label-text sb-clear a lend label-text sb+
      a lend + u lend - exit
    then
    a 0 exit
  then
  a nl pc @ qn cur-section 0 -1 lab-put 0= if a 0 exit then
  a nl vliw-pend-note
  label-text sb-clear a lend label-text sb+
  a lend + u lend - ;
