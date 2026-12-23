\ srcdir.fs -- 出力バッファ (BinaryWriter) とソース側のディレクティブ

decimal

defer elf-sectioned? ( -- f )
: elf-sectioned?-nn63 false ; bind elf-sectioned?-nn63 elf-sectioned?

\ ---- 出力語の置き場 ----
variable wbuf  variable wset  variable wcap  variable omax
variable verbose  variable text-output  variable opt-debug
variable listing-open
variable out-file-a  variable out-file-u  variable has-outfile

: wbuf-init ( -- )
  1048576 wcap !
  wcap @ cells allocate throw wbuf !
  wcap @ allocate throw wset !
  wset @ wcap @ erase  0 omax ! ;
: wgrow ( need -- )
  dup wcap @ < if drop exit then
  wcap @ { old }
  begin dup wcap @ >= while wcap @ 2* wcap ! repeat drop
  wcap @ 134217728 > abort" output too large"
  wbuf @ wcap @ cells resize throw wbuf !
  wset @ wcap @ resize throw wset !
  wset @ old + wcap @ old - erase ;
: wmask ( -- u ) bts @ 64 >= if -1 else 1 bts @ lshift 1- then ;
\ .textmode の -V で標準出力へ出すバイト列（行の終わりに書いて空にする）。
\ axx.py の BinaryWriter.text_bytes、caxx.c の st->text_bytes と同じ。
lazy-sb text-bytes
: text-bytes+ ( v -- ) { v } bts @ 7 + 8 / { bpw }       \ -b と同じバイト数とバイト順
  bpw 0 ?do
    endian-big @ 0= if v i 8 * rshift 255 and else v bpw 1- i - 8 * rshift 255 and then
    text-bytes sb-c
  loop ;
: wstore ( pos val -- ) { pos val }
  bts @ 0<= if exit then
  pos 0< if exit then
  \ 1 GiB を超える位置の語はしまわず、出力の終わりだけを進める。書き出すときの大きさの検査が
  \ caxx.c・axx.py と同じ診断で誤りにする (以前は置き場を広げられずに "output too large" で止まった)
  pos 1+ bts @ 7 + 8 / * 1073741824 > if pos 1+ omax @ max omax ! exit then
  pos 1+ wgrow
  val wmask and wbuf @ pos cells + !
  1 wset @ pos + c!
  pos 1+ omax @ max omax !
  textmode @ text-output @ and pass @ 2 = and verbose @ 0= and if val wmask and text-bytes+ then ;
: hexw ( u width -- ) { u w }                              \ 0 詰めの小文字 16 進
  w 0 ?do
    u w 1- i - 4 * rshift 15 and dup 10 < if 48 + else 87 + then emit
  loop ;
: listing-on? ( -- f ) pass @ 2 = verbose @ and pass @ 0= or ;
: fwrite ( pos val prt -- ) { pos v prt }
  v wmask and { x }
  prt if
    s"  0x" type
    x bts @ 3 + 4 / hexw
  then
  pos x wstore ;
: outbin ( pos q -- ) @ swap { v pos }
  report? 0= if exit then
  pos v listing-on? fwrite ;
: outbin2 ( pos q -- ) @ swap { v pos }
  report? 0= if exit then
  pos v false fwrite ;
: outbin-n ( pos n -- ) qn outbin ;
: outbin2-n ( pos n -- ) qn outbin2 ;

\ ---- セクション ----
4 lazy-om sections                      \ 名前 -> [start size entry_pc confirmed]
variable nranges
create range-na 4096 cells allot  create range-nu 4096 cells allot
create range-s 4096 cells allot   create range-l 4096 cells allot
: range+ ( na nu s l -- ) { na nu s l }
  nranges @ 4096 >= if exit then
  na nu hdup nranges @ cells range-nu + !  nranges @ cells range-na + !
  s nranges @ cells range-s + !  l nranges @ cells range-l + !  1 nranges +! ;
: sec-entry ( a u -- slot ) sections om-put ;
: cur-section ( -- a u ) cur-sec-a @ cur-sec-u @ ;
: cur-section! ( a u -- ) hdup cur-sec-u ! cur-sec-a ! ;

\ ---- ディレクティブの補助 ----
create sub-sep-buf 16 allot
\ 段 lv の入れ子の区切りの書き方 (1 段目は !!&、ほかは !!&(n)。axx.py の _sub_sep_text())
: sub-sep-text ( lv -- a u ) { lv }
  s" !!&" sub-sep-buf swap move
  lv 1 = if sub-sep-buf 3 exit then
  40 sub-sep-buf 3 + c!
  lv n>s { na nu }  na sub-sep-buf 4 + nu move
  41 sub-sep-buf 4 + nu + c!
  sub-sep-buf nu 5 + ;
\ VLIW の区切り (内部の文字) を書いたとおりの !! / !!!! / !!& / !!&(n) に戻す (解放は呼び手)。
\ 254 / 255 / 249 は line1.fs の VLIW-SEP-C / VLIW-STOP-C / VLIW-NEST-C (ここより後で読み込む)
: vliw-unsep ( a u -- a' u' ) { a u }
  u 4 * 1+ allocate throw 0 0 0 { b n k lv }
  begin k u < while
    a k + c@ 249 = if
      0 to lv
      begin k u < if a k + c@ 249 = else false then while lv 1+ to lv k 1+ to k repeat
      lv sub-sep-text b n + swap dup n + to n move
    else
      a k + c@ 254 = if b n + 2 33 fill  n 2 + to n then
      a k + c@ 255 = if b n + 4 33 fill  n 4 + to n then
      a k + c@ 254 < if a k + c@ b n + c!  n 1+ to n then
      k 1+ to k
    then
  repeat
  b n ;
\ 区切りは !! / !!!! に戻して見せる (axx.py の _dir_trailing())
: dir-rest-error ( a u idx name-a name-u -- stop? ) { a u idx na nu }
  a u idx over min /string trim { ra ru }
  ru 0= if false exit then
  ra ru vliw-unsep { xa xu }
  mb-reset s"  error - " mb+ na nu mb+ s" : unexpected text after the argument: " mb+ xa xu repr1 mb+ s" ." mb+
  xa free throw
  mb-get diag-e
  true ;
: arg-eval ( a u -- v idx undef? ) false undef-flag !  0 expr-asm undef-flag @ ;

: dir-org ( l2a l2u -- ) { a u }
  a u arg-eval { v idx un }
  idx 1+ u < if a idx + c@ 44 = a idx 1+ + c@ uc 80 = and else false then { fill }
  a u idx fill if 2 + then s" .ORG" dir-rest-error if exit then
  un v qundef-derived? or if s"  error - .ORG argument contains undefined label." diag-e exit then
  v q-neg? if
    mb-reset s"  error - .ORG address must be non-negative, got " mb+ v q>dec mb+ s" ." mb+ mb-get diag-e exit
  then
  elf-sectioned? v @ pc @ < and if
    mb-reset s"  error - .ORG moves the location counter backwards (from " mb+ pc @ mb-n s"  to " mb+ v q>dec mb+
    s" ); an ELF object (-o, -E) cannot hold that." mb+ mb-get diag-e exit
  then
  fill if v @ pc @ > if
    v @ pc @ - dup 268435456 > if
      mb-reset s"  error - .ORG ,P fill count " mb+ dup mb-n s"  exceeds maximum 268435456." mb+ mb-get diag-e drop exit
    then
    0 ?do pc @ i + padding-v @ outbin2-n loop
  then then
  v @ pc ! ;
