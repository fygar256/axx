\ gram.fs -- パターンファイルの文法 (GRAMMAR.md)。1 行を読んで、内部の行 (欄の並び) にする。
\ 行は 2 種類だけ:
\   パターン行      命令 :: [エラー条件 ::] 出力 [:: 索引]
\   ディレクティブ  .名前 [対象] [= 値] [性質=値 ...] [=> 式]
\ 文字列の外に :: のある行がパターン行で、:: はほかの意味に使わない。内部の行の形は、照合器・式の評価器・
\ ディレクティブの処理が読むもので、文法には現れない。axx.py の PatGrammar、caxx.c の pat_parse_line() と同じ規則。

decimal

: g-err ( a u -- ) gerr-u @ if 2drop else sdup gerr-u ! gerr-a ! then ;   \ 先に見つけた誤りを残す
: g-err3 ( a u b v c w -- ) { a u b v c w } a u b v sconcat c w sconcat g-err ;
: gf ( a u -- ) nflds @ fld!  1 nflds +! ;
: g-find ( a u ma mu -- k | -1 ) { a u ma mu } 0 0 { i q }   \ 文字列の外で最初に m が現れる位置
  begin i mu + u <= while
    a u i quoted-span to q
    q 0> if i q + to i else
      a i + mu ma mu str=cs if i exit then
      i 1+ to i
    then
  repeat
  -1 ;

\ ---- 式: $count・.global(n) などを内部の綴りにする (文字列の中は {{ }} の中だけ) ----
lazy-sb gx-b
: g-term? ( a u k na nu -- f ) { a u k na nu }
  k nu + u > if false exit then
  a k + nu na nu str=cs 0= if false exit then
  k nu + u < if a k + nu + c@ corec? 0= else true then ;
: g-term ( a u k -- n ia iu ) { a u k }
  a u k s" $count" g-term? if 6 s" !!!" exit then
  a u k s" $slot" g-term? if 5 s" !!#" exit then
  a u k s" $order" g-term? if 6 s" !!@" exit then
  a u k s" $stop" g-term? if 5 s" !!!!" exit then
  0 0 0 ;
: g-old-term ( -- ) s" '!!' is the old notation; write $count, $slot, $order or $stop." g-err ;
: g-at ( a u i -- c ) { a u i } i u < if a i + c@ else 0 then ;
\ i から語 w (大文字の綴り。fold なら大文字・小文字を区別しない、でなければ小文字だけ)・空白・( と続けば ( の位置、無ければ 0
: g-wparen ( a u i wa wu fold -- p | 0 ) { a u i wa wu fold }
  i wu + u >= if 0 exit then
  a i + wu wa wu str=ci 0= if 0 exit then
  fold 0= if a i + wu slower a i + wu str=cs 0= if 0 exit then then
  i wu + to i
  begin i u < if a i + c@ spc? else false then while i 1+ to i repeat
  i u < if a i + c@ 40 = else false then if i else 0 then ;
: g-close ( a u i -- e ) { a u i } 0 0 { dp q }    \ ( に対応する ) の位置 (無ければ u)
  begin i u < while
    a u i quoted-span to q
    q 0> if i q + to i else
      a i + c@ 40 = if dp 1+ to dp then
      a i + c@ 41 = if dp 1- to dp  dp 0= if i exit then then
      i 1+ to i
    then
  repeat
  u ;
: g-gname? ( a u -- f ) { a u }
  u 0= if false exit then
  a c@ digc? if false exit then
  true u 0 ?do a i + c@ corec? 0= if drop false leave then loop ;
defer gx-scan ( a u tpl echo -- )
: gx-global ( a u i -- i' ) { a u i }             \ i の ( から始まる .global(名前)・.global(名前, 式)
  a u i g-close { e }
  e u < if a i 1+ e split-end else i 1+ then { c }
  a i 1+ + c i - 1- ws-strip { na nu }
  c e < e u < and { hask }
  hask if a c 1+ + e c - 1- ws-strip else 0 0 then { ka ku }
  e u < na nu g-gname? and { ok }
  hask if ku 0= if false to ok then  a c 1+ e split-end e <> if false to ok then then
  ok 0= if s" .global: write '.global(NAME)' or '.global(NAME, LINES)'." g-err u exit then
  hask if s" #>(" gx-b sb+  ka ku false false gx-scan  41 gx-b sb-c  na nu gx-b sb+
  else s" #<" gx-b sb+  na nu gx-b sb+ then
  e 1+ ;
: gx-str ( a u -- ) { a u } 0 0 { i z }           \ "..." の中
  begin i u < while
    i to z
    a u i 123 123 at2? if
      i 2 + to z
      begin z u < if a u z 125 125 at2? 0= else false then while z 1+ to z repeat
    then
    z i > z u < and if
      s" {{" gx-b sb+  a i 2 + + z i - 2 - true false gx-scan  s" }}" gx-b sb+  z 2 + to i
    else
      a i + c@ gx-b sb-c  i 1+ to i
    then
  repeat ;
: gx-capfn ( a u i -- wa wu | 0 0 ) { a u i }     \ 引数の .islabel(x)・.islinked(x)・.exp(x) (旧記法)
  a u i s" .EXP" true g-wparen if s" exp" exit then
  a u i s" .ISLABEL" true g-wparen if s" islabel" exit then
  a u i s" .ISLINKED" true g-wparen if s" islinked" exit then
  a u i s" .ISGLOBAL" true g-wparen if s" isglobal" exit then
  a u i s" .ISWEAK" true g-wparen if s" isweak" exit then
  0 0 ;
: gx-dot ( a u i tpl -- i' ) { a u i tpl }        \ i の . から
  a u i s" .GLOBAL" false g-wparen { p }
  p if a u p gx-global exit then
  tpl if 0 0 else a u i gx-capfn then { wa wu }
  wu if
    s" '." wa wu sconcat s" (x)' in an argument is the old notation; pass 'x' and write '." sconcat
    wa wu sconcat s" (NAME)' inside the function." sconcat g-err  u exit
  then
  46 gx-b sb-c  i 1+ ;
: gx-one ( a u i tpl -- i' ) { a u i tpl }        \ 文字列でない所の 1 つを足す
  a i + c@ { c }
  c 36 = if
    a u i g-term { n ta tu }
    n if ta tu gx-b sb+ i n + exit then
    a u i 36 36 at2? if s" $$" gx-b sb+ i 2 + exit then
  then
  c 46 = if a u i tpl gx-dot exit then
  a u i 35 62 at2? a u i 35 60 at2? or if
    s" '#>name' is the old notation; write '.global(NAME, LINES)'." g-err u exit
  then
  a u i 33 33 at2? if g-old-term u exit then
  c gx-b sb-c  i 1+ ;
: gx-scan-impl ( a u tpl echo -- ) { a u tpl echo } 0 0 { i q }
  begin i u < gerr-u @ 0= and while
    a u i quoted-span to q
    q 0> if
      a i + q  q 3 > a i + c@ 34 = and echo 0= and if gx-str else gx-b sb+ then
      i q + to i
    else a u i tpl gx-one to i then
  repeat ;
bind gx-scan-impl gx-scan
: g-expr ( a u -- a' u' ) gx-b sb-clear  false false gx-scan  gx-b sb$ sdup ;
: g-echo ( a u -- a' u' ) gx-b sb-clear  false true gx-scan  gx-b sb$ sdup ;   \ .echo の引数
\ 出力の欄の `.call 名前(引数, ...)` に、束の項だけの引数 (旧記法) が無いか調べる (axx.py の PatGrammar.callargs())
: sp-at ( a u i -- i' ) { a u i } begin i u < if a i + c@ spc? else false then while i 1+ to i repeat i ;
: word-at ( a u i -- i' ) { a u i } begin i u < if a i + c@ corec? else false then while i 1+ to i repeat i ;
: g-termarg? ( a u -- f ) { a u }                 \ 全体が束の項 ($slot・$slot(1)) か
  a u 0 g-term { n ta tu }
  n 0= if false exit then
  a u n sp-at { r }
  r u >= if true exit then
  a r + c@ 40 <> if false exit then
  r 1+ { m }
  begin m u < if a m + c@ dup 40 <> swap 41 <> and else false then while m 1+ to m repeat
  m u < if a m + c@ 41 = else false then if m 1+ u = else false then ;
: g-callarg ( a u na nu -- ) { a u na nu }        \ 引数 1 つ (na nu は関数の名前)
  a u ws-strip to u to a
  a u 0 word-at { v }
  a u v sp-at { eq }
  v 0> eq u < and if a eq + c@ 61 = a u eq 61 61 at2? 0= and else false then if
    a u eq 1+ sp-at { b }  a b + to a  u b - to u
  then
  a u g-termarg? if
    s" '.call " na nu sconcat s" ': passing '" sconcat a u sconcat
    s" ' as an argument is the old notation; read '" sconcat a u sconcat s" ' inside the function." sconcat g-err
  then ;
: g-callargs ( a u -- ) { a u } 0 { i }
  begin i u < while
    a u i quoted-span { q }
    q 0> if i q + to i else
      i 1+ { nx }
      i 6 + u <= if a i + 5 s" .CALL" str=ci a i 5 + + c@ spc? and else false then if
        a u i 5 + sp-at { j }
        a u j word-at { w }
        a u w sp-at { p }
        w j > if a u p g-at 40 = else false then if
          a u p g-close { e }  p 1+ { b }
          begin b e <= while
            a b e split-end { z }
            a b + z b - a j + w j - g-callarg
            z 1+ to b
          repeat
          p 1+ to nx
        then
      then
      nx to i
    then
  repeat ;

\ ---- 命令: 捕捉 ![種類][[表]]変数 を内部の綴りにする ----
lazy-sb gi-b
: g-cap-sub ( a u i -- n ) { a u i } i 3 + { e }   \ !S[表] の長さ (続きが変数でなければ 0)
  begin a u e g-at corec? while e 1+ to e repeat
  e i 3 + =  a u e g-at 93 <> or  a u e 1+ g-at lowc? 0= or if 0 exit then
  s" !S{{" gi-b sb+  a i 3 + + e i - 3 - gi-b sb+  s" }}" gi-b sb+
  e 1+ i - ;
: g-cap-set ( a u i -- n ) { a u i } i 3 + 0 { e v }   \ !Y[集合]変数 の長さ (書き方が違えば 0)
  a u i 2 + g-at 91 <> if 0 exit then
  begin e u < if a e + c@ dup 93 <> swap ws? 0= and else false then while e 1+ to e repeat
  e i 3 + =  a u e g-at 93 <> or  a u e 1+ g-at lowc? 0= or if 0 exit then
  e 1+ to v
  begin a u v g-at dup lowc? over 95 = or swap digc? or while v 1+ to v repeat
  s" !Y" gi-b sb+  a i 3 + + e i - 3 - gi-b sb+
  91 gi-b sb-c  a e 1+ + v e - 1- gi-b sb+  93 gi-b sb-c
  v i - ;
: g-cap ( a u i -- n ) { a u i } 0 { n }           \ i の ! から。読んだ長さ (誤りなら 0)
  a u i 1+ g-at { c }
  c 33 = if s" '!!x' is the old notation; write '!Px'." g-err 0 exit then
  c 83 = if
    a u i 2 + 123 123 at2? if s" '!S{{table}}x' is the old notation; write '!S[table]x'." g-err 0 exit then
    a u i 2 + g-at 91 = if a u i g-cap-sub to n n if n exit then then
  then
  c 89 = if
    a u i g-cap-set to n
    n 0= if s" a set capture is written '!Y[set]x'." g-err then
    n exit
  then
  c 80 = if a u i 2 + g-at lowc? if s" !!" gi-b sb+ 2 exit then then
  33 gi-b sb-c 1 ;
: g-instr ( a u -- a' u' ) { a u } 0 0 { i n }
  a u 33 has-ch? 0= if a u exit then
  gi-b sb-clear
  begin i u < while
    a i + c@ 92 = i 1+ u < and if
      a i + 2 gi-b sb+  i 2 + to i
    else
      a i + c@ 33 = if
        a u i g-cap to n
        n 0= if a u exit then
        i n + to i
      else a i + c@ gi-b sb-c  i 1+ to i then
    then
  repeat
  gi-b sb$ sdup ;

\ ---- 旧記法 → 新しい書き方 (誤りの文言に出す) ----
: g-old ( a u -- fa fu )
  2dup s" .setsym" str=cs if 2drop s" .set NAME = VALUE" exit then
  2dup s" .clearsym" str=cs if 2drop s" .clear set NAME" exit then
  2dup s" .check" str=cs if 2drop s" .check VAR = NAME,..." exit then
  2dup s" .clrcheck" str=cs if 2drop s" .clear check VAR" exit then
  2dup s" .map" str=cs if 2drop s" .map VAR = NAME,... => EXPR" exit then
  2dup s" .enum" str=cs if 2drop s" .enum VAR = NAME,... => EXPR" exit then
  2dup s" .clrenum" str=cs if 2drop s" .clear enum VAR" exit then
  2dup s" .sub" str=cs if 2drop s" .sub NAME" exit then
  2dup s" .free" str=cs if 2drop s" .free NAME,..." exit then
  2dup s" .as" str=cs if 2drop s" .as VAR,... = VAR" exit then
  2dup s" .reloc" str=cs if 2drop s" .reloc VAR = TYPE" exit then
  2dup s" .clrreloc" str=cs if 2drop s" .clear reloc VAR" exit then
  2dup s" .bits" str=cs if 2drop s" .bits WIDTH [big|little]" exit then
  2dup s" .padding" str=cs if 2drop s" .padding VALUE" exit then
  2dup s" .symbolc" str=cs if 2drop s\" .symbolc \"CHARS\"" exit then
  2dup s" .error" str=cs if 2drop s\" .error CODE = \"TEXT\"" exit then
  2dup s" .vliw" str=cs if 2drop s" .vliw NAME=VALUE ..." exit then
  2dup s" .epic" str=cs if 2drop s" .epic INDEX,... => TEMPLATE" exit then
  2dup s" .elf" str=cs if 2drop s" .elf NAME=VALUE ..." exit then
  2dup s" .elftype" str=cs if 2drop s" .elftype NAME = NUMBER [width=N] ..." exit then
  2dup s" .elfsection" str=cs if 2drop s" .elfsection NAME NAME=VALUE ..." exit then
  2dup s" .elfgroup" str=cs if 2drop s" .elfgroup NAME sig=SYMBOL flags=N members=NAME,..." exit then
  2dup s" .elfcfi" str=cs if 2drop s" .elfcfi ra=N code=N data=N" exit then
  2dup s" .coff" str=cs if 2drop s" .coff machine=N" exit then
  2dup s" .cofftype" str=cs if 2drop s" .cofftype NAME = NUMBER [width=N] ..." exit then
  2dup s" .coffsection" str=cs if 2drop s" .coffsection NAME NAME=VALUE ..." exit then
  2dup s" .coffsymbol" str=cs if 2drop s" .coffsymbol NAME NAME=VALUE ..." exit then
  2dup s" .func" str=cs if 2drop s" .func NAME(ARG, ...)" exit then
  2dup s" .passthru" str=cs if 2drop s" .passthru [on|off]" exit then
  2dup s" .eol" str=cs if 2drop s" .eol [on|off]" exit then
  2dup s" .textmode" str=cs if 2drop s" .textmode [on|off]" exit then
  2drop 0 0 ;

\ ---- パターン行 ----
: g-dname ( a u -- na nu ) { a u } 1 { e }        \ 行頭のディレクティブの名前 (小文字で。無ければ長さ 0)
  a u 0 g-at 46 <> if 0 0 exit then
  begin a u e g-at dup lowc? swap capc? or while e 1+ to e repeat
  e 1 = a u e g-at corec? or e 63 > or if 0 0 exit then
  a e slower ;
: g-check-instr ( a u -- ) { a u }                \ 命令の欄がディレクティブの名前だけなら誤り
  a u 0 g-at 46 <> if exit then
  a u g-dname { na nu }
  nu u = if
    na nu g-old { oa ou }
    ou if s" '" na nu s" ::' is the old notation; write '" sconcat oa ou sconcat s" '." g-err3 then
  then
  a u slower { la lu }
  la lu is-directive?  la lu s" .sub .endsub" word-in? or
  if s" '" la lu s" ' is a directive and cannot be an instruction." g-err3 then ;
: g-pattern ( a u -- )
  split-fields
  0 fld@ trim g-check-instr
  gerr-u @ if exit then
  0 fld@ g-instr 0 fld!
  nflds @ 1 ?do
    gerr-u @ 0= if i fld@ { fa fu }  fa fu g-expr i fld!  gerr-u @ 0= if fa fu g-callargs then then
  loop ;

\ ---- ディレクティブ ----
variable gn-a  variable gn-u                      \ 名前
variable gr-a  variable gr-u                      \ その後ろ
: gn ( -- a u ) gn-a @ gn-u @ ;
: gr ( -- a u ) gr-a @ gr-u @ ;
: gis ( a u -- f ) gn str=cs ;
: g-word1 ( a u -- ha hu ra ru ) { a u }          \ 最初の語と、その後ろ
  a u 32 find-ch { k }
  a k  a k + u k - lstrip ;
: g-assign ( a u eval -- ) { a u ev }             \ `対象 = 値` を 2 つの欄に
  a u s" =" g-find { k }
  k 0< if true else a u k 1+ g-at 62 = then if gn s" : '=' is missing." sconcat g-err exit then
  a k trim gf
  a k + 1+ u k - 1- trim ev if g-expr then gf ;
: g-known ( a u ka ku -- ) { a u ka ku }          \ `性質=値` を読み、ka ku の順に欄に足す
  0 eat-n !  a u eat-read
  eat-n @ 0 ?do
    i eat-val? i ka ku eat-word? and 0= if
      gn s" : unknown attribute '" sconcat  i eat-tok  s" '." g-err3
    then
  loop
  begin ku 0> while
    ka ku 32 find-ch { n }
    ka n eat-get gf
    ka n + 1+ to ka  ku n - 1- 0 max to ku
  repeat ;
: g-table ( -- )                                  \ .map / .enum
  gn gf  gr false g-assign
  gerr-u @ if exit then
  2 fld@ { va vu }
  va vu s" =>" g-find { k }
  k 0< if exit then
  va k trim 2 fld!
  va k + 2 + vu k - 2 - trim g-expr gf ;
: g-clear ( -- )
  gr g-word1 { ha hu ra ru }
  ha hu slower s" set check map enum reloc" word-in?  hu 0> and 0= if
    s" .clear: write set, check, map, enum or reloc, and a name (none for all)." g-err exit
  then
  s" .clear " ha hu slower sconcat gf
  ru if 0 0 gf ra ru gf then ;
: g-reloc ( -- )
  gn gf  gr false g-assign
  gerr-u @ if exit then
  2 fld@ g-word1 { ha hu ra ru }
  ha hu 2 fld!
  ra ru s" mask also" g-known ;
: g-bits ( -- ) gn gf
  gr { a u } u { k }
  begin k 0> if a k + 1- c@ 32 <> else false then while k 1- to k repeat
  k 0> if a k + u k - slower s" big little" word-in? else false then if
    a k + u k - gf  a k trim gf
  else 0 0 gf  a u gf then ;
: g-symbolc ( -- )
  gr { a u }
  u 2 < if true else a c@ 34 <> a u + 1- c@ 34 <> or then if
    s" .symbolc: the characters must be a double-quoted string." g-err exit
  then
  gn gf  0 0 gf  a u get-string sdup gf ;
lazy-sb gv-b
: g-vliw-rel ( i -- ) { i }                       \ reloc= の値だけに式を書ける
  i eat-tok i eat-val { ta tu va vu }
  vu 0= if ta tu gv-b sb+ exit then
  va ta - { k }
  ta k gv-b sb+  va vu g-expr gv-b sb+  ta k + vu + tu k - vu - gv-b sb+ ;
: g-vliw ( -- )
  gv-b sb-clear
  0 eat-n !  gr eat-read
  eat-n @ 0 ?do
    i if 32 gv-b sb-c then
    i s" reloc" eat-is? if i g-vliw-rel else i eat-tok gv-b sb+ then
  loop
  gn gf  0 0 gf  gv-b sb$ sdup gf ;
: g-attr-at ( a u p -- q | 0 ) { a u p }          \ p の空白の後ろが性質ならその位置
  p { q }
  begin a u q g-at spc? while q 1+ to q repeat
  q { w }
  a u q g-at dup lowc? swap capc? or if begin a u w g-at corec? while w 1+ to w repeat then
  w q = if 0 exit then
  a u w g-at 61 = if q exit then
  a u w g-at 0<> a u w g-at spc? 0= and if 0 exit then
  p 0= if 0 exit then
  a p + 1- c@ dup corec? over 41 = or over 93 = or swap 125 = or if q else 0 then ;
: g-epic ( -- ) gn gf
  gr s" =>" g-find { k }
  k 0< if 0 0 gf  gr gf exit then
  gr-a @ k trim { a u }
  0 u { q e }
  u 0 ?do
    a i + c@ spc? q 0= and if a u i g-attr-at to q  q if i to e then then
  loop
  a e g-expr gf
  gr-a @ k + 2 + gr-u @ k - 2 - trim g-expr gf
  q if a q + u q - gf else 0 0 gf then ;
lazy-sb gt-b
: g-elftype ( -- ) gn gf
  gr g-word1 { ha hu ra ru }
  ha hu gf
  ru if ra c@ 61 <> else true then  hu 0= or if ra ru gf exit then
  ra 1+ ru 1- lstrip g-word1 { na nu aa au }
  na nu gf
  0 eat-n !  aa au eat-read
  gt-b sb-clear
  eat-n @ 0 ?do
    i s" width" eat-eq? 0= if gt-b sb-len if 32 gt-b sb-c then  i eat-tok gt-b sb+ then
  loop
  s" width" eat-get gf  gt-b sb$ sdup gf ;
: g-elfcfi ( -- ) gn gf
  gr g-word1 { ha hu ra ru }
  ha hu s" init reg" word-in? hu 0> and if ha hu gf ra ru gf exit then
  gr s" ra code data pad" g-known ;
: g-unknown ( -- )
  gn g-old { oa ou }
  ou if s" '" gn s" ' is the old notation; write '" sconcat oa ou sconcat s" '." g-err3 exit then
  gn old-decl? if s" '" gn s" ' is the old notation." g-err3 exit then
  s" unknown directive '" gn s" '." g-err3 ;
\ .cofftype 名前 = 番号 性質 ...
: g-cofftype ( -- )
  gn gf  gr false g-assign
  gerr-u @ if exit then
  2 fld@ trim g-word1 { ha hu ra ru }
  ha hu 2 fld!  ra ru gf ;
: g-directive ( -- )                              \ gn の行を欄にする
  gn s" .passthru .eol .textmode" word-in? if
    gr-u @ if
      gr slower s" on off" word-in? 0= if gn s" : write on or off (on when omitted)." sconcat g-err then
      gn gf gr gf exit
    then
    gn gf exit
  then
  gn s" .unordered .endsub" word-in? if
    gr-u @ if gn s" : takes no operand." sconcat g-err then
    gn gf exit
  then
  gn s" .check .as .error" word-in? if gn gf gr false g-assign exit then
  s" .set" gis if gn gf gr true g-assign exit then
  gn s" .map .enum" word-in? if g-table exit then
  s" .clear" gis if g-clear exit then
  gn s" .sub .elf" word-in? if gn gf gr gf exit then
  s" .free" gis if gn gf 0 0 gf gr gf exit then
  s" .padding" gis if gn gf 0 0 gf gr g-expr gf exit then
  s" .reloc" gis if g-reloc exit then
  s" .bits" gis if g-bits exit then
  s" .symbolc" gis if g-symbolc exit then
  s" .vliw" gis if g-vliw exit then
  s" .epic" gis if g-epic exit then
  s" .elftype" gis if g-elftype exit then
  s" .elfsection" gis if gn gf  gr g-word1 2swap gf gf exit then
  s" .elfgroup" gis if gn gf  gr g-word1 2swap gf  s" sig flags members" g-known exit then
  s" .elfcfi" gis if g-elfcfi exit then
  s" .coff" gis if gn gf gr gf exit then
  s" .cofftype" gis if g-cofftype exit then
  gn s" .coffsection .coffsymbol" word-in? if gn gf  gr g-word1 2swap gf gf exit then
  g-unknown ;

\ コメントを落とした 1 行を欄の並びにする。文字列の外に :: があればパターン行。誤りは gerr-a gerr-u に
: pat-parse-impl ( a u -- ) { a u }
  0 gerr-u !  0 nflds !
  a u s" ::" g-find 0>= if a u g-pattern exit then
  a u trim { ta tu }
  ta tu g-dname { na nu }
  nu 0= if ta tu gf exit then
  na gn-a !  nu gn-u !
  ta nu + tu nu - lstrip gr-u ! gr-a !
  g-directive ;
bind pat-parse-impl pat-parse
