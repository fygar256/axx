; vliwmode.s -- .vliw の組み方（var / pack）と NOP の命令。vliwvar.axx・vliwpack.axx・vliwpackt.axx・vliwnop.axx で組む。
; pack（256 ビットのフェッチパケット）では、4 行目・8 行目・11 行目のバンドルが境目をまたぐので、
; 残りを NOP で埋めて次のフェッチパケットの頭に置く。top と lab は埋めた後ろを指し、
; 埋めたバンドルの $$ も埋めた後ろの番地になる。11 行目は .org で語の途中から始まるので、
; 端数の 3 バイトを NOP のバイト（0）で埋めてから NOP の命令を置く。
        ad r1,r2,r3
        ad r1,r2,r3 !! ad r2,r3,r4
        ad r1,r2,r3 !! ad r2,r3,r4 !! jmp top !!!!
top:    ad r1,r2,r3 !! nop !! ad r3,r4,r1 !! jmp top
        ad r4,r3,r2
        ad r2,r1,r4
lab:
        ad r1,r2,r3 !! ad r2,r3,r4 !! ad r3,r4,r1
        jmp lab !! jmp top
        .org 0x75
        ad r1,r2,r3 !! ad r2,r3,r4 !! ad r3,r4,r1 !! ad r4,r1,r2
        jmp lab
