; vliwreloc.s -- VLIW のバンドルの中のリロケーション（-o）。vliwreloc.axx・vliwrelocp.axx・vliwrelocf.axx・vliwrelocx.axx。
; 2 番目以降のスロットの参照も、そのスロットのバンドルの中の位置にリロケーションが付く。
; pack（vliwrelocp.axx）では loop の行が 256 ビットの境目をまたぐので、埋めた後ろで組み直した位置に付く。
        .extern func
start:  ad r1,r2,r3 !! ldi r2,func !!!!
        call func !! ad r1,r2,r3 !! call start
loop:   ldi r1,loop !! call loop
        ad r1,r2,r3
        call func
        ldi r3,data !! ad r1,r2,r3
        ad r1,r2,r3 !! ad r2,r3,r4
        .section .data
data:   ad r4,r3,r2
