; vliwsubr.s -- 入れ子のバンドルの中のリロケーション（-o）。vliwsubr.axx・vliwsubrf.axx。
; F（索引 2）と P（索引 1）を書いた順と逆に並べるので、参照も並べた後のスロットの欄に付く。
        .extern func, ext
start:  P func !!& F ext
        F ext !!& P func !! W data
        W start !! X 1 !!& F loop
loop:   P loop !!& X 2
        F data !!& F func
        .section .data
data:   W ext
