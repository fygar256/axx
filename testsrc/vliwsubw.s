; vliwsubw.s -- 入れ子のバンドルの中の -o の欄（vliwsubw.axx・vliwsubwr.axx）。128 ビットの語の上位の欄、
; .elfencode の型（外部の記号と、axx が解決する同じセクションのラベル）、2 段目の入れ子の追加の再配置。
        .extern ext
start:  W 1 !! H ext !!&(2) H 2 !!& F ext
        H 3 !!&(2) H 4 !!& E loc
        W 5
        H data+1 !!&(2) H 6 !!& E ext+2
loc:    W 0x01020304
        .section .data
data:   W 7
