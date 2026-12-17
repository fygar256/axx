; bigexport.s -- -e / -E が絶対値 2**192 以上のラベルも書き出すこと（z80.axx）
; faxx だけがこの帯のラベルを黙って落としていた。値は両実装がそろう 2**255 未満にする
small:  .equ    0x1234
below:  .equ    2**192-1
at:     .equ    2**192
big:    .equ    2**200+5
negbig: .equ    -(2**200)
top:    .equ    2**254
start:  nop
        .export small, below, at, big, negbig, top, start
