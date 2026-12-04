; vliwrelocr.s -- 並べ替える束の中のリロケーション（-o）。vliwrelocr.axx。
        .extern func
start:  ldi r2,func !! ad r1,r2,r3              ; 番号の並び 1,0: ad がスロット 0、ldi がスロット 1・2
        call func !! ad r1,r2,r3                ; 索引の小さい順: ad、call
        ldi r1,data !! call start               ; call がスロット 0、ldi がスロット 1・2
        call loop !! call func !! ad r2,r3,r4   ; ad、call loop、call func
loop:   ldi r3,loop !! ad r1,r2,r3
        .section .data
data:   ad r4,r3,r2
