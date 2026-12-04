; vliwvart.s -- var の組み方のテンプレート（命令の前の語）と -o の参照。vliwvart.axx で組む。
; 索引の小さい順に並べるので ldi（索引 1）が前に来る。参照はテンプレートの 2 バイトのぶん後ろに付く。
        .extern func
start:  ad r1,r2,r3 !! ldi r2,func !!!!
        call func !! ad r1,r2,r3
loop:   ldi r1,loop !! call start !! ad r2,r3,r4
        ad r1,r2,r3
        .section .data
data:   ad r4,r3,r2 !! ldi r3,data
