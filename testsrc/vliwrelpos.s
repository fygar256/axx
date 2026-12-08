; vliwrelpos.s -- 束の中のリロケーションの決め方（.vliwreloc）。vliwrelocw.axx・vliwrelocs.axx・vliwrelocl.axx・
; vliwrelocv.axx で組む。call は 16 ビットの PC 相対（幅で推測）、jmp は 12 ビットの型の欄（.reloc）。
        .extern func
start:  ad r1,r2,r3 !! ldi r2,func !!!!
        call func !! ad r1,r2,r3 !! jmp start+4
loop:   ldi r1,loop !! call loop
        jmp func+2 !! call start !! ad r1,r2,r3
        call func
        ldi r3,data !! jmp loop
        .section .data
data:   ad r4,r3,r2 !! jmp data
