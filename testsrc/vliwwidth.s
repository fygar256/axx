; vliwwidth.s -- 幅の違うスロット（vliwwidth.axx）。3 行目は書いた順 B A B を並べ方 1,0,2 で A B B に置く。
; 4・6 行目は空きを NOP で埋める（6 行目は 1 命令の束）（12 ビットのスロットは 2 バイト、8 ビットは 1 バイト）。
        .extern ext
        A 0x123 !! B 0x45 !! B 0x67
        A 0xfff !! B 1
        B 0x11 !! A 0x222 !! B 0x33
        A 0x456 !!!!
        A 0x789 !! F ext !! B 2
        F start
start:  W 0x01020304
