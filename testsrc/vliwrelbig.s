; vliwrelbig.s -- 256 ビットを超える束の REL（vliwrelbig.axx・vliwrelbigl.axx）。加数のある参照を上位と下位のスロットに置く。
        .extern func
start:  ldi func+0x11 !! ldi 2 !! ldi 3 !! ldi start+0x22 !! ldi 5 !! ldi 6 !! ldi 7 !! ldi func+0x33
        ldi start !! ldi func+0x44
