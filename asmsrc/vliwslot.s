; vliwslot.s -- binary_list の !!#（命令のバンドルの中の番号、0 起点）。vliwslot.axx と vliwslote.axx。
; 1 行・行末の !!・行頭の !! のどれで書いても、番号は バンドルの中の命令の順に 0, 1, 2 となる。
        ad r1,r2,r3                     ; バンドルにしない行は 0
        ad r1,r2,r3 !!!!                ; 1 命令だけのバンドル
        ad r1,r2,r3 !! lod r4,[0x12] !!!!
        ad r1,r2,r3 !! lod r4,[0x12] !! jmp 0x34 !!!!
        ad r2,r3,r4 !! lod r1,[0x56]    ; ストップビットの無いバンドル
        jmp 0x78 !!
        ad r4,r3,r2 !!!!                ; 行末の !! で続ける
        jmp 0x9a
        !! ad r3,r1,r4
        !! nop !!!!                     ; 行頭の !! で続ける
