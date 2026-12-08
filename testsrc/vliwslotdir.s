; vliwslotdir.s -- 束のスロットの頭のディレクティブの状態（vliwslotdir.axx）。ad r1 は R1 = 1 で 0x12。
        .extern func
        ad r1,r2
        jmp func !! ad r1,r2 !! call func
        call func !! jmp func !! ad r1,r2
        sb r1 !!& sa r1 !! ad r1,r2
        call func
