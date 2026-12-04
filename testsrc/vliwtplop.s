; vliwtplop.s -- テンプレートの式が命令のオペランドを読む（vliwtplop.axx）。
        mv r1,r2 !! mv r3,r0
        ld r2,0x35 !! mv r1,r3          ; mv（索引 1）が前に来ても r[0] は書いた順の ld の r
        ld r3,0x7f !! ld r1,0x12 !! mv r2,r1
