; coffbe.s -- test source for coffbe.axx
;   axx coffbe.axx coffbe.s -o out.obj --objfmt coff
        .extern ext
        .global f
        .section .text
f:      lui     r1,ext+0x12348
        ori     r1,ext+0x12348
        br      ext
        br      f
        .section .data
v:      dw      ext+4
        dw      v+0x10203
        .section .debug_x
        dw      1
