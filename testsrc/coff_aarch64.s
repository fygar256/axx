; coff_aarch64.s -- AArch64 relocations of --objfmt coff
;   axx aarch64.axx coff_aarch64.s -m 183 -o out.obj --objfmt coff
        .extern ext
        .global f
        .section .text
f:
        bl      ext
        b       ext
        b.eq    ext
        cbz     x0,ext
        tbz     x1,#3,ext
        adr     x2,var
        adrp    x3,var
        add     x3,x3,:lo12:var
        adrp    x3,var+4096
        add     x3,x3,:lo12:var+8
        ldr     x4,[x3,:lo12:var+16]
        ldr     w4,[x3,:lo12:var+8]
        ldrb    w4,[x3,:lo12:var+3]
        ldr     q4,[x3,:lo12:var+16]
        adr     x5,var+5
        adrp    x6,var-4096
        adrp    x7,var+20483
        ret
        .section .data
var:
        .quad   0
        .quad   f+4
        .quad   0
        .quad   0
