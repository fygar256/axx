; coffgen.s -- test source for coffgen.axx
;   axx coffgen.axx coffgen.s -o out.obj --objfmt coff
        .extern ext
        .global f
        .global one
        .weak   w
        .comm   shared::16::8
        .global two
        .section .text
f:
        .cfi_startproc
        push    rbp
        .cfi_def_cfa_offset 16
        .cfi_offset rbp, -16
        call    ext
        jmpf    one+1
        jmpf    two
        jmpf    w
        pop     rbp
        .cfi_def_cfa rsp, 8
        ret
        .cfi_endproc
w:      ret
        .section .rdata
msg:    dq      f
        dq      shared+8
        .section .rdata$wr
        dq      msg
        .section .shared
        dd      1
        .section .text$one
before: nop
one:    call    before
        ret
        .section .xdata$one
        dd      one@imgrel32
        .section .text$two
two:    call    tab@plt32
        ret
        .section .rdata$two
tab:    dq      two
