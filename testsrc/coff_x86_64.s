; coff_x86_64.s -- every feature of --objfmt coff on x86-64
;   axx x86_64.axx coff_x86_64.s -o out.obj --objfmt coff
absval:   .equ 0x1234
localabs: .equ 77
        .extern ext
        .extern a_long_external_name
        .weak   weakund
        .comm   shared::32::8
        .global entry
        .global gfn
        .global absval
        .weak   weakdef
        .type   gfn::func
        .section .text
entry:
        call    gfn
        call    ext
        call    a_long_external_name
        call    weakdef
        lea     rax,[rip+shared+8]
        lea     rdx,[rip+var+4]
        mov     rcx,[rip+var]
        mov     eax,ext
        jmp     ext
        je      gfn
gfn:    ret
weakdef: ret
        .section .data
var:    dq      0
        dq      gfn+3
        dd      gfn@imgrel32
        dd      var@secrel32
        dw      var@secidx
        dq      weakund
        dq      shared-4
        dd      gfn
        .section .rdata$zzz
        dq      ext-1
        .section .averylongsectionname
        dq      entry
        .section .bss
room:   dq      0
        .section .pdata
        dd      entry@imgrel32
        dd      gfn@imgrel32
        dd      info@imgrel32
        .section .xdata
info:   dd      1
