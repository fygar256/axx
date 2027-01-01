; coffsym.s -- test source for coffsym.axx
;   axx coffsym.axx coffsym.s -o out.obj --objfmt coff
        .extern imp_Sleep
        .extern opt_default
        .weak   opt
        .weak   wdef
        .global entry
        .global cxx
        .global f1
        .global f2
        .comm   big::64::32
        .comm   byte1::1
        .comm   imp_c::8::8
        .coffsymbol wdef name=?wdef@@YAXXZ weak=2
        .coffsymbol note = 0x1234 type=1
        .coffsymbol lab class=3 aux=ff             ; the row of the source wins
        .coffsection .rdata align=32
        .coffsection .pick$one comdat=one select=largest
        .section .text
entry:  call    imp_Sleep
        call    cxx
        call    f1
        call    f2
        call    wdef
        call    opt
lab:    ret
cxx:    ret
wdef:   ret
        .section .text$fn_f1
f1:     mov     rax,[rip+t1]
        ret
        .section .rdata$fn_f1
t1:     dq      f1
        .section .text$fn_f2
f2:     ret
        .section .text$fn_none
        nop
        .section .rdata$fn_none
        dq      1
        .section .rdata
        dq      big
        .section .pick$one
one:    dq      2
        dd      entry@symidx
        .section .gfids$y
        dd      entry@symidx
        dd      cxx@symidx
        dd      f1@symidx
        dd      one@symidx2
        .section .zeros
        .zero   16
        .section .bss$init
        .zero   8
