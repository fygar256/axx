; coffraw.s -- test source for coffraw.axx
;   axx coffraw.axx coffraw.s -o out.obj --objfmt coff
        .extern ext
        .weak   w
        .global fn_a
        .global fn_b
        .global one
        .global two
        .coffsymbol tmp_keep omit=0
        .coffsymbol after aux={fn_b}{end_b-fn_a}FF
        .section .text
fn_a:
bf_a:   call    ext
tmp1:   call    tmp2                    ; tmp1 is left out, tmp2 is referred to by a data word
        call    w
ef_a:   ret
end_a:
fn_b:
bf_b:   nop
tmp_keep: nop
ef_b:   ret
end_b:
tmp2:   ret
        .section .data
        dq      tmp2
        dw      0x1234
        dw      ext@abs16at+5
        dd      ext@hi16at+0x54321      ; the field is 2 bytes, the addend 32 bits
after:  dd      1
        .section .rdata
tmp3:   dd      fn_b
        .section .text$one
one:    ret
        .section .text$two
two:    ret
