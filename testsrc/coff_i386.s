; coff_i386.s -- i386 relocations of --objfmt coff (test pattern coff_i386.axx)
;   axx coff_i386.axx coff_i386.s -m 3 -o out.obj --objfmt coff
        .extern _ext
        .global _f
        .section .text
_f:     call    _ext
        ret
        .section .data
var:    dd      var+4
        dd      _f
        dd      _f@imgrel32
        dd      var@secrel32
