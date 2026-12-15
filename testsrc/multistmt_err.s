; multistmt_err.s -- `::` で並べた文の診断（z80.axx で組む）
;
;   - 同じ行の別の文の同じ診断も、文ごとに出ること
;   - 誤った文があっても、同じ行の他の文は組まれること
        nop :: bogus 1 :: nop :: bogus 1
        ld a,undefined1 :: ld b,2
        ld a,256 :: ld a,300
