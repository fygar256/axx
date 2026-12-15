; multistmt.s -- `::` で並べた文（マルチステートメント）のテスト（z80.axx で組む）
;
;   - 1 行に `::` で並べた文が、別々の行に書いたのと同じ順・同じバイト列になること
;   - 2 つ目からの文も `label:` で始められること（前方参照も）
;   - "..." の中・文字定数 ':' の中・`;` コメントの中の `::` では割らないこと
;   - 中身の無い文（行頭・行末・続けて書いた `::`）は落ちること
;   - `::` を書式に使う指令（.equ の ::型）で始まる文は行末までであること
;   - 文の中の .include と、取り込み先の `::` の行
;   - マクロ層が展開した行の `::`
start:  ld a,1 :: ld b,2 :: halt
loop:   dec b :: jr nz,loop     ; コメントの中の :: は区切りではない
        nop :: next: nop :: jp next
        jp fwd :: fwd: nop
        .db ':' :: .db "a::b" :: .db 0
        cp ':'::nop
        .ascii "x :: y" :: .db '\''
:: nop ::
        nop :: :: halt ::
val:    .equ 0x1234::abs16
        ld hl,val :: ld de,val+1
        .include "multistmt_inc.s" :: nop
!def two(x, y) {
        ld a,!{x} :: ld b,!{y}
}
        !two(5, 6)
        xor a::or a::and a
