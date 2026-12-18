; refrtypep.s -- パターンが式の変数の直後に `@` を書いているときは、`@@` はパターンの文字
; （5.6.2 節。testpat/refrtype.axx で組む）
;
;   - ldx の `@@` はパターンの文字で、後ろの pc32 は型名ではなくラベル
;   - ldl の `@L` もパターンの文字
;   - call のパターンには `@` が無いので、`@@pc32` は参照の型（.extern の既定の plt32 の代わり）
;
;   axx refrtype.axx refrtypep.s -o refrtypep.o
        .extern ext
        .section .text
start:  ldx start@@pc32
        ldl start@L
        call ext@@pc32
        call ext
        .section .data
pc32:   .dq 0
