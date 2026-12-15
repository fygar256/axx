; multistmt_elf.s -- `::` で並べた文の -o（x86_64.axx で組む）
;
;   - `::` を書式に使う指令（.extern 名前::型・.global・ラベル: .equ 式::型）は
;     行末までの 1 文であること（行の最後に置く）
;   - 並べた文のラベル参照のリロケーションが文ごとの位置に付くこと
        .extern ext1::pc32, ext2
        .global start, loop
start:  push rbp :: mov rbp,rsp :: call ext1 :: call ext2
loop:   dec ecx :: jnz loop :: lea rax,[rip+data]
        pop rbp :: ret
abs:    .equ data::abs32
data:   .db 1, 2 :: .dd ext2 :: .dq data
