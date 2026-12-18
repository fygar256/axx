; refrtype.s -- 参照ごとのリロケーションタイプ `名前@@型名`（5.6.2 節。x86_64.axx で組む）
;
;   - `名前@@型名` は、その文のその名前への参照にだけ型を付ける。.extern・.global の
;     `::型名` より先に効き、次の文では元の型に戻る
;   - 型名は -m の機種の名前表か .elftype の名前で、大文字と小文字を区別しない
;   - -b の出力は `@@型名` を書かないときと同じ
;
;   axx x86_64.axx refrtype.s -o refrtype.o
        .extern puts
        .extern ext::gotpcrel
        .global start
        .section .text
start:  call puts                   ; .extern の既定の型（plt32）
        call puts@@pc32             ; この参照だけ pc32
        call puts                   ; 次の文では元の型（plt32）
        mov rax,[rip+ext]           ; .extern の型（gotpcrel）
        mov rax,[rip+ext@@pc32]     ; 参照の型が .extern の型に勝つ
        lea rdi,[rip+msg@@PLT32]    ; 型名の大文字と小文字は区別しない
        call puts@@pc32 :: call puts  ; `::` で並べた文ごとに決まる
        .section .data
msg:    .db 1
        .dq puts@@pc64
        .dq start@@abs64
        .dd ext@@abs32 + 4
        .dd puts
