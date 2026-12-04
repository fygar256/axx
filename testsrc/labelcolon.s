; 行頭の label: の判定（labelcolon.axx で組む）
start:  nop             ; 空白が続くのでラベル
end:
semi:; コメントが続くのでラベル
r1:0 = combine(2,3)
a:b
        jmp start       ; 30 00
        jmp end         ; 30 01
        jmp semi        ; 30 01
