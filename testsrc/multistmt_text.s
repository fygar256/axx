; multistmt_text.s -- .textmode で `::` で並べた文（textmode.axx で翻訳する）
;
;   - 文ごとに 1 行ずつ出て、2 つ目からの文にも行の字下げが付くこと
;   - `;` コメントは最後の文に付くこと
;   - 素通しの文も 1 文ずつ出ること
	mvi a,1 :: mvi b,2 :: nop
start:	lxi h,msg :: jmp start	; 最後の文のコメント
    nop :: here: nop :: xyzzy foo, bar
nop :: nop
