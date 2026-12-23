; vliwsubx.s -- 入れ子のバンドルの中の .reloc の追加の再配置（-o）。vliwsubx.axx。E の x6 は語の中、
; x32 は関数が語の前に出した 4 バイトに付く。P（索引 1）が上のスロットに並ぶ。
; .data の W ext は型を書かない .extern（.elf::extern= の無い機種）の 4 バイトの欄で、幅から abs32 を推測する
; （2026-12-10 まで型 0 でリロケーションを黙って落としていた）。
        .extern ext
start:  E ext !!& P 1
        W 0 !! P 2 !!& E loc+3
loc:    E 5 !!& P start
        .section .data
        W ext
