; ミニ言語のグローバル（.let と .global）。letglobal.axx で組む。
        cnt                     ; 01
        jmp fwd                 ; 前方参照。パス 1 の反復で 4 バイトに決まる（番号 02）
        cnt                     ; 03
        .zero 130
fwd:    cnt                     ; 04
        set r1 !! use r1 !! set r2 !! use r2   ; 境目をまたぐので NOP で埋めて組み直す
        set r3 !! nop !! use r3 ; 距離 2
        cnt                     ; 05
        set r0 !! set r1 !! use r0 !! use r1   ; 距離 2 と 2
        jmp start               ; 後方参照（番号 06）
start:  get                     ; 6 2 18 36
