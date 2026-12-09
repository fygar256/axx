; vliwprobebr.s -- 関数がバイトを入れ替える入れ子のバンドルの、隣り合う型の無い参照（vliwprobebr.axx）。
; 2 行目の入れ子は外の束の 2 つ目のスロット、3 行目は 1 つ目のスロット。どの P にも R_HEX_8 が 1 つずつ付く。
        .extern ext
        W 0x5a5a5a5a
        W 0 !! P ext+61 !!& P ext+22 !!!!
        P ext+1 !!& P ext+2 !! W ext !!!!
