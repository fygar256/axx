; vliwword.s -- 8 ビットでないワードの VLIW（vliwword.axx）。2 行目の B は 2 スロット、3・4 行目は入れ子の
; スロット（4 行目は書いた順と逆に並べ、F の外部の記号は -o で語の頭に付く）。
        .extern ext
        A 0x1234 !! A 0x5678
        B 0xaaaabbbb !! A 0x9999
        A 1 !! P 0x12 !!& F 3 !! A 2
        A 3 !! F ext !!& P 0x34
        A 0x4444
