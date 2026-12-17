; bigorg_err.s -- 1 GiB を超える位置に語を出すと、出力の大きさの誤りになる（z80.axx、9 章の表）。
; Faxx だけが出力の置き場を広げられずに "output too large" の 1 行で止まっていた。
        nop
        .org    0x7fffffff
        nop
