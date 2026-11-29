; vliwmode_err.s -- .vliw の組み方と NOP の命令の誤り（vliwmode_err.axx）。
; 2 行目は 32 バイトのフェッチパケットに入りきらない（36 バイト）。
; 4 行目は境目をまたぐので NOP2 で埋めようとするが、NOP2 は 2 バイトで 1 スロットの 4 バイトと違う。
        ad r1,r2,r3
        ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3
        ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3
        ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3
