; vliwprobe.s -- 関数が入れ子の語のビットを動かすときの -o（vliwprobe.axx・vliwprober.axx・vliwprobeerr.axx・
; vliwprobeerr2.axx）。
        .extern ext
start:  W 1 !! J ext !!& L start
        W 2 !! L ext+4 !!& J start+8
