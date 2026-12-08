; vliwaheadr.s -- 先読みで長さが変わる命令（vliwaheadr.axx）。
start:  p 1
        j fin
        p 2
        p 0
        p 3
fin:    j start
        j fin
