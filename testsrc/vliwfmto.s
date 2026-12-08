; vliwfmto.s -- 束ごとの形式の中のリロケーション（vliwfmto.axx）。
        .extern func
start:  ld func !! j start
        j func !!!!
        ld start !! n func !!& n start
        ld 0 !! m 0x1234 !!& n func
