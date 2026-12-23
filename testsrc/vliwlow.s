; vliwlow.s -- vliwlow.axx（first=low と束の途中の停止）
        ld 1 !! add 2 !! add 3                 ; MII（停止なし）
        ld 1 !! add 2 !! add 3 !!!!            ; 束の最後の停止
        ld 1 !! add 2 !!!! add 3 !!!!          ; MI;;I（!!!! の後ろに命令が続く）
        ld 1 !!!! !! st 2 !! add 3             ; M;;MI（!!!! の後ろに !! が続く）
        ld 1 !!!! !!                           ; 行末の !!!! !! で途中の停止のまま次の行へ続く
        st 2 !!
        add 3 !!!!
        ld 4 !! add 5                          ; 命令が 2 つなら後ろを NOP で埋める
