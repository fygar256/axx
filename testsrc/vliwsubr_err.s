; vliwsubr_err.s -- vliwsubrf.axx が拒む入れ子のバンドルの中のリロケーション（-o）
        .extern func
        P 1 !!& P func                  ; 2 つ目の P はバイトに揃わないスロット 1 に入る
        W 1 !! W 2 !! P func !!& X 3    ; 外のパケットの命令が 3 つなので、関数が欄を動かす
        P func !!& X 4                  ; これは組める
