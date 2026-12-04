; vliwsub2_err.s -- vliwsub2.axx が拒む入れ子
        W 1 !! P 1 !!& Q 1 !!&&& Q 2     ; 3 段目（.vliwsub3）の宣言が無い
        P 1 !!& Q 1 !!&& !!& P 2         ; 2 段目の空の命令
        W 3 !! P 2 !!& Q 1 !!&& R 2      ; これは組める
