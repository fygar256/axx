; vliwtplop_err.s -- vliwtplop.axx が拒むテンプレートの読み
        no r1 !! no r2                  ; 2 つの束で r[2] は範囲外
        no r1 !! no r2 !! no r3         ; r[0 の `]` が無い
        mv r1,r2 !! mv r3,r0            ; これは組める
