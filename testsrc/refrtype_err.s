; refrtype_err.s -- 参照ごとのリロケーションタイプ `名前@@型名` の誤り（5.6.2 節。x86_64.axx で組む）
;
;   - 1 つの文で同じ名前に違う型を付けるとエラー（-o のとき。同じ型番号の名前なら誤りでない）
;   - `@@` の前後に空白をはさむと型の指定にならない（当たるパターンが無く構文エラー）
;   - 名前表に無い型名も型の指定にならない（構文エラー）
;
;   axx x86_64.axx refrtype_err.s -o refrtype_err.o
        .extern puts
        .section .data
        .dd puts@@pc32 + puts@@abs32
        .dd puts@@pc32 - puts@@rel32
        .section .text
        call puts @@plt32
        call puts@@ plt32
        call puts@@nosuch
