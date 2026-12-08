; vliwrelpos_err.s -- .vliwreloc の誤り。vliwrelocerr.axx・vliwrelocerr2.axx・vliwrelocerr3.axx で組む（-o）。
        .extern func
        ad r1,r2,r3 !! ldi r2,func
        ldx r1,func !! ad r1,r2,r3
        ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ad r1,r2,r3 !! ldi r3,func
