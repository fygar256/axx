; hexagon_dup_err.s -- hexagon.axx が拒む duplex
	duplex r3 = r4 \; r5 = r6 !! r0 = add(r1,r2)
	duplex r3 = add(r3,#100) \; r5 = r6
	duplex jumpr r31 \; memw(r2+#4) = r3
	duplex memd(r29+#8) = r1:0 \; memw(r2+#4) = r3
	duplex r1:0 = combine(#0,#4) \; r5 = r6
