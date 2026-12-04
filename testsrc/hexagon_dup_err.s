; hexagon_dup_err.s -- hexagon.axx が拒む duplex
	r3 = r4 !!& r5 = r6 !! r0 = add(r1,r2)
	r3 = add(r3,#100) !!& r5 = r6
	jumpr r31 !!& memw(r2+#4) = r3
	memd(r29+#8) = r1:0 !!& memw(r2+#4) = r3
	r1:0 = combine(#0,#4) !!& r5 = r6
	r1 = add(r1,#3) !!& r0 = ##5
	r0 = ##5 !!& r1 = add(r1,##7)
	r0 = #64 !!& r1 = memw(r2+#4)
	r1 = add(r1,#-65) !!& memw(r29+#0) = r2
