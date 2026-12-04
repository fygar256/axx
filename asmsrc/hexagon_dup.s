; hexagon_dup.s -- hexagon.axx の duplex（副命令 !!& 副命令）。上下・ICLASS・endloop の nop がすべて llvm-mc（+duplex）と一致する。
r0 = add(r0,#1) !!& r1 = memw(r2+#4)
r1 = memw(r2+#4) !!& r0 = add(r0,#1)
r3 = r4 !!& r5 = r6
r5 = r6 !!& r3 = r4
r7 = add(r7,#-3) !!& allocframe(#16)
r2 = add(r3,#5) !! r1 = memw(r2+#4) !!& r0 = add(r0,#1)
r1 = r2 !!& r3 = add(r3,#5)
r1 = memub(r2+#1) !!& r3 = memw(r4+#8)
jumpr r31 !!& r1 = memh(r2+#2)
memw(r2+#4) = r3 !!& memb(r4+#1) = r5
memb(r4+#1) = r5 !!& memw(r2+#4) = r3
L: endloop0 !! r0 = add(r1,r2) !! r3 = r4 !!& r5 = r6
endloop0 !! r0 = add(r1,r2) !! r7 = add(r1,r2) !! r3 = r4 !!& r5 = r6
endloop0 !! r3 = r4 !!& r5 = r6
endloop1 !! r0 = add(r1,r2) !! r7 = add(r1,r2) !! r3 = r4 !!& r5 = r6
endloop1 !! r0 = add(r1,r2) !! r3 = r4 !!& r5 = r6
endloop01 !! r3 = r4 !!& r5 = r6
r0 = ##1000 !!& r1 = memw(r2+#4)
r1 = memw(r2+#4) !!& r0 = ##5
r1 = add(r1,##100000) !!& memw(r29+#0) = r2
r1 = add(r1,##-3) !!& memw(r29+#0) = r2
r3 = ##63 !!& r1 = r2
r0 = #lab !!& r1 = memw(r2+#4)
endloop0 !! r0 = ##lab !!& r1 = memw(r2+#4)
endloop1 !! r0 = ##lab !!& r1 = memw(r2+#4)
endloop01 !! r0 = ##lab !!& r1 = memw(r2+#4)
lab:
