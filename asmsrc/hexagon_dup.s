; hexagon_dup.s -- hexagon.axx の duplex（duplex 副命令 \; 副命令）。上下・ICLASS・endloop の nop がすべて llvm-mc（+duplex）と一致する。
duplex r0 = add(r0,#1) \; r1 = memw(r2+#4)
duplex r1 = memw(r2+#4) \; r0 = add(r0,#1)
duplex r3 = r4 \; r5 = r6
duplex r5 = r6 \; r3 = r4
duplex r7 = add(r7,#-3) \; allocframe(#16)
r2 = add(r3,#5) !! duplex r1 = memw(r2+#4) \; r0 = add(r0,#1)
duplex r1 = r2 \; r3 = add(r3,#5)
duplex r1 = memub(r2+#1) \; r3 = memw(r4+#8)
duplex jumpr r31 \; r1 = memh(r2+#2)
duplex memw(r2+#4) = r3 \; memb(r4+#1) = r5
duplex memb(r4+#1) = r5 \; memw(r2+#4) = r3
L: endloop0 !! r0 = add(r1,r2) !! duplex r3 = r4 \; r5 = r6
endloop0 !! r0 = add(r1,r2) !! r7 = add(r1,r2) !! duplex r3 = r4 \; r5 = r6
endloop0 !! duplex r3 = r4 \; r5 = r6
endloop1 !! r0 = add(r1,r2) !! r7 = add(r1,r2) !! duplex r3 = r4 \; r5 = r6
endloop1 !! r0 = add(r1,r2) !! duplex r3 = r4 \; r5 = r6
endloop01 !! duplex r3 = r4 \; r5 = r6
