; hexagon_err.s -- hexagon.axx が拒む行。出力ファイルは書かれない。llvm-mc 19 も拒むが、5 行目
; （32 ビットを超える値。llvm-mc は黙って切る）と 12 行目（axx は数の的を番地として読むので届かない。
; llvm-mc は距離として読む）だけは llvm-mc が通す。
	r0 = asl(r1,#32)
	r0 = memw(r1+##0x100000000)
	r2:1 = combine(r1,r2)
	r0 = memw(r0++#4)
	c9 = r0
	c9:8 = r1:0
	memw(r1+#0) = r2.new
	r0 = r1 !! endloop0 !! r2 = r3
	if (p0) jump 0x100000
	r1:0 = combine(#200,#300)
	r0 = mpyi(r1,#256)
	p0 = cmp.geu(r1,#256)
	p0 = cmp.ge(r1,#128)
	if (cmp.eq(r1.new,r2)) jump:t 0x10
	r0 = r1 !! r2 = r3 !! r4 = r5 !! r6 = r7 !! r8 = r9
