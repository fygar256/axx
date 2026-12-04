; itanium_err.s -- itanium.axx の誤りの試験（-b と -o）。どの行も gas でも誤りか、axx の束の規則で組めない形。
	.extern ext
	add r1 = in0, r2 !! nop.i 0 !! nop.i 0
	alloc r34 = ar.pfs, 1, 1, 1, 0 !! add r1 = loc1, r2 !! nop.i 0
	nop.m 0 !! add r1 = out1, r2 !! nop.i 0
	adds r1 = 8192, r2 !! nop.i 0 !! nop.i 0
	addl r1 = 5, r5 !! nop.i 0 !! nop.i 0
	adds r1 = r2, r3 !! nop.i 0 !! nop.i 0
	nop.m 0 !! nop.i 0 !! br.cond.sptk 0x1008
	nop.m 0 !! mov.i r1 = ar.unat !! nop.i 0
	mov.m r1 = ar.lc !! nop.i 0 !! nop.i 0
	cmpxchg8.acq r1 = [r2], r3, ar.pfs !! nop.i 0 !! nop.i 0
	nop.m 0 !! nop.m 0 !!!! nop.i 0
	nop.m 0 !! cover !! nop.b 0
	nop.m 0 !! itc.d r1 !! nop.i 0
	alloc r34 = ar.pfs, 50, 50, 0, 0 !! nop.i 0 !! nop.i 0
	alloc r34 = ar.pfs, 8, 0, 0, 4 !! nop.i 0 !! nop.i 0
	nop.m 0 !! nop.i 0 !! br.ctop.sptk.few 0 !! nop.b 0
	nop.m 0 !! nop.i 0
	shl r1 = r2, 64 !! nop.i 0 !! nop.i 0
	nop.b 0 !! nop.m 0 !! nop.i 0
	(p1) alloc r34 = ar.pfs, 0, 1, 0, 0 !! nop.i 0 !! nop.i 0
	.section .data
	data8 @fptr(ext+8)
