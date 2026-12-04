; hexagon_reloc.s -- hexagon.axx の -o（ELF32 RELA、R_HEX_*）。llvm-mc 19 の .o と型・位置・加数が同じ
; （並びと、局所ラベルをセクションの記号で指すかどうかは違う）。ld.lld 19 でリンクできる。
; 2 つ目のスロットの分岐と、拡張子の語の B32_PCREL_X は、パケットの頭からの加数になる。
; duplex の add(r,##x) の R_HEX_8_X は、ld.lld 19 が duplex でない命令のマスクで書くので、リンク後の値が誤る。
	.global _start
	.extern ext
_start:
	r0 = add(r1,#ext)
	r0 = #ext
	r0 = memw(r1+#ext)
	if (p0) jump ##ext
	jump ext
	call ext
	r0 = memw(gp+#ext)
	r0 = ##ext
	r0.l = #ext
	r0.h = #ext
	call ##ext
	memw(r1+#4) = ##ext
r1:0 = combine(#1,#ext)
	r1:0 = combine(#ext,#1)
	r1:0 = #ext
	if (p0) jump local
	r0 = add(r1,#local)
	p0 = cmp.eq(r0,#1) \; if (p0.new) jump:t ##ext
	r2 = #5 !! r3 = memw(r4+#ext)
	r3 = add(r1,r2) !! call ext
	r3 = add(r1,r2) !! if (p1) jump ##ext
	r2 = #5 !! memw(r4+#ext) = r2.new
	jump ext+8
	r0 = add(r1,#ext+12)
	r0 = ##ext !!& r1 = memw(r2+#4)
	r1 = add(r1,##local+4) !!& memw(r29+#0) = r2
	r3 = #ext+8 !!& r1 = r2
	endloop1 !! r0 = ##local !!& r1 = memw(r2+#4)
local:
	jumpr r31
	.section .data
	.dd ext
	.dd local
	.dd ext+4
