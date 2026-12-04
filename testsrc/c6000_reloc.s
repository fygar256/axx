; c6000_reloc.s -- c6000.axx の -o（ELF32 RELA、R_C6000_*）。tic6x-elf-as 2.43.1 の .o と型・位置・
; 加数が同じ（局所ラベルをセクションの記号で指すかどうかは違う）。tic6x-elf-ld でリンクできる。
; セクションの中の局所ラベルへの分岐は gas と同じくその場で解決し、大域・外部の記号への分岐は
; リロケーションにする。2 つ目以降のスロットの分岐も加数は 0（フェッチパケットの頭はリンカが引く）。
	.section .text
	.global _start
	.extern ext
	.extern dvar
_start:
	b .s1 ext
	b .s2 _start
	b .s1 loc
	bnop .s2 ext+8,2
	bdec .s1 ext,a1
	bpos .s2 ext,b1
	addkpc .s2 ext,b3,0
	callp .s1 ext,a3
	nop 5
	add .l1 a1,a2,a3
!!	b .s2 ext
!!	mvkl .s1 ext+0x12345,a4
	mvkh .s1 ext+0x12345,a4
	mvklh .s2 ext,b4
	mvk .s1 ext,a5
	mvk .s2 -5,b5
	addk .s1 ext,a6
	ldw .d2t2 *+b14(dvar),b5
	ldh .d2t1 *+b14(dvar+2),a5
	ldb .d2t2 *+b14(dvar+1),b6
	stw .d2t1 a7,*+b15(dvar)
	addaw .d2 b14,dvar,b7
	addah .d2 b14,dvar+2,b8
	addab .d1x b14,dvar+1,a8
loc:	nop
	.section .data
	.dd ext
	.dd _start+4
	.dw 0x1234
	.db 1
