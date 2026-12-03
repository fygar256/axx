; c6000_compact_err.s -- compact の領域で c6000.axx が拒む行。出力ファイルは書かれない。
; 外部の記号への bnop（18 行目）は -o だけエラー（GNU ld はその欄を 4 バイト単位で数える）。
	.extern ext
	.section .text
	nop
	.compact
	.align 32
	.compact dsz1,dsz2
	.compact
	.compact
	add .l1 a0,a1,a2
	.dd 0
	add .l1 a0,a1,a2
	mvk .s2 $PCR_OFFSET(f,g),b2
f:	nop
g:	nop
	bnop .s2 g,2
	bnop .s2 ext,2
	add .l1 a0,a1,a2
	!! add .l2 b0,b1,b2
	!! add .s1 a3,a4,a5
	!! add .s2 b3,b4,b5
	!! ldw .d1t1 *+a4[1],a0
	!! ldw .d2t2 *+b4[1],b0
	!! mpy .m1 a1,a2,a3
	!! mpy .m2 b1,b2,b3
	!! nop
	.endcompact
	.endcompact
