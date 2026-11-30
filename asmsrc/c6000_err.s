; c6000_err.s -- c6000.axx が拒む行。出力ファイルは書かれない。tic6x-elf-as 2.43.1 もすべて拒む。
; 12 行目（側の違うレジスタ）は、定数の形の行が b1 をラベルとして読むので未定義のラベルになる。
	.section .text
L0:	add .l1 a32,a1,a2
	abs .l1 a2:a1,a5:a4
	add .s1 16,a1,a2
	ldw .d1t1 *+a4(2),a5
	ldw .d1t1 *+a4[32],a5
	ldw .d2t2 *+b4(400),b5
	b .s1 L0+2
	mvk .s1 32768,a1
	add .l1 b1,a1,a2
	mvc .s2 b1,ifr
	[a1] spkernelr
	spkernel
	sploop 2
	sploop 2
	nop 10
