; c6000_err.s -- c6000.axx が拒む行。出力ファイルは書かれない。tic6x-elf-as 2.43.1 もすべて拒む。
; 12 行目（側の違うレジスタ）は、定数の形の行が b1 をラベルとして読むので未定義のラベルになる。
; 19 行目から: $ 演算子の誤り（$DSBT_INDEX の名前と加数、使えない命令、未定義のラベル）、
; 実行パケットの検査（同じ機能単位を 2 回、頭に無い sploop・spmask）。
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
	ldw .d2t2 *+B14($DSBT_INDEX(L0)), B0
	ldw .d2t2 *+B14($DSBT_INDEX(L0)+4), B0
	ldb .d2t2 *+B14($GOT(L0)), B0
	mvk .s2 $DPR_GOT(L0), B1
	mvkl .s2 $PCR_OFFSET(L0,nolabel), B1
	mvkl .s2 $PCR_OFFSET(L0,L0)+4, B1
	ldw .d2t2 *+B13($GOT(L0)), B0
	add .L1 a1,a2,a3
	!! add .L1X a4,b5,a6
	ldw .d1t2 *a0,b1
	!! ldw .d1t1 *a1,a2
	nop
	!! sploop 1
	nop
	!! spmask l1
	add .S2 b1,b2,b3
	!! [b1] add .S2 b1,b2,b3
	!! [!b1] add .S2 b4,b5,b6
