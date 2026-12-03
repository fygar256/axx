; c6000_op.s -- c6000.axx の $ 演算子（gas の $GOT・$DSBT_INDEX・$DPR_GOT・$DPR_BYTE・
; $DPR_HWORD・$DPR_WORD・$PCR_OFFSET）。-o は tic6x-elf-as 2.43.1 と同じ型・位置・加数。
; -b では GOT と DSBT_INDEX の欄は 0、$DPR_* は記号を DP からの距離とした値、
; $PCR_OFFSET(s,l) は s − (l & ~31)。
	.extern sym
	.extern __c6xabi_DSBT_BASE
	.section .text
	.align 32
f:
	ldw .d2t2 *+B14($GOT(sym)), B0
	stw .d2t2 B0,*+B14($GOT(sym))
	ldw .d2t1 *+B15($GOT(sym)+4), A0
	[b1] ldw .d2t2 *+B14($GOT(sym)), B0
	addaw .d2 b14,$GOT(sym),b1
	addaw .d1x b15,$GOT(sym)+8,a7
	ldw .d2t2 *+B14($DSBT_INDEX(__c6xabi_DSBT_BASE)), B0
	addaw .d2 b14,$DSBT_INDEX(__c6xabi_DSBT_BASE),b1
	mvkl .s2 $DPR_GOT(sym), B1
	mvkh .s2 $DPR_GOT(sym)+4, B1
	mvk .s2 $DPR_BYTE(sym), B1
	mvk .s1 $dpr_byte ( sym )-2, A1
	addk .s2 $DPR_BYTE(sym)+5, B3
	mvkl .s2 $DPR_BYTE(sym), B1
	mvkh .s2 $DPR_BYTE(sym), B1
	mvkl .s2 $DPR_HWORD(sym), B1
	mvkh .s2 $DPR_HWORD(sym)+6, B1
	mvkl .s2 $DPR_WORD(sym)-8, B1
	mvkh .s2 $DPR_WORD(sym), B1
	mvklh .s1 $DPR_WORD(sym), A1
	[!a2] mvkl .s1 $DPR_WORD(sym), A1
L0:
	ldw .d1t1 *a0,a1
	ldw .d1t1 *a0,a1
L1:
	mvc .s2 pce1, b0
	mvk .s2 $PCR_OFFSET(S0,L1), b2
	mvkh .s2 $PCR_OFFSET(S0,L1), b2
	mvkl .s2 $PCR_OFFSET(sym,L2), b2
	mvkh .s2 $PCR_OFFSET(sym,L2), b2
	nop
	!! mvkl .s1 $PCR_OFFSET(S1,L0), a2
	!! mvkh .s2 $PCR_OFFSET(S1,L0), b2
S0:
	ldw .d1t1 *a0,a1
L2:
	mvc .s2 pce1, b0
S1:
	ldw .d1t1 *a0,a1
