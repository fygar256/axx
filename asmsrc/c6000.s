; c6000.s -- c6000.axx の抜粋の試験（c6mktest.py が作り、ファイル全体を tic6x-elf-as 2.43.1 と照合済み）。
; 命令表から満遍なく選んだ行と、実行パケット・述語・番地の形・SPLOOP・SPMASK・制御レジスタ・分岐の行。
; gas の || は行頭の !!（または行の中の !!）。分岐の的は局所ラベル（L0・L1）。
	.section .text
L0:
	ABS .L1 a6,a19
	ABS2 .L2 b11,b18
	ADD .L1 a17,a9,a24
	ADD .L1 10,a21:a20,a17:a16
	ADD .D1X b4,1,a1
	ADDDP .S2 b25:b24,b1:b0,b9:b8
	ADDSP .L2X b14,a26,b14
	ADDSUB2 .L2 b4,b22,b19:b18
	ADDU .L2X a24,b3:b2,b7:b6
	ADD2 .L2X b1,a22,b23
	ADD4 .L2X b21,a1,b20
	AND .D2X 11,a27,b28
	ANDN .S2X b0,a19,b31
	AVG2 .M2X b20,a7,b13
	B .S2X a18
	BITC4 .M2X a26,b3
	CALL .S2 IRP
	CALLRET .S1 L1
	CLR .S1 a21,a17,a8
	CMPEQ .L1 -15,a17,a0
	CMPEQ4 .S2 b27,b15,b26
	CMPEQSP .S2 b8,b1,b15
	CMPGT .L1X b20,a16,a2
	CMPGT .L2 b31:b30,b22,b15
	CMPGTDP .S1 a29:a28,a7:a6,a19
	CMPGTU .L1 a9,a19,a24
	CMPGTU .L1 a3,a27:a26,a27
	CMPGTU4 .S2 b6,b14,b25
	CMPLT .L1X b23,a14,a16
	CMPLT .L2 b17:b16,b12,b3
	CMPLTDP .S1 a23:a22,a17:a16,a27
	CMPLTU .L1 a24,a2,a9
	CMPLTU .L1 a24,a29:a28,a29
	CMPLTU4 .S2 b21,b10,b9
	CMTL .D2T2 *b14,b9
	DDOTPL2 .M2 b9:b8,b15,b27:b26
	[!a0] DMV .S1 a14,a8,a1:a0
	[!a1] DOTP2 .M1 a14,a8,a5:a4
	[!b2] DOTPNRSU2 .M1 a12,a29,a16
	[!b1] DOTPRSU2 .M1 a16,a24,a17
	[a2] DOTPSU4 .M1 a22,a3,a11
	[!b2] DOTPU4 .M1 a27,a1,a12
	[a1] DPINT .L1 a23:a22,a10
	[!a1] EXT .S1 a9,a10,a20
	[!a1] EXTU .S2 b14,b29,b9
	INTDP .L1X b24,a7:a6
	INTSP .L1X b17,a24
	LDB .D1T1 *++a8(25),a27
	LDB .D1T2 *+a14(4),b14
	LDB .D1T2 *++a18[a29],b11
	LDB .D1T2 *a1++[a11],b24
	LDB .D2T1 *+b23[b21],a5
	LDB .D2T1 *--b2,a29
	LDB .D2T1 *b14--,a7
	LDB .D2T2 *-b28[12],b2
	LDBU .D1T1 *--a7(22),a17
	LDBU .D1T1 *a26--(13),a19
	LDBU .D1T2 *-a22[a22],b15
	LDBU .D1T2 *--a22[a17],b14
	LDBU .D1T2 *a27--[a11],b6
	LDBU .D2T1 *++b3,a12
	LDBU .D2T1 *b15++,a28
	LDBU .D2T2 *b6,b3
	LDBU .D2T2 *++b14[24],b14
	LDBU .D2T2 *b14++[20],b11
	LDDW .D1T1 *+a31[8],a11:a10
	LDDW .D1T1 *++a24(32),a29:a28
	LDDW .D1T1 *a23++(128),a1:a0
	LDDW .D1T2 *++a8[a21],b21:b20
	LDDW .D1T2 *a24++[a10],b21:b20
	LDDW .D2T1 *+b15[b0],a15:a14
	LDDW .D2T1 *--b14,a17:a16
	LDDW .D2T2 *-b15[26],b13:b12
	LDDW .D2T2 *--b15[8],b7:b6
	LDH .D1T2 *-a3[a2],b29
	LDH .D1T2 *--a5[a24],b19
	LDH .D1T2 *a7--[a13],b18
	LDH .D2T1 *++b15,a13
	LDH .D2T1 *b29++,a24
	LDH .D2T2 *b9,b22
	LDH .D2T2 *++b8[18],b6
	LDHU .D1T1 *+a3[27],a16
	LDHU .D1T1 *a22++(60),a27
	LDHU .D1T2 *+a24(32),b13
	LDHU .D1T2 *++a29[a17],b15
	LDHU .D1T2 *a2++[a5],b12
	LDHU .D2T1 *+b20[b25],a0
	LDHU .D2T1 *--b1,a12
	LDHU .D2T1 *b30--,a19
	LDNDW .D1T1 *-a19[13],a21:a20
	LDNDW .D1T1 *++a26(a29),a27:a26
	LDNDW .D1T1 *a25++(19),a25:a24
	LDNDW .D1T2 *-a26(a6),b1:b0
	LDNDW .D1T2 *a6--,b25:b24
	LDNDW .D2T1 *b16++,a11:a10
	LDNDW .D2T1 *b7--[b14],a1:a0
	LDNDW .D2T2 *-b31(28),b11:b10
	LDNDW .D2T2 *--b26,b1:b0
	LDNW .D1T2 *+a23(32),b9
	LDNW .D1T2 *++a18[a7],b30
	LDNW .D1T2 *a2++[a13],b14
	LDNW .D2T1 *+b15[b25],a8
	LDNW .D2T1 *--b27,a20
	LDNW .D2T1 *b15--,a3
	LDNW .D2T2 *--b14[9],b25
	LDW .D1T2 *-a3[a9],b16
	LDW .D1T2 *--a5[a15],b15
	LDW .D1T2 *a13--[a31],b14
	LDW .D2T1 *++b0,a30
	LDW .D2T1 *b19++,a2
	LDW .D2T2 *b14,b15
	LDW .D2T2 *++b15[13],b0
	LMBD .L1 a10,a13,a21
	MAX2 .L1 a10,a13,a8
	MAXU4 .L1 a3,a20,a25
	MIN2 .S1 a1,a14,a12
	MPY .M1 a30,a3,a15
	MPYDP .M1 a7:a6,a7:a6,a3:a2
	MPYHI .M1 a12,a31,a31:a30
	MPYHL .M1 a9,a4,a9
	MPYHSLU .M1 a23,a1,a1
	MPYHU .M1 a5,a24,a2
	MPYHUS .M1 a25,a26,a16
	MPYID .M1 8,a27,a27:a26
	MPYIHR .M1 a3,a12,a0
	MPYILR .M1 a7,a12,a10
	MPYLHU .M1 a3,a16,a30
	MPYLIR .M1 a13,a16,a1
	MPYLUHS .M1 a10,a21,a2
	MPYSPDP .M1 a6,a15:a14,a1:a0
	MPYSU .M1 a9,a8,a20
	MPYSU4 .M1 a31,a6,a5:a4
	MPYU4 .M1 a7,a14,a31:a30
	MPYUS4 .M1 a17,a20,a7:a6
	MPY2IR .M1 a31,a29,a9:a8
	MPY32 .M2 b31,b15,b31:b30
	MPY32U .M2 b17,b14,b5:b4
	MV .L2 b14,b15
	MV .D1 a29,a7
	MVD .M1X b14,a11
	NEG .S1X b14,a26
	NEG .L2 b15:b14,b7:b6
	NOT .L1 a30,a23
	NOT .D1 a24,a2
	OR .L1 2,a15,a14
	PACK2 .S1 a13,a10,a2
	PACKH2 .S1 a18,a12,a30
	PACKHL2 .L1 a22,a12,a8
	PACKLH2 .L1 a25,a15,a25
	PACKL4 .L1 a30,a5,a30
	RCPSP .S2 b0,b14
	RETP .S1 L1+8,A3
	[b2] RSQRSP .S2 b14,b9
	[b1] SADD .L2 b15,b1:b0,b29:b28
	[!b1] SADD .S1 a29,a25,a10
	[!a0] SADDUS2 .S1 a3,a12,a31
	[!b1] SAT .L1 a5:a4,a29
	[b0] SHFL .M1 a7,a7
	[!a0] SHL .S2 b15,b5,b13
	[!b1] SHLMB .S2 b15,b15,b28
	[b0] SHR2 .S2 b8,b31,b18
	[!b1] SHRMB .L2 b9,b7,b14
	[a0] SHRU .S2 b20,b14,b17
	[b1] SHRU .S1 a13:a12,16,a7:a6
	[!b1] SMPYH .M1X a15,b4,a29
	[b1] SMPYLH .M1X a14,b14,a5
	SMPY32 .M2X b12,a28,b14
	[b1] SPACKU4 .S2X b23,a24,b14
	[!a2] SPINT .L2X a26,b15
	SPTRUNC .L2X a29,b14
	SSHVR .M2X a22,b15,b22
	SSUB .L1X 0,b31,a29
	SSUB2 .L2X b30,a15,b14
	STB .D1T1 a21,*++a20
	STB .D1T1 a12,*a22++
	STB .D1T2 b14,*a10
	STB .D1T2 b16,*++a31[22]
	STB .D1T2 b14,*a29++[19]
	STB .D2T1 a15,*+b27[31]
	STB .D2T1 a30,*++b15(21)
	STB .D2T1 a31,*b1++(8)
	STB .D2T2 b30,*+b15(1000)
	STB .D2T2 b15,*++b14[b1]
	STB .D2T2 b14,*b22++[b16]
	STDW .D1T1 a29:a28,*+a2[a29]
	STDW .D1T1 a7:a6,*--a10
	STDW .D1T1 a27:a26,*a20--
	STDW .D1T2 b19:b18,*a17--[31]
	STDW .D2T2 b7:b6,*-b25[b20]
	STDW .D2T2 b23:b22,*--b9[b12]
	STDW .D2T2 b21:b20,*b12--[b30]
	STH .D1T1 a3,*++a17
	STH .D1T1 a28,*a2++
	STH .D1T2 b8,*a14
	STH .D1T2 b26,*++a3[16]
	STH .D1T2 b1,*a28++[4]
	STH .D2T2 b14,*++b15[b11]
	STH .D2T2 b28,*b15++[b13]
	STNDW .D1T1 a21:a20,*+a14[a30]
	STNDW .D1T1 a7:a6,*a13++
	STNDW .D1T1 a9:a8,*a20--[a16]
	STNDW .D1T2 b13:b12,*-a31(4)
	STNDW .D1T2 b13:b12,*--a0
	STNDW .D2T1 a29:a28,*++b14
	STNDW .D2T1 a27:a26,*--b18[b22]
	STNDW .D2T2 b11:b10,*+b14(b0)
	STNDW .D2T2 b13:b12,*++b14[b23]
	STNDW .D2T2 b11:b10,*b14--(b2)
	STNW .D1T1 a9,*++a31
	STNW .D1T1 a24,*a20++
	STNW .D1T2 b14,*a18
	STNW .D1T2 b12,*++a17[25]
	STNW .D2T1 a31,*+b30[31]
	STNW .D2T1 a13,*++b30(8)
	STNW .D2T1 a2,*b22++(32)
	STNW .D2T2 b15,*++b18[b13]
	STNW .D2T2 b24,*b14++[b20]
	STW .D1T1 a11,*+a30[a14]
	STW .D1T1 a15,*--a22
	STW .D1T1 a13,*a19--
	STW .D1T2 b4,*--a24[18]
	STW .D1T2 b14,*a20--[7]
	STW .D2T2 b27,*-b14[b30]
	STW .D2T2 b14,*--b11[b24]
	STW .D2T2 b21,*b24--[b1]
	SUB .L1X a4,b31,a15:a14
	SUB .L2 b23:b22,12,b25:b24
	SUB .D2 b0,b15,b4
	SUBC .L2X b15,a3,b14
	SUBSP .L2X b5,a0,b21
	SUBSP .S2X a21,b8,b14
	SUB2 .L1X a1,b15,a6
	SUB2 .D1X a29,b15,a25
	SWAP2 .L2 b14,b14
	UNPKHU4 .L1 a29,a3
	UNPKLU4 .L1 a3,a22
	XOR .L1 a13,a27,a1
	XOR .S1 a7,a24,a30
	XOR .D1 a31,a13,a2
	XORMPY .M1 a15,a23,a24
	XPND4 .M2 b31,b19
	ZERO .D1 a16
; 実行パケット（gas の || は行頭の !!）。p ビットは次の命令が同じパケットにあるとき 1
	add .l1 a1,a2,a3
!!	add .l2 b1,b2,b3
!!	mpy .m1 a4,a5,a6
!!	mpy .m2 b4,b5,b6
!!	ldw .d1t1 *a4++[2],a7
!!	stw .d2t2 b7,*+b15[3]
!!	shl .s1 a8,4,a9
!!	[!b0] b .s2 L1
	nop 5
	[a1] add .s1 5,a1,a3 !! [!a2] sub .s2 b1,b2,b3 !! mv .l1 a1,a2
; 述語の全部
	[a0] add .l1 a1,a2,a3
	[!a0] add .l1 a1,a2,a3
	[a1] add .l1 a1,a2,a3
	[!a1] add .l1 a1,a2,a3
	[a2] add .l1 a1,a2,a3
	[!a2] add .l1 a1,a2,a3
	[b0] add .l1 a1,a2,a3
	[!b0] add .l1 a1,a2,a3
	[b1] add .l1 a1,a2,a3
	[!b1] add .l1 a1,a2,a3
	[b2] add .l1 a1,a2,a3
	[!b2] add .l1 a1,a2,a3
; 番地の形（*R、*+R[c]、*-R(c)、*++R、*R--[Rk]、B14/B15 の長い形と短い形）
	ldw .d1t1 *a4,a5
	ldw .d1t2 *+a4[31],b5
	ldw .d1t1 *-a4(124),a5
	ldh .d2t2 *++b4,b5
	ldb .d2t1 *b4--[b6],a5
	ldbu .d1t1 *a4++(31),a5
	ldw .d2t2 *+b14[31],b5
	ldw .d2t2 *+b14[32],b5
	ldw .d2t1 *+b15(0x1fffc),a5
	ldhu .d2t2 *+b14(64),b5
	stb .d2t2 b1,*+b14(32767)
	ldndw .d1t1 *a4++(a6),a9:a8
	stndw .d2t2 b9:b8,*+b4(31)
	ldnw .d1t1 *-a4[a5],a6
	lddw .d1t1 *++a4[1],a7:a6
	addaw .d2 b14,31,b5
	addaw .d2 b14,32767,b5
	addab .d1x b15,12,a5
; SPLOOP（ii は gas と同じく spkernel まで覚える）
	sploop 4
	add .l1 a1,a2,a3
	spkernel 3,2
	[a1] sploopd 1
	spkernelr
	sploopw 9
	spkernel 0,8
	spmask l1,s2,d1,m2
	spmaskr
	spmask
; 制御レジスタ
	mvc .s2 amr,b1
	mvc .s2x a1,istp
	mvc .s2 b2,isr
	mvc .s2 tsch,b3
; 分岐（的はその命令のフェッチパケットの頭から数える）
	b .s1 L0
	bnop .s2 L1,3
	callp .s1 L0,a3
	addkpc .s2 L1,b3,4
	bdec .s1 L1,a1
	bpos .s2 L0,b2
	b .s2 b3
	b .s2 irp
	b .s2 nrp
	nop
	nop 9
	idle
L1:
	nop
