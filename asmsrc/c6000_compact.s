; c6000_compact.s -- c6000.axx の compact（C64x+ のヘッダ付きフェッチパケット）。
; .compact 〜 .endcompact の間は、16 ビットの形のある命令を 16 ビットにし、32 バイトごとに
; 最後の語へヘッダを置く。-b の像を objdump に逆アセンブルさせると元の命令に戻る。
	.extern ext
	.section .text
	.align 32
	.compact
f:
	add .l1 a0,a1,a2
	add .l2 b0,b1,b2
	!! add .s1 a3,a4,a5
	!! mvk .s2 5,b6
	ldw .d1t1 *+a4[1],a0
	mvk .s1 3,a1
	sub .l1 a6,a0,a5
	mvk .s1 1000,a1          ; 32 ビット（前に詰め物の NOP）
	add .d1 a1,a2,a3
	ldw .d2t2 *+b15[2],b3
	nop 5
	stw .d1t1 a3,*a5++[2]
	lddw .d2t2 *+b4(16),b1:b0
	ldb .d2t1 *--b6(1),a7
	mv .s2 b3,b4
	shl .s1 a1,3,a2
	extu .s2 b0,8,24,b1
	cmpeq .l1 2,a3,a4
	mpy .m1 a1,a2,a3
	[a0] mvk .l1 0,a1
	[!b0] mvk .s2 1,b5
	b .s1 g                  ; 32 ビットの分岐（命令の本当の番地のパケットから）
	add .l1 a0,a1,a2
	!! add .l2 b0,b1,b2
	!! add .s1 a3,a4,a5
	!! add .s2 b3,b4,b5
	!! ldw .d1t1 *+a4[1],a0
	!! ldw .d2t2 *+b4[1],b0
	!! mpy .m1 a1,a2,a3
	!! mpy .m2 b1,b2,b3
	bnop .s2 g,2             ; ヘッダ付きのパケットでは 2 バイト単位
g:	nop
	nop
	add .l1 a0,a1,a2
	nop 2
	.endcompact
	.align 32
	.compact br,sat,dsz4
	sadd .l1 a1,a2,a3
	ldw .d1t1 *+a4[1],a1
	ldb .d1t1 *+a4[1],a1
	addk .s2 7,b3
	b .s2 ext
	mvkl .s1 g,a3            ; ラベルは 32 ビット（リロケーションの欄）
	add .l1 a0,a1,a2
	.endcompact
	.align 32
	.compact rs
	add .l1 a16,a17,a18
	add .l2 b20,b21,b22
	add .l1 a0,a1,a2         ; RS では 32 ビット
	mvk .s1 4,a19
	.endcompact
	nop
	add .l1 a0,a1,a2
