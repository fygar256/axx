; isbind.s -- isbind.axx の試験。-o と -b の両方で組む。
; 行ごとの .isglobal / .isweak / .islinked（-o）。-b ではどれも 0。
	.extern ext
	.global g1, both
	.weak w1
	.weak wdef, both
	.section .text
g1:	foo g1		; 1 0 0
wdef:	foo w1		; 0 1 1  （定義の無い .weak は外部）
	foo wdef	; 0 1 0
both:	foo both	; 0 1 0  （.weak が勝つ）
loc:	foo loc		; 0 0 0
	foo ext		; 0 0 1
	foo late	; 1 0 0  （宣言は後ろ）
	foo lw		; 0 1 0
	foo loc+g1-4	; 1 0 0
	foo 5		; 0 0 0
	foo gd		; 1 0 1  （別のセクション）
late:	foo late-loc	; 1 0 0
lw:
	.global late
	.weak lw
	.section .data
gd:	.dd 0
	.global gd
