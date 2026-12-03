; islinked.s -- islinked.axx の試験。-o と -b の両方で組む。
; 行ごとの .islinked / .islabel:
;   -o: ext 1/1、wk 1/1、l1 0/1、5 0/0、d1 1/1、ext+4 1/1、k 0/0、fwd 0/1
;   -b: どれも .islinked は 0
	.extern ext
	.weak wk
k:	.equ 7
	.section .text
l1:	foo ext
	foo wk
	foo l1
	foo 5
	foo d1
	foo ext+4
	bar k
	bar 3
	foo fwd
fwd:
	.section .data
d1:	.dd 0
