	.extern ext
	mov a,ext
	mov b,ext+3
	mov a,5
l:	mov a,l+1
	fn c,ext
	fn2 c,ext+1
	fn2 c,7
