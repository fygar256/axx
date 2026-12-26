	.org 0x100
here:	cap 1+2,here
	cap here,5*3
	cap fwd+1,#A
	capa here,2
	capa 1,(2)
	capv 0x12
	capv fwd
	capt here
	arg1 1
	arg2 1
	arg3 1
	arg4 3
	argm 4
	gahd
	step 1
	gahd
	step 2
	garg
	gcond 3
	gcond 5
	comp 0
	comp 2
	comp 5
	nest 6
	ops 3
	show a,9
	show b,0x41
	terms
fwd:	ops 0
