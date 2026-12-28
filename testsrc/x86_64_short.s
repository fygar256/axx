; x86_64_short.s -- the lengths x86_64.axx / x86_64m.axx pick by themselves.
;
; 1. [b+disp]: no displacement for 0 (disp8 when the base is RBP / R13), disp8
;    for -128..127, disp32 otherwise, and disp32 when a label is in it. EVEX
;    scales disp8 by N (64 here).
; 2. jmp / jcc: the 2-byte form within reach of a local label. An external,
;    .global or .weak label gets the 32-bit form with R_X86_64_PLT32 under -o.
; 3. jmp32 / jcc32 are always 32-bit, jmp8 / jcc8 always 8-bit.
; Compared with llvm-mc 19 (bytes, and the relocations under -o).
	.extern ext
	.global gfn
	.weak wfn
	.section .text
start:
	mov rax,[rbx+0]
	mov rax,[rbp+0]
	mov rax,[r13+0]
	mov rax,[rsp+0]
	mov rax,[r12+127]
	mov rax,[rbx+128]
	mov rax,[rbx-128]
	mov rax,[rbx-129]
	mov [rbx+rcx*4+0],eax
	mov [rbp+rcx*4+0],eax
	mov [rbx+rcx*4+5],eax
	add qword [rsp+8],5
	mov rax,[rbx+start]
	mov rax,[rbx+ext+4]
	vmovaps512 zmm1,[rbx+64]
	vmovaps512 zmm1,[rbx+65]
	vmovaps512 zmm1,[rbx+8128]
	vmovaps512 zmm1,[rbx+8192]
self:	jmp self
	jmp near1
	je near1
	jne start
	jmp far1
	jg far1
near1:
	jmp ext
	je ext
	jmp gfn
	jne gfn
	jmp wfn
	je wfn
	jmp late
gfn:	nop
wfn:	nop
late:	nop
	jmp32 near1
	je32 near1
	jmp8 near1
	je8 near1
	.zero 130
far1:	jmp near1
	.global late
