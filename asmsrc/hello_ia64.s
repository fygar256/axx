; hello_ia64.s -- IA-64（Itanium）Linux の hello world（itanium.axx）
; システムコールは r15 に番号、out0〜 に引数を入れて break.i 0x100000（write は 1027、exit は 1025）。
; 束は !! で結び、!!!! は停止（gas の ;;）。
        .section .text
        .global _start
_start:
        alloc r14 = ar.pfs, 0, 0, 3, 0 !!!! mov out0 = 1 !! mov r15 = 1027 !!!!   ; M;;MI: 出力レジスタ 3 つ、fd = 1、write
        mov out2 = len !! movl out1 = msg !!!!                                       ; MLX: 長さ 14、文字列の番地
        nop.m 0 !! break.i 0x100000 !!!!                                            ; write(1, msg, 14)
        mov out0 = 0 !! mov r15 = 1025 !!!!                                         ; 終了コード 0、exit
        nop.m 0 !! break.i 0x100000 !!!!                                            ; exit(0)

        .section .data
msg:    .ascii "Jump off the top of a 30-story building.\n"
len:    .equ    $$-msg
