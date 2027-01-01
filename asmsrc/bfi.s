; Brainfuck interpreter
; FreeBSD x86_64 / Linux x86_64 / Windows x64
; Intel syntax (axx) -- マクロ層を使用
;
; build:
;   下の !set OS を "freebsd" / "linux" / "windows" のどれかにするだけで切り替わる。
;   (以前はソース中の .equ を手で書き換える必要があった)
;
;   python3 axx.py patfile/x86_64.axx asmsrc/bfi.s -o bf.o --osabi FreeBSD && ld -o bf bf.o
;   python3 axx.py patfile/x86_64.axx asmsrc/bfi.s -o bf.o --osabi Linux   && ld -o bf bf.o
;
;   Windows (COFF で出して lld-link でリンクする):
;     python3 axx.py patfile/x86_64.axx asmsrc/bfi.s -o bf.obj --objfmt coff
;     lld-link /subsystem:console /entry:_start /nodefaultlib /out:bf.exe bf.obj kernel32.lib
;   kernel32.lib が無いときは llvm-dlltool で作れる:
;     printf 'LIBRARY kernel32.dll\nEXPORTS\nGetStdHandle\nGetCommandLineW\nCreateFileW\nReadFile\nWriteFile\nCloseHandle\nExitProcess\n' >kernel32.def
;     llvm-dlltool -m i386:x86-64 -d kernel32.def -l kernel32.lib
;
;   展開結果だけを見たいとき:
;     python3 axx.py patfile/x86_64.axx asmsrc/bfi.s -P
;
; ===== テープアクセスの方針 =====
; tape_a: .equ tape::abs32 と定義し、
; x86_64.axx の [!s\+r] パターンが 4バイト disp32 フィールドに
; R_X86_64_32 (絶対32bitアドレス) リロケーションを生成する。
;
; これにより [symbol+register] SIBアドレッシングが使用でき、
; r15 をテープインデックス (0オリジン) として扱える。
;
; Windows では実行ファイルが 4GB より上に置かれる (ASLR) ので、32bit の
; 絶対アドレスは使えない。rbx に tape の先頭を入れて [rbx+r15*1] で触る。
; 両者の違いは下のマクロ変数 CELL だけで、命令の側はどの OS でも同じ。
;
; レジスタ割り当て:
;   r12 = fd (ファイルオープン時のみ)
;   r13 = プログラム長 (バイト数)
;   r14 = 命令ポインタ (prog_buf インデックス)
;   r15 = テープインデックス (tape[r15] が現在セル)
;   Windows だけで使うもの (どれも API 呼び出しで壊れないレジスタ):
;   rbx = tape の先頭, rdi = 標準入力のハンドル, rsi = 標準出力のハンドル

; ===========================================================
; ビルド設定
; ===========================================================
!set OS        = "freebsd"      ; "freebsd"・"linux"・"windows" のどれか
!set TAPE_SIZE = 65536
!set PROG_SIZE = 1048576

!echo "bf.s: OS=" + OS + " tape=" + str(TAPE_SIZE) + " prog=" + str(PROG_SIZE)

.global _start

; --- 現在セルのアドレス ---
!if OS == "windows" !then {
!set CELL = "rbx+r15*1"
} !else {
!set CELL = "tape_a+r15"
}

; --- syscall番号 (Windows は kernel32 の関数) ---
!if OS == "freebsd" !then {
SYS_EXIT:  .equ  1
SYS_READ:  .equ  3
SYS_WRITE: .equ  4
SYS_OPEN:  .equ  5
SYS_CLOSE: .equ  6
} !elif OS == "linux" !then {
SYS_EXIT:  .equ  60
SYS_READ:  .equ  0
SYS_WRITE: .equ  1
SYS_OPEN:  .equ  2
SYS_CLOSE: .equ  3
} !elif OS == "windows" !then {
.extern GetStdHandle
.extern GetCommandLineW
.extern CreateFileW
.extern ReadFile
.extern WriteFile
.extern CloseHandle
.extern ExitProcess
} !else {
    !error "unknown OS: " + OS + " (use \"freebsd\", \"linux\" or \"windows\")"
}

; ===========================================================
; マクロ定義
; ===========================================================

; exit(code) -- code が 0 のときだけ xor で 3 バイト縮める
!def sysexit(code) {
!if OS == "windows" !then {
    mov ecx, !{code}
    call ExitProcess
} !else {
    mov rax, SYS_EXIT
!if code == 0 !then {
    xor rdi, rdi
} !else {
    mov rdi, !{code}
}
    syscall
}
}

; Windows: ReadFile / WriteFile(handle, rdx = バッファ, r8 = バイト数, &io_count, NULL)
; 実際に読み書きしたバイト数は io_count に入る
!def winio(func, handle) {
    mov rcx, !{handle}
    lea r9, [RIP+io_count]
    mov qword [rsp+32], 0
    call !{func}
}

; prog_buf[r14] を al に読み込む (3箇所で使用)
!def load_op() {
    lea rax, [RIP+prog_buf]
    add rax, r14
    mov al, [rax]
}

; ディスパッチ表の1エントリ
!def case(ch, target) {
    cmp al, '!{ch}'
    je  !{target}
}

; rsi = &tape[r15], rdx = 1  (read/write の共通前処理)
!def tape_ptr_1byte() {
    mov rsi, tape_a        ; tape の絶対アドレス (imm64, R_X86_64_64)
    add rsi, r15
    mov rdx, 1
}

; 対応する括弧を探す走査ループ。
;   forward=1: r14 を前進させながら inc_ch で深度+1、dec_ch で深度-1
;   forward=0: r14 を後退させながら同上
; '[' 側と ']' 側は完全な鏡像なので、方向と文字の組だけを差し替える。
; ラベルは __id__ (呼び出しごとに一意) で生成するので、以前のように
; .inc_depth / .inc_depth2 と手で番号を振り分ける必要がない。
!def bracket_scan(forward, inc_ch, dec_ch) {
    mov rcx, 1             ; ネスト深度
.scan!{__id__}:
!if forward !then {
    inc r14
    cmp r14, r13
    jge exit
} !else {
    cmp r14, 0
    jle exit
    dec r14
}
    !load_op()
    cmp al, '!{inc_ch}'
    je  .deeper!{__id__}
    cmp al, '!{dec_ch}'
    je  .shallower!{__id__}
    jmp .scan!{__id__}
.deeper!{__id__}:
    inc rcx
    jmp .scan!{__id__}
.shallower!{__id__}:
    dec rcx
    cmp rcx, 0
    jne .scan!{__id__}
    jmp next
}

; ===========================================================
.section .text

_start:
!if OS == "windows" !then {
    ; シャドウ領域 32 + 第 5〜7 引数 24。入口の rsp は 16n+8 なので、これで揃う
    sub rsp, 56
    mov ecx, -10           ; STD_INPUT_HANDLE
    call GetStdHandle
    mov rdi, rax
    mov ecx, -11           ; STD_OUTPUT_HANDLE
    call GetStdHandle
    mov rsi, rax
    lea rbx, [RIP+tape]

    ; コマンドライン (UTF-16) からプログラム名を飛ばす。
    ; 空白を含む名前は "..." で囲まれて来る。cl は引用符の中なら 1
    call GetCommandLineW
    xor rcx, rcx
win_skip_name:
    mov dx, [rax]
    movzx edx, dx
    cmp edx, 0
    je  win_usage
    cmp edx, 34            ; 引用符
    jne win_name_char
    xor rcx, 1
    jmp win_name_next
win_name_char:
    cmp rcx, 0
    jne win_name_next
    cmp edx, 32
    je  win_skip_blank
    cmp edx, 9
    je  win_skip_blank
win_name_next:
    add rax, 2
    jmp win_skip_name

win_skip_blank:
    mov dx, [rax]
    movzx edx, dx
    cmp edx, 32
    je  win_blank_next
    cmp edx, 9
    jne win_arg
win_blank_next:
    add rax, 2
    jmp win_skip_blank

    ; 第 1 引数を、引用符を外しながらその場に詰めて 0 で終わらせる
win_arg:
    cmp edx, 0
    je  win_usage
    mov r8, rax            ; r8 = ファイル名の先頭
    mov r9, rax            ; r9 = 書き込み位置
    xor rcx, rcx
win_arg_loop:
    mov dx, [rax]
    movzx edx, dx
    cmp edx, 0
    je  win_arg_end
    add rax, 2
    cmp edx, 34
    jne win_arg_char
    xor rcx, 1
    jmp win_arg_loop
win_arg_char:
    cmp rcx, 0
    jne win_arg_store
    cmp edx, 32
    je  win_arg_end
    cmp edx, 9
    je  win_arg_end
win_arg_store:
    mov [r9], dx
    add r9, 2
    jmp win_arg_loop

win_usage:
    ; 引数不足: 使い方を stderr に表示して終了
    mov ecx, -12           ; STD_ERROR_HANDLE
    call GetStdHandle
    lea rdx, [RIP+usage]
    mov r8, usage_len
    !winio("WriteFile", "rax")
    !sysexit(1)

win_arg_end:
    xor rdx, rdx
    mov [r9], dx

    ; CreateFileW(name, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL)
    mov rcx, r8
    mov edx, 0x80000000
    mov r8d, 1
    xor r9, r9
    mov qword [rsp+32], 3
    mov qword [rsp+40], 0
    mov qword [rsp+48], 0
    call CreateFileW
    cmp rax, -1            ; INVALID_HANDLE_VALUE
    je  exit_error
    mov r12, rax           ; r12 = ファイルのハンドル

    ; ファイルを prog_buf に一括読み込み
    lea rdx, [RIP+prog_buf]
    mov r8, !{PROG_SIZE}
    !winio("ReadFile", "r12")
    cmp eax, 0
    je  exit_error
    mov r13d, [RIP+io_count]   ; r13 = プログラム長

    mov rcx, r12
    call CloseHandle
} !else {
    ; System V AMD64 ABI (FreeBSD 共通 linux:rdi->rsp):
    ;   プロセスエントリ時 RDI → argc, RDI+8 → argv[0], RDI+16 → argv[1]
!if OS == "freebsd" !then {
    mov  r8,rdi
} !else {
    mov  r8, rsp
}
    mov eax, [r8]         ; eax = argc
    cmp eax, 2
    jge  _open_file

    ; 引数不足: 使い方を stderr に表示して終了
    mov rax, SYS_WRITE
    mov rdi, 2
    lea rsi, [RIP+usage]
    mov rdx, usage_len
    syscall
    !sysexit(1)

_open_file:
    mov rax, r8
    add rax, 16            ; &argv[1]
    mov rdi, [rax]         ; argv[1] = ファイル名ポインタ
    mov rax, SYS_OPEN
    xor rsi, rsi           ; O_RDONLY = 0
    xor rdx, rdx
    syscall
    jc  exit_error
    jl  exit_error
    mov r12, rax           ; r12 = fd

    ; ファイルを prog_buf に一括読み込み
    mov rax, SYS_READ
    mov rdi, r12
    lea rsi, [RIP+prog_buf]
    mov rdx, !{PROG_SIZE}  ; バッファ確保と同じ定数から生成
    syscall
    mov r13, rax           ; r13 = プログラム長

    mov rax, SYS_CLOSE
    mov rdi, r12
    syscall
}

    ; 初期化
    xor r14, r14           ; 命令ポインタ = 0
    xor r15, r15           ; テープインデックス = 0

main_loop:
    cmp r14, r13
    jge exit

    ; 現在の BF 命令を al に読み込む
    !load_op()

!case(">", "op_inc_ptr")
!case("<", "op_dec_ptr")
!case("+", "op_inc_val")
!case("-", "op_dec_val")
!case(".", "op_output")
!case(",", "op_input")
!case("[", "op_loop_start")
!case("]", "op_loop_end")

next:
    inc r14
    jmp main_loop

; ===== Brainfuck 命令実装 =====

op_inc_ptr:
    inc r15                ; > : テープポインタを+1
    jmp next

op_dec_ptr:
    dec r15                ; < : テープポインタを-1
    jmp next

op_inc_val:
    inc byte [!{CELL}]      ; + : 現在セルをインクリメント [FreeBSD/Linux: SIB R_X86_64_32]
    jmp next

op_dec_val:
    dec byte [!{CELL}]      ; - : 現在セルをデクリメント [FreeBSD/Linux: SIB R_X86_64_32]
    jmp next

op_output:
    ; . : write(1, &tape[r15], 1)
!if OS == "windows" !then {
    lea rdx, [!{CELL}]
    mov r8, 1
    !winio("WriteFile", "rsi")
} !else {
    !tape_ptr_1byte()
    mov rax, SYS_WRITE
    mov rdi, 1
    syscall
}
    jmp next

op_input:
    ; , : read(0, &tape[r15], 1)
!if OS == "windows" !then {
    lea rdx, [!{CELL}]
    mov r8, 1
    !winio("ReadFile", "rdi")
    cmp eax, 0             ; 失敗 (パイプの終わりもここに来る)
    je  exit
    mov eax, [RIP+io_count]
    cmp eax, 0             ; 0 バイト = EOF
    je  exit
} !else {
    !tape_ptr_1byte()
    mov rax, SYS_READ
    xor rdi, rdi
    syscall
    cmp rax, 0
    jle exit               ; EOF またはエラー
}
    jmp next

op_loop_start:
    ; [ : 現在セルが 0 なら対応する ']' の直後へジャンプ
    cmp byte [!{CELL}], 0   ; [FreeBSD/Linux: SIB R_X86_64_32]
    jne  next
!bracket_scan(1, "[", "]")

op_loop_end:
    ; ] : 現在セルが 0 でなければ対応する '[' の直後へ戻る
    cmp byte [!{CELL}], 0   ; [FreeBSD/Linux: SIB R_X86_64_32]
    je   next
!bracket_scan(0, "]", "[")

exit_error:
!sysexit(1)

exit:
!sysexit(0)

.section .data
usage:     .ascii "Usage: bf <file>\n"
usage_len: .equ $$ - usage
.endsection

.section .bss
; SIB abs32 エイリアス:
;   INCB/DECB/CMPB [tape_a+r15] が R_X86_64_32 リロケーションを生成する (FreeBSD/Linux)
tape_a: .equ tape::abs32

tape:     .zero !{TAPE_SIZE}
prog_buf: .resb !{PROG_SIZE}
!if OS == "windows" !then {
io_count: .zero 8
}
.endsection
