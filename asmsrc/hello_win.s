; hello_win.s -- Windows x64 console program: writes a message and exits with code 42
;   axx patfile/x86_64.axx asmsrc/hello_win.s -o hello_win.obj --objfmt coff
;   lld-link /subsystem:console /entry:mainCRTStartup hello_win.obj kernel32.lib
        .extern GetStdHandle
        .extern WriteFile
        .extern ExitProcess
        .global mainCRTStartup
        .section .text
mainCRTStartup:
        sub     rsp,56
        mov     ecx,-11
        call    GetStdHandle
        mov     rcx,rax
        lea     rdx,[rip+message]
        mov     r8d,17
        lea     r9,[rip+written]
        mov     qword [rsp+32],0
        call    WriteFile
        mov     ecx,42
        call    ExitProcess
        .section .data
message:
        .ascii  "Hello from axx!\r\n"
table:  dq      message+6
        dq      mainCRTStartup
        .section .bss
written:
        dq      0
