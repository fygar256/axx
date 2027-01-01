# axx Tutorial

axx is a general assembler: it turns assembly source into machine code by
following the instruction forms written in a **pattern file**. The assembler
itself knows no processor. Swap the pattern file, and the same program becomes
an assembler for the Z80, for x86-64, or for anything else.

This tutorial builds the pattern file of a small imaginary 8-bit CPU, "TOY",
from scratch, and walks through axx along the way. Every output shown was
produced by actually assembling the examples. The full rules are in the
technical manual (`Technical_Manual.md`).

---

## 1. Getting ready

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                 # builds caxx (C), paxx (Python) and axx (a copy of paxx)
sudo make install    # optional: installs them into /usr/local/bin
```

axx has three implementations that behave the same; for the same input they
produce byte-identical output.

| Command | Implementation | Notes |
|---|---|---|
| `caxx` | C | the fastest |
| `paxx` (`axx`) | Python | the reference |
| `faxx` | Forth | built with `make faxx` (needs ccforth) |

They are all used the same way:

```sh
caxx patternfile source -v            # show a listing (address, source, bytes)
caxx patternfile source -b out.bin    # write the machine code as is
caxx patternfile source -o out.o      # an ELF relocatable object
caxx patternfile source -o out.obj --objfmt coff   # a Windows COFF object
```

The examples below use `caxx`; `paxx` and `faxx` give the same results
(`--objfmt coff` is supported by `caxx` and `paxx` only).

---

## 2. The smallest pattern file

Each line of a pattern file is one instruction form and its machine code.

```
// step1.axx -- the smallest pattern file
NOP  :: 0x00
HALT :: 0x76
```

- Left of `::` is the instruction form; right of it is the list of bytes to
  emit (`binary_list`).
- `/* ... */` is a comment, and so is a line that starts with `//`.
- Uppercase letters match both upper- and lowercase letters in the source.

The source `step1.s`:

```
        nop
        halt
        nop
```

```sh
$ caxx step1.axx step1.s -v
0000000000000000 step1.s 1         nop // 0x00
0000000000000001 step1.s 2         halt // 0x76
0000000000000002 step1.s 3         nop // 0x00
$ caxx step1.axx step1.s -b step1.bin
raw: wrote step1.bin (3 bytes)
```

The `-v` listing shows, from the left, the address, the file name, the line
number, the source, and after `//` the bytes emitted.

---

## 3. Three fields: form, error conditions, bytes

A pattern line usually has three fields:

```
instruction form :: error conditions :: bytes to emit
```

The middle field (`error_patterns`) may be empty. A line with a single `::`,
like `NOP :: 0x00` above, is the form without the middle field. From here on we
write all three.

---

## 4. Reading operands

In the instruction form, a name starting with `!` reads the **expression**
written at that position. The value is used by the same name in the fields on
the right (without the `!`).

```
LD A,!n :: :: 0x3e,n
```

`ld a,10` gives `0x3e 0x0a`, and `ld a,4*3` gives `0x3e 0x0c`.

**Error conditions.** The middle field lists "condition;error code" pairs
separated by commas. A true condition is an error.

```
LD A,!n :: n>255;3 :: 0x3e,n
```

Code 3 is "Value out of range." The main codes are:

| Code | Message |
|---|---|
| 1 | Invalid syntax. |
| 2 | Address out of range. |
| 3 | Value out of range. |
| 5 | Register out of range. |
| 6 | Port number out of range. |

You can attach your own messages with `.error` (chapter 9).

---

## 5. Registers: symbols and lowercase variables

Register names get their numbers from `.set`. A **lowercase name** in the
instruction form is a variable that reads the **value of the symbol** written
at that position.

```
.set A = 7
.set B = 0
.set C = 1
.set D = 2
.check r = A,B,C,D
.check s = A,B,C,D
MOV r,s :: :: 0x40|r<<3|s
```

- `mov c,a` reads C (1) into `r` and A (7) into `s`, and emits `0x40|1<<3|7` =
  `0x4f`.
- `.check r = A,B,C,D` limits the symbols that may stand where `r` is to A, B,
  C and D. Without it, any symbol of the pattern file would match, so a
  `.check` on register variables is recommended.

---

## 6. The TOY pattern file

With these tools we can write all of TOY's instructions.

```
// toy.axx -- the small 8-bit CPU "TOY" of the tutorial
// registers
.set A = 7
.set B = 0
.set C = 1
.set D = 2
.check r = A,B,C,D
.check s = A,B,C,D
// instructions
NOP           ::                          :: 0x00
HALT          ::                          :: 0x76
LD r,!n       :: n>255;3                  :: 0x06|r<<3,n
MOV r,s       ::                          :: 0x40|r<<3|s
ADD A,r       ::                          :: 0x80|r
INC r         ::                          :: 0x04|r<<3
JP !a         :: a>0xffff;2               :: 0xc3,a,a>>8
JR !a         :: a-$$-2<-128||a-$$-2>127;2 :: 0x18,a-$$-2
OUT (!p),A    :: p>255;6                  :: 0xd3,p
RET           ::                          :: 0xc9
RET !c        :: c>255;3                  :: 0xc2,c
```

What is new:

- **`$$`** is the address of the current instruction. In `JR`, `a-$$-2` is the
  distance from the next instruction to the target; when it does not reach,
  the condition is true and gives code 2 (address out of range).
- **`a,a>>8`** emits a 16-bit address as two bytes, low byte first.
- **`RET`** and **`RET !c`** have different opcodes with and without the operand,
  so they are written as two lines. `RET` gives `0xc9`, `RET 3` gives
  `0xc2 0x03`, and `RET 0` gives `0xc2 0x00`.
- The order of the pattern lines does not matter; axx picks the most specific
  line that matches.

TOY does not need it, but variants can also share one line. **`[[ ]]`** is an
**optional part**; when it is left out, the variables in it are 0. A leading
**`;`** on an element of the bytes means "do not emit it when its value is 0".
This suits a prefix that may or may not be written, such as `rep` on x86.

```
.set REP = 0xf3
.check rep = REP
[[rep]]MOVSB :: :: ;rep,0xa4
```

`movsb` gives `0xa4`, and `rep movsb` gives `0xf3 0xa4`. If 0 is a meaningful
operand value, `;` would drop its byte when 0 is written, so use separate lines
as in `RET !c`.

The source `toy.s`:

```
; toy.s -- a TOY program
        .org 0x100
start:  ld a,10
        ld b,0
loop:   add a,b
        inc b
        jr loop
        mov c,a
        out (0x10),a
        ret
        ret 3
        jp start
COUNT:  .equ 3
        ld d,COUNT*2
msg:    .db "Hi",0
        halt
```

```sh
$ caxx toy.axx toy.s -v
0000000000000000 toy.s 1 ; toy.s -- a TOY program //
0000000000000000 toy.s 2         .org 0x100 //
0000000000000100 toy.s 3 start:  ld a,10 // 0x3e 0x0a
0000000000000102 toy.s 4         ld b,0 // 0x06 0x00
0000000000000104 toy.s 5 loop:   add a,b // 0x80
0000000000000105 toy.s 6         inc b // 0x04
0000000000000106 toy.s 7         jr loop // 0x18 0xfc
0000000000000108 toy.s 8         mov c,a // 0x4f
0000000000000109 toy.s 9         out (0x10),a // 0xd3 0x10
000000000000010b toy.s 10         ret // 0xc9
000000000000010c toy.s 11         ret 3 // 0xc2 0x03
000000000000010e toy.s 12         jp start // 0xc3 0x00 0x01
0000000000000111 toy.s 13 COUNT:  .equ 3 //
0000000000000111 toy.s 14         ld d,COUNT*2 // 0x16 0x06
0000000000000113 toy.s 15 msg:    .db "Hi",0 // 0x48 0x69 0x00
0000000000000116 toy.s 16         halt // 0x76
```

On the source side:

- `label:` names the address of its line. Forward references (to labels
  defined later) work too.
- `;` starts a comment that runs to the end of the line.
- `.org` moves the address, `.equ` gives a name a value, and `.db` emits bytes
  (and strings) as they are.
- Assembly lines are case-insensitive, except for labels.

Written with `-b`, the space before `.org 0x100` is filled with zeros, making a
279-byte file.

---

## 7. What errors look like

Let us write some mistakes on purpose.

```
        .org 0x100
far:    nop
        ld a,300
        ld e,1
        .org 0x300
        jr far
```

```sh
$ caxx toy.axx bad.s -b bad.bin
Line 3 Error code 3 Value out of range.:
 error - Syntax error.  [bad.s:4]
Line 6 Error code 2 Address out of range.:
 error - one or more errors were reported during assembly; output would be incomplete or wrong.
         Aborting: no output file written.
```

- Line 3: `n>255` is true, so code 3.
- Line 4: `e` is not among the registers allowed by `.check`, so no pattern
  matches: *Syntax error*.
- Line 6: `jr` cannot reach 0x100, so code 2.
- With errors, no output file is written.

---

## 8. Several statements on one line: `::`

Where short instructions follow one another, you can put them on one line,
separated by `::`.

```
; multi.s -- statements side by side on one line
        .org 0x100
start:  ld a,1 :: ld b,2 :: ld c,3
loop:   add a,b :: inc b :: jr loop   ; a line of three statements
        out (0x10),a :: ret
msg:    .db "a::b",0 :: halt
```

```sh
$ caxx toy.axx multi.s -v
0000000000000000 multi.s 1 ; multi.s -- statements side by side on one line //
0000000000000000 multi.s 2         .org 0x100 //
0000000000000100 multi.s 3 start:  ld a,1  // 0x3e 0x01
0000000000000102 multi.s 3 ld b,2  // 0x06 0x02
0000000000000104 multi.s 3 ld c,3 // 0x0e 0x03
0000000000000106 multi.s 4 loop:   add a,b  // 0x80
0000000000000107 multi.s 4 inc b  // 0x04
0000000000000108 multi.s 4 jr loop   ; a line of three statements // 0x18 0xfc
000000000000010a multi.s 5         out (0x10),a  // 0xd3 0x10
000000000000010c multi.s 5 ret // 0xc9
000000000000010d multi.s 6 msg:    .db "a::b",0  // 0x61 0x3a 0x3a 0x62 0x00
0000000000000112 multi.s 6 halt // 0x76
```

- The statements are assembled from left to right exactly as if each were
  written on a line of its own. The `-v` listing shows one row per statement,
  all with the same line number.
- A `::` inside a string, as in `"a::b"`, does not separate statements. Nor
  does one inside a character constant `':'`, in the comment after `;`, or
  written as `\::`.
- The `;` comment goes with the last statement.

The second and later statements can start with a `label:` too. Errors are
reported per statement.

```
        nop :: here: inc a :: jr here
        ld a,300 :: ld e,1 :: ld b,256
```

```sh
$ caxx toy.axx multi2.s -b multi2.bin
Line 2 Error code 3 Value out of range.:
 error - Syntax error.  [multi2.s:2]
Line 2 Error code 3 Value out of range.:
 error - one or more errors were reported during assembly; output would be incomplete or wrong.
         Aborting: no output file written.
```

Each of the three statements of line 2 reports its own error (`ld a,300` and
`ld b,256` are out of range, `ld e,1` is the *Syntax error* of chapter 7).

**Watch out.** Some directives use `::` in their own syntax, like the `::type`
of `.equ` (a relocation type, used for the ELF output of chapter 12). A
statement that starts with `label: .equ`, `.extern`, `.global` and the like
runs to the end of the line and is not split at a later `::`. Put such a
directive last on the line.

```
COUNT:  .equ 3 :: ld d,COUNT
        ld d,COUNT :: halt
```

```sh
$ caxx toy.axx multi3.s -b multi3.bin
 warning - unknown reloctype 'ld d,count' in .EQU for machine 62  [multi3.s:1]
raw: wrote multi3.bin (3 bytes)
```

The `ld d,COUNT` of line 1 is read as the type name of the `.equ` and is not
assembled. Keep the `.equ` on a line of its own, as in line 2, and you get
what you meant.

---

## 9. Your own error messages, and the mini language

**`.error`** attaches a message to a code.

```
.error 7 = "the bit number must be 0 to 7"
BIT !b,(!a) :: b>7;7 :: 0xcb,0x40|b<<3,a
```

`bit 9,(0x20)` gives `Line 1 Error code 7 the bit number must be 0 to 7:`.

**The mini language.** Computations awkward to write as an expression can be
written as functions in the pattern file. Called with `.call`, a function's
return value becomes the bytes emitted.

```
.func parity(v)
p = 0
.while v
p = p ^ (v & 1)
v = v >> 1
.endwhile
.return p
.endfunc
DATA !n :: n>255;3 :: n,.call parity(n)
```

```
0000000000000003 step3.s 2         data 7 // 0x07 0x01
0000000000000005 step3.s 3         data 0x81 // 0x81 0x00
```

The mini language has `.if`, `.while`, `.for`, arrays, strings, globals
(`.let`) and more, and is Turing-complete. See `mini_en.md`.

---

## 10. Emitting text instead of machine code

Writing `"..."` in the bytes field emits a string, with `{{ }}` replaced by
the value of the expression inside. `-V` shows the text produced. This
**translates** one assembly language into another notation.

```
MOVE R!d,!v :: :: "LD R{{d}},{{.hex(v)}}"
```

```sh
$ caxx step3.axx step3t.s -V        # step3t.s is the single line "move r1,0x2a"
LD R1,2a
```

The bundled `patfile/8080toz80.axx` translates 8080 source into Z80 source.

---

## 11. Lowering structured assembly into imperative assembly

The translation of chapter 10 can also lower **structured constructs** such as
`if` and `while` into a sequence of `cmp` and conditional jumps. Here we build
the smallest such translator, handling only x86-64 `if a == b` … `endif`.

```
// struct.axx -- the smallest translator lowering IF / ENDIF into cmp and a conditional jump
.textmode
.let n=0
.let st=[]
.func s_if(a, b)
.global n, st
n = n + 1
st = st + [n]
.return "cmp " + .exp(a) + ", " + .exp(b) + "\n\tjne _L" + .str(n)
.endfunc
.func s_endif()
.global st
t = .len(st) - 1
l = st[t]
st = st[0:t]
.return "\n_L" + .str(l) + ":"
.endfunc
IF !La \=\= !Lb :: .call s_if(a,b)
ENDIF           :: .call s_endif()
```

- **`.textmode`** writes lines that match no pattern as they are, and keeps the
  source comments and indentation. Ordinary instructions such as `inc ebx` pass
  through untouched.
- **`!La`** reads an expression and remembers its spelling as written.
  Inside the function `.exp(a)` returns that spelling, so `eax` and `0x10+4` come out as written.
  Under `.textmode` an undefined name such as `eax` is not an error either.
- **`\=\=`** is written so that the expression of `!La` stops there instead of
  reading on into `==` (a character with `\` matches the same character in the
  source).
- Globals declared with **`.let`** keep their values from line to line. `if`
  pushes the label number onto the stack `st` and `endif` pops it, so the
  constructs nest.
- The string `.call` returns becomes the output text as it is; separate it with
  `\n` to write several lines. An axx label can only stand at the start of a
  line, so a newline comes before the label.

```
	if eax == 1		; eax が 1 なら
	  inc ebx
	  if ecx == 0
	    inc edx
	  endif
	endif
	ret
```

```sh
$ caxx struct.axx struct.s -V
	cmp eax, 1
	jne _L1 ; eax が 1 なら
	  inc ebx
	  cmp ecx, 0
	jne _L2
	    inc edx
	  
_L2:
	
_L1:
	ret
```

(The comment `eax が 1 なら` means "if eax is 1".) The text that comes out
assembles with `patfile/x86_64.axx` as it is.

**The bundled `patfile/structx64.axx`** is the complete translator.

| Construct | Meaning |
|---|---|
| `IF a op b` … `ELSEIF a op b` … `ELSE` … `ENDIF` | Conditional |
| `WHILE a op b` … `ENDW` | Loop tested at the top |
| `REPEAT` … `UNTIL a op b` | Loop tested at the bottom |
| `BREAK` / `CONTINUE` (`BREAK IF a op b` / `CONTINUE IF a op b`) | Leave the loop / go on to the next iteration |

`op` is `==` `!=` `<` `<=` `>` `>=` or the unsigned `u<` `u<=` `u>` `u>=`.
`a` and `b` can be registers, immediates, label expressions, `[...]`,
`DWORD [...]` and so on, written as in `x86_64.axx`. An unmatched `ENDIF` or a
`BREAK` outside a loop is an error.

```sh
caxx patfile/structx64.axx asmsrc/sample.sx -V > sample.s    # structured -> imperative
caxx patfile/x86_64.axx sample.s -o sample.o                  # imperative -> ELF
ld sample.o -o sample && ./sample ; echo $?                    # 163
```

`asmsrc/sample.sx` is a Linux program that sums the multiples of 3 from 1 to
20, adds 100 when the sum exceeds 15, and exits with the result (on FreeBSD,
add `brandelf -t Linux sample` after linking to run it under the Linuxulator).
The technical manual explains how it works in section 3.18, "Example:
structured assembly to imperative assembly".

---

## 12. Emitting ELF objects

`-o` emits an ELF relocatable object that a linker accepts. For that, the
pattern file declares the ELF machine and the relocation types.

```
// elf.axx -- the least declarations for ELF relocatable objects (borrowing x86-64)
.elf machine=62 name=X86_64 class=64 rela=1 data4=abs32 extern=abs32
.elftype abs32 = 10 width=4
CALL !a :: 0xe8,a,a>>8,a>>16,a>>24
```

```sh
$ caxx elf.axx elf.s -o elf.o        # elf.s is ".extern func" and "call func"
$ readelf -r elf.o
  Offset          Info           Type           Sym. Value    Sym. Name + Addend
000000000001  00020000000a R_X86_64_32       0000000000000000 func + 0
```

The 4-byte reference to the external symbol `func` got an `R_X86_64_32`
relocation. Bundled pattern files such as `patfile/x86_64.axx` carry the full
ELF declarations of their machines.

---

## 13. VLIW: several instructions in one bundle

On VLIW machines, instructions joined with `!!` are packed into one bundle.
`.vliw` lists by name the bits of the bundle (`bits=`), the bits of an
instruction (`insn=`) and the NOP that fills empty slots (`nop=`).

```
// vliw.axx -- a VLIW packing four 8-bit instructions into a 32-bit bundle
.bits 8 big
.vliw bits=32 insn=8 nop=0x00
ADD !a :: 0x10|(a&15)
SUB !a :: 0x20|(a&15)
```

```
0000000000000000 vliw.s 1         add 1 !! sub 2 !! add 3 // 0x11 0x22 0x13 0x00
0000000000000004 vliw.s 2         sub 4 // 0x24
```

- The three instructions joined with `!!` become one 32-bit bundle, and the
  empty slot is filled with the NOP (0x00).
- A line without `!!` is assembled as one ordinary instruction.
- `.bits 8 big` makes the output big-endian (the default is little-endian).

### Bundles with a template (EPIC)

On machines such as Itanium, a "template" field tells which kinds of
instructions the bundle holds. `template=` gives its bits, and `.epic` gives
its value for each sequence of kinds.

```
// epic.axx -- an EPIC packing three instructions and an 8-bit template into a 32-bit bundle
.bits 8 big
.vliw bits=32 insn=8 template=8 nop=0x00
.epic M=1 I=2 Any=M,I
.epic M,I => 0x01
.epic M,M,I => 0x02
.epic I,Any order=1,0 => 0x03
LD !a :: :: 0x10|(a&15) :: 1
ADD !a :: :: 0x20|(a&15) :: 2
```

```
0000000000000000 epic.s 1         ld 1 !! add 2 // 0x11 0x22 0x00 0x01
0000000000000004 epic.s 2         ld 1 !! ld 2 !! add 3 // 0x11 0x12 0x23 0x02
0000000000000008 epic.s 3         add 1 !! ld 2 // 0x12 0x21 0x00 0x03
```

- The fourth field of a pattern line (`1`, `2`) is the number of the
  instruction's kind (its index).
- `.epic M=1 I=2 Any=M,I` names the indices. A name starts with a capital
  letter. `Any` stands for either M or I.
- `.epic M,I => 0x01` says that a bundle of M then I has the template 0x01. It
  goes into the last byte of the bundle, at the right end.
- `order=1,0` puts the first instruction in slot 1 and the second in slot 0; in
  the third bundle the `ld` comes first.

Nested bundles (Hexagon's duplexes), scattered fields, formats per bundle and
look-ahead are declarations too, such as attributes of `.vliw`; see
`vliw_epic_generalization_en.md`.

---

## 14. Where to go next

| To learn about | Read |
|---|---|
| All the rules of pattern files, sources and expressions | `Technical_Manual.md` |
| The mini language | `mini_en.md` |
| Macros | `macro_en.md` |
| VLIW / EPIC | `vliw_epic_generalization_en.md` |
| How ELF output works | `elf_generalization_en.md` |
| How COFF output works | `coff_generalization_en.md` |
| A guide for having an AI write pattern files | `axx_ai_pattern_guide_en.md` |

Pattern files of real processors are in `patfile/`, and their sources in
`asmsrc/`.

```sh
caxx patfile/z80.axx asmsrc/z80.s -v
caxx patfile/x86_64.axx asmsrc/hello.s -o hello.o
```

They include the 4004, 8080, Z80, 6502, 6800, 6809, 8048, 8051, 68000,
x86-64, AArch64, RISC-V, MIPS, SPARC, PowerPC, Itanium, Hexagon and C6000.
To add a new processor, the quickest way is to copy the closest one and adapt
it.
