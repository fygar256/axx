# axx — one line in, an assembler for any CPU

December 4, 2026

## The 30-second version

axx is a **general assembler**: write one text file, and you have an assembler for any instruction set.

> axx is a general assembler of exceptionally broad processor coverage: it describes instruction syntax, encoding, VLIW bundles and ELF relocations by declarations alone, and handles everything from the 4004 to Itanium with a single core.

```
RET :: 0xc3
```

That single line is a complete assembler for the x86_64 `RET` instruction. Stack up lines of the same shape (`instruction syntax :: error conditions :: output`) and you get assemblers for real CPUs, from the Intel 4004 to x86_64 with AVX-512, AArch64 with SVE/SME2, the real Intel Itanium, Qualcomm Hexagon and TI C6000. No C++, no Scheme, no code-generation step.

- GitHub: https://github.com/fygar256/axx
- Author: fygar256 (Taisuke Maekawa)
- License: MIT
- Name: **A**rbitrary e**X**tended **X** assembler

axx is *general* not in the sense of "widely usable" but in the sense of one mechanism common to every assembler. It turns an assembler from a program written per ISA into data that describes the ISA.

## An idea from 1986 that took 38 years to bloom

The idea, the name and a prototype in C were born in 1986, while the author was a university student working part-time at Tokyo Denshi Sekkei. The original listing resurfaced 38 years later, and axx was rewritten in Python and released in April 2024.

In those 38 years came VLIW, EPIC, word sizes other than 8 bits and scalable vector extensions. axx takes all of them without changing its core design, so the gap doubled as a long test of the idea.

Development is lively: as of December 4, 2026 the repository has more than 1,650 commits, and work continues.

## What you can check for yourself

Not marketing copy: these are things you can reproduce. The results below were run on the author's machine on December 4, 2026.

| What was run | Result |
| --- | --- |
| `caxx patfile/x86_64.axx asmsrc/hello.s -o out.o` | `ELF 64-bit LSB relocatable, x86-64` in about 0.11 s; the Python and Forth versions write the same bytes |
| The same source with the macro-based `x86_64m.axx` | The same bytes as with `x86_64.axx` |
| `caxx patfile/intel2att.axx asmsrc/intel2att.s -V` fed to GNU as | The translated AT&T text assembles unchanged |
| `caxx patfile/8080toz80.axx asmsrc/hello8080.s -V` | A CP/M hello world in Z80 notation, labels, comments and indentation kept |
| `caxx patfile/z80.axx asmsrc/z80.s -v` | A listing of addresses, source lines and output bytes |
| Every pattern line of `itanium.axx` with random operands against ia64-linux-gnu-as 2.43.1 | All 7,393 bundles match, and all 624 relocations of `-o` |
| Every Hexagon duplex pair against llvm-mc 19 (`-mattr=+duplex`) | All 4,932 packets match; the 228 pairs llvm-mc does not make into a duplex are all refused by axx |
| The 41 VLIW and EPIC test pairs across the Python, C and Forth implementations | Byte-identical output and diagnostics |

## Three implementations, one specification

axx has three independent implementations that produce byte-identical output for the same input.

| Implementation | Source | Size | Notes |
| --- | --- | --- | --- |
| Paxx (Python) | `axx.py` | 14,806 lines | The reference implementation; new features land here first |
| Caxx (C) | `caxx.c` | 25,720 lines | Fast: the x86_64 hello world against about 24,000 patterns in about 0.1 s |
| Faxx (Forth) | `faxx.fs`, `faxxsrc/` (69 files) | 16,440 lines | Runs on gforth, or compiles to an executable with ccforth |

The bundled `test1` script assembles 192 pattern/source pairs with Caxx and Paxx, 316 runs on each side, and `cmp`s the results: besides the `-b` images it compares the ELF32 and ELF64 objects, DWARF, listings, translated text and the diagnostics on standard error. `test2` compares the same pairs between Caxx and Faxx. The C and Forth versions carry their own 256-bit integers, so expressions and the mini language wrap around exactly as the Python version does. The specification stands on its own, apart from any one implementation.

## How axx works, and why it is worth a look

### 1. One line per instruction, transcribed from the manual

Syntax, range checks and output fit on one line. An 8048 example:

```
ADD A,R!n :: n>7;5 :: n|0x68
```

`add a,r1` emits 0x69, and an out-of-range register number reports error 5. Pattern files look almost like the instruction tables in a datasheet, so they are easy to read and to fix.

### 2. Free-form syntax with no tokenizer

axx matches character by character, so the pattern author defines the grammar. Classic forms like `MOV A,B` work, and so do assignment-style instructions like `r1 = r2 + r3` and ARM64 notation such as `{v0.4s}`, with no special handling. `.symbolc` / `.labelc` declare which characters may form identifiers, so MIPS names like `$v0` work as they are. LLVM's assembler machinery (TableGen/AsmMatcher) needed dedicated handling for Hexagon's mnemonic-less `r0 = r1` syntax; axx never had that assumption to begin with.

### 3. Matching that does not depend on order

Among all matching patterns, axx picks the most specific one by a specificity score. Special cases need not come first, so pattern files of tens of thousands of lines stay easy to grow. With `.unordered`, directive order becomes free as well.

### 4. Three layers: declarative safety plus computing power

- **Macro layer** (`!def` / `!if` / `!while`): generates patterns or source before loading. The full x86_64 set (through AVX-512/EVEX) is 23,420 pattern lines written flat; the macro-based `x86_64m.axx` is a 9,170-line file that expands to the same pattern set at load time.
- **Pattern layer**: the declarative core. It is deliberately not Turing-complete, so matching always terminates.
- **Mini language** (`.func` / `.call`): computes, by name, the encodings no expression can write. It has assignment, `.if`/`.elif`, `.while`, `.for`, recursion, arrays, strings and globals (`.let` / `.global`), and it reads labels and the location counter.

```
BR !t :: .call rel8(t)

.func rel8(target)
d = target - $.
.if d < -128 || d > 127 .then
.raise 2
.endif
.emit(d & 0xff)
.return
.endfunc
```

AArch64's logical immediates need a search that splits a bitmask into `N:immr:imms`, which no fixed expression can do; with the mini language the whole instruction group fits in 86 pattern lines. The mini language is Turing-complete, and the proof ships with axx (`axx_turing_proof_en.md`).

### 5. Linkable ELF from code that knows no machine

`-o` emits ELF32/64 relocatable objects that go straight to GNU ld or ld.lld. `-g` adds DWARF, and `.cfi_*` builds `.eh_frame`. The ELF writer has no per-machine branches: relocation types, REL/RELA, bit fields inside instruction words and the layout of `r_info` are all declared in the pattern file. Even the built-in tables for 11 machines are declarations written in advance (`elf_generalization_en.md`).

### 6. VLIW and EPIC from declarations too

How several instructions are packed into one word is declared in the pattern file as well, with no per-machine branches in the assembler (`vliw_epic_generalization_en.md`).

- `.vliw`: the shape of the bundle, listed by name as in `.vliw bits=128 insn=41 template=5`: the bundle size, the instruction width, the template width and position, the NOP that fills empty slots, and the mode (`fixed`, `var`, `pack`)
- `.epic`: the table from the kinds of the instructions to the template, with **index sets** such as `{1,5,7}`, names for them (`M=1,5,7`) and **slot reordering** with `order=sort` or `order=1,0`
- `slots=` of `.vliw`: masks for machines whose template or slots are **scattered fields**
- `!!&` and `nest=` of `.vliw`: **nested bundles** inside a slot

The real Itanium's full instruction set chooses its templates with 30 `.epic` lines, and a Hexagon duplex is written `r0 = add(r0,#1) !!& r1 = memw(r2+#4)`. Both match their reference assemblers byte for byte.

### 7. A translator between assembly languages

Put string templates in the output field and declare `.textmode`, and a pattern file becomes a source-to-source translator.

- `8080toz80.axx`: Intel 8080 source into Z80 notation
- `intel2att.axx`: x86-64 Intel syntax into AT&T syntax (45 lines expand to 3,422 patterns)
- `a64tox64_axx.axx`: AArch64 assembly into x86_64, all the way to an executable with axx alone

### 8. Any word size, and floating point

Word sizes from 1 to 64 bits are set with `.bits 12` and the like, covering bit-slice and 4-bit machines. Floating-point immediates from half to quad precision use `!F` / `!D` / `!Q`.

### 9. A theoretical foundation

For an imperative assembly language, axx can process the assembly of any processor whose ISA is a **generic processor ISA**: one where the mapping from assembly to machine code is **one-to-one** and a **finite static transformation**. *One-to-one* means each instruction line corresponds to exactly one piece of machine code; *static* means each line's encoding is decided from the line's text, the pattern-file declarations and the label values; *finite* means finitely many instruction forms, a finite word sequence per line, and an encoding computation that finishes. Section 1.7 of the technical manual states the thesis, and `axx_generality_proof_en.md` proves it. `axxsemantics` formalizes axx in denotational semantics, with relaxation as a fixed point over label environments.

## Supported ISAs

`patfile/` ships 37 pattern files for processor ISAs and the translators, and `testpat/` 156 more that test the features of axx. The major ISAs are checked byte for byte against external reference assemblers, and their ELF output links directly.

| ISA | Coverage | Checked against / links with |
| --- | --- | --- |
| x86_64 | x86_64-v3, segments, AVX/AVX2, BMI1/2, x87, EVEX/AVX-512 | VEX/EVEX per llvm-mc 19; links with ld |
| AArch64 | All of A64, Advanced SIMD, crypto, SVE/SVE2, SME/SME2 | llvm-mc 19 / ld.lld 19 |
| PowerPC64 | Power ISA v3.1 (POWER10), BE/LE, VMX, VSX, MMA, prefixed instructions | GNU as, GNU ld |
| RISC-V | All of RV64: I/M/A/F/D/Q/Zfh/C, bit manipulation, scalar crypto, H, V 1.0 | llvm-mc, `ld -m elf64lriscv` |
| MIPS | MIPS I to MIPS64 Release 6, BE/LE, o32/n64, DSP, MSA and other extensions | GNU as / llvm-mc, GNU ld |
| SPARC | V7/V8/V9, VIS 1–3, UA2005/2007, LEON | llvm-mc, ld.lld |
| Hexagon | V5 to V73 scalar instructions (not HVX), packets, constant extenders, new-value, endloop, explicit duplexes with `!!&` (with constant extenders) | llvm-mc 19 / ld.lld 19 |
| TI C6000 | C674x 32-bit instructions, C64x+ compact 16-bit instructions with header-based fetch packets, execute packets, predicates, SPLOOP | tic6x-elf-as 2.43.1 / tic6x-elf-ld |
| Itanium | All IA-64 instructions, template bundles (stops inside a bundle), predicates, in/loc/out, gas operators such as `@gprel` | ia64-linux-gnu-as 2.43.1 / ia64-linux-gnu-ld |
| Legacy | 68000, 6809, 6800, 6502, Z80, 8080, 8051, 8048, 4004 | capstone, objdump, MAME, ucsim; edge-case and error tests |
| Special | VLIW and EPIC feature tests, a Brainfuck virtual CPU | Cross-checked between the three implementations |

Pattern files for ARM (A32/T32), RV32 and 32-bit PowerPC are still to be written. That is not a design limit, only a matter of hands. The format is fully documented in the technical manual, so anyone can start one.

## How it compares

Most assemblers that cover many CPUs carry the knowledge of each CPU in their own source code. axx moves all of that knowledge into pattern files, so the core stays small and identical for every target, and adding a CPU means writing a text file, not changing and rebuilding the assembler.

| Tool | How you add or describe a target | Object output | Best suited for |
| --- | --- | --- | --- |
| **axx** | One free-form pattern file; no rebuild | ELF32/64 generated from declarations, DWARF, CFI; Windows COFF (`.obj`) | Bringing historical, homebrew or unusual ISAs to a real OS from a description you can read end to end |
| GNU as | C code per CPU inside binutils, then rebuild | ELF, COFF, Mach-O and more | Production toolchains in the GNU ecosystem |
| LLVM MC | TableGen plus substantial hand-written C++, then rebuild | ELF, COFF, Mach-O, wasm | Production toolchains for mainstream architectures |
| customasm | Declarative rules (Rust) | Dump formats such as binary, hexdump, intelhex | Homebrew CPUs targeting ROMs or emulators |
| fasmg | Instructions written as macros (`macro`, `calminstruction`); no rebuild | Binary, ELF, PE, COFF, Mach-O and others, each written as macros | x86 development, and output formats you define yourself |
| CGEN | Instruction semantics in Scheme | Generates parts of binutils | Embedded ports of GNU binutils/GDB |

- **A homebrew CPU gets an assembler the same day.** For an FPGA soft core or a teaching CPU that exists only on paper, transcribe the instruction table into a pattern file and you can assemble, and link ELF, right away.
- **The assembler and the translator are one tool.** Put text instead of bytes in the output field and the same mechanism translates between assembly languages.
- **Bundling is declared too.** How Hexagon pairs its duplexes and how Itanium chooses its templates live in C/C++ code in LLVM and binutils; in axx they are `.epic` and `.vliw` declarations.

For deep, optimized support of a particular mainstream CPU inside a large toolchain, GNU as and LLVM MC are the right choice. axx leads along a different axis: reaching any CPU quickly, from a description you can read end to end.

## Who this is for

- Anyone who wants a real, linkable ELF object out of an assembler for an old CPU or a homebrew one
- OS and bootloader hobbyists who need a toolchain for an unusual target
- Anyone who wants to translate or port between assembly languages with declarations alone
- People interested in what an assembler fundamentally is
- Anyone writing a pattern file for a large ISA with AI help: the format is declarative and mechanical, which suits it well (`axx_ai_pattern_guide_en.md` has the steps)

## Try it

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                                                   # builds caxx, paxx and axx
./axx patfile/z80.axx asmsrc/z80.s -v                  # Z80 listing
./axx patfile/x86_64.axx asmsrc/hello.s -o out.o       # x86_64 ELF object
./axx patfile/x86_64.axx asmsrc/hello_win.s -o out.obj --objfmt coff   # Windows COFF object
./axx patfile/8080toz80.axx asmsrc/hello8080.s -V      # 8080 -> Z80 translation
./bfsh/bf_x86_64_linux.sh run                          # draw the Mandelbrot set in Brainfuck
make faxx                                              # optional: build the Forth version with ccforth
sudo make install                                      # optional: install caxx, paxx, faxx and the man page
```

`bfsh/` has a script per CPU and OS (x86_64, AArch64, PowerPC64, MIPS, RISC-V, SPARC), so `mandelbrot.bf` runs under qemu as well.

## Documentation

| Topic | English | Japanese |
| --- | --- | --- |
| Technical manual (full reference) | `Technical_Manual.md` | `Technical_Manual_ja.md` |
| Introduction paper | `axx_introduction_paper_en.md` | `axx_introduction_paper.md` |
| ELF generalization | `elf_generalization_en.md` | `elf_generalization.md` |
| VLIW / EPIC generalization | `vliw_epic_generalization_en.md` | `vliw_epic_generalization.md` |
| Macro layer | `macro_en.md` | `MACRO.md` |
| Mini language | `mini_en.md` | `MINI.md` |
| Writing pattern files with AI | `axx_ai_pattern_guide_en.md` | `axx_ai_pattern_guide_ja.md` |
| Proof of the generality proposition | `axx_generality_proof_en.md` | `axx_generality_proof.md` |
| Proof of Turing completeness | `axx_turing_proof_en.md` | `axx_turing_proof_ja.md` |
| Denotational semantics | — | `axxsemantics` |
| Man page | `axx.1.gz` | — |

## Help it grow

Pattern files for ARM (A32/T32), RV32 and 32-bit PowerPC are open for contributors. With validation on real hardware or emulators, they are more than one person can comfortably take on alone. Come and widen the world that starts from one line, `RET :: 0xc3`.

---

*The table under "What you can check for yourself" was produced by building and running the current repository on December 4, 2026.*
