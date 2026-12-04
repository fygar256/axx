# axx — An assembler conceived in 1986, dormant for 38 years

## The 30-second version

axx aims to let you build an assembler for **any instruction set** from a single declarative text file — no C++, no Scheme, no code generation step.

```
RET :: 0xc3
```

That one line is a complete assembler for the x86_64 `RET` instruction. Stack up lines in the same shape (`instruction syntax :: error conditions :: output bytes`) and you get an assembler for anything from the Intel 4004 to x86_64 with AVX-512.

- GitHub: https://github.com/fygar256/axx
- Author: fygar256 (Taisuke Maekawa)
- License: MIT

## Why it exists

The idea, the name, and a prototype written in C already existed in 1986, when the author was a university student working part-time at Tokyo Denshi Sekkei. The original listing resurfaced 38 years later and was rewritten in Python and released in 2024.

That gap wasn't just dormancy — it doubled as a validation period. VLIW, EPIC, processors whose word size isn't 8 bits: all of these appeared during those 38 years, and the core idea still held up when it was finally implemented. axx supports all of them: the real Intel Itanium (IA-64), Qualcomm Hexagon and TI C6000 run from pattern-file declarations alone.

## What's actually been verified

Not marketing copy — things you can reproduce yourself in a few minutes.

**Three independent implementations agree byte-for-byte.** axx ships a Python implementation (`axx.py`, nicknamed Paxx, 14,806 lines), a C implementation (`caxx.c`, nicknamed Caxx, 25,720 lines) and a Forth implementation (`faxx.fs` and `faxxsrc/`, nicknamed Faxx, 16,440 lines). The bundled `test1` script assembles all one hundred and sixty bundled pattern/source pairs — from the 4004 to x86_64 to AArch64 to PowerPC64 to MIPS to SPARC to Hexagon to C6000 to Itanium to a Brainfuck virtual CPU — with Caxx and Paxx, 278 runs on each side, and `cmp`s the results: besides the `-b` images, the ELF32 and ELF64 objects, the DWARF, the listings, the text output and the diagnostics on standard error are compared too. `test2` compares the same pairs between Caxx and Faxx. Run it and you get `test all passed`. This isn't a claim; it's reproducible from a fresh clone.

**It produces real ELF objects.**

```sh
axx patfile/x86_64.axx asmsrc/hello.s -o out.o
file out.o
# => out.o: ELF 64-bit LSB relocatable, x86-64, version 1 (SYSV), not stripped
```

`-o` emits an ELF32/64 relocatable object for FreeBSD or Linux that you can hand straight to `ld`, with optional DWARF debug info. Eleven architectures have their relocation numbering built in, and any other `e_machine` works too — the pattern file declares the relocation types, the ELF class, RELA/REL, the header fields and the section attributes it needs. None of the comparable tools in this space do this (more on that below).

**VLIW and EPIC are declarations too.** How several instructions are packed into one word is written in the pattern file: `.vliw` gives the shape of the bundle, `EPIC::` the table from the kinds of the instructions to the template (with index sets such as `{1,5,7}` and slot reordering with `sort`), `.vliwlayout` scattered fields, and `!!&` with `.vliwsub` nested bundles. The real Itanium's full instruction set chooses its templates with 30 `EPIC::` lines and matches ia64-linux-gnu-as on all 7,393 bundles and 624 relocations checked. Hexagon duplexes (two sub-instructions packed into one word) are written `r0 = add(r0,#1) !!& r1 = memw(r2+#4)` and match llvm-mc on all 4,932 packets. [vliw_epic_generalization_en.md](vliw_epic_generalization_en.md) has the details.

**The grammar itself is free-form.** axx has no tokenizer; it matches character by character. That means it isn't limited to the conventional "mnemonic plus operands" shape — a register-transfer style instruction like `r1 = r2 + r3` is just as legal a pattern as `MOV A,B`. This isn't incidental: LLVM's assembler-generation machinery (TableGen/AsmMatcher) explicitly assumes mnemonic-led syntax, and had to be specially patched to handle Hexagon's mnemonic-less `r0 = r1` transfer syntax. axx never had that assumption baked in to begin with.

**A macro layer keeps large ISAs maintainable.** The full x86_64 pattern set (through AVX-512/EVEX) is 28,659 pattern lines written flat. The macro-based version is 6,531 — a quarter of the size — and expands back to an identical, byte-for-byte matching pattern set at load time. Runtime cost of matching against ~24,000 patterns is still sub-second in the C implementation (0.2 s to assemble `hello.s`).

**When an encoding can't be written as an expression, compute it.** The output field of a pattern is normally just data — `0x03,d` emits two bytes — but it can also be `.call f(d)`, which runs a function written in a small procedural language kept in the same pattern file:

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

It has assignment, `.if`/`.elif`, `.while`, `.for`, recursion, arrays, strings, and `.echo` for debugging, and it can read labels, the location counter and `.setsym` symbols through the assembler's own expression evaluator. `aarch64_logical_mini.axx` uses it for real: AArch64's logical-immediate encoding is a bitmask-to-`N:immr:imms` search that no fixed expression can express, and the whole instruction group fits in 86 pattern lines because of it. Both implementations run the language to the same spec, down to 256-bit wraparound. [MINI.md](MINI.md) / [mini_en.md](mini_en.md) are the reference.

## What's covered today

Bundled and working: **x86_64** (x86_64-v3: segment addressing, AVX/AVX2, BMI1/BMI2, x87, EVEX/AVX-512), **AArch64** (the A64 instruction set — data processing, branches, system, loads and stores, scalar floating point, Advanced SIMD, cryptography and the scalar extensions, plus SVE, SVE2, SME and SME2: the Z and P register files, predication, the whole SVE load/store family including gathers and scatters, the SVE2 widening and complex arithmetic, the SME ZA array and outer products, and the SME2 predicate-as-counter registers, ZT0 lookup table and multi-vector operations), **PowerPC64** (Power ISA v3.1 / POWER10, big- and little-endian: fixed point, branches with the extended mnemonics, floating point, decimal floating point, VMX, VSX, quad precision, MMA including the prefixed masked forms, and the prefixed instructions, with a nop inserted before one that would cross a 64-byte boundary; under `-o` the ELF relocations of the 64-bit PowerPC ABI — `REL24`, `REL14`, the `ADDR16` family for `@l` / `@ha` / `@high` / `@highest` ..., `D34` / `PCREL34` — so objects link with GNU ld), **MIPS** (MIPS I through MIPS64 Release 6, big- and little-endian, o32 and n64: the whole integer set with the Release 2 bit-field and byte-swap instructions, the privileged instructions, the FPU with paired single and COP1X, COP2, the extensions DSP, MSA, MT, VZ, EVA, MIPS-3D, SmartMIPS, MCU, XPA, CRC and GINV, and under Release 6 its re-encoded and new instructions (the compact branches, the PC-relative loads and `auipc`, the three-register multiply and divide, `cmp.cond.fmt` ...), the GNU pseudo-instructions that need no `$at` and the `%hi` / `%lo` / `%higher` / `%highest` / `%got` / `%call16` / TLS / `%pcrel` relocation modifiers — `mips.axx`, `mipsel.axx`, `mips64.axx`, `mips64el.axx` and the Release 6 `mipsr6.axx`, `mipsr6el.axx`, `mips64r6.axx`, `mips64r6el.axx`; the base set is checked byte-for-byte against GNU as, the extensions and Release 6 against llvm-mc; under `-o` o32 objects are ELF32 REL and n64 objects ELF64 RELA, and both link with GNU ld), **SPARC** (V7 / V8 / V9 and VIS 1-3 in one file, `sparc.axx`: the integer set, Bicc / BPcc / FBfcc / FBPfcc / BPr with the `,a` / `,pt` / `,pn` suffixes, Tcc, the conditional moves, every load and store including the alternate space forms and `casa` / `casxa`, every FPop with quad precision, the UltraSPARC Architecture 2005 / 2007 additions, the fused multiply-add, the privileged and hyperprivileged registers, the V8 coprocessor and the LEON extensions, the synthetic instructions such as `set` / `setx` / `mov` / `cmp`, and the `%hi` / `%lo` / `%hh` / `%hm` / `%h44` / `%m44` / `%l44` / GOT / TLS operand modifiers; checked byte-for-byte against llvm-mc, and the rows llvm-mc lacks against the architecture manuals; under `-o` ELF64 SPARCV9 objects that link with ld.lld — the bundled Brainfuck interpreter `bf_sparc.s` runs mandelbrot.bf under qemu-sparc64), **Qualcomm Hexagon** (V5 to V73 scalar instructions, not HVX: `!!` packets, parse bits, constant extenders, new-value, endloop and explicit duplexes with `!!&`; generated from the LLVM 19 instruction tables, every row checked against llvm-mc 19, and the ELF32 objects of `-o` link with ld.lld 19), **TI TMS320C6000** (the C674x 32-bit instructions of the C62x, C64x, C64x+, C67x and C67x+, the C64x+ compact 16-bit instructions with header-based fetch packets, execute packets, predicates and SPLOOP; checked against tic6x-elf-as 2.43.1, linked with tic6x-elf-ld), **Intel Itanium** (all IA-64 instructions: template bundles with stops inside a bundle, predicates, in/loc/out, gas operators such as `@gprel`, `data1` to `data8`; generated from the binutils 2.43.1 tables, every line checked against ia64-linux-gnu-as 2.43.1, and the ELF64 objects of `-o` link with ia64-linux-gnu-ld), **Motorola 6809 / 68000 / 6800**, **MOS 6502**, **Zilog Z80**, **Intel 8080 / 8051 / 8048 / 4004**, and **RISC-V** (RV64: the base set, M, A, F, D, Q, Zfh, C and its Zcb / Zcmp / Zcmt, the bit-manipulation and scalar cryptography groups, Zicond, the cache-block instructions, CSRs by name, the privileged and hypervisor instructions, and the vector extension 1.0 with its crypto and bit-manipulation parts, plus the GNU pseudo-instructions — `riscv64full.axx`, checked against LLVM's assembler; under `-o` the RISC-V relocations link with `ld -m elf64lriscv`. `riscv64.axx` is the small RV64I file that shows how the relocations are declared).

What AArch64 stops short of is SVE2.1, SME2.1 and the optional extensions the reference assembler used for validation does not accept either (FEAT_SME_F16F16, FEAT_SME_B16B16, FEAT_SME_LUTv2, FEAT_FAMINMAX).

ARM (A32/T32) doesn't have a pattern file yet (nor 32-bit PowerPC as an ELF32 target; the PowerPC64 file covers the 64-bit ABI). RISC-V has one for RV64 (not for RV32). That's not a design limitation — it's a labor constraint: the author doesn't currently have real hardware or emulators to validate against, and doing it solo is more than one person wants to take on. The pattern-file format itself is fully documented, and there's nothing architecture-specific stopping someone from writing one. The pattern layer proper is deliberately Turing-incomplete, which is what guarantees pattern matching terminates; where an encoding genuinely needs computation, the mini language above is the escape hatch, and it is invoked only from output fields that ask for it by name.

## How it compares

**customasm** (Rust, actively maintained) shares the same core idea — describe an ISA declaratively, get an assembler for it .  Its output formats (binary, hexdump, intelhex, and similar dump formats) stop short of anything like ELF; there's no relocatable-object output at all. If you're building a toy VM or an FPGA CPU, customasm is the better fit. If you need something that links into a real OS binary, axx is the one that does that.

**LLVM MC** is the production-grade backend actually used by clang and rustc, with object-format support (ELF, COFF, Mach-O, wasm) and target coverage that axx doesn't come close to. But TableGen alone rarely suffices for a real target — most non-trivial backends carry thousands of lines of hand-written C++ alongside the declarative description. If you need a mainstream architecture in production today, use LLVM. If you want a historical or unusual ISA running from a single file you can actually read end to end, that's axx's territory.

**CGEN** is a Scheme-based CPU description language used to generate parts of GNU binutils/GDB for a handful of embedded architectures. It describes instruction *semantics* (in an RTL-like form) rather than matching surface text patterns, which puts it in a different category from axx or customasm.

## Who this is for

- Anyone who wants a real, linkable ELF object out of an assembler for an old CPU (or a homebrew one)
- OS/bootloader hobbyists who need a toolchain component for an unusual target
- People interested in assembler design as a subject in its own right
- Anyone writing a pattern file for a large ISA — it's mechanical and declarative enough that AI-assisted generation works well for it

## Try it

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                              # builds caxx, paxx and axx in this directory
sudo make install                 # optional: caxx and paxx into /usr/local/bin, the man page into /usr/share/man/man1
./axx patfile/z80.axx asmsrc/z80.s -v              # assemble the Z80 sample, print the listing
./axx patfile/x86_64.axx asmsrc/hello.s -o out.o   # assemble x86_64 hello-world into an ELF object
./axx patfile/ppc64.axx asmsrc/hello_ppc64.s -o hello.o        # PowerPC64 BE hello-world
powerpc64-linux-gnu-ld hello.o -o hello                      # links with GNU ld
./axx patfile/sparc.axx asmsrc/bf_sparc.s -o bf.o --osabi FreeBSD   # SPARC V9 Brainfuck interpreter
ld.lld -o bf bf.o && qemu-sparc64-static ./bf mandelbrot.bf         # links with ld.lld, runs under qemu (bsd-user)
./bfsh/bf_riscv64_linux.sh run    # build the RISC-V Brainfuck interpreter and run mandelbrot.bf under qemu
```

`bfsh/` has one such script per CPU and OS (`bf_<CPU>_<OS>.sh`: x86_64, AArch64, PowerPC64, MIPS, RISC-V, SPARC); `run` builds and runs `mandelbrot.bf`, and Technical_Manual.md Appendix A.4 explains the options and which qemu each one uses.

A pattern file for ARM (A32/T32) doesn't exist yet. Getting there — including real hardware/emulator validation — is more than one person can reasonably do alone. If you're interested in taking it on, that's where help would matter most.

---

*Every verification claim in this document (byte-identical implementations, actual ELF object generation, the line-count comparison, the Itanium and Hexagon checks) was checked by cloning, building, and running the repository directly

