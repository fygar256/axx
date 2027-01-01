# axx — General Assembler

axx (**A**rbitrary e**X**tended **X** assembler) is a *general* assembler: the
assembler itself holds no knowledge of any instruction set. All
processor-specific knowledge lives in an external, declarative **pattern file**.
Writing a pattern file for a processor gives you an assembler for it.

## Quick start

```sh
git clone https://github.com/fygar256/axx.git
cd axx
make                            # builds caxx, paxx and axx in this directory
make faxx                       # optional: builds faxx (needs ccforth, see below)
sudo make install               # optional: caxx, paxx and faxx into /usr/local/bin,
                                # the man page into /usr/share/man/man1
```

`make all` builds caxx, paxx, axx and faxx together. `make install` installs `faxx` as well, so build it
first or drop that line. To build only the C implementation:

```sh
gcc caxx.c -o caxx -lm -lquadmath -O2   # -lm for the expression evaluator,
                                        # -lquadmath for the 128-bit float
                                        # conversion (strtoflt128)
```

The Forth implementation runs under gforth from the top of the repository,
with no build step, or is compiled into the executable `faxx` by
`build_ccforth.sh` (what `make faxx` runs):

```sh
gforth faxx.fs patfile/z80.axx asmsrc/z80.s -b out.bin
./build_ccforth.sh              # writes ./faxx; needs ccforth and a C compiler
```

`build_ccforth.sh` takes the output name as its argument (default `faxx`) and
reads `CCFORTH` (the ccforth to use), `CC`, `CFLAGS`, `MEMSIZE` (the Forth
memory in bytes, default 64 MB) and `KEEPC` (keep the generated C under that
name). ccforth is at <https://github.com/ncw/ccforth>.

Assemble:

```sh
./axx patfile/z80.axx asmsrc/z80.s -v            # listing to stdout
./axx patfile/z80.axx asmsrc/z80.s -b out.bin    # raw binary
./axx patfile/x86_64.axx asmsrc/hello.s -o out.o # ELF relocatable object
./axx patfile/8080toz80.axx asmsrc/hello8080.s -V > out.s  # translated text to stdout
```

`axx` is a copy of `axx.py` (the Python implementation) that `make` creates in
this directory. `make install` does not install `axx`, so with the installed
programs type `paxx` (Python), `caxx` (C) or `faxx` (Forth) instead. The `axx`
in the examples that follow can be read as any of them.

In the repository the pattern files for processor ISAs (and the translators)
live in `patfile/` and their assembly sources in `asmsrc/`; the pattern files
that test the features of axx live in `testpat/`; `testsrc/` holds their
sources and the error, edge and relocation tests (`*_err.s`, `*_edge.s`,
`*_reloc*.s`) of the ISA pattern files. The examples further down write the bare file names for
readability; running them on a fresh clone needs the directory in front, as
above.

## Three implementations

| Language | File | Nickname | Role |
|---|---|---|---|
| Python | `axx.py` | Paxx | Reference implementation; new features land here first |
| C | `caxx.c` | Caxx | Much faster (the x86_64 hello world in about 0.1 s against several seconds for Paxx) |
| Forth | `faxx.fs`, `faxxsrc/` | Faxx | Written from `axx.py`; runs under gforth, or as an executable built with ccforth (about 0.2 s for the same hello world) |

All three are intended to produce **byte-identical output** for the same input.
The bundled pattern files, test sources and the `test1` script exist to check
exactly that for Paxx and Caxx: `test1` assembles all two hundred and
seventy-nine bundled pattern/source pairs with both and `cmp`s the results, four
hundred and nine runs on each side. Besides the `-b` images it compares the translated
text of `-V` (the `.textmode` pairs, `exprmiss.axx`, `regress.axx`), the `.echo`
lines written to standard error (`echo.axx`, `ministr.axx`), the diagnostics of
the `_err.s` files and of the regression tests, the ELF objects of the
relocation tests and the `--elfdesc` output. The sixteen core pairs are run
under `-o`, `-m 3 -f 32 -o`, `-g -o`, `-v` and `-V` as well, so the ELF32 and
ELF64 objects, the DWARF, the listing and the text output are compared too, for
four hundred and forty-six comparisons in all. Appendix B lists them.

Faxx is not run by `test1`. Where this manual says "both implementations" it
means Paxx and Caxx, the pair `test1` checks; Faxx follows the same rules,
since it was written from `axx.py`, and section 2.4 lists where it differs.

**Contents**

1. [Scope: what axx can and cannot do](#1-scope-what-axx-can-and-cannot-do)
2. [Command line](#2-command-line)
3. [Pattern file reference](#3-pattern-file-reference)
4. [VLIW and EPIC processors](#4-vliw-and-epic-processors)
5. [Assembly source reference](#5-assembly-source-reference)
6. [Expressions and operators](#6-expressions-and-operators)
7. [Macro layer](#7-macro-layer)
8. [Object output, export and import](#8-object-output-export-and-import)
9. [Errors](#9-errors)
10. [Design notes and background](#10-design-notes-and-background)

Appendices: [A. Examples](#appendix-a-examples) ·
[B. Bundled pattern files](#appendix-b-bundled-pattern-files) ·
[C. Related resources](#appendix-c-related-resources) ·
[D. Roadmap](#appendix-d-roadmap) ·
[E. Project notes](#appendix-e-project-notes)

---

## 1. Scope: what axx can and cannot do

Read this section first. The rest of the document assumes you know where the
boundary is.

### 1.1 The model

Every pattern in a pattern file has this shape:

```
instruction :: error_patterns :: binary_list
```

- `instruction` — the syntax to match against an assembly line. Mandatory.
- `error_patterns` — conditions that make the line an error. Optional.
- `binary_list` — the bytes to emit. Mandatory.

Example (x86_64):

```
RET :: 0xc3
```

That is the whole model. The claim axx makes rests on two separate legs, and
they have different reach:

### 1.2 Leg one: instruction syntax — very wide

An `instruction` is any combination of

- string literals (uppercase letters, digits, symbols),
- symbols replaceable by integer values,
- integer expressions,
- integer factors,
- floating-point expressions.

This is enough to express the *surface syntax* of essentially any imperative
assembly language, and it is not restricted to conventional mnemonic-plus-
operand forms. `r1 = r2 + r3` is a legal instruction pattern, which makes axx
usable as a general binary generator rather than only as an assembler.

### 1.3 Leg two: binary generation — deliberately narrower

`binary_list` has only five control structures: assignment, the ternary
operator, the `;` modifier, alignment, and `@@[]`. This is **not** a universal
encoder. The practical condition is:

> axx can assemble a processor whose instructions map **one-to-one** onto
> machine code.

Two consequences follow, and both are design decisions rather than oversights:

**The pattern notation itself is Turing-incomplete.** This guarantees that
pattern *matching* terminates. An encoding that needs unbounded computation
cannot be written in `binary_list` alone.

**Unbounded computation is available, but only by asking for it.** A
`binary_list` element may be `.call name(...)`, which runs a function written in
the **mini language** of [section 3.15](#315-mini-language-func--call) — loops,
recursion, conditionals and arrays, and therefore Turing complete. Matching
still terminates; only the encoding step can compute without a fixed bound, and
it is bounded in practice by the step, depth and output caps in section 3.15.
(The macro layer in section 7 is a third, earlier stage and is likewise not
restricted.)

**Some real architectures fall outside the model.** Not because their syntax
cannot be written down, but because their encoding cannot be produced by
`binary_list`:

| Processor | Why it is out of scope |
|---|---|
| Mill CPU | Belt architecture: operand references depend on execution history |
| ZISC | Has no instructions at all |
| Thinking Machines | Massively parallel; no per-instruction encoding to target |

Quantum computers and LISP machines are also out of scope; what they run is
not an imperative assembly language.

EPIC and VLIW machines have meta-level structure in their machine code that the
basic model does not cover, and are handled by a later extension — see
[section 4](#4-vliw-and-epic-processors).

The "one-to-one" condition above, restated generally as a property of the ISA,
is the condition of
[section 1.7](#17-the-generality-thesis-any-processor-whose-isa-is-a-one-to-one-finite-static-transformation)
that the mapping is *one-to-one and a finite static transformation*.

### 1.4 Where axx sits relative to other tools

axx operates at a **lower level of abstraction** than LLVM, CGen or customasm.
It is not a "general-purpose assembler" in the sense of being widely usable
out of the box; it is a "general assembler" in the sense of having one common
mechanism underneath every target.

fasmg sits close to axx in that its core holds no knowledge of instructions and
takes it from external text. The difference is in how that text is written:
fasmg expresses both instructions and output formats as macro procedures, while
axx writes the correspondence between syntax and encoding as a table of
patterns, and ELF as declarations.

It does not do the optimizations a hand-written assembler for a specific chip
would do. It does have a full macro layer (section 7).

Structured assembly (constructs such as `IF` / `WHILE` / `REPEAT`) can be
lowered into imperative assembly by a pattern file. With `.textmode` (3.18) and
the mini language (3.15), the pattern file itself becomes a "structured
assembly to imperative assembly" translator, and its output is assembled with
the ISA's pattern file. The bundled `structx64.axx` does this for x86_64 (3.18,
"Example: structured assembly to imperative assembly"). A translator that lowers
functional assembly constructs is not bundled yet.

Because the pattern file and the source file are separate, one source can be
assembled for a different processor by swapping the pattern file, and a common
source language can target several processors. Whether that is *useful* depends
entirely on how much work you are willing to put into the pattern files.

### 1.5 Practical note on writing pattern files

Writing a pattern file for a large ISA is a long job, but a finished one is
done for good and is reusable. The format is declarative and mechanical, which
makes it a reasonable target for AI-assisted generation — for a small ISA you
can have a model produce the pattern file and have a working assembler quickly.

If a pattern proves hard to express, the fallback is always available: pass
only the operands that really need evaluating, and write the rest as string
literals. Parts of an ISA that resist structure can simply be enumerated.

The execution platform is not significant. `chr(13)` at the end of DOS lines is
ignored, Paxx runs anywhere Python 3 runs, and Faxx anywhere gforth runs.

### 1.6 Implementation limits

Section 1.3 describes the scope of the model. This section collects the concrete
limits imposed by the code of the implementations (`axx.py` and `caxx.c`;
`faxxsrc/` has the same limits, apart from the expression nesting depth noted
in section 2.4). Ordinary von Neumann processors rarely come near any of them.

**What cannot be assembled**

| Target | Reason (where it comes from in the code) |
|---|---|
| Machines whose minimum addressable unit is wider than 64 bits | The `.bits` word width is limited to 1–64 (`bits()` in Paxx and the `.bits` handling in Caxx both require `1..64`). An instruction may span several words, so this limits the addressable unit, not the instruction length |
| Non-binary machines (e.g. the ternary Setun) | Output is written as binary integers, each word masked with `(1 << bts) - 1` (`_store()` / `flush()`). There is no way to represent trits or other non-binary values. Decimal machines that store digits in binary (BCD) are handled without trouble |
| Machines whose encoding depends on execution history (e.g. the Mill CPU) | Pattern matching fixes the binary for each line statically. Operand references that depend on run-time state cannot be expressed in principle |

**Minor limits**

- At most 20 optional parts `[[ ]]` per pattern and 65,536 combinations tried
  per line (Paxx's `_MAX_OPT_GROUPS` and `_MAX_COMBINATIONS`, Caxx's
  `MAX_OPT_GROUPS` and `MAX_COMBINATIONS`). Section 3.8 has what happens past them.
- The `.vliw` NOP value and the `slots=` masks may be up to the 8192-bit
  bundle limit when written as plain numbers, and up to the 256 bits of an
  expression's integer when written as expressions (section 4.1; the NOP used to
  be truncated to 64 bits).
- Integers in expressions and in the mini language wrap at 256 bits (`_MINI_BITS = 256`;
  `uint256_t` in Caxx). Since output can be split across several words, this is rarely a
  practical issue.
- Expressions nest at most 500 levels deep (parentheses, unary `-` `~` `@`, and the
  ternary `?:`; `_EXPR_MAX_DEPTH` in Paxx, `EXPR_MAX_DEPTH` in Caxx). Beyond that,
  `expression nesting too deep.` is reported and that part reads as 0.
- Floating-point conversion (`enfloat()`) supports IEEE 754 formats only (half through
  quadruple precision). IBM hexadecimal floating point and VAX formats cannot be emitted
  by the built-in directives. This is a limit on data definitions, not on instructions.

### 1.7 The generality thesis: any processor whose ISA is a one-to-one finite static transformation

The condition of section 1.3, that instructions map one-to-one onto machine
code, can be stated in a general form:

> **Thesis.** If an ISA has an imperative assembly language and the mapping
> from its assembly to machine code is **one-to-one** and a **finite static
> transformation** —
> call such an ISA a **generic processor ISA** — then axx can process the
> assembly of that processor, whichever processor it is. Write a pattern file
> that describes the ISA, and you have an assembler for that processor.

#### 1.7.1 Definitions

An **imperative assembly language** is one whose source is a sequence of lines
(instructions, directives, labels), each instruction line standing for a piece
of machine code. It need not be mnemonic-plus-operands; assignment forms such
as `r1 = r2 + r3` are fine (section 1.2).

The mapping from assembly to machine code is **one-to-one** when each
instruction line corresponds to exactly one piece of machine code (a sequence
of words) and each piece comes from exactly one instruction line. A line is
not expanded into a sequence of several instructions as a structured construct
would be, and several lines do not combine into one piece of machine code. Structured
constructs are lowered into a sequence of imperative lines by a translator in
the stage before (`structx64.axx`, 3.18) and passed on from there.

The mapping from assembly to machine code is a **finite static
transformation** when it is both of the following.

**Static** — the encoding of each instruction line is decided by information
known at assembly time:

- the text of the line (and the values and spellings captured from it),
- the declarations in the pattern file (symbols, sets, `.check`, `.map`, `.sub`
  and so on),
- the values of labels and `.equ`, and the location counters `$` / `$$`.

It does not depend on the state of the running program (register contents,
execution history, the sequence of instructions executed so far).

**Finite** — all three of these are finite:

1. **The number of instruction forms.** The ways of writing instructions can be
   covered by finitely many forms. Operand values may be infinitely many, as
   long as the forms are finite (the values are taken by the captures `!`,
   `!P`, `!F` and so on). When there are many forms, the macro layer
   (section 7), sets and subtables can generate them.
2. **The length of the output.** Each instruction line emits a finite sequence
   of words. Each word is binary, 1 to 64 bits wide (`.bits`, section 1.6).
   An instruction may span several words, so the instruction length itself
   has no upper bound.
3. **The encoding computation.** The computation that turns the captured
   values, label values and location counter into words finishes in a finite
   number of steps (that is, it is a computable function).

VLIW and EPIC machines, which bundle several instructions, are also generic
processor ISAs when they meet the same conditions with the bundle as the unit
(section 4).

#### 1.7.2 Why axx can process them — the correspondence with the implementation

Each item of the definition corresponds directly to a mechanism in axx.

| Condition of one-to-one and a finite static transformation | The axx mechanism that handles it |
|---|---|
| Each line corresponds to one piece of machine code | One pattern is chosen per line, and its `binary_list` is emitted as one sequence of words |
| Finitely many instruction forms | One form is one pattern line, `instruction :: error_patterns :: binary_list`. Matching is character by character, so the pattern decides how the syntax is split (section 3.3) |
| Several forms may match the same line | Every matching pattern gets the specificity score `(n_expr, -n_lit, n_sym)` and the smallest wins, independent of the order of writing (section 3.2) |
| Ranges and constraints on operand values | Conditions in `error_patterns`; register-class constraints with `.check`, `.map` and sets (sections 3.4, 3.7) |
| Encodings an expression can write | Expressions in `binary_list` (bit operations, `@`, `'`, `*(x,y)` and so on; section 6) |
| Encodings that are awkward as expressions | The mini language called with `.call`. It has loops, recursion and arrays and is Turing complete, so any computable encoding can be written there (section 3.15) |
| Encodings that depend on label values | Pass 1 relaxation iterates until every label address equals that of the previous iteration (including forward references of variable-length instructions) |
| Output as a sequence of words | `.bits` sets a word width of 1–64 bits; `-b` writes a raw binary, `-o` an ELF object (section 3.7.7) |

In the implementation, Paxx's `Assembler.lineassemble2()` (`lineassemble2_impl()`
in Caxx) matches every candidate pattern against a line, evaluates the
`error_patterns` of the best one, and then turns its `binary_list` into words.
That is exactly a function from "the text of the line, the declarations and
the label environment" to "a finite sequence of words", the same shape as the
definition of a one-to-one finite static transformation. The dependence on labels is
solved by the relaxation loop in `Assembler.run()`, which treats the layout as
converged once it equals that of the previous iteration.

So for a generic processor ISA, you get an assembler for the processor by

1. transcribing each instruction form as a pattern line,
2. writing ranges and constraints with `error_patterns`, `.check` and the like,
3. writing the encoding as an expression, or as a mini-language function when
   needed.

The procedure does not depend on the kind of ISA. The bundled pattern files
(appendix B), which run everything from the 4-bit 4004 to x86\_64 (through
AVX-512), AArch64 (through SVE/SME2), Power ISA v3.1, all of RISC-V RV64, MIPS,
SPARC and Itanium-style EPIC, are concrete instances of the thesis.

The same holds when the output is text. If rewriting one assembly language
into another is one-to-one and a finite static transformation, writing string templates in
`binary_list` and declaring `.textmode` gives that translator (section 3.18).

Section 14.1 of `axxsemantics.md` (in Japanese) restates the thesis in terms
of the meaning function and sketches how the pattern file is constructed.

#### 1.7.3 A checklist

Whether an ISA fits the definition can be checked with these questions:

- Can each instruction line be made to correspond to exactly one piece of
  machine code?
- Can the ways of writing instructions be listed as a table of finitely many
  forms?
- Can the machine code of each instruction be decided from the text of that
  instruction and the label values alone?
- Can the encoding procedure be written as an algorithm that finishes?
- Can the output be represented as a sequence of binary words of 64 bits or
  less?

If the answer to every question is yes, the ISA is a generic processor ISA and
axx handles it. The machines in the tables of sections 1.3 and 1.6 (the Mill
CPU, ZISC, Thinking Machines, the ternary Setun and so on) can be understood as
those for which one of these questions does not apply. The Mill CPU, for
example, resolves operand references by execution history, so it is not
"static", and the Setun's output is not binary words. Quantum computers and
LISP machines lie outside the premise of an imperative assembly language.

As practical limits, one `.call` of the mini language may run at most
4,000,000 statements, nest calls 128 deep, emit 1,048,576 words and hold arrays
of 1,048,576 elements (section 3.15). Encoding an ordinary instruction takes
far less computation than that.

---

## 2. Command line

### 2.1 Synopsis

```
axx [-h] [--osabi ELF_OSABI] [-b OUTFILE] [-e EXPORT_TSV]
    [-E EXPORT_ELF_TSV] [-i IMPORT_TSV] [-o OBJ_FILE] [--objfmt {elf,coff}] [-f {32,64}]
    [-m MACHINE] [-v] [-V] [-d] [-g] [--no-macro] [-P [FILE]] [-p [FILE]]
    [--elfdesc] patternfile [sourcefile]
```

| Argument | Meaning |
|---|---|
| `patternfile` | Pattern definition file (`.axx`). Required. |
| `sourcefile` | Assembly source (`.s`). Omit to read from stdin (prompt mode). Naming it `stdin` reads all of standard input as the source file first (line ends, bytes that are not UTF-8 and the base directory of `.include` are treated as for a file; the base is the working directory). |

| Option | Meaning |
|---|---|
| `-b OUTFILE` | Write raw binary |
| `-o OBJ_FILE` | Write a relocatable object: ELF by default (class selected by `-f`), COFF with `--objfmt coff` |
| `--objfmt {elf,coff}` | Format of `-o`. Default `elf`; `coff` writes a Windows `.obj` (section 2.2.1) |
| `-f {32,64}` | ELF class for `-o`. Default: the pattern file's `.elf class=`, else the machine's conventional class (section 3.7.7) |
| `-m MACHINE` | ELF `e_machine` value. Default: the pattern file's `.elf machine=`, else 62 (`EM_X86_64`). A number outside the built-in table is accepted too (section 3.7.7) |
| `--osabi ELF_OSABI` | ELF OSABI. Default Linux; FreeBSD/Linux, case-insensitive |
| `-e EXPORT_TSV` | Export labels to TSV (plain format) |
| `-E EXPORT_ELF_TSV` | Export labels to TSV (with ELF section flags) |
| `-i IMPORT_TSV` | Import labels from TSV |
| `-v`, `--verbose` | Print assembly listing to stdout (default: silent) |
| `-V`, `--text-output` | Print the text built from string templates (section 3.5.2) plain to stdout (default: silent). This is what you use to translate a source with `.textmode` (section 3.18); under `.textmode` it writes the same bytes as `-b`, the words of `.emit` included |
| `-d`, `--debug` | Debug output: forward-ref fallback, relaxation log |
| `-g`, `--gen-debug` | Emit DWARF (`.debug_info`/`.debug_abbrev`/`.debug_line`). Requires `-o` (written for ELF32 and ELF64 alike) |
| `--no-macro` | Disable the macro layer on both the source and pattern side |
| `-P [FILE]` | Macro-expand the source and write it out without assembling |
| `-p [FILE]` | Macro-expand the pattern file and write it out without assembling |
| `--elfdesc` | Print the effective ELF machine description (the built-in table plus the pattern file's declarations) as pattern-file declarations to stdout, and stop without assembling (section 3.7.9) |
| `-h`, `--help` | Usage |

If no output option is given, nothing is written; `-v` is what makes the run
visible. Use `-V` when you want only the translated text of the string
templates, plain.

### 2.2 ELF output

`-o` produces a relocatable object and works on FreeBSD and Linux. It is not
limited to x86_64. `-m` accepts the architectures axx has built-in relocation
numbering for:

| Value | Machine | Value | Machine |
|---|---|---|---|
| 3 | i386 | 43 | SPARCV9 |
| 4 | M68K | 62 | x86-64 (default) |
| 20 | PowerPC | 183 | AArch64 |
| 21 | PowerPC64 | 243 | RISC-V |
| 22 | s390x | | |
| 40 | ARM | | |
| 42 | SuperH | | |

An `e_machine` number outside this table may be given to `-m` as well. The
relocation types, the ELF class, RELA/REL and the header fields then come from
the pattern file's ELF description (section 3.7.7); with no declarations, a
reference whose type cannot be determined gets no relocation entry, rather than
a guessed type number. With no `-m` at all, the pattern file's `.elf machine=` is
the target, and failing that 62 (x86-64).

There is no limit on the number of sections. When a section's index is
`SHN_LORESERVE` (0xff00) or above, `e_shnum` / `e_shstrndx` go in section header 0
as ELF specifies, and the symbols' section indices go in a `.symtab_shndx`
(`SHT_SYMTAB_SHNDX`) section.

The table above is itself made only of things a pattern file can declare: the
code that writes the ELF has no branch on the machine number. The whole
description can also be written in the pattern file, with no table at all
(`.elf builtin=0`, section 3.7.9).

`-f` selects ELF32 or ELF64 independently of `-m`. Without it the class comes
from the pattern file's `.elf class=`, and failing that from the conventional
class of the machine (ELF32 for the 32-bit machines, ELF64 for the 64-bit ones
and for a machine outside the table). A combination that is not conventional for
the chosen machine (for example `-m 62 -f 32`, the real x32 ABI layout) is
honored, with a warning.

#### 2.2.1 COFF output (Windows `.obj`)

With `--objfmt coff`, `-o` writes a COFF object instead of ELF, ready for `link.exe`, `lld-link`
or MinGW `ld`. Without it the output is ELF as before.

```
axx patfile/x86_64.axx asmsrc/hello_win.s -o hello_win.obj --objfmt coff
lld-link /subsystem:console /entry:mainCRTStartup hello_win.obj kernel32.lib
```

The machine number, the relocation types and the attributes of sections and symbols are declared in the
pattern file with `.coff`, `.cofftype`, `.coffsection` and `.coffsymbol` (section 3.7.13). The core holds no per-machine table, so declarations are enough for
any machine. The bundled `x86_64.axx`, `x86_64m.axx` and `aarch64.axx` already declare them and give
COFF as they are; the instruction lines are the ones used for ELF. Since a COFF relocation has no
addend field, the addend is stored in the instruction or data field.

| Type name | COFF type declared by `x86_64.axx` |
|---|---|
| `abs64` | `IMAGE_REL_AMD64_ADDR64` |
| `abs32`, `abs32s` | `IMAGE_REL_AMD64_ADDR32` |
| `pc32`, `plt32` | `IMAGE_REL_AMD64_REL32` |
| `imgrel32` | `IMAGE_REL_AMD64_ADDR32NB` (address from the image base) |
| `secrel32` | `IMAGE_REL_AMD64_SECREL` |
| `secidx` | `IMAGE_REL_AMD64_SECTION` |

The last three names exist only for COFF and are written as `dd func@imgrel32`; with them the
`.pdata` / `.xdata` unwind tables can be written in the source.

- **A pattern file without `.coff machine=` is an error**, and no file is written.
- **A reference whose type has no `.cofftype` is an error** (a one-byte `db ext`, `@gotpcrel`, an AArch64
  branch with an addend such as `bl ext+8`), and no file is written.
- **Sections.** Attributes follow the same rules as ELF, `.elfsection` declarations included
  (section 3.7.7). Undeclared alignment is 16, except 4 for `.pdata`, `.xdata` and `.idata`, 8 for
  `.CRT$`, and 1 for `.drectve` and `.debug`. COFF allows at most 8192.
- **Symbols.** `.global`, `.extern`, `.weak`, `.comm` and `.type name::func` take effect. COFF has
  no field for `.size` or visibility. `.coff aligncomm=1` writes the alignment of `.comm` as a linker
  option; otherwise the linker derives it from the size. `.coff prefix=_` adds the leading `_` of i386
  C names, and `.coffsymbol name name=...` gives C++ names.
- **COMDAT** comes from `comdat=` / `assoc=` of `.coffsection`, or from `.elfgroup` with `flags=1`.
- **`-g` and `.cfi_*`** write DWARF and `.eh_frame`. `.cfi_*` is an error on machines where the linker
  shortens code.
- The time stamp is 0 unless `.coff time=` is given, so the same input always gives the same file.

All three implementations (`axx.py`, `caxx` and `faxx`) support this and write the same bytes
(`./testcoff` checks it). `coff_generalization_en.md` explains how it works, with examples.

### 2.3 Differences in the C version

`caxx` takes the same option names as `axx.py`, except:

- Of the `-d` / `--debug` output, the Python exceptions caught while matching or
  in the forward-reference fallback, with their tracebacks, come from `axx.py`
  only (`caxx` has no exceptions). The other lines (the relaxation converging,
  relocations left out, ...) are the same in both.
- Because the filename after `-P` may be omitted, `caxx` treats the next
  argument as the output file only when both the pattern file and the source
  file have already been given: `caxx pat.axx src.s -P out.s`. `-p` follows the
  same rule.
- A command-line mistake (an unknown option, a missing or invalid value, an
  extra argument) stops both with exit status 2, but the wording and the usage
  text differ: `axx.py` uses the format of Python's argparse, `caxx` its own.
  The `-h` help text differs too.
- When a diagnostic quotes non-ASCII UTF-8 text, `axx.py` escapes the
  characters Python's `repr()` does not print (spaces such as U+00A0 become
  `\xa0`), where `caxx` writes the bytes as they are. Where and how many
  diagnostics appear is the same.
- The characters used internally to split VLIW bundles differ: `caxx` uses the
  single bytes 0xFE / 0xFF, `axx.py` U+0092 / U+0093. Writing those characters
  in a source (Latin-1 `þ` `ÿ`, or the C1 controls) makes each implementation
  mistake them for a separator in a different place. UTF-8 sources never
  contain the bytes 0xFE / 0xFF.

### 2.4 Differences in the Forth version

`faxx` (and `gforth faxx.fs`) takes the same arguments as `axx.py`. Where the
C version differs from `axx.py` in section 2.3, Faxx sides as follows:

- `-d` / `--debug`: like `caxx`, there are no Python exceptions or tracebacks;
  the other lines are the same.
- Command-line mistakes: like `axx.py`, the messages have the form of Python's
  argparse and the exit status is 2. `-h` prints the help text of `axx.py`; the
  indentation of a few lines differs.
- Non-ASCII UTF-8 text quoted in a diagnostic: like `caxx`, the bytes are
  written as they are.
- The VLIW bundle separators: like `caxx`, the single bytes 0xFE / 0xFF.
- The expression nesting limit of section 1.6 is 1,000 in Faxx
  (`EXPR-MAX-DEPTH` in `faxxsrc/expr.fs`), so a chain of 501 to 1,000 unary
  `-` that the other two refuse with `expression nesting too deep.` is accepted.
- Faxx keeps one cell per output word, so the output it can build is at most
  134,217,728 words (128 MiB with 8-bit words). An output above that but not
  above 1 GiB (words after `.org 0x10000000`, for one) stops with `output too
  large`. An output above 1 GiB is the `output size ... exceeds maximum` error,
  as in the other two.
- The mini language keeps its values in a 128 MiB area for each `.call` and
  does not reclaim them, so a loop that makes values for long enough runs out of
  it before the limit of 4,000,000 statements. Faxx then reports *mini language
  ran out of its value memory (134217728 bytes); assuming a runaway loop* where
  the other two report *mini language ran more than 4000000 statements*.
- `-P` / `-p` with a file name, and the other rules of section 2.3 that are not
  listed here, are the same in all three.

`faxx.fs` reads its parts with paths relative to the working directory
(`faxxsrc/load.fs`), so under gforth run it from the top of the repository.
The executable built by `build_ccforth.sh` has no such restriction. Under
gforth the x86_64 hello world takes a few seconds, about as long as Paxx; the
ccforth build takes about 0.2 s, close to Caxx.

### 2.5 Prompt mode

With no source file, axx reads assembly lines from the terminal at a `>>`
prompt. `?` displays the label table. The macro layer is bypassed in this mode.
VLIW bundles may be split over several lines as in a file (section 4.4).

---

## 3. Pattern file reference

### 3.1 Structure

A pattern file is a processor description file. It is a small ISA description
language (ISADL) — a metalanguage for the relationship between assembly text
and machine code.

```
instruction :: error_patterns :: binary_list
instruction :: error_patterns :: binary_list
:
```

The three fields are separated by `::`. `error_patterns` may be empty, but if
you omit it entirely the line has only one `::`, which is the two-field form.

**Two kinds of line.** A line with `::` outside a string is a **pattern line**; a line
without one that starts with `.name` is a **directive**. `::` has no other meaning. An
instruction that starts with `.`, such as `.SET NOREORDER :: 0`, therefore is a pattern line,
because it has `::`.

```
instruction :: [error_patterns ::] binary_list [:: index]     /* pattern line */
.name [target] [= value] [attribute=value ...] [=> expression]     /* directive */
```

Every directive has this one shape. `=` gives the target a value, `attribute=value` is a named
value whose order does not matter, and `=>` maps what is on its left to the expression on its
right. Names are case-insensitive. An unknown name, a `.set` without `=`, an operand after
`.eol` and the like are errors with the file name and the line number. The whole grammar is in
[GRAMMAR_en.md](GRAMMAR_en.md).

**Comments.** There are two forms.

- `/* ... */` runs to `*/`. It may stand in the middle of a line and may span lines. It does
  not nest. A file that ends before the `*/` gives a warning.
- `//` at the start of a line (blanks may precede it) runs to the end of the line. A `//` in
  the middle of a line is the division operator, not a comment. The macro layer does not read
  such a line either.

**Inside strings.** Inside `"..."`, `/*` does not open a comment and `::` does
not separate fields. `.set msg = "a::b"`, `.error 3 = "x /* y"`,
`.call f("p::q")` and the mini language's `u = "/* r */"` all give the string
as written. A `"` opens a string only when a closing `"` follows on the same
line; an unclosed `"`, `\"` and the character constant `'"'` are read as plain
characters, so a `"` written in the `instruction` field never turns the rest of
the line into a string.

**The old notation.** The notation used until 2026-12-27 (`.setsym::name::value`, `!!x`,
`!S{{table}}x`, `!!!` and so on) is not read; it is an error that shows the new spelling. The
bundled `axxconv.py` rewrites an old pattern file (`axxconv.py old.axx > new.axx`, or
`axxconv.py -i file...` in place).

```
 error - my.axx:3: '.setsym::' is the old notation; write '.set NAME = VALUE'.
```

**Line continuation.** A line whose last character before the line end is `\`
is joined to the next line, without the `\` (the same rule as for sources,
chapter 5). A long `binary_list` can be folded by putting a `\` there. The
blanks at the start of the next line become part of the text too, so when
folding in the middle of an expression, do not indent the next line. A line
folded without the `\` is warned about as a line with no `::`. A line that
ends in an even number of `\` (`\\`) is not a continuation.

### 3.2 Pattern order does not matter

Directive definitions **are** order-dependent — a later `.set` overrides an
earlier one, and `.check` applies from where it appears. **Patterns are not.**
To make the directives order-independent as well, write `.unordered` in the
pattern file ([3.19](#319-unordered--order-independent-directives)).

axx does not stop at the first pattern that matches. It tries every pattern,
scores each successful match, and emits the best one. The score is the tuple

```
(n_expr, -n_lit, n_sym)
```

where `n_expr` counts `!`-prefixed expression captures, `n_lit` counts literal
characters matched, and `n_sym` counts symbol captures. The **smallest** tuple
wins, which reads as:

1. Fewest expression captures.
2. On a tie, the most literal characters matched.
3. On a tie, the fewest symbol captures.

In other words the most specific pattern wins, whatever order it sits in. Given

```
MOV A,!d :: 0xAA,d
MOV A,B  :: 0xBB
```

`mov a,b` emits `0xBB` and `mov a,5` emits `0xAA 0x05`, and swapping the two
lines changes nothing.

This removes the bookkeeping that table-driven assemblers usually demand —
there is no need to hand-sort an instruction table so that special forms
precede general ones. It matters most in a large pattern file, where the
special cases are far from the general rule they override.

**Which lines are tried.** The implementations do not try every pattern on
every line: they try only the lines whose leading run of capitals (normally the
mnemonic) matches the head of the source line. When `instruction` begins with
`[...]` (not `[[`), the run of capitals after the first `]` is used instead
(the TI C6000 predicate `[a1] add ...`, section 4.10). Likewise, when it
begins with `(...)`, the run of capitals after the first `)` is used (the
Itanium predicate `(p6) add ...`, section 4.11). This never changes the
result. A line whose `instruction` does not begin with a capital (one that
begins with `!e`, a lowercase variable or `[[ ]]`) is tried on every line, so a
pattern file with thousands of such lines is slow.

### 3.3 Case and variables

In the `instruction` field:

| Written as | Meaning |
|---|---|
| Uppercase letters, digits, symbols, escaped characters | Character constants. Uppercase matches both cases in the source. |
| lowercase name | Value of the **symbol** at that position |
| `!x` | Value of the **integer expression** at that position |
| `!Px` | Value of the **integer factor** at that position |
| `!Fx` | IEEE-754 bit pattern of a **32-bit** float expression |
| `!Dx` | IEEE-754 bit pattern of a **64-bit** float expression |
| `!Qx` | IEEE-754 bit pattern of a **128-bit** float expression |
| `!Lx` | Value of an **integer expression**, exactly as `!x`; the only difference is that in text replacement mode a label defined nowhere in the source is not an error (section 3.18) |
| `!Ex` | Value of an **enumerated operand list** declared with `.enum` (section 3.7.1) |
| `!Y[x]z` | Reads one item name of the **set** `x` (section 3.6.2) and binds its **index** to the variable `z` (section 3.6.3) |
| `!S[name]x` | Value of the matching entry of the **sub table** `name` declared with `.sub` (section 3.7.2) |

Not only `!L`: **whichever form captures a variable**, the variable remembers the
**text as written in the source** along with its value. That text can be taken
out as a string by the text template `{{.exp(x)}}` (section 3.18) and by `.exp(x)`
in the mini language (section 3.15). A lowercase
variable gives the name of the symbol that matched (`b`, `cx`), `!x` the
expression read (`1+2*3`), `!E` the whole list (`a0-a2`); the table in section
3.18, "Every capture remembers its text", lists every form.

Captured values are referenced from `error_patterns` and `binary_list` by the
bare name — the `!` prefix is not repeated there. Every variable is reset to 0
for each pattern line, so an unmatched optional operand reads as 0.

**No expression or factor, no match.** The expression captures `!x`, `!Lx`,
`!Fx`, `!Dx` and `!Qx` and the factor capture `!Px` do not match when there is
no expression or factor at that position. That covers the empty case (`ld a,`
against `LD A,!n`) and also an expression with a factor missing inside it —
`1+`, `-`, `~`, `()`, `( )`. The value is never read as 0 to make the pattern
match. A line that fails this way takes another pattern if one matches, and
otherwise is a *Syntax error* (or is let through when `.passthru` is on,
3.16). To let an operand be left out, enclose it in `[[ ]]` (3.8).

```
LD A,!n :: 0x3e,n
```

| Source | Result |
|---|---|
| `ld a,5` | `0x3e 0x05` |
| `ld a,(2)` | `0x3e 0x02` |
| `ld a,` | no match |
| `ld a,1+` | no match |
| `ld a,()` | no match |

**Variable names.** A variable is written `x` above, but a name may be longer:
it starts with a lowercase letter and continues over lowercase letters, digits
and `_`, so `abcdef`, `var1` and `var_2` are all variable names. The same names
are used by `.check`, `.enum`, `.clear check`, `.clear enum`, `.map`, `.clear map`,
`.free` and `.as`.

```
.check reg = BC,DE,HL,SP
INC reg,!imm_1 :: :: 0x03|reg,imm_1
```

Length makes no difference: `a` and `var_2` are read by the same rule. In
`error_patterns` and `binary_list`, a run of text that starts with a lowercase
letter is a variable, whether or not this line captured it — an uncaptured name
reads as 0, the same as an unmatched optional operand. Nothing has to be
declared first.

A pattern file can use up to 2048 different variable names (Caxx and Faxx; beyond
that they report *too many pattern variable names (maximum 2048).* Paxx has no
limit). A name counts once however many lines use it.

A bare lowercase word there is therefore never a label. The run stops at the
first character that is not a lowercase letter, a digit or `_`, and if the
character that follows is one a label may contain (an upper-case letter or `.`),
the whole word is a label after all — so `aB` and `a.b` still read as labels,
while `a1` and `var_2` are variables. A label a pattern line has to name must
therefore carry an upper-case letter or a `.` somewhere in it.

**A separator that is itself a name character.** Because `_` continues a
variable name, an underscore written in `instruction` directly after a capture
is swallowed by that name rather than matched as text. In

```
MRS xt,S!S[tbl]a_Z
```

the name reads as `a_`, the separator disappears, and `mrs x0,s3_z` no longer
matches. The same happens before a capture when a lowercase variable name comes
first: `r_!c` is the name `r_`. Putting a space where the name should end —
`!a _X`, `r _!c` — ends it there and matches the underscore as text; a space in
a pattern matches zero or more spaces in the source, so `!a _X` matches both
`5_X` and `5 _X`:

```
LD !a _X :: :: 0x10,a          /* ld 5_X -> 0x10 0x05 */
DP r _!c :: :: 0x50,r,c        /* dp A_3 -> 0x50 0x01 0x03 (r from .check) */
```

Escaping it ends the name and matches the underscore literally as well:

```
MRS xt,S!S[tbl]a\_Z          /* matches mrs x0,s3_z */
```

The same escape is what separates two expression captures. In `!v_!w` the
underscore is swallowed into the variable name `v_` and never matched as a
character, so against `3_5` the capture `v_` reads 3 and `!w` reads `_5` as a
label (a label may start with `_`); `!v _!w` or `!v\_!w` matches the underscore
literally and reads 3 and 5. Note that a numeric literal in the main
expressions does not accept `_` as a digit separator (`3_5` is never one
number); `_` is accepted only inside `flt{}` and friends (section 5.4), by the
mini-language `.int()`, and in macro-layer integer literals. This applies to every
kind of capture: a symbol placeholder, `!x`, `!Px` and `!S[name]x` alike.
An underscore that follows neither a capture nor a variable name (`_!b`,
`X_!c`) needs no space or escape, and a
`.set` name containing one — `TPIDR_EL0` — is unaffected, because `_` is in
the default symbol character set and the whole word is one symbol.

Assembly lines are case-insensitive except for labels and section names.

The escape character `\` may be used inside `instruction`; see
[section 3.12](#312-escapes-in-expressions).

### 3.4 error_patterns

Conditions that raise an error, comma-separated, each with an error code after
`;`:

```
a>3;4,b>7;5
```

Here `a>3` raises code 4 and `b>7` raises code 5. Comparison operators
including `!=` are available, so `a!=3;2` and `(s&0xf!=0)||(s>>4)>3;9` are both
valid.

A condition must be followed by `;`, and a code by `,` or the end of the field.
Text left over after an expression (`a>3 x;4`, `a>3;4 5`) or a missing operand
(`a>;4`, `a>3;`) is an error — the same rule as for the elements of section 3.5.

Codes 1, 2, 3, 5 and 6 have message text; see [section 9](#9-errors). Any other
code — including 4, and anything from 7 up — still raises the error and still
aborts the assembly, but prints an empty message. Either pick one of the five
with text, or add your own to the `ERRORS` table in `axx.py` and `caxx.c`.

Each `condition;code` pair of `error_patterns` is evaluated in integer mode
first. Integers compare exactly, so a 64-bit range check such as
`e>18446744073709551615;3` works as written. Only a pair that matches one of
the following is evaluated in floating-point mode, where values travel as
IEEE-754 double bit patterns (integers above 2**53 are rounded):

- it reads a variable written in floating-point mode, such as one taken by `!F`;
- it contains a floating-point constant such as `1.5`;
- it contains `/` or `**`, whose results differ between the two modes
  (`7/2>3` is true, as 3.5>3).

In floating-point mode too the bitwise and shift operators compensate
internally, so `(8>>2)>0;2` evaluates as written.

**Labels whose value the linker decides, under `-o`.** Under `-o` the value of
an external label (`.extern`, `.weak`, `-i`) and of a label in a section other
than the one being assembled is decided by the linker. A displacement or size
worked out from its present value (0 for an external label, the position within
its own section otherwise) means nothing, so a condition that touches a variable
whose spelling contains such a label is not judged; the linker checks the range
(GNU as, too, only writes the relocation). Conditions on labels of the same
section and on numbers are judged as usual. Whether the spelling contains a
label is read the same way as for `.islabel` (section 3.15). For the same
reason, under `-o` a condition on a variable that `.reloc` gave an instruction
field type (a type with `mask=`) is not judged either when the variable's
spelling contains a label (the same test as `.islabel`): that field is still 0
and the linker puts the value in (for a type resolved in place by
`resolve`, axx checks that the value fits; section 3.7.7). When the
spelling is only a number, no relocation is written and the pattern fills the
field, so the condition is judged as usual (`mvk .s1 32768,a1` of `c6000.axx` is
out of range under `-o` too).

```
.extern ext
.org 0x20000
bra.w ext            ; 68000.axx: under -o, no error, an R_68K_PC16
```

### 3.5 binary_list

Comma-separated output values. `0x03,d` emits `0x03` followed by `d`.

Each element is one expression (or one of the strings and `.call`s below), and
only `,` or the end of the field may follow it. Text left over after an
expression (`0x3e,n m`, `n|0x68)`) or a missing operand (`1+`, `n|`) is an
error; the rest used to be dropped silently and a missing operand read as 0.

```
ADD A,R!n :: n>7;5 :: n|0x68
```

`add a,r1` emits `0x69`; `n>7` raises code 5 (Register out of range).

- An **empty element** performs alignment. A leading comma, or `0x12,,0x13`,
  pads to the exact address.
- An element starting with `;` is **suppressed when its value is 0**.
- An element starting with `;;` is **evaluated but never output**. `0x11,;;n,0x22`
  emits two words, and a `binary_list` of just `;;n` emits none at all.

#### 3.5.1 `@@[]` — repetition

`@@[n,<str>]` repeats `<str>` n times. `%%` is the repetition index; `%0`
resets it to 0.

#### 3.5.2 Text templates — emitting a string

An element of the `binary_list` may be a **string** in double quotes instead
of an expression. It builds **text**: the assembly result for that source
line, written in some other mnemonic syntax. This turns a pattern file into a
source-to-source translator. The same text is also emitted as **binary**, one
byte per word, so the string itself becomes the output of that line.

```
MOV R!r,!e:: "LD R{{r}},0x{{.hex(e)}}"
```

Given `MOV R1,0x10`, that pattern outputs `LD R1,0x10`, as both text and the
ten bytes `4c 44 20 52 31 2c 30 78 31 30`.

A string is one element of the list like any other, so it may be mixed freely
with expressions, repeated with `@@[...]`, and written more than once. A comma
inside a string does not separate elements.

```
MOV A,!e::"load a,{{e}}\n",0x12,0x13
```

```
MOV A,3   ->  6c 6f 61 64 20 61 2c 33 0a 12 13   ("load a,3\n" then 0x12 0x13)
```

**Only `{{ }}` is substituted.** Everything else in the string is the text as
written — upper case, lower case, `.hex(e)` outside braces, all of it comes
out unchanged. The only other thing read is a backslash escape. Inside `{{ }}`
goes exactly one of the forms in the table below; text left over after the
expression (`{{e 1}}`, `{{.hex(e)z}}`) or a missing operand (`{{e+}}`) is an
error.

| Form | Meaning |
|---|---|
| `{{<expr>}}` | Evaluate the expression and insert it in decimal |
| `{{.hex(<expr>)}}` | Hexadecimal digits of the value |
| `{{.dec(<expr>)}}` | Decimal digits of the value |
| `{{.bin(<expr>)}}` | Binary digits of the value |
| `{{.float(<expr>)}}` | The value as a decimal 128-bit floating point number, 34 significant digits (`16` becomes `16.0`) |
| `{{<name>}}` `{{<name>[<expr>]}}` | A string symbol or array symbol, else a pattern variable — see below |
| `{{.index <name>[<expr>]}}` | The subscript that `{{<name>[<expr>]}}` uses, in decimal (3.6.1) |
| `{{.exp(<variable>)}}` | The expression, label, symbol and so on captured by the variable, spelled exactly as in the source (3.18) |
| `\n` `\t` `\r` `\\` `\"` | Newline, tab, carriage return, backslash, double quote |
| `\<char>` | any other `<char>` literally |

The four conversions emit digits only, with no radix prefix, so you write the
prefix yourself — `0x{{.hex(e)}}`, `0b{{.bin(e)}}`.

`.float` renders the value as a decimal 128-bit floating point number: 34
significant digits, rounded half to even. A value with no fractional part still
gets one, so `16` is written `16.0`. Beyond 34 digits, or for very small
magnitudes, it switches to exponent form (`1.234567890123456789012345678901235e+36`).
Both implementations produce byte-identical text.

**Names in `{{ }}`.** A name written alone inside the braces resolves in this
order:

1. a **string symbol** — `.set <name> = "<text>"` — inserts its text;
2. an **array symbol** — with `[<expr>]`, the item at that index;
3. anything else — the **expression**, so a pattern variable gives its value in
   decimal.

That is why `R{{r}}` becomes `R1`: `R` is outside the braces and therefore
literal, and `r` is bound by `!r`.

Numeric `.set` symbols are deliberately *not* looked up by rule 1, so a
plain word is never silently replaced by a number. Write `{{#NAME}}` when you
want the value of a numeric symbol.

**String symbols.** `.set` stores text instead of a number when its value
field starts with a double quote:

```
.set x = "LD"
MOV R!r,!e::"{{x}} R{{r}},{{.dec(e)}}"        ->  LD R0,12
```

```
.set x = "LO"
.set y = "AD"
MOV R!r,!e::"{{x}}{{y}} R{{r}},{{.dec(e)}}"   ->  LOAD R0,12
```

Given `mov r0,12`, those produce `LD R0,12` and `LOAD R0,12`. A string symbol
carries no numeric value, so it cannot appear in an expression — it exists for
text templates. `.clear set` removes string symbols in the same way as numeric
ones.

Given `MOV R1,0x10`:

```
MOV R!r,!e:: "LD R{{r}},0x{{.hex(e)}}"    ->  LD R1,0x10
MOV R!r,!e:: "LD R{{r}},{{.dec(e)}}"      ->  LD R1,16
MOV R!r,!e:: "LD R{{r}},0b{{.bin(e)}}"    ->  LD R1,0b10000
MOV R!r,!e:: "LD R{{r}},0f{{.float(e)}}"  ->  LD R1,0f16.0
```

Where the text goes:

- A newline appears only where you write one. To make one source line become one
  output line, `.eol` (section 3.17) can do it instead of an `\n` in every
  template.
- It is emitted as bytes, exactly like `.ascii` (section 4.4): the rendered
  text is encoded in UTF-8 and each byte becomes one output word, so the line
  advances the location counter and lands in the binary and ELF output. A byte
  wider than the output word width (`.bits`) is truncated with a warning.
  There is no `\0` or `\xHH` escape — a byte that is not text is written as a
  number in the list, next to the string.
- With `-V`, the rendered line alone is also written to standard output, so
  the translated program can simply be redirected to a file. Standard output
  gets one newline per source line, so a template that ends in `\n` leaves a
  blank line there (the output words get exactly the newlines you wrote; to
  have one line per line in both, use `.eol`, section 3.17, instead of `\n`).
  Without `-V` nothing reaches standard output (silent by default).
- With `-v`, it appears at the end of that line's diagnostic, after the `//`,
  enclosed in double quotes: `... MOV R1,0x10 // "LD R1,0x10"`. There it is
  shown escaped — a newline reads `\n`, not a line break — so the diagnostic
  stays on one line, and a line with several strings shows them apart, as they
  are written in the field: `... // "A","B"`.

  A `;;` element is evaluated and emitted nowhere, text included; a `;` string
  is skipped when it renders empty.

So one pattern file serves both uses at once: the text on standard output for
translation (`-V`), and the same string in the binary for assembly (`-b`/`-o`).

```
NOP  :: "ABC"
DW !e:: e,e>>8
```

```
NOP        ->  0x41 0x42 0x43
NOP        ->  0x41 0x42 0x43
L1:
DW L1      ->  0x06 0x00        ; L1 is 6, the three bytes of each NOP counted
```

### 3.6 Symbols

```
.set name = value
```

One directive defines every kind of symbol; what the value field looks like
decides which kind it is:

| Value field | Defines |
|---|---|
| `0x20`, `#OTHER+1` | a **numeric symbol** — any pattern expression |
| `"LD"` | a **string symbol** — text for a template (3.5.2) |
| `[1,"A",#B]` | an **array symbol** — a list of numbers and text (3.6.1) |
| `other` | a **copy** of that string or array symbol, or else a **string symbol holding that name** (3.6.1) |
| `r0,r1,r2` | a **set** — a list of names (3.6.2) |
| `a&b`, `a\|b`, `a^b`, `a+b`, `a-b` | a **set** computed from other sets (3.6.2) |

The special forms — a quote, a bracket, a bare name, a list of names, a set
expression — are recognised as such wherever they fit; a field that is none of
them is read as a numeric expression. Each form is described in the section
named beside it.

A symbol name may contain letters, digits and symbol characters. Symbols are
case-insensitive. A later definition of the same name overrides an earlier one,
so the same identifier can mean different things in different regions of the
file:

```
.set B = 0
.set C = 1
ADD A,s              /* C here is 1 */

.set NZ = 0
.set Z = 1
.set NC = 2
.set C = 3
RET s                /* C here is 3 */
```

An `.unordered` file (3.19) cannot redefine a name; give each variable its own
values with `.map` instead.

To define a symbol from another symbol, use `#`:

```
.set symbol1 = 1
.set symbol2 = #symbol1
```

A value field that starts with a double quote makes a **string symbol**:

```
.set x = "LD"
```

String symbols hold text rather than a number, so they cannot appear in an
expression. They are used by text templates (section 3.5.2), where `{{x}}`
inserts `LD`. `.clear set` removes them like any other symbol.

#### 3.6.1 Array symbols

A value field that starts with `[` makes an **array symbol**. Its items may be
numeric expressions, bare names, string literals, or a mix of them:

```
.set x = [1,2,3,4,5]
.set y = ["A","B","C","D","E"]
.set regs = [R0,R1,R2]          /* the same as ["R0","R1","R2"] */
```

Items are separated by top-level commas; commas inside `"..."` or inside nested
brackets or parentheses do not split. An item that is a **bare name** (`R0`,
`_tmp`) is held as text, spelled exactly as written, so `[r0,r1]` keeps its
lower case. Every other item is an ordinary pattern expression, so earlier
symbols are available (`.set m = [1,#BASE,#BASE+1]`); write `#R0` when you
want the number a name was given by `.set` or `.map` rather than the name
itself.

An item is selected with `[<index>]`, counting from 0. The index is itself an
expression, so a pattern variable can drive it:

| Where | How | Example |
|---|---|---|
| Text template (3.5.2) | `{{x[3]}}` | `{{y[3]}}` → `D` |
| Expression | `#x[3]` | `MOV !e :: #x[3],e` emits `4` |

In a template, a numeric item is written in decimal and a string item is
inserted as text. `#x[3]` in an expression needs a numeric item — a string item
is an error there, since it has no numeric value. An array name with no index
in a template expands to all of its items joined by `,`.

**How a subscript resolves.** In a template — `{{<name>[<expr>]}}` and
`{{.index <name>[<expr>]}}` — a subscript written as a **string literal** is
opened to its text first, so `arrb["CX"]` reads the same as `arrb[CX]`. Inside a
template the closing `"` of the pattern's own string comes first, so the literal
is escaped there: `{{.index arrb[\"CX\"]}}`. The text is then resolved in this
order:

1. the name of a **string symbol** — its text is read again as the subscript;
2. the name of a **pattern variable** — rule 4 (the variable's value is used);
3. the name of an **item of that array** — the position of that item;
   failing that, a `.set` or `.map` **numeric symbol** of the same name — its
   value;
4. anything else — an ordinary **expression**.

Rule 3 is what makes a name usable as a subscript. Given

```
.map r = AX,BX,CX                  /* AX=0, BX=1, CX=2 and .check r */
.set arrb = [R0,R1,R2]
.set arra = [AX,BX,CX]
.set var1 = BX                  /* var1 is the name BX (3.6) */
```

`{{arrb[var1]}}` is `R1`: `var1` is the name `BX` (rule 1), `BX` is not an item
of `arrb`, and `BX` is the numeric symbol 1 that `.map` defined (rule 3), so the
subscript is 1. `{{arra[var1]}}` is `BX` for the other half of rule 3 — `BX` is
an item of `arra`, at position 1. `{{arrb[r]}}` uses rule 2, so
`MOV r,!e::"LD {{arrb[r]}},0x{{.hex(e)}}"` turns `mov bx,5` into `LD R1,0x5`.

**`.index` — the subscript itself.** `{{.index <name>[<expr>]}}` resolves the
subscript by exactly those rules and writes the resulting index in decimal
instead of the item. It is the name-to-number direction of a lookup:

```
.set var1 = BX
TEST v::"LD A,{{.index arra[v]}}"     /* TEST CX  ->  LD A,2 */
                                      /* {{.index arrb[var1]}}    ->  1 */
                                      /* {{.index arrb[\"CX\"]}}   ->  2 */
                                      /* {{.index arra[\"CX\"]}}   ->  2 */
```

The last two are the two halves of rule 3 arriving at the same answer: `CX` is
not an item of `arrb`, so its numeric symbol 2 is the subscript, while in `arra`
it is the item at position 2.

`.index(<name>[<expr>])` may be written with parentheses; the two forms are the
same. The array must exist and the subscript must be in range, as for any other
reference.

Out-of-range indices and `name[...]` on a name that is not an array are
reported as errors. `.clear set` removes array symbols like any other symbol.

**Copying.** A value field that is just the name of an array or string symbol
copies it:

```
.set x = ["R1","R2","R3"]
.set y = x                  /* y is now a copy of x */
```

The copy is independent — redefining `x` afterwards leaves `y` as it was. A bare
name that is neither an array nor a string symbol becomes a **string symbol
holding that name**:

```
.set var1 = BX              /* var1 is the name BX; {{var1}} writes BX */
```

That is what lets a name be carried around and used as a subscript (see *How a
subscript resolves* above). Write `#BX` for the number the name was given by
`.set` or `.map`, and `BX+0` (any expression, not a lone name) when you mean
the value of a *label* called `BX`.

**An array can stand in for a list of elements.** Wherever a directive takes an
enumerated list of names — `.check`, `.enum` and `.map` — writing the name of an
array symbol expands it to its contents in place:

```
.set regs = ["R0","R1","R2","R3","R4"]
.check x = regs           /* same as .check x = R0,R1,R2,R3,R4 */
.map x = regs => 1<<x       /* same as .map x = R0,R1,R2,R3,R4 => 1<<x */
.enum f = regs => …
```

Arrays and plain names may be mixed in one list (`.check x = regs,SP`), and a
numeric item contributes its decimal spelling. One list of register names can
therefore be written once and used by every directive that needs it.

Z80 register example:

```
.set B = 0
.set C = 1
.set D = 2
.set E = 3
.set H = 4
.set L = 5
.set A = 7
.set BC = 0x00
.set DE = 0x10
.set HL = 0x20
.set SP = 0x30
```

Symbols may contain punctuation and digits: `.set $s5 = 21`.

**Clearing.** `.clear set ax` undefines `ax`; `.clear set` with no argument
clears everything (as the argument-less `.clear check`, `.clear reloc` and
`.clear enum` do).

**Character set.** `.symbolc "<characters>"` extends the character set used for
symbols. The default is letters, digits, and `_%$-~&|`. `.symbolc` rewrites the
characters added to letters and digits, so the default `_%$-~&|` is replaced;
list any of them you want to keep (`.symbolc "_%$-~&|{}"`).

Note that `-` is in the default set. This is what lets a symbol be followed
directly by a negative displacement — the matcher tries the longest symbol
prefix first and falls back:

```
MOV EAX,[RBX-8]      ; x86_64.axx -> 8b 43 f8
LD A,(IX-5)          ; z80.axx
```

The same rule means that writing a negative value where the pattern expects a
symbol — `ASR #-1` when the instruction has no immediate form — is reported as
`undefined symbol: '#-1'` rather than as a range error.

#### 3.6.2 Sets

A value field that is a plain list of names, separated by commas, makes a
**set**:

```
.set a = a1,a2,a3
.set b = b1,b2,b3,a2
```

A set is an array symbol whose items are those names, so everything in section
3.6.1 applies to it — `.check x = a`, `.map x = a => …`, `.enum f = a => …`, and
`{{a}}` or `{{a[0]}}` in a template all work. Its items are names rather than
numbers, so `#a[0]` in an expression reports a string item as it would for any
other array of text. Names are upper cased like any other symbol name, and a
name repeated in the list is kept once. A name in the list that is itself a set
is expanded in place, so `.set c = a,b` is the union of the two.

**Set algebra.** Sets combine with five operators:

| Written | Result |
|---|---|
| `a&b` | intersection — the names in both |
| `a\|b` | union — the names in either |
| `a+b` | union, the same as `a\|b` |
| `a^b` | symmetric difference — the names in one but not the other |
| `a-b` | difference — the names in `a` that are not in `b` |

```
.set x = a&b        /* A2                      */
.set y = a|b        /* A1,A2,A3,B1,B2,B3       */
.set z = a^b        /* A1,A3,B1,B2,B3          */
.set t = a+b        /* A1,A2,A3,B1,B2,B3       */
.set q = a-b        /* A1,A3                   */
```

Each result is an independent copy, so redefining `a` afterwards leaves `x`
… `q` as they were, and `.set a = a|b` is safe.

Order follows the first appearance of each name: the left operand's names
first, then the right operand's. Operators are applied left to right with no
precedence of their own, so `a&b|c` means `(a&b)|c`.

**When the field is not a set.** The set reading is tried before the ordinary
numeric one and gives way to it whenever the field cannot be a set, so nothing
that assembled before changes meaning:

- every item of a comma list must be a name — a list whose items start with a
  digit, such as `.set X = 1,2`, is left to the expression evaluator;
- every operand of an operator must be a bare identifier naming an existing
  set — `.set X = #N1+#N2` adds two numeric symbols as it always did;
- a field holding a single name is a copy (section 3.6.1), not a one-element
  set. Write `.set a = ["A1"]` for that.

Because `-`, `&` and `|` may appear inside a symbol name, an operand is only
recognised as a set when it is spelled with letters, digits and `_` alone.

#### 3.6.3 Symbol capture (`!Y`)

```
!Y[<set>]<variable>
```

At that position in the `instruction` field, one item name of a **set**
(section 3.6.2) is read and its **index** — the position of the item, counted
from 0 — is bound to `<variable>`. The index is referenced from
`error_patterns`, `binary_list` and text templates by the bare name, exactly
like every other capture.

```
.set y = R0,R1,R2
.set x = AX,BX,CX
MOV !Y[x]z,!e::"mov {{y[z]}},0x{{.hex(e)}}"
```

```
mov ax,0x12      ->  mov R0,0x12
mov bx,0x34      ->  mov R1,0x34
mov cx,0x56      ->  mov R2,0x56
```

`ax` is item 0 of the set `x`, so `z` becomes 0 and `{{y[z]}}` writes item 0 of
the set `y`, `R0`. The lookup goes **name to index and index back to name**, so
two sets listed in the same order let one spelling be rewritten into the other.

Where `.check` only *restricts* the position to one of a set, `!Y` restricts it
and also hands over **which one it was**. The index is an ordinary integer, so
it can be written in expressions as well as in template subscripts:

```
.set x = AX,BX,CX
ENC !Y[x]z :: 0x40|z          /* enc ax -> 0x40, enc bx -> 0x41, enc cx -> 0x42 */
```

Notes.

- The **set name** is spelled like a variable name: a lowercase letter followed
  by lowercase letters, digits and `_`. If no set or array symbol of that name
  exists at match time, the line does not match.
- The **variable name** is written in `[` `]`. It is separate from the set
  name, so it need not repeat it as in `!Y[x]x`.
- The match is **longest first**. Against `.set over = A,AX,AL`, `al` hits
  `AL`, not `A`. An item name is not a match when the source continues with a
  letter, digit or `_` right after it, since that is the middle of a word.
- Item names are matched **case-insensitively**. Bare names of an array symbol
  keep the spelling they were written with (section 3.6.1), but both sides are
  uppercased for the comparison.
- **Numeric items** (each item of `.set m = [1,2,3]`) have no name, so they
  are never candidates. Only name items are.
- Specificity counts it as a **symbol**, not as an expression. Since the
  spellings it accepts are limited to the items of the set, `!Y[x]z` is chosen
  over a pattern that writes `!a` at the same position.

### 3.7 Symbol check (`.check`)

```
.check x = r1,r2,r3
```

Restricts what may appear at the position captured by `x`. Anything else is an
error. `.clear check x` removes the restriction. The list may be an array symbol
(section 3.6.1) or a set (section 3.6.2), or a mix of those and plain names.

**`.check` is worth setting whenever a lowercase variable is reused for more
than one class of operand.** Without it the variable accepts *any* symbol
defined anywhere in the pattern file, so a nonsensical operand combination
assembles silently into wrong bytes instead of being rejected. `.check` is
positional and stays in effect until changed, so place a new `.check` (or a
`.clear check`) at each point where the meaning of the variable changes.

Registers of different widths sharing a mnemonic:

```
.set AL = 0x00
.set BL = 0x01
.set AX = 0x00
.set BX = 0x01
.check s = AL,BL
.check t = AX,BX
MOV s,!a :: 0xb0|s,a
MOV t,!a :: 0xb8|t,a,a>>8
```

This distinguishes `mov al,0x12` from `mov ax,0x1234`.

#### 3.7.1 Enumerated operand lists (`.enum`)

Where `.check` restricts a position to *one* symbol out of a set, `.enum`
declares a position that takes a *list* of them — a register list such as the
68000's `MOVEM`.

```
.enum <variable> = <element,element,...> => <expression>
```

The element list may be an array symbol (section 3.6.1) instead of names
written out.

The element order is the enumeration order, and it is what a `-` range in the
source means. In `<expression>` each element name evaluates to

- its `.set` value, if that element appears in the source list, and
- `0`, if it does not.

The list is captured with `!E<variable>`; the value of `<expression>` is bound
to the variable and is then referenced from `error_patterns` and `binary_list`
by the bare letter, exactly like every other capture.

```
.set A0 = 0x01
.set A1 = 0x02
.set A2 = 0x04
.set B0 = 0x08
.set B1 = 0x10
.set B2 = 0x20
.enum x = A0,A1,A2,B0,B1,B2 => A0|A1|A2|B0|B1|B2
MOVEM !Ex :: :: @@[8,*(x,%%)]
```

```
movem a0-a2,b2       -> 27 00 00 00 00 00 00 00   (0x01|0x02|0x04|0x20)
movem a0-a2/b2       -> the same; `,` and `/` are both separators
movem a0/a2          -> 05 00 00 00 00 00 00 00
movem a1             -> 02 00 00 00 00 00 00 00
```

The expression is an ordinary axx expression, so the elements do not have to
combine as a bit mask. Weighting them by hand gives a positional encoding
instead:

```
.enum y = A0,A1,A2,B0,B1,B2 => A0*100000+A1*10000+A2*1000+B0*100+B1*10+B2
```

Notes.

- **Separators.** `,` and `/` both separate elements, and `first-last` is a
  range over the enumeration order. A separator is consumed only when another
  element follows it, so a pattern may keep using `,` after the list:
  `PUSH !Ex,-(SP)` matches `push a0-a2,-(sp)`. A `-` that is not followed by an
  element is likewise left for the rest of the pattern, so `SUBT !Ev-!d`
  matches `subt a0-9`.
- **A reversed range** (`a2-a0`) is not read as a range; the `-` is left to the
  pattern.
- **An element that appears in the source but has no `.set` definition**
  makes the pattern not match, rather than contributing 0 silently.
- `#name` inside `<expression>` is the plain `.set` value, unaffected by
  whether the element appeared.
- `.enum` is positional like `.check`: a later `.enum` for the same variable
  replaces the earlier one, and `.clear enum x` (or `.clear enum` with no argument)
  removes it.

#### 3.7.2 Sub tables (`.sub` / `.endsub`)

A sub table is a named set of alternatives that can be spliced into a position
of an `instruction` field. Where `.check` restricts a position to one *symbol*,
a sub table lets that position be a whole *pattern*, each alternative carrying
its own value.

```
.sub <name>
<pattern> :: <value list>
...
.endsub
```

The block ends with `.endsub`. No other directive may be written inside it.

The table is referenced with `!S[<name>]<variable>`. Every entry is tried in
the order written; the entry's `<pattern>` is matched in place of the reference,
and the value of its `<value list>` is bound to the variable, which is then
referenced from `error_patterns` and `binary_list` by the bare letter, exactly
like every other capture.

```
MOV!S[sub1]x A,!e :: 0x01,x,e<<8,e
.sub sub1
R1::0x01,0x01
R2::0x02,0x02
R3::0x03,0x03
.endsub
```

```
movr1 a,0x22         -> 01 01 01 00 22
movr2 a,0x33         -> 01 02 02 00 33
```

**A list of values is an array.** When the value is a single number, the variable is
that number. When there are two or more values, or an element is a string, a
`.call`, an `@@[]` or starts with `;`, the variable stands for the **list**.

| Written | Meaning |
|---|---|
| `r` alone as a `binary_list` element | Emits what writing the list there would. `;r` and `;;r` apply to every element of the list, and the list opens inside `@@[2,r]` too |
| `r[i]` | The i-th value (from 0), 0 when out of range. Using a string element in an expression is an error. For an entry whose value is a single number, `r[0]` is that number |
| `.call f(r)` | Passed as an array (as a string when the list is one string). The captured text (`.exp(r)`) goes with it (section 3.15) |
| `.call f(r[0])` | Only that element is passed (a string element as a string) |
| `r` inside an expression | The number, when the value is a single number. A list is an error; write `r[i]` (or `r[0]<<8\|r[1]` when a joined number is wanted) |

```
.sub regs
A1,A2,!e :: :: "B1,B2",e
A2,A3,!e :: :: "B2,B3",e
A3,A4,!e :: :: "B3,B4",e
.endsub
MOV !S[regs]r :: r
LEN !S[regs]r :: .call count(r)
.func count(r)
.return .len(r)
.endfunc
```

```
mov a2,a3,0x99       -> 42 32 2c 42 33 99        ("B2,B3",0x99)
len a2,a3,0x99       -> 02
```

The elements are written as in a `binary_list` (section 3.5), and under `-o` they
get the same relocations as when the list is written in place. When the value of
an entry that refers to another table is just `i` (the inner variable), the inner
list becomes the list of the outer variable.

A list with a `.call g(x)` in it can be passed to `.call f(r)` too. That element is
the return value of `g`; when `g` emitted words with `.emit`, it is an array of those
words followed by the return value. An `@@[]` is opened first, and an element with a
leading `;` is left out when it is 0 or empty (as in an array argument, section 3.15).

```
.sub mem
R!x      :: 1,.call g(x),3
.endsub
.func g(x)
.return [x,x+1]
.endfunc
LOG !S[mem]r :: .call f(r)          /* r4 -> f([1, [4, 5], 3]) */
```

As in `binary_list`, only `,` or the end of the field may follow an element: text left
over after an expression (`0x02,\0x02`) or a missing operand (`1+`) is an error
(*.sub: unexpected text after an element: ...* / *.sub: an operand is missing in
the expression ...*), reported when the entry is used.

Notes.

- The entry pattern is an ordinary pattern, so it may itself capture: with
  `.sub cc` holding `NZ::0` / `Z::0x08`, `JMP!S[cc]c !e` matches `jmpz 0x1234`.
- The value list is evaluated **after** the match, so it may use variables the
  entry pattern captured: `R!n::n` binds the captured digit.
- The entries live in the sub table only; they are never matched as ordinary
  pattern lines.
- The whole pattern file is read before references are resolved, so a table may
  be defined after its use. Unknown table names and circular references are
  reported once when the pattern file is read.

**Nesting.** A `.sub` block may **not** be written inside another `.sub` block;
that is an error. Nesting is expressed instead by letting an entry pattern
reference a second table, which is expanded exactly like a reference in an
ordinary pattern:

```
LD!S[outer]a :: 0x10,a
.sub outer
A!S[inner]b::b
B!S[inner]b::b+0x40
.endsub
.sub inner
1::0x01
2::0x02
.endsub
```

```
lda1                 -> 10 01
ldb2                 -> 10 42
```

The inner variable is bound before the outer one, so an outer value list may use
it — above, `b` is the inner value and the outer entry adds `0x40` to it.

A chain of references is expanded at most **8** deep. A longer chain is not
expanded, and the line simply fails to match.

#### 3.7.3 `.map` — a symbol table and its check in one line

```
.map <variable> = <name,name,...> => <expression in the variable>
.map <variable> = <name,name,...> => <value,value,...>
```

Gives each name in the list a value, and restricts the variable to that list.
The value field is read either way round: one expression that computes every
value, or a list of values that pairs up with the names one by one.

Inside the expression the variable stands for the **position of the name in the
list**, counted from 0.

```
.map x = R0,R1,R2,R3,R4 => 1<<x
```

is exactly equivalent to:

```
.set R0 = 1<<(0)
.set R1 = 1<<(1)
.set R2 = 1<<(2)
.set R3 = 1<<(3)
.set R4 = 1<<(4)
.check x = R0,R1,R2,R3,R4
```

The expression may be left out, in which case it is the variable itself, so the
names get 0, 1, 2, … in order:

| Written | Values given to `R0`…`R4` |
|---|---|
| `.map x = R0,R1,R2,R3,R4` | 0, 1, 2, 3, 4 |
| `.map x = R0,R1,R2,R3,R4 => x` | 0, 1, 2, 3, 4 |
| `.map x = R0,R1,R2,R3,R4 => 1<<x` | 1, 2, 4, 8, 16 |
| `.map x = R0,R1,R2,R3,R4 => 10**x` | 1, 10, 100, 1000, 10000 |

**A list of values.** When the value field holds more than one item, separated
by commas, the items pair up with the names in order:

```
.map x = R0,R1,R2,R3 => 9,7,14,41
```

is exactly equivalent to:

```
.set R0 = 9
.set R1 = 7
.set R2 = 14
.set R3 = 41
.check x = R0,R1,R2,R3
```

That is the form for a table whose values follow no rule. The two lists must be
the same length, or the directive reports an error and defines nothing. Each
item is an expression like any other, so `.map x = R0,R1,R2 => x*10,100+x,7`
gives 0, 101 and 7 — the variable still stands for the position.

Only commas outside brackets separate the items, so an expression that contains
one of its own is a single item: `.map x = R0,R1,R2 => *(#W,x)` stays one
expression, and the names get successive bytes of `W`.

**Taking it back.** `.clear map x` removes, in one line, the values of the names
that the `.map x` lines above it gave, and the restriction on `x`:

```
.map x = R0,R1,R2 => 1<<x
.clear map x
```

The second line is equivalent to:

```
.clear set R0
.clear set R1
.clear set R2
.clear check x
```

When `x` has more than one `.map`, the names of all of them go (those an earlier
`.clear map` removed are not counted). A name has one value for the whole pattern
file, so if the `.map` of another variable lists the same name, it loses its value
there too. `.clear map` with no argument takes back every `.map`, and leaves names
defined only with `.set` and variables that only have a `.check`. Like `.clear set`
it is positional, and it cannot be used in an `.unordered` file (error).

Register files, bit masks and other tables whose names *are* the numbering are
the common case, and writing the `.set` lines out by hand makes it easy for
the list and the values to drift apart. `.map` is expanded into the directives
above as the pattern file is read, so nothing downstream treats it specially.

The position is substituted into the expression in parentheses, so operator
precedence is unaffected, and only whole-word occurrences of the variable are
replaced — the `x` of `0xff` is left alone.

An empty element (`""`) consumes its position without defining a symbol, which
keeps the numbering aligned while marking the operand as optional in the
`.check` list. With a list of values it consumes its value too, so the two
lists stay aligned.

The list may also be an array symbol (section 3.6.1), so the register names can
be written once and shared with `.check` and `.enum`:

```
.set regs = ["R0","R1","R2","R3","R4"]
.map x = regs => 1<<x
```

**Optional positions.** `""` in a `.check` list permits the position to be
absent:

```
.set a1 = 1
.set a2 = 2
.set a3 = 3
.set b1 = 1
.set b2 = 2
.set b3 = 3
.set c1 = 1
.set c2 = 2
.set c3 = 3
.check a = a1,a2,a3,""
.check b = b1,b2,b3,""
.check c = c1,c2,c3,""
MOV a b c :: ::a*100+b*10+c
```

```
mov                  0
mova1              100
mova1c3            103
movb2               20
movb2c1             21
```

Separate adjacent variables with a space. A variable name runs over lowercase
letters, digits and `_`, so `MOVabc` written without spaces is a single variable
`abc`. A space in a pattern matches whether or not the source has one there, so
the pattern still matches source written run together, such as `mova1c3`. The
matcher decides where such a run splits: at each position it takes the longest
word it can and then backs off to the longest prefix that is a defined symbol, so
`a1c3` splits into `a1` and `c3`.

AVX-512 masking notation uses the same mechanism:

```
.symbolc "{}"
.set EAX = 0
.set EBX = 1
.set {K1} = 1
.set {K2} = 2
.check x = EAX,EBX
.check k = {K1},{K2},""
FOO x k,y :: :: 0x90,k,x,y
```

```
FOO EAX,EBX          -> 0x90 0x00 0x00 0x01   (k omitted)
FOO EAX{K1},EBX      -> 0x90 0x01 0x00 0x01
FOO EAX{K2},EBX      -> 0x90 0x02 0x00 0x01
FOO EAX {K1},EBX     -> 0x90 0x01 0x00 0x01   (a space is allowed too)
```

`.symbolc "{}"` makes `{` and `}` symbol characters, so at `x` the matcher first
takes all of `EAX{K1}`, backs off to `EAX`, and then `k` reads the remaining
`{K1}`.

#### 3.7.4 `.free` — release a name from every table

```
.free x1,y1,z1
```

Removes each name from every table the pattern layer keeps, so the name can be
reused without having to remember which directive defined it. It clears:

- the `.set` numeric, string, array and set symbol of that name;
- the `.sub` table of that name;
- that name wherever it appears as a candidate in a `.check` list;
- and, when the name reads as a variable name, that variable's whole
  `.check` list and its `.enum`.

Like `.clear set` and `.clear check`, `.free` is positional: patterns written above
it still see the names, patterns below it do not.

```
.set N1 = 7
.sub T1
X::0x99
.endsub
BEFORE     :: :: #N1        /* 0x07 */
.free N1,T1
AFTER      :: :: #N1        /* error - undefined symbol: '#N1' */
```

#### 3.7.5 `.reloc` — declaring a relocation type

```
.reloc <variable> = <type name>[mask=<mask>] [also=<type>@<offset>[,...]]
```

Writes the label reference that variable captured into the `-o` output as the
named ELF relocation. Like `.check` it is positional: a later `.reloc` replaces
an earlier one, `.clear reloc x` takes it back (with no argument, all of them),
and `.free` clears it too.

The type name comes from the name table of the machine selected with `-m` — the
same table the source-side `::pc32` spelling uses (section 8.3). A name defined
with `.elftype` (section 3.7.6) may be written here too, and it is looked up
first, so a definition of your own overrides a built-in name of the same
spelling.

The declaration only has an effect when `-o` was given. Without it the rows
below it behave exactly as if it were not there, which is what lets one set of
rows serve both outputs: a relocation for the linker under `-o`, an address axx
worked out itself under `-b`.

**Why it is needed.** Normally the type and the addend are inferred from the
emitted bytes: the value sits there as a plain integer across consecutive
bytes, so "emitted value minus label value" is the addend. But an AArch64
branch or address-generation instruction packs its value into scattered bit
fields of a 32-bit instruction word, scaled to words or to pages. The addend
cannot be read back out of that, and a guess made from width alone gives `bl` a
`PREL32` — which links without complaint and then branches four times too far.

`.reloc` states the type per instruction. The addend becomes the difference
between the operand value the pattern captured and the label value, so `bl
func` gives 0 and `bl func+8` gives 8. The instruction's own bit field is
emitted as 0 (RELA, so the linker fills it in — the same shape GNU as
produces).

```
.reloc t = call26
BL !t :: :: @@[4,(0x94000000|(((t-$$)>>2)&0x3ffffff))>>(%%*8)]
.clear reloc t
```

```
bl func      ->  R_AARCH64_CALL26  func + 0
bl func+8    ->  R_AARCH64_CALL26  func + 8
```

**Why it cannot be stated on the symbol.** The type follows the operand
position, not the symbol. The `adrp` / `add` pair that builds one address on
AArch64 refers to the same symbol under two different types,
`ADR_PREL_PG_HI21` and `ADD_ABS_LO12_NC`. A per-symbol spelling such as
`.extern name::type` cannot express that at all.

```
.reloc p = adrp
ADRP X!d,!p :: :: ...
.clear reloc p
.reloc o = add_abs_lo12_nc
ADD X!d,X!n,#!o :: :: ...
.clear reloc o
```

```
adrp x0,msg      ->  R_AARCH64_ADR_PREL_PG_HI21  msg + 0
add  x0,x0,#msg  ->  R_AARCH64_ADD_ABS_LO12_NC   msg + 0
```

A per-symbol type written in the source also *beats* the `.reloc` of the pattern
file (section 3.7.8), so on a symbol referred to this way, do not write one:
`.extern msg::abs64` would give both instructions above that one type.

Because `t` is the operand variable of nearly every row in a large pattern
file, the `.clear reloc` matters as much as the `.reloc`: without it the
declaration stays in force for every row the pattern scan walks past
afterwards. `aarch64.axx` is the worked example — its Relocation modifiers
section declares a type for each of `:lo12:`, `:pg_hi21:`, `:abs_g*:`,
`:prel_g*:`, `:got:` and `:got_lo12:`, and takes it back immediately after the
rows it belongs to.

One caveat when both outputs are asked for in the same run. The fields left at
0 are left at 0 in the raw binary too, so a `-b` image written alongside a `-o`
object is only correct once that object has been linked. Under RELA the same
holds for a data field (`.quad sym+8`): the addend is in the entry and the field
is 0, as GNU as and llvm-mc write it. axx says so rather than letting it pass:

```
 warning - 16 field(s) were left 0 for the linker (.text+0x0, ...);
 this raw binary is only correct after linking a.o. Drop -o to have axx fill
 them in.
```

These are the instruction-field types built in for AArch64 (any other machine
declares its own with `mask=`, section 3.7.7). The data types
(`abs64` `abs32` `abs16` `pc64` `pc32` `pc16`) are still inferred without a
`.reloc`.

| Type name | ELF | Field |
|---|---|---|
| `call26` / `jump26` | 283 / 282 | imm26 of `bl` / `b` |
| `condbr19` | 280 | imm19 of `b.cond`, `cbz` |
| `tstbr14` | 279 | imm14 of `tbz` / `tbnz` |
| `ld_prel_lo19` | 273 | imm19 of a literal `ldr` / `ldrsw` / `prfm` |
| `adr_prel_lo21` | 274 | immlo/immhi of `adr` |
| `adr_prel_pg_hi21` (`adrp`) | 275 | immlo/immhi of `adrp` |
| `adr_prel_pg_hi21_nc` | 276 | the same, without the overflow check |
| `add_abs_lo12_nc` | 277 | imm12 of `add` |
| `ldst8_abs_lo12_nc` | 278 | imm12 of a load or store |
| `ldst16` / `ldst32` / `ldst64` / `ldst128_abs_lo12_nc` | 284 / 285 / 286 / 299 | the same, scaled per access width |
| `movw_uabs_g0` ... `g3` (`_nc` forms too) | 263-269 | imm16 of `movz` / `movk` |
| `movw_prel_g0` ... `g3` (`_nc` forms too) | 287-293 | the same, PC-relative |
| `got_page` (`adr_got_page`) | 311 | immlo/immhi of `adrp` — the GOT page |
| `got_lo12` (`ld64_got_lo12_nc`) | 312 | imm12 of a 64-bit `ldr` — offset within the GOT |
| `got_ld_prel19` | 309 | imm19 of a literal `ldr` |
| `ld64_gotpage_lo15` | 313 | imm12 |

The two GOT types differ in kind from the rest. Their value is the address of a
GOT entry the linker builds, so it is not knowable at assembly time: the field
goes out as 0 and the relocation carries the whole meaning.

**`mask=` — one type, fields of two shapes.** The optional `mask=`
replaces, for the rows below it, the type's `mask=`
(section 3.7.7): the bits that RELA writes as 0 and REL fills with the addend.
The offset, shift and bias stay as declared, and the type number is
unchanged. It is for an ABI that uses one relocation type for fields of
different widths and tells them apart by the instruction. PowerPC64's
`R_PPC64_ADDR16_DS` / `_LO_DS` cover both the DS form (`ld`, `std`: a 14-bit
field over bits 2-15, opcode bits in bits 0-1) and the DQ form (`lq`, `lxv`: a
12-bit field over bits 4-15, opcode bits and `TX` in bits 0-3), and the linker
keeps the low bits by looking at the opcode. One `mask=` cannot say both:
with the DQ mask a DS row leaks bits 2-3 of the address into the object, with
the DS mask a DQ row loses its `TX` bit. So the type gets the DS mask and the DQ
rows say theirs:

```
.elftype addr16_ds = 56 width=2 mask=0xfffc offset=2  /* DS: bits 2-15 of the low halfword */
.reloc d = addr16_ds mask=0xfff0              /* DQ: bits 4-15                     */
LXV xt,!d(ra) :: ...
.clear reloc d
```

```
ld  3,ext+12(1)   ->  e8 61 00 00   R_PPC64_ADDR16_DS  ext + 12
lxv 35,ext+48(1)  ->  f4 61 00 09   R_PPC64_ADDR16_DS  ext + 48   (TX and XO kept)
```

The mask is a constant expression (1 to 0xFFFFFFFFFFFFFFFF) and is written only
for a type that has a `mask=`; for any other type it is an error. Like the
type, it is only read under `-o`, and `.clear reloc` / `.free` take it back with the
type. Leave `mask=` out (`.reloc v = type also=lo16@4`) to keep the type's mask
and still write extra relocations.

**`also=` — one row, several fields (extra relocations).** `also=` lists up to
eight more relocations for each row, as `<type>@<offset>` separated by commas:
`<type>` at `<offset>` bytes from the start of the reference (counted as
`offset=` is), against the same symbol, with the same addend (the
operand value minus the label value) plus the type's bias. Under RELA the bits
of the type's `mask=` are cleared at that offset; under REL the addend is written back
into the field as for any instruction-field type (`encode=` included). This is
what a pseudo-instruction that expands into several instructions needs: the MIPS
`la` is `lui` + `addiu` with `%hi` and `%lo` of one symbol, and the n64 `dla` six
words with four relocations.

```
.reloc v = hi16 also=lo16@4
LA t,!v :: .call la32(t,v)
.reloc v = highest also=higher@4,hi16@12,lo16@20
DLA t,!v :: .call la64(t,v)
.clear reloc v
```

```
la  $t1,ext+0x12348   ->  3c09 0001  R_MIPS_HI16  ext   (o32, REL: the rounded upper half)
                          2529 2348  R_MIPS_LO16  ext
dla $t0,ext           ->  R_MIPS_HIGHEST / HIGHER / HI16 / LO16  ext + 0   (n64, words 0 4 12 20)
```

**`anchor` — a relocation that points at the instruction itself.**
An extra relocation of a type declared with `anchor` does not name the
symbol: it names a local symbol axx places where the row's first relocation is,
and its addend is the type's bias alone. This is the RISC-V `auipc` pair. The
`%pcrel_lo` of the second instruction names the `auipc` that holds the
`%pcrel_hi`, so a pseudo-instruction that expands to both needs a label on its
own `auipc`.

```
.elftype pcrel_lo12_i anchor
.reloc v = pcrel_hi20 also=pcrel_lo12_i@4
LA d,!v :: .call pair_i(v-$$,d,0x13|(d<<15)|(d<<7))
.clear reloc v
```

```
la a0,ext   ->  auipc a0,0    R_RISCV_PCREL_HI20    ext + 0
                addi  a0,a0,0 R_RISCV_PCREL_LO12_I  .Lanchor0 + 0
```

The local symbol is named `.Lanchor<n>` (an underscore is added while the name
is taken by a label, as for `.Lcfi<n>`), and one place gets one symbol however
many relocations point at it. `anchor` affects only extra relocations: a row
that `.reloc` types `pcrel_lo12_i` directly (`%pcrel_lo(label)`) still names its
label. Each type in the list must have a `mask=`, and an offset is 0-255.
Under `-b` the row computes everything itself, as before.

#### 3.7.6 `.elftype` — naming a relocation type yourself

```
.elftype <name> = <value> [width=<width>] [pc]
```

Gives a name to an ELF relocation type number. The name can then be written
everywhere a relocation type name is written:

| Where | Example |
|---|---|
| `.reloc` in a pattern file (section 3.7.5) | `.reloc t = gotpcrelx` |
| `.extern` in the source (section 5.6) | `.extern ext1::gotpcrelx` |
| `.global` in the source (section 5.6) | `.global here::tpoff32` |
| `.EQU` / `.reloctype` in the source (section 5.5.1) | `.reloctype ,,gotpcrelx,` |
| An import TSV (section 8.3) | `otherlabel::gotpcrelx	401020` |

- The value is the type number (the type field of the ELF `r_info`): a constant
  expression whose value is an integer of 1 or more. Decimal, `0x` hex and
  expressions such as `20+3` all work. 0 is not taken, because it is used
  internally to mean "no type given".
- The name is matched without regard to case, and spaces in the name field are
  dropped — the same way `.reloc` reads a type name. Writing the same name twice
  lets the later declaration win.
- The lookup order is "`.elftype` names, then the name table of the machine
  selected with `-m`". A definition of your own is found first, even when a
  built-in name has the same spelling.
- The declarations are all collected once the pattern file has been read. So a
  declaration written *below* the `.reloc` that uses it still resolves, and so
  do the source-side `.extern` / `.global`, which are read before the pattern
  table is ever walked.
- On the `-E` side the name is used for a type number that the machine's name
  table has no name for. The import side looks names up the same way, so a write
  out / read back round trip keeps the type.

**What it is for.** The name tables axx carries hold the types that are commonly
used on each machine. When you need one that is not in there — `R_X86_64_GOTPCRELX`
or the TLS types on x86-64, or a type of a machine whose names axx does not know —
you can name it in the pattern file yourself.

```
.elftype gotpcrelx = 41            /* R_X86_64_GOTPCRELX */
.elftype rexgotpcrelx = 0x2a       /* R_X86_64_REX_GOTPCRELX */
.elftype tpoff32 = 23              /* R_X86_64_TPOFF32 */

.reloc t = gotpcrelx
CALLX !t :: 0xe8,t,t>>8,t>>16,t>>24
.clear reloc t
```

```
        .extern ext1::gotpcrelx
        callx   ext1        ->  R_X86_64_GOTPCRELX  ext1 + 0
```

**Width and PC-relativeness (both optional).** The item after the number is the width in
bytes of the field this type rewrites (1, 2, 4 or 8 — any value from 1 to 8 is
accepted), and `pc` marks the type as PC-relative.

```
.elftype abs16 = 2 width=2          /* a 2-byte absolute reference    */
.elftype pcrel16 = 4 width=2 pc  /* a 2-byte PC-relative reference */
```

With both left out: when the number is one the machine's name table carries, its
width and PC-relativeness are taken from there; when it is not, the type counts
as "any width" (it passes the width check of `.reloctype` as well). On a machine
with no built-in name table, write the width for any type that `data=` or
`extern=` (section 3.7.7) will reach, because the addend is computed from the
width of the field. For a type that packs its value into bit fields of an
instruction word, combine it with `.reloc` (section 3.7.5).

The bundled `elftype.axx` / `elftype.s` are a worked example.

#### 3.7.7 Describing the ELF — writing `-o` for a machine axx does not know

axx carries built-in relocation numbering for eleven machines — i386(3),
m68k(4), PowerPC(20), PowerPC64(21), s390x(22), ARM(40), SuperH(42),
SPARCV9(43), x86-64(62), AArch64(183) and RISC-V(243). Any other `e_machine`
can be written with `-o` as well, as long as the pattern file says what the
ELF object should look like.

Five declarations write the whole ELF description. Everything about a type goes
on the line of that type.

| Declaration | What it writes |
|---|---|
| `.elf <name=value> ...` | the settings of the machine |
| `.elftype <name> = <number> [width=<width>] [<attribute> ...]` | a relocation type and all its attributes |
| `.elfsection <name> <name=value> ...` | the attributes of a section header |
| `.elfgroup <name> sig=<signature> flags=<flags> members=<member>[,...]` | a section group |
| `.elfcfi ra=<RA column> code=<code align> data=<data align> [pad=<padding>]`, `.elfcfi init <instruction>`, `.elfcfi reg <register=number> ...` | the CIE fields of the CFI, its initial instructions, register names |

```
.elf machine=21 name=PowerPC64 class=64 pcguess=1 data=,addr16,addr32,addr64
.elftype addr16 = 3 width=2 mask=0xffff offset=2
.elftype addr32 = 1 width=4
.elftype addr64 = 38 width=8
.elftype rel24 = 10 width=4 pc mask=0x03fffffc shift=2 resolve
.elfsection .text flags=6 type=1 align=64
```

**The names of `.elf`.** Put any number on a line, over any number of lines.

| Name | What it writes | Former name (an error) |
|---|---|---|
| `machine=` `name=` | the `e_machine` number and the name used in diagnostics (`name=` goes on the line of `machine=`) | `.elfmachine` |
| `class=` `rela=` | `32` / `64`, `1` (`rela`) / `0` (`rel`) | `.elfclass` `.elfrela` |
| `data=<1>,<2>,<4>,<8>` | the default types of data 1, 2, 4 and 8 bytes wide; an empty item changes nothing, `0` means "no type" | `.elfwidth` |
| `data<n>=` | the default type for width n (1-8) | `.elfwidth::<n>` |
| `extern=` `dwarf=` | the type of `.extern` with no type name, the absolute type of `-g` | `.elfextern` `.elfdwarf` |
| `diff<n>=<add>,<subtract>` | sums and differences of labels of width n | `.elfdiff::<n>` |
| `flags=` `type=` `version=` `entry=` `osabi=` `abiversion=` | the fields of the ELF header | `.elfheader` |
| `pcguess=` `relax=` `builtin=` `unit=` `rinfo=` | the setting of that name | `.elfpcguess` `.elfrelax` `.elfbuiltin` `.elfunit` `.elfrinfo` |

When `data=` (or `data4=` / `data8=`) on the same line as `class=` gives the type
of the class's width (4 bytes for 32, 8 for 64), that type is also the default of
`extern=` and `dwarf=`. Write them only when they differ.

**The attributes of `.elftype`.**

| Attribute | What it writes | Former name (an error) |
|---|---|---|
| `pc` | the type is PC-relative | — |
| `mask=` `offset=` `shift=` `bias=` | the field within the instruction (the last three go with `mask=`; 0 when left out) | `.elffield` |
| `resolve` | axx resolves a reference to a local label of the same section | `.elfresolve` |
| `anchor` | names the local symbol on the row's first relocation | `.elfanchor` |
| `encode=<function>[,1]` | the function that writes the field | `.elfencode` |
| `extra=<type>[,1]` | a companion relocation (any number) | `.elfextra` |
| `diff=<add>,<subtract>` | sums and differences of labels in fields of this type | `.elfdiff` |
| `unaligned=<type>` | the type used instead at an unaligned place | `.elfunaligned` |

`.elftype <type> <attribute> ...`, with no number, adds attributes to a type of
the built-in table or of an earlier line
(`.elftype call26 mask=0x3ffffff shift=2 resolve`; `pc` needs a line with the number).

**The names of `.elfsection`** are `flags=` `type=` `align=` `entsize=`
`link=` `info=` (the last two were `.elflink`).

**Spelling.** Items are separated by blanks, with no blank around `=` or inside a
value; a value with blanks is quoted, as in `name="My CPU"`. Names are
case-insensitive. An unknown name or an attribute in the wrong place is an error
(*.elftype: unknown or misplaced attribute 'frob'.*). For the same item the later one
wins.

**Former names.** The names in the right-hand columns above, and `.elfcfiinit` /
`.elfcfireg` (now `.elfcfi init` / `.elfcfi reg`), are errors as unknown
directives. Only attributes may follow the width of `.elftype` and the name of
`.elfsection`; a bare number there (`1`) is the same error as an unknown attribute.

```
 error - my.axx:4: '.elfmachine' is the old notation.
 error - .elftype: unknown or misplaced attribute '1'.
```

- Every declaration is a difference *laid over* the built-in table selected with
  `-m`. On a machine that is in the table, only what you write is replaced — so
  adding one type name to x86-64 with `.elftype`, or only an
  `.elf flags=`, works just as well.
- Wherever `<type>` is written, an `.elftype` name, a built-in name, or a type
  number (decimal or `0x` hex) is accepted. Names are matched without regard to
  case.
  The number is in 0..2147483647; any other number is an unknown
  type.
- The width of `data<n>=` is any of 1 to 8. A reference whose source wrote no
  `::<type name>` looks up this table by the byte width of its field. Widths
  that are not powers of two are accepted because on a machine whose word is not
  8 bits (`.bits`, section 3.10) the width of a reference is a multiple of the
  bytes per word: a three-word reference on a 12-bit machine is 6 bytes. Even on
  an 8-bit machine some ISAs have a 3-byte field (`R_MN10300_24`, for one).
- The declarations may be written anywhere. Like `.elftype` they are all
  collected once the pattern file has been read, so a declaration below its
  first use still resolves.
- A number field holds one constant expression. Text left over after it
  (`machine=0x3e,1`, `machine="164 junk"`) or a missing operand (`1+`)
  makes the field an error (*.elf machine: value must be an integer in
  0..65535, got '164 junk'.*), as an out-of-range value does; the rest used to
  be dropped silently.

**How they relate to `-m` and `-f`.** With no `-m`, the number from
`machine=` is the target; with `-m`, that wins (so one pattern file can be
used for more than one number). `-f` works the same way: without it the class
comes from `class=`, and failing that from the conventional class of the
machine (ELF64 for a machine that is not in the built-in table).

**When a declaration is missing.** A reference whose type cannot be determined
gets no relocation entry, rather than a guessed (and wrong) type number; `-d`
lists the places that were skipped. Writing `-o` with an `-m` that is not in the
built-in table warns about exactly this. The `-g` DWARF sections are likewise
written only when the absolute type is known, from `dwarf=` or the built-in
table.

**The ELF header fields.** Written as in `.elf flags=0x2a abiversion=1`.

| Name in `.elf` | ELF header field | Default | Range |
|---|---|---|---|
| `type` | `e_type` | 1 (`ET_REL`) | 0-0xFFFF |
| `flags` | `e_flags` | 0 | 0-0xFFFFFFFF |
| `version` | `e_version` | 1 (`EV_CURRENT`) | 0-0xFFFFFFFF |
| `entry` | `e_entry` | 0 | 0-0x7FFFFFFFFFFFFFFF |
| `osabi` | `e_ident[EI_OSABI]` | the `--osabi` value (0 by default) | 0-0xFF |
| `abiversion` | `e_ident[EI_ABIVERSION]` | 0 | 0-0xFF |

This is what machine-specific `e_flags` (the ARM EABI version, the RISC-V ABI
marks) are written with. A field you do not write keeps its default. The values
are constant expressions.

**The section attributes `.elfsection` sets.** A section you do not declare gets
its attributes from its name, as before.

| Name (a prefix) | `sh_flags` | `sh_type` |
|---|---|---|
| `.text` | `SHF_ALLOC` + `SHF_EXECINSTR` (6) | `SHT_PROGBITS` (1) |
| `.data` | `SHF_ALLOC` + `SHF_WRITE` (3) | `SHT_PROGBITS` (1) |
| `.bss` | `SHF_ALLOC` + `SHF_WRITE` (3) | `SHT_NOBITS` (8) |
| `.rodata`, anything else | `SHF_ALLOC` (2) | `SHT_PROGBITS` (1) |

```
.elfsection .vectors flags=0x6                  /* ALLOC+EXECINSTR, type left alone */
.elfsection .noinit flags=0x3 type=8            /* ALLOC+WRITE, SHT_NOBITS */
.elfsection .note.axx flags=0 type=7            /* no flags, SHT_NOTE, align 4 */
.elfsection .vectors2 flags=0x6 type=1 align=2  /* alignment written out: 2 */
.elfsection .rodata.str1.1 flags=0x32 type=1 align=1 entsize=1
                                     /* ALLOC+MERGE+STRINGS, entsize 1   */
```

This is how a section the name rule does not know — a machine's own vector
table, an uninitialised region that is not called `.bss`, a note section, a
string table the linker handles element by element — gets the attributes it
needs.

- The section name is matched without regard to case, and only as a whole name
  (unlike the name rule above, which matches a prefix).
- `flags=` (`sh_flags`) and `type=` (`sh_type`) are both constant expressions in
  0-0xFFFFFFFF. With no `type=` written, the type stays the one the name rule gives.
- A section made `SHT_NOBITS` (8) carries only its `sh_size`; its contents are
  not written to the file, exactly as `.bss` is treated.
- `align=` is `sh_addralign`. It must be 0 or a power of two (the ELF
  requirement); anything else is diagnosed and the declaration ignored.
- `entsize=` is `sh_entsize`: the size in bytes of one element, for a
  section that is an array of fixed-size elements. It is a constant expression
  in 0-0xFFFFFFFF, and 0 (no fixed-size element) when not written. A section
  with `SHF_MERGE` (0x10) set requires a non-zero value, since the linker cannot
  fold duplicates without knowing how wide an element is; for a string table
  (`SHF_MERGE|SHF_STRINGS`, 0x30) it is 1.

`sh_link` and `sh_info` are written with `link=` and `info=` (section 3.7.10). In
`.rela.*` and `.symtab`, both of which axx builds itself, it fills in the right
section numbers.

**The default alignment.** A section with no alignment written gets 16, except
`SHT_NOTE` (7), which gets 4. A note's `sh_addralign` has to be 4 or 8, and at
16 binutils reports `Corrupt note: alignment 16, expecting 4 or 8` and cannot
read the contents. It is 4 rather than 8 even for ELF64 because a note's
`n_namesz` / `n_descsz` padding follows the alignment, and real notes such as
`.note.gnu.build-id` are written with 4 in ELF64 too. A note that needs 8
(`.note.gnu.property`) says `align=8`.

The bundled `elfsec.axx` / `elfsec.s` are a worked example; `elfsec.s` writes a
note `readelf -n` can read, so the alignment can be checked.

**Instruction-field types — `mask=`.**

```
.elftype <type> mask=<mask> [offset=<offset>] [shift=<shift>] [bias=<bias>]
```

Declares that `<type>` packs its value into bit fields of an instruction rather
than into plain consecutive bytes, the way `.reloc` (section 3.7.5) needs. It
gives any machine what the built-in table gives AArch64: a row typed with
`.reloc t = <type>` then carries the addend "operand value - label value +
`<bias>`", and the range and alignment checks on that operand are left to the
linker. What the field holds depends on RELA or REL:

- Under RELA (`rela=1`) the field is written as 0 and the addend goes in
  the relocation entry (the shape GNU as produces).
- Under REL (`rela=0`) the addend is shifted right by `<shift>` bits and
  put back into the field, filling the set bits of `<mask>` **from the bottom
  up**. The bits outside the mask (the rest of the instruction) are kept.

- `<mask>` is the set of bits the linker writes, within the bytes of the type's
  width (from `.elftype` or the machine's name table) read as an integer in the
  target byte order. A 34-bit field split over two instruction words is one
  64-bit mask. Any of the 64 bits may be used (1 to 0xFFFFFFFFFFFFFFFF). An
  8-byte field can reach the top bit: RISC-V's `R_RISCV_CALL_PLT` covers an
  `auipc`+`jalr` pair, and read little-endian the `jalr` imm12 lands in bits
  52-63, so its mask is `0xfff00000fffff000`.
- `<offset>` (default 0) is where the field starts, in bytes from the first
  word the row emits for that operand; `r_offset` points there. A 16-bit field
  in the low half of a 32-bit word is at 2 big-endian and at 0 little-endian.
- `<shift>` (default 0, 0 to 63) is how far the addend is shifted right before
  REL writes it into the field: 2 for a field counted in 4-byte words, like
  ARM's `bl`. RELA does not use it.
- `<bias>` (default 0, -2147483647 to 2147483647) is a constant added to the
  addend. It tells the linker how far ahead of the instruction the PC points on
  machines where it does: an ARM branch counts from the instruction address
  plus 8, so the bias is -8 (GNU as gives `bl ext` the addend -8 too).
- The type may be an `.elftype` name, a built-in name or a number. Writing the
  same type again replaces the earlier declaration.
- A row whose field has another shape under the same type number can replace
  the mask with `mask=` of `.reloc` (section 3.7.5).
- Because the bits of the mask are filled from the bottom up, a type whose
  field reorders the bits of the value (RISC-V's B format, for one) cannot be
  written back under REL. Describe such a machine with RELA, as the real ABIs
  do.

```
.elftype rel24 = 10 width=4 pc mask=0x03fffffc       /* PowerPC64 bl: the LI field */
.elftype addr16_ha = 6 width=2 mask=0xffff offset=2  /* the low halfword, big-endian */

.reloc t = rel24
BL !t :: .call w4(0x48000001|((t-$$)&0x3fffffc))
.clear reloc t
```

```
bl ext+8        ->  R_PPC64_REL24  ext + 8
```

A REL example (ARM, the bundled `elfrel.axx`):

```
.elf rela=0
.elftype call = 28 width=4 pc mask=0x00ffffff shift=2 bias=-8  /* imm24, in words, PC+8 */
.elftype movw_abs_nc = 43 width=4 mask=0x000f0fff              /* imm4:imm12 */
```

```
bl   ext                   ->  eb fffffe   R_ARM_CALL         ((0 - 8) >> 2)
bl   ext+16                ->  eb 000002   R_ARM_CALL         ((16 - 8) >> 2)
movw r1,%lo16(dat+0x12345) ->  e302 1345   R_ARM_MOVW_ABS_NC  (imm12 <- low 12 bits, imm4 <- the next 4)
```

A `.extern` written without a type name does not override the type `.reloc`
gives an instruction field: only a type the source wrote (`.extern ext::abs64`)
counts as "the source file" in the priority of section 3.7.8.

**Resolved in place — `resolve`.**

```
.elftype <type> resolve
```

A field of `<type>` — a PC-relative instruction-field type with a `mask=` —
that refers to a local label of the section being assembled gets no relocation:
axx writes into it the value a linker would, `(label + addend + bias - place) >>
shift`, filling the mask's bits from the bottom up, as GNU as and llvm-mc resolve
a branch within a section. A type with an `encode=` function (section 3.7.10)
is written by that function instead, given (the field, `label + addend + bias -
place`): that is how a field whose bits are reordered is written — the AArch64
`adr`, the RISC-V B, J, CB and CJ formats, and the RISC-V `call` split over
`auipc` + `jalr`. The label must be defined in this section, and not be
`.global` or `.weak`; any other reference keeps its relocation. A value that does
not fit the field (the bits of `mask=`, after the shift) or is not a multiple
of `1 << shift` is an error, since under `-o` the range checks of the pattern are
left to the linker. A type written with `encode=<function>,1` leaves this
check to the function (section 3.7.10). Use it only for a type whose value is
a displacement checked for range: a truncating type such as SPARC's `%pc10`
would be reported as out of range. Nothing is resolved on a machine that relaxes
(`relax=1`, section 3.7.10).

```
.elftype wdisp22 = 8 width=4 pc mask=0x3fffff shift=2 resolve
```

```
start: nop
       nop
       ba start      ->  10bf fffe   no relocation (two words back)
       nop
       ba ext        ->  1080 0000   R_SPARC_WDISP22 ext
```

`sparc.axx` resolves WDISP30, WDISP22, WDISP19 and WDISP16 (an object that
branches within its sections then links with ld.lld, which cannot apply the last
three), `ppc64.axx` / `ppc64le.axx` REL24 and REL14, `mips_isa.axx` PC16,
PC21_S2, PC26_S2 and PC19_S2, `riscv64.axx` / `riscv64full.axx` BRANCH, JAL,
CALL_PLT (and RVC_BRANCH / RVC_JUMP), and `aarch64.axx` JUMP26, CALL26,
CONDBR19, TSTBR14, LD_PREL_LO19 and ADR_PREL_LO21. Each matches what llvm-mc 19
resolves; the page-relative and `%pcrel_hi` / `%pcrel_lo` pairs and the MIPS
`ldpc` keep their relocations, as there. `c6000.axx` resolves PCR_S21, PCR_S12,
PCR_S10 and PCR_S7 as tic6x-elf-as does.

**Example.** A description of EM_MSP430 (105), a machine axx has no built-in
table for.

```
.bits 8

.elf machine=105 name=MSP430 class=32 rela=1 data=abs8,abs16,abs32 extern=abs16
.elf flags=0x2a abiversion=1

.elftype abs32 = 1 width=4
.elftype abs16 = 2 width=2
.elftype pcrel16 = 4 width=2 pc
.elftype abs8 = 3 width=1

CALL !t :: 0xb0,0x12,t,t>>8
.reloc t = pcrel16
JMP !t :: 0x00,0x3c,t,t>>8
.clear reloc t
```

```
        .extern ext1            ->  R_MSP430_ABS16   ext1 + 0
        call    ext1
        jmp     start           ->  R_MSP430_PCR16   start + 6
```

The bundled `elfgen.axx` / `elfgen.s` are a worked example.

#### 3.7.8 The relocation type priority

The type of one reference can be decided in three places. Strongest first:

| Rank | Decided in | Written as |
|---|---|---|
| high | the source file | `::<type>` on `.extern` / `.global` / `.EQU` / an import TSV, and `.reloctype` (section 5.5.1) |
| middle | the pattern file | `.reloc <variable> = <type>` (section 3.7.5) |
| low | the default | guessed from the width of the field (`data=`, the machine's table) |

That is **default < pattern file < source file**: the source has the last word.

- The pattern file says with `.reloc` which type the field of that instruction
  normally carries. This is what gives a type to the instructions a width guess
  cannot reach (an AArch64 branch, `adrp`, and so on).
- A symbol the source typed with `::<type>` is written with that type. One
  source line can therefore change the type per symbol. Where `.reloc` has said
  "the value sits in a bit field of the instruction word", that knowledge and
  the way the addend is computed stay as they are; only the type number is
  replaced.
- A reference neither of them typed gets the default type for the width of its
  field (`data=`, section 3.7.7).

```
.reloc t = pcrel16              /* the pattern: this field is PC relative */
JMP !t :: 0x00,0x3c,t,t>>8
.clear reloc t
```

```
        .extern ext::abs16      ; a symbol the source typed
        .global start
start:
        jmp     start           ->  R_MSP430_PCR16   start + 2
        jmp     ext             ->  R_MSP430_ABS16   ext + 0
        dw      start           ->  R_MSP430_ABS16   start + 0
```

**A caution.** In a pattern file that types with `.reloc` the instructions which
refer to one symbol under two types — the AArch64 `adrp` / `add` pair — do not
write `::<type>` on that symbol in the source: both instructions would then take
that one type (section 3.7.5, "Why it cannot be stated on the symbol"). A type
that belongs to the operand position belongs in the pattern file alone.

The bundled `elfprio.axx` / `elfprio.s` are a worked example.

#### 3.7.9 The built-in tables are declarations too — `builtin=` / `pcguess=` / `--elfdesc`

The built-in tables axx carries for eleven machines (section 2.2) are nothing
more than pattern-file declarations written in advance. Every entry can be
written with the declarations of sections 3.7.6-3.7.7, and the code that writes
the ELF has no branch on the machine number.

| Table entry | The declaration that says the same |
|---|---|
| the machine's name | `.elf machine=<number> name=<name>` |
| the conventional ELF class | `.elf class=` |
| RELA or REL | `.elf rela=` |
| type names, numbers, widths, PC-relativity | `.elftype` |
| the default type per width | `.elf data=` |
| the default type of `.extern` | `.elf extern=` |
| the absolute type of DWARF | `.elf dwarf=` |
| instruction-field types (AArch64) | `mask=` of `.elftype` |
| the absolute-to-PC-relative guess (m68k) | `.elf pcguess=` |

**`.elf builtin=<0|1>`.** Writing 0 leaves the built-in table out even when the
`-m` number has one, so the description is made of the pattern file's
declarations alone. The default 1 lays the declarations over the table
(section 3.7.7). Use it for a closed description that no type of the table can
leak into.

**`.elf pcguess=<0|1>`.** With 1, a reference in a field that `.reloc` does not
type is recognised as PC-relative in two ways:

- **By the spelling.** An operand written as a label minus `$$` plus a constant
  (`.long ext-$$`, `.quad ext+8-$$`, `.short ext-$$-2`) is PC-relative: it gets
  the PC-relative type of the field's width, the constant part as its addend,
  and under RELA a field of 0 — the relocation GNU as writes for
  `.long ext-.`. A label in the section being assembled gives a constant
  instead: the distance is known, so no relocation is written and the field
  keeps it. The spelling is read the way the label differences of section 3.7.10
  are (labels, numbers, `+`, `-`, parentheses); a type written in the source on
  the label (`::<type>`) is used when its width matches.
  A label minus a label of the section being assembled is read the same way
  (`.long ext-dat` is `ext-$$` plus the distance from `dat` to the field, which
  goes in the addend), as GNU as and llvm-mc read it.
  When `diff=` (section 3.7.10) declares a pair for the field's width, the
  reference is written as that pair instead: the add type against the label,
  with the constant part, and the subtract type against a local symbol axx
  places on the field (`.Lanchor<n>`, as for `anchor`). That
  is the form llvm-mc gives RISC-V's `.quad ext-.`; RISC-V has no 64-bit
  PC-relative type.
- **By the value.** Otherwise, when the type is guessed from the field's width
  (the source wrote none) and the field does not hold the operand's value
  (the label plus the constant written with it), the pattern computed a
  displacement from it — the field of an m68k `bra.w label`, `t-$$-2` in the
  `binary_list` — and the absolute type guessed from the width is swapped for
  the PC-relative type of the same width. `.long ext+4` holds `ext+4` and stays
  absolute. The comparison is made on the bits of the field's width. The
  addend is the spelled constant plus (field - label + place - constant,
  wrapped signed to the field's width); since the field is cut to its width,
  this keeps the addend right where the place is beyond that width (a 68000
  `bra.w ext` after `.org 0x10000`, say).

Either way the PC-relative type is a data type: a type with a `mask=` (an
instruction field, such as RISC-V's `R_RISCV_BRANCH`, which is PC-relative and
4 bytes wide too) is never chosen.

**`.elftype <type> unaligned=<unaligned type>`.** In a field `.reloc` does not type
(data), when the type decided is this one and the field's offset in its section
is not a multiple of the field's width, the unaligned type is used instead. It
is for machines with relocation types for unaligned places: `sparc.axx` gives
`r64` / `r32` / `r16` the types `R_SPARC_UA64` / `UA32` / `UA16`, as llvm-mc
does. It is looked at after the type is guessed from the width and after the
`pcguess=` swap. `--elfdesc` writes the declarations in order of type number.

```
.elftype r64 = 32 width=8 unaligned=ua64
        .section .data
        WORD    ext             ; .data+0 -> R_SPARC_32
        XWORD   ext+8           ; .data+4 -> R_SPARC_UA64 (4 is not a multiple of 8)
```

The spelling is read rather than the value because the value alone cannot tell
`ext-$$` from `ext+<constant>`: under `-o`, `$$` is relative to the start of the
section (section 3.7.10), so the value of `ext-$$` has the same shape as `ext`
plus a negative constant, least of all distinguishable at offset 0 of a section.

Of the built-in tables only m68k sets it; any machine may. `ppc64.axx` and
`ppc64le.axx` set it for `R_PPC64_REL64` / `REL32` / `REL16`, `riscv64.axx`
and `riscv64full.axx` for the `ADD` / `SUB` pairs, and `mips_isa.axx` for
`R_MIPS_PC32` (and the n64 composite `R_MIPS_PC32` / `R_MIPS_64`).

**`--elfdesc`.** Prints the description in effect — the built-in table of the
`-m` machine with the pattern file's declarations laid over it — to standard
output as the declarations of section 3.7.7, headed by `.elf builtin=0`, and stops without
assembling. No source file is needed.

```
$ axx any.axx -m 183 --elfdesc
.elf builtin=0 machine=183 name=AArch64 class=64 rela=1 pcguess=0 unit=byte
.elf data2=pc16 data4=pc32 data8=abs64 extern=pc32 dwarf=abs64
.elftype abs64 = 257 width=8
.elftype abs32 = 258 width=4
...
.elftype movw_uabs_g0 = 263 width=4 mask=0x1fffe0
.elftype call26 = 283 width=4 mask=0x3ffffff
...
```

Pasting this into a pattern file (or including it) gives the same ELF with no
built-in table. That the output matches byte for byte has been checked for all
eleven built-in machines and the bundled ELF pattern files. To describe a new
machine close to one in the table, copying that machine's `--elfdesc` and
editing it is the quick way.

Types are written by name, and by number where they have none. The ELF header
fields, `.elfsection` (with `link=` / `info=`) and `.elfgroup` appear only when the pattern file wrote
them (the built-in tables carry none of them). The `unit=`, `diff=`,
`extra=`, `encode=` and `rinfo=` of section 3.7.10 and the `.elfcfi`,
`.elfcfi init` and `.elfcfi reg` of section 3.7.11 are printed too. The
functions `encode=` and `rinfo=` name are not printed, so use the output
together with the pattern file that defines them.

The bundled `elfrel.axx` / `elfrel.s` are a worked example. They describe ARM
(EM_ARM, 40) with `builtin=0`, with no built-in table, and write REL
instruction-field types (`R_ARM_CALL`, `R_ARM_JUMP24`, `R_ARM_MOVW_ABS_NC`,
`R_ARM_MOVT_ABS`). The instruction words and relocations match llvm-mc's, and
so does the result of linking with `ld.lld -m armelf`.

#### 3.7.10 Paired relocations, write-back functions, `r_info`, units and groups

The declarations of sections 3.7.6-3.7.9 describe a machine that writes one
relocation per reference, whose fields are runs of bits, and whose `r_info` has
the ELF default layout. The declarations of this section cover the machines
outside that: ones whose linker shrinks code, ones whose REL fields are written
in an involved way, ones whose `r_info` is laid out differently, and ones that
count addresses in words.

| Declaration | What it sets |
|---|---|
| `.elftype <type> extra=<companion>[,<symbol>]` | every relocation of `<type>` gets another at the same offset |
| `.elf diff<width>=<add type>,<subtract type>` | sums and differences of labels (`a-b`, `a-b+c-d+4`, `-(a-b)`) as add/subtract relocations |
| `.elftype <type> diff=<add type>,<subtract type>` | the same for a field `.reloc` gives that type (a ULEB128, a 6-bit field and the like) |
| `.elf relax=<0>` / `<1>` | whether the linker may shrink code; with 0 a difference inside one section is a constant |
| `.elftype <type> encode=<function>[,<0\|1>]` | under REL, the function that writes the addend back into the field; with 1 it also does the range check when resolving |
| `.elf rinfo=<function>` | the function that lays out the `r_info` of each entry |
| `.elf unit=<byte>` / `<word>` | the unit of addends and symbol values (`st_value` / `st_size`) |
| `.elfgroup <name> sig=<signature> flags=<flags> members=<member>[,<member>...]` | a section group (`SHT_GROUP`) |
| `.elfsection <section> link=<sh_link> [info=<sh_info>]` | the `sh_link` and `sh_info` of a section header |

**`extra=` — a companion relocation.** Each time a relocation of `<type>` is
written, `<companion>` follows it at the same `r_offset` with addend 0. With
`<symbol>` 0 (the default) the companion's symbol index is 0; with 1 it is the
same symbol. RISC-V's `R_RISCV_RELAX` on a `call` is one: seeing it, the linker
may shrink `auipc`+`jalr` into a `jal`. A type may have several.

```
.elftype relax = 51
.elftype call extra=relax  /* call ext -> R_RISCV_CALL_PLT ext, R_RISCV_RELAX */
```

**`diff=` — sums and differences of labels.** A reference whose value is
labels added and subtracted, such as `dword a-b`, gets at the same offset, when
`diff<width>=` of `.elf` is declared for its width:

- `<add type>` against each added label;
- `<subtract type>` against each subtracted label.

The constant part (4 for `a-b+4`) goes in the addend of the first add type; an
expression with no added label (`-a+5`) puts it, negated, in the addend of the
first subtract type. The add types come first and the subtract types after (so
that a SET type, which overwrites the field, acts first). On a machine whose
linker shrinks instructions, even a difference within one section changes at
link time, so the relocations are needed (RISC-V's `R_RISCV_ADD32` /
`R_RISCV_SUB32` and the like).

- The captured expression is made of labels, numbers, `+`, `-` and parentheses.
  Each label's sign is read from the captured text, a `-` before parentheses
  negating what is inside: `a-b+c-d+4`, `-(a-b)` and `a-(b-c)` all work. An
  expression with a multiplication or the like, or with the same label twice, is
  ambiguous and gets no relocation.
- A single label with a negative sign (`-a+5`) is written with the subtract type
  alone when `diff=` is declared, and gets no relocation otherwise (an add
  type's addend cannot express it).
- Under RELA the field itself is written as 0: these types add to and subtract
  from what is in the field, so the constant goes in the addend (the shape GNU
  as and llvm-mc write). Under REL the constant is in the field.
- A width with no `diff=` gets no relocation (`-d` reports it).

**Typed differences.** On an `.elftype` line,
`diff=` gives the same relocations to a field `.reloc` types with that type.

```
.elftype sub6 = 52 width=1
.elftype set6 = 53 width=1 mask=0x3f diff=set6,sub6  /* the low 6 bits of a byte */
.reloc v = set6
ADV6 !v :: 0x40|(v&0x3f)               /* the shape of DW_CFA_advance_loc */
.clear reloc v

.elftype sub_uleb128 = 61
.elftype set_uleb128 = 60 diff=set_uleb128,sub_uleb128
.reloc v = set_uleb128
ULEB !v :: .call uleb(v)               /* a field of varying length */
.clear reloc v
```

- The field's position and width follow the type's `mask=` when it has one,
  and under RELA the mask bits are zeroed. Without `mask=` the field is the
  words the reference emitted, and their assembled value is kept (a linker
  rewrites a ULEB128 in place, keeping its length).
- The constant part is, as for any `.reloc` field, "operand value - the sum and
  difference of the labels".

**Several entries at one offset (REL).** A `diff=` pair or an `extra=`
companion puts two or more entries at the same `r_offset`. Under REL only the
first entry at an offset writes its addend back into the field, so that the
others' 0 does not wipe it out.

**`encode=` — a write-back function.** Under REL the addend is put back into
the field. For a run of bits `mask=`, `shift=` and `bias=` are enough,
but not every field is one:

- MIPS `R_MIPS_HI16`: the linker adds back the sign-extended low half of the
  following `LO16`, so the field must hold `(addend + 0x8000) >> 16`, rounded.
- Thumb `BL`: some of its bits are the exclusive or of other bits (J1 / J2).

`.elftype <type> encode=<function>` hands the write-back of the type to a
mini-language function (section 3.15). It gets (the field's value, the addend)
and returns the new field. The field's value is the type's width of words read
as an integer in the target byte order (the reading `mask=` uses);
the addend may be negative. When `mask=` is declared too, `encode=`
does the write-back (`mask=` still places the relocation and zeroes the field
under RELA). Under RELA it is called only to resolve a field in place, for a type
named by `resolve` (section 3.7.7), given (the field, the value).

```
.elftype hi16 = 5 width=4 mask=0xffff encode=hi16enc

.func hi16enc(f, a)
.return (f & 0xffff0000) | (((a + 0x8000) >> 16) & 0xffff)
.endfunc
```

```
lui 3,%hi(ext+0x18000)    ->  3c03 0002   R_MIPS_HI16 ext      ((0x18000 + 0x8000) >> 16)
```

**`,1` — leaving the range check to the function.** Written as
`.elftype <type> encode=<function>,1`, the check made when `resolve` (section
3.7.7) resolves a field in place — that the value fits the field and is a
multiple of `1 << shift` — is not made by axx but left to the function, which
reports a value that does not fit with `.raise`. Left out or 0, axx checks as
before. The value passed to the function is `label + addend + bias - place`, so
this is for a machine that counts the field from some other place. A TI
C6000 branch counts from the head of its own fetch packet (`address & ~31`), so
axx's check would wrongly reject the last seven words of the backward range.
`c6000.axx` gives a function that returns the field the pattern built as it is
and only checks that it did not overflow (the field word × 4 minus the value
passed must lie in 0 to 28) and that the target is aligned.

```
.elftype pcr_s21 = 4 width=4 mask=0x0fffff80 shift=2 resolve encode=pce21,1
```

**`rinfo=` — the layout of `r_info`.** By default an ELF64 `r_info` is
`(symbol index << 32) | type` and an ELF32 one `(symbol index << 8) | type`.
MIPS64 follows the symbol index with three one-byte types (`type3` / `type2` /
`type`), so read little-endian the type is in the top byte. The function of
`.elf rinfo=<function>` gets (symbol index, type number) and returns `r_info`.
A composite type (three types in one entry) is a type number with the three
bytes packed in, declared with `.elftype`. The same function lays out the
relocations of the `-g` DWARF sections. The ELF32 warning about type numbers
above 255 (section 3.7.7) is not given when a function lays out `r_info`.

```
.elf rinfo=rinfo64
.func rinfo64(sym, t)
.return sym | (((t >> 16) & 0xff) << 40) | (((t >> 8) & 0xff) << 48) | ((t & 0xff) << 56)
.endfunc
```

The function must take two arguments and return a number. A function that does
not exist, or takes a different number of arguments, is an error once the
pattern file has been read.

**`unit=` — the unit of addends and symbol values.** On a machine whose
words are not 8 bits (`.bits`, section 3.10) axx counts addresses in words.
ELF's `r_offset` and `sh_size` are always bytes, but which unit the addends and
the symbol values are in is the machine ABI's choice.

| Value | Addends | `st_value` / `st_size` |
|---|---|---|
| `byte` (default) | bytes (a word difference times the bytes per word) | bytes |
| `word` | words (as axx counts them) | words |

On a machine with 8-bit words both give the same values.

**`relax=` — whether the linker shrinks code.** With 1 (the default when a
`diff=` is declared) the linker may relax the code, so every label difference
is written as its add/subtract relocations, even one inside a section, and the
CFI of section 3.7.11 is written with relocated advances. With 0 (the default
otherwise) nothing moves at link time: a difference whose labels are all defined
in one section, with as many added as subtracted, is a constant written into the
field with no relocation, and the CFI is the plain form — what GNU as
`-mno-relax` and llvm-mc without relaxation write. A difference across sections,
or with an external symbol, still gets its pair.

```
.elf diff4=add32,sub32 relax=0
```

```
dword dat2-dat     ->  the distance, no relocation
dword ext-dat      ->  R_RISCV_ADD32 ext   R_RISCV_SUB32 dat
```

`riscv64.axx` and `riscv64full.axx` declare 0 (axx writes no `R_RISCV_RELAX`
there); `elfpair.axx`, which writes it, declares 1. `--elfdesc` prints it only
when it was declared.

**`.elfgroup` — section groups.** Writes an `SHT_GROUP` section, for a group the
linker folds with others of the same signature, as with COMDAT (flags 1,
`GRP_COMDAT`).

- `<name>` is the group section's name (usually `.group`) and `<signature>` the
  name of the signature symbol. A signature that is not in the symbol table but
  is a section's name uses that section's symbol; failing both, a warning is
  given and 0 written.
- Member sections get `SHF_GROUP` (0x200), and their relocation sections join
  the group too.
- Group sections come first in the section header table (before their members,
  as the gABI requires).
- A member that is not in the output is skipped with a warning; a group with no
  member left is not written.

**`link=` / `info=` — `sh_link` and `sh_info`.** Two more fields of an
`.elfsection` line (section 3.7.7): for a `SHF_LINK_ORDER` (0x80) section pointing
at its related section, for instance. A value is a section name (an output
section, a `.rela.*` / `.rel.*`, `.symtab`, `.strtab`, `.shstrtab` or a `-g`
DWARF section, case-insensitive) or a number (decimal or `0x` hex). A name that
is not found is written as 0, with a warning.

```
.elfsection .meta flags=0x82 link=.text  /* ALLOC+LINK_ORDER, sh_link -> .text */
.elfsection .text.foo flags=0x6
.elfgroup .group sig=foo flags=1 members=.text.foo   /* COMDAT [foo]      */
```

**Examples.** Four bundled pairs, each checked against llvm-mc assembling the
same code.

| Pattern / source | Machine | What it shows |
|---|---|---|
| `elfpair.axx` / `elfpair.s` | RISC-V (includes `riscv64.axx`) | `extra=` (`R_RISCV_RELAX`), `diff=` (`ADD32`/`SUB32`, `ADD64`/`SUB64`, expressions of several labels, `-(a-b)`, typed `SET_ULEB128`/`SUB_ULEB128` and `SET6`/`SUB6`), `.elfgroup` (COMDAT), `link=` (`SHF_LINK_ORDER`), CFI on a relaxing machine. The relocations, the group and the section headers match llvm-mc, and the differences and the CFI rows shrink correctly through `ld.lld`'s relaxation |
| `elfmips.axx` / `elfmips.s` | MIPS32 (REL, big-endian) | `encode=` (`R_MIPS_HI16`) and `mask=` (`R_MIPS_26`, `R_MIPS_LO16`). The words and relocations match llvm-mc, and the `.text` linked with `ld.lld` matches byte for byte |
| `elfmips64.axx` / `elfmips64.s` | MIPS64 (n64, little-endian) | `rinfo=`. `readelf -r` reads the three types of each entry as it does for llvm-mc's object |
| `elfword.axx` / `elfword.s` | a toy machine with 16-bit words | `unit=word`: addends and symbol values written in words |

**Outside the scope — executables and shared libraries.** axx writes
relocatable objects (`ET_REL`). Under `-o` (and `-E`), inside a `binary_list`,
while matching a pattern (capturing operands and evaluating `error_patterns`) and
in the values of `.db` and friends (section 5.3), a label of the same section and
`$$` / `$.` are filled in relative to the section start (the linker decides where
it goes); under `-b` alone they are addresses in the flat image, where the
sections lie one after another. The arguments of built-in directives such as
`.org` are read as addresses in the flat image either way. So writing an executable (`ET_EXEC`, with program headers) would
mean axx resolving every relocation itself, type by type. That is the linker's
job, and so is a shared library (`ET_DYN`, with `.dynamic`, `.dynsym` and the hash
table). For a raw image at fixed addresses use `-b`; for an executable, hand the
`-o` output to a linker.

#### 3.7.11 CFI — building the `.eh_frame` from `.cfi_*`

`.cfi_*` directives in the source, as GNU as takes them, add an `.eh_frame`
(CIEs and FDEs) and its relocation section to the `-o` ELF: the table exception
unwinders and debuggers read to find the caller's frame at every instruction.
What depends on the machine is declared in the pattern file.

| Declaration (pattern file) | What it sets |
|---|---|
| `.elfcfi ra=<RA column> code=<code align> data=<data align> [pad=<padding>]` | the CIE's return address register, code alignment factor, data alignment factor, and the unit CIEs and FDEs are padded to (default: the pointer size) |
| `.elfcfi init <instruction>` | an initial instruction of the CIE, written as a directive without `.cfi_` (`def_cfa rsp, 8`), in the order written |
| `.elfcfi reg <name>=<DWARF number> ...` | a register name for the `.cfi_*` directives and its DWARF number |

```
.elfcfi ra=16 code=1 data=-8                     /* x86-64: RA = rip (16), code 1, data -8 */
.elfcfi init def_cfa rsp, 8
.elfcfi init offset rip, -8
.elfcfi reg rbp=6 rsp=7 rip=16
.elfsection .eh_frame flags=0x2 type=0x70000001  /* SHT_X86_64_UNWIND */
```

**The source directives.** A register is an `.elfcfi reg` name or a number; an
offset is a constant expression.

| Directive | Meaning |
|---|---|
| `.cfi_startproc [simple]` / `.cfi_endproc` | the start and end of a function (an FDE); `simple` uses no CIE initial instructions |
| `.cfi_def_cfa r, off` / `.cfi_def_cfa_offset off` / `.cfi_def_cfa_register r` / `.cfi_adjust_cfa_offset n` | the rule for the CFA (the caller's frame) |
| `.cfi_offset r, off` / `.cfi_rel_offset r, off` / `.cfi_val_offset r, off` | where a register is saved |
| `.cfi_restore r` / `.cfi_undefined r` / `.cfi_same_value r` / `.cfi_register r1, r2` | register rules |
| `.cfi_remember_state` / `.cfi_restore_state` | saving and restoring the rules |
| `.cfi_return_column r` / `.cfi_signal_frame` | the CIE's return address column; a signal frame (augmentation `S`) |
| `.cfi_window_save` / `.cfi_negate_ra_state` | `DW_CFA_GNU_window_save` (0x2d) |
| `.cfi_escape b, ...` | instruction bytes written as they are |
| `.cfi_personality enc, sym` / `.cfi_lsda enc, sym` | the personality routine and the LSDA (augmentation `P` / `L`). Encodings: absolute (0x00) or PC-relative (0x10), 2, 4 or 8 bytes or the pointer size, optionally indirect (0x80); 0xff means none |
| `.cfi_sections ...` | ignored (only `.eh_frame` is written) |

**How it is built.** A CIE has the augmentation `zR` (with `P`, `L`, `S` as
needed), and an FDE address is encoded `DW_EH_PE_pcrel|sdata4` (0x1b). Functions
with the same settings share a CIE. An advance of the location takes the
smallest of the 6-bit, 1-, 2- and 4-byte forms that fits, and every instruction
takes the form GNU as and llvm-mc use (the `_sf` form for a negative offset).
The FDE address uses the first type of the effective table, in declaration
order, that is a 4-byte PC-relative data type (not an instruction-field type):
`R_X86_64_PC32` on x86-64, `R_AARCH64_PREL32` on AArch64; on RISC-V declare
`R_RISCV_32_PCREL` with `.elftype`.

**Machines whose linker relaxes code.** When `diff4=` is declared, the
function length and every advance of the location are written with its add and
subtract types (the advances as `DW_CFA_advance_loc4`), on local symbols
`.Lcfi<n>` placed at the function start, at every point the location advances,
and at the end. The FDE address is written against such a symbol too. The table
then shrinks with the code when the linker shrinks it. The code alignment factor
must be 1 in this case.

**Errors.** A directive outside `.cfi_startproc`, a function left open, an offset
the data alignment factor does not divide, a `restore_state` with no
`remember_state`, an unknown symbol or encoding, and a pattern file with no
`.elfcfi` are errors.

The bundled `elfcfi.axx` / `elfcfi.s` (x86-64) and `elfpair.axx` / `elfpair.s`
(RISC-V, relaxing) are worked examples. On x86-64 the table `llvm-dwarfdump
--eh-frame` reads matches llvm-mc's, and with padding 4 (`pad=` of
`.elfcfi`) the `.eh_frame` matches byte for byte; AArch64 has been checked to
match too. On RISC-V, after `ld.lld`'s relaxation shrinks each `call` into a
`jal`, the rows sit where they do in llvm-mc's object linked the same way.

#### 3.7.12 `.as` — copy a variable's declarations to other variables

```
.as <variable,variable,...> = <variable>
```

Copies what the variable on the right has at that point — its `.check`, `.map`,
`.enum` and `.reloc` declarations — to the variables listed on the left. What
the right variable does not have is taken off the left ones too. When an
instruction has two or more operands that take the same set of registers, this
saves writing the same `.check` once per variable.

```
.check r = B,C,D,E,H,L,A
.as s = r
LD r,s :: 0x40|r<<3|s
```

```
ld b,c          -> 41
ld a,l          -> 7d
```

- **The copy is made where the line stands.** Like `.check`, `.as` is positional:
  it copies what the right variable has at the `.as` line. Declaring the right
  variable again later does not change the left ones. Declaring a left variable
  again later with `.check` and so on takes effect as usual.

  ```
  .check r = B,C,D,E,H,L,A
  .as s = r
  .check r = BC,DE,HL,SP          /* s keeps B..A */
  ```

- Only the per-variable declarations are copied. The captured values stay
  separate: in `LD r,s`, `r` and `s` each hold their own value. Symbols (names
  defined by `.set` or `.map`) do not belong to a variable, so there is nothing
  to copy there.
- The left side can list several variables separated by commas
  (`.as p,q = r`). Writing the right variable itself on the left does nothing.
- Copying a variable that has nothing declared takes every declaration off the
  left variables (`.clear check`, `.clear enum` and `.clear reloc` together).
- As with the other directives, a variable name written in upper case is read in
  lower case. Something that is not a variable name, or an empty side, is an
  error.
- `.reloc` is copied only under `-o` (`.reloc` itself only takes effect under
  `-o`).

**In an `.unordered` file** (3.19) every declaration holds for the whole file, so
`.as` copies what the right variable has in the whole file. The `.as` lines are
processed after all the other directives, and when the right variable is on the
left of another `.as`, that `.as` is processed first. So `.as q = p` written above
`.as p = r` and `.check r = …` still makes `q` the same as `r`. The per-variable
table built by `.map` is copied too. These are errors:

- writing the same variable on the left of two `.as` lines with different right
  variables (repeating the same right variable is fine);
- writing a `.check` / `.map`, an `.enum` or a `.reloc` for a variable that is on
  the left of an `.as`;
- `.as` lines that copy each other (a cycle).

The bundled `as.axx` / `as.s` (`-b` and `-m 62 -o`), `as_unord.axx` /
`as_unord.s`, and `as_err.axx` and `as_uerr.axx` for the errors (both with the
source `as_err.s`) are the tests of this section.

#### 3.7.13 COFF — `.coff`, `.cofftype`, `.coffsection` and `.coffsymbol`

The machine knowledge `--objfmt coff` (section 2.2.1) uses is written with these four declarations. When ELF is
written they are read and not used, so they can stand in the same pattern file.

```
.coff machine=0x8664
.cofftype abs64 = 1 width=8
.cofftype pc32 = 4 width=4 add=4
.cofftype imgrel32 = 3 width=4
```

`.coff` sets the header fields and the rules for the whole file. Only `machine=` is required.

| Attribute | Meaning | Default |
|---|---|---|
| `machine=number` | machine number (0 to 65535) | none: required |
| `flags=number`, `time=number` | Characteristics and time stamp of the file header | 0 |
| `endian=little` / `big` | byte order of the headers and tables | `little` |
| `align=number` | alignment of sections that declare none | 16 |
| `prefix=string` | put in front of the names of symbols visible outside the file | nothing |
| `weak=number` | how a weak external is searched for (1 to 4) | 3 |
| `secrel=type` | type for the positions that link the `-g` tables | not used |
| `bigobj=0` / `1` | whether to write the bigobj header | above 65,279 sections |
| `builtin=0` / `1` | whether to use the built-in section rows | 1 |
| `file=string` | name of a `.file` symbol put first (`*` is the name of the source file) | none |
| `aligncomm=0` / `1` | whether to write the alignment of `.comm` in `.drectve` | 0 |
| `filealign=number` | alignment of contents and tables within the file | 4 |
| `weakname=text` | name given to the body of a weak symbol (`*` is the name of the symbol) | `.weak.*.default` and the name of a global symbol |
| `opthdr=hex` | contents of an optional header | none |

`.cofftype type-name = COFF-number [attribute ...]` writes relocations of the type on the left with the
number on the right. The left side is an ELF type name, built in or defined with `.elftype`. A name ELF
does not have becomes a COFF-only type, used in the source as `dd func@imgrel32`.

The value stored in the field is the addend plus `add`.

| Attribute | Meaning |
|---|---|
| `width=width` | bytes of the field (1 to 8). Without it, the width of the ELF type, and failing that the width of the reference |
| `add=number` | added to the value. `REL32` on x86-64 counts from the end of the field, hence `add=4` |
| `mask=number shift=number` | shifts the value right by `shift` and puts it into the set bits of `mask`, lowest first |
| `offset=number` | moves the position recorded in the relocation away from the field that holds the value |
| `encode=function` | the new field is what `function(field, value)` returns; the function reports a value out of range with `.raise 3` |
| `noadd` | the type takes no addend; one that is not 0 is an error |
| `pair=number[,function]` | adds a paired relocation at the same position, whose symbol field holds the addend (or `function(original field, addend)`) |
| `index` | writes no relocation; the field gets the number of the symbol in the symbol table (`.gfids$y` and the like) |

A value that does not fit the field is an error. Use `encode=` for instructions whose bits are scattered;
`adr`/`adrp`, `add` and `ldr`/`str` in `aarch64.axx` are examples.

`.coffsection name [attribute ...]` sets the attributes of a section. A name ending in `*`, as in
`.coffsection .rdata* ...`, applies to every section that begins with it. An exact name is stronger than
a longer prefix, which is stronger than a shorter one, and declared rows win over built-in ones.

| Attribute | Meaning |
|---|---|
| `flags=number`, `set=number`, `clear=number` | the Characteristics, bits to set, bits to clear |
| `align=number` | alignment (a power of two up to 8192; `0` leaves the alignment field empty) |
| `vaddr=number`, `vsize=number` | the VirtualAddress and VirtualSize fields of the header |
| `checksum=number`, `symclass=number` | the CheckSum field and the storage class of the section symbol |
| `comdat=symbol` | makes the section a COMDAT, led by this symbol |
| `select=rule` | `any` (default), `noduplicates`, `same_size`, `exact`, `largest` or `newest` |
| `assoc=section` | kept or dropped together with the named section |
| `name=name` | the section name written; several sections may share one name |

```
.coffsection .rdata* align=8
.coffsection .text$pick comdat=pick
.coffsection .xdata$pick assoc=.text$pick
.coffsection .text$fn_* name=.text$mn comdat=*
```

In a row with `*`, a `*` in the value of `comdat=`, `assoc=` or `name=` is replaced by the text the `*`
of the row matched. The last row above writes `.text$fn_f1` under the name `.text$mn`, as the COMDAT of
`f1`.

`.coffsymbol name [attribute ...]` says how a symbol is written. As for sections, `prefix*` is allowed.

| Attribute | Meaning |
|---|---|
| `name=name` | the name written |
| `class=number`, `type=number` | storage class (0 to 255) and type (0 to 65535) |
| `aux=contents` | contents of the auxiliary records, in hexadecimal. `{symbol}` is a number in the symbol table and `{label-label}` the distance between two labels (4 bytes each) |
| `omit=1` | leave out a symbol local to the file when no relocation refers to it |
| `weak=number` | how this weak external is searched for (1 to 4) |
| `default=symbol` | the symbol used in place of a weak symbol with no definition |

`.coffsymbol name = value [name=] [class=] [type=] [section=] [aux=]` adds a symbol that is not in the source.

```
.coffsymbol f name=?f@@YAXXZ
.coffsymbol @feat.00 = 0x800
```

`.coffsection` and `.coffsymbol` can be written the same way in the source file. A row of the source is
stronger than the rows of the pattern file.

The built-in rows, the order in which alignment is decided and examples are in
`coff_generalization_en.md`.

A new machine needs only declarations and no change to the core. For RISC-V the machine number is as
follows (take the relocation numbers from the linker you use):

```
.coff machine=0x5064
```

When a type is declared twice the later line counts. The test is `./testcoff`.

### 3.8 Optional parts (`[[ ]]`)

Double brackets mark an optional section of an instruction:

```
INC (IX[[+!d]]) :: 0xdd,0x34,d
```

`inc (ix+0x12)` emits `0xdd,0x34,0x12`; `inc (ix)` emits `0xdd,0x34,0x00`,
because lowercase variables default to 0.

When an optional part is written, its closing `]]` is read as a space:
`[[xxx]]yyy` is `xxx yyy`. Otherwise two variables would run together into
one name (`[[rep]]p` is `rep p`, not `repp`). An optional prefix can be
written this way:

```
.set REP = 0xf3
.check rep = REP
[[rep]]MOVSB :: :: ;rep,0xa4
[[rep]]p MOVSB :: :: ;rep,0x60|(p&7),0xa4
```

`movsb` gives `0xa4` and `rep movsb` gives `0xf3 0xa4`. Without `rep` the
variable is 0, so `;rep` emits nothing.

**Limits.** The combinations are tried removing zero groups first, then one, and
so on, so the form that keeps the most optional parts wins. At most 20 groups of
one pattern are treated as optional; any beyond that are always included. At
most 65,536 combinations are tried for one line; past that the pattern is treated
as not matching, even on a line it would match (a line that leaves out 9 or more
of 17 groups, for instance). Each is warned about once per pattern, with the
place of the first line it happened on. The bundled pattern files have at most
seven groups on a line and never come near the limits. Split a pattern into
several lines when it needs more groups.

### 3.9 Padding

```
.padding 0x12
```

Sets the padding byte used by alignment. Default `0x00`.

### 3.10 Word widths other than 8 bits (`.bits`)

```
.bits 12
.bits 12 big
```

For bit-slice processors and machines whose word is not a byte. Default is 8
bits and `little`.

Output is always in 8-bit units, so a 4-bit machine emits the low 4 bits per
byte, and an 11-bit machine emits (low 8, high 3) or (high 3, low 8) depending
on endianness. Unused bits within a byte are masked to 0.

When `.bits` is in effect, **the location counter counts words, not bytes**.
For a byte-addressable machine such as x86_64, `.bits` is unnecessary.

### 3.11 Include

```
.include "file.axx"
```

On the pattern side this is processed *after* macro expansion, so a macro can
generate the `.include` line itself. Each included file is macro-expanded in
turn and inherits the macros defined by the top-level pattern file.

### 3.12 Escapes in expressions

Expression evaluation stops at the escape character `\`. The escaped part is
deferred and processed again within the pattern file.

An escaped character in a pattern matches the same character in the source.
`\ ` is the one way to write a space that must be there: it matches only a
space escaped as `\ ` in the source (chapter 5), while a plain space in a
pattern matches zero or more blanks. `\\` matches a source `\\`.

```
LEAQ r, [ s + t * !h \+ !i ] :: 0x48,0x8d,0x04,((@h)-1)<<6|t<<3|s,i
```

matches `leaq rax,[rax+rbx*(2+2)+0x40]`, and

```
LEAQ r,(s+t*!Ph+!Pi) :: 0x48,0x8d,0x04,((@h)-1)<<6|t<<3|s,i
```

matches the parenthesized form `leaq rax,(rax+rbx*(2+2)+0x40)`.

The escape also ends a **name** that would otherwise run on. A variable name
continues over lowercase letters, digits and `_`, so an underscore meant as a
separator has to be escaped where a capture precedes it:

```
MRS xt,S!S[p0]a\_!S[d8]b\_C!S[d16]c\_C!S[d16]e\_!S[d8]f
T   xt,!v\_!w
```

The first matches `mrs x0,s3_3_c4_c2_0`, binding the five fields separately;
the second matches `t x0,3_5` as 3 and 5. Written without the escapes, both
lose the separator, because the underscore is swallowed into a variable name. `aarch64.axx` uses the first form
for the generic system-register spelling. Section
[3.3](#33-case-and-variables) has the rule this follows from.

### 3.13 Negative index displacements

```
mov rax,[rbp-8]
```

matches

```
MOV RAX,[RBP+!e]
```

When the matcher meets `-` in the source where the pattern has `+`, it matches
the two against each other, skips the pattern's `+`, and hands the expression —
starting at the `-` — to the expression evaluator. No special notation is
needed in the pattern file.

### 3.14 Custom error messages (`.error`)

```
.error n = "Message text"
```

Registers the text shown for error code `n` — the same `n` an
`error_patterns` condition raises with `;n` (section 3.4). Two of the six
built-in codes (4, and 7 and above) ship with no message (section 9); `.error`
gives them one, and can also override the text of an existing code (1, 2, 3,
5, 6). `n` must be a non-negative integer expression; the message must be a
double-quoted string literal, with the same `\n` `\t` `\r` `\"` `\\`
`\xHH` `\uHHHH` `\UHHHHHHHH` escapes as `.INCLUDE` filenames (section 3.11).

```
.error 4 = "Immediate value not representable in this addressing mode."
.error 9 = "Shift amount out of range."
ADD A,!v :: v<0||v>0xff;4 :: 0xc6,v
SHL A,!v :: v>7;9 :: 0xd0,v
```

`add a,300` now reports code 4 with the message above instead of the default
empty text; `shl a,9` reports the newly-defined code 9. Like `.set`, a
later `.error` for the same `n` overrides an earlier one — but unlike
`.set`, the table has no meaningful notion of region-dependent
redefinition, so in practice one `.error` per code near the top of the file is
the natural style. A code that is never given a message still raises its
error and still blocks the output file from being written; only the printed
text stays blank, exactly as for an undeclared code today.

#### 3.14.1 `.echo` — debug output from a body line

```
.echo(<item>, <item>, ...)
```

A debug print that can be written on a **body line** of a pattern file. It writes
one line to stderr and emits no words, so adding or removing it never changes the
bytes produced.

An item is either a `"..."` string literal or a pattern-layer expression, and the
two can be mixed. Strings print as they are, values as signed 256-bit decimal, and
the items of one `.echo` are joined with spaces onto one line. `.echo()` prints an
empty line. The formatting comes from the routine shared with the mini language's
`.echo` (section 3.15) and the macro layer's `!echo` (section 7), so all three
agree.

```
.set N = 7
.echo("head", 1+2, "#N=", #N)      /* -> head 3 #N= 7 */
.echo("tab:\there", "colon::ok")   /* -> tab:<TAB>here colon::ok */
.echo()                            /* -> an empty line */
```

The escapes in a string are the same four as in the mini language's `.echo` —
`\\` `\"` `\n` `\t` — and any other `\` is an error. A `/*` or a `::` inside
a string prints as written (section 3.1, "Inside strings").

**When it prints.** Matching walks the pattern table again for every source line,
so an `.echo` line runs once per source line. Where you write it does not change
that count (matching scans the whole table to pick the most specific pattern). It
stays silent during the trial encodings that only measure instruction length and
during pass 1 while relaxation is still converging, so exactly one line is printed
per assembled line. Running once per source line does slow matching down, so
remove it once the debugging is done.

The expressions are pattern-layer expressions, so `#name` (a `.set` numeric
symbol), labels and `$$` can be written (section 6.3). Pattern variables `a`-`z`
are cleared before a directive line is evaluated, so they hold no value there.

`.echo` cannot be written inside a `.sub` (section 3.7.2). An `.echo` in the body
of a `.func` is a mini language statement (section 3.15).

### 3.15 Mini language (`.func` / `.call`)

A `binary_list` element may be `.call name(argument, ...)`, which runs a
function written in a small procedural language and emits the words that
function produces — the values it passes to `.emit`, followed by its return
value if it has one. The language has assignment, `.if`/`.elif`, `.while`,
`.for`, recursion, arrays and strings, so an encoding that cannot be written as a fixed
expression can be computed instead. `.echo` prints to stderr without emitting
anything, for working out why a function produced what it did (the same `.echo`
can also be written on a body line of a pattern file; section 3.14.1).

A function is defined at the top level of a pattern file:

```
.func <name>(<parameter, parameter, ...>)
<statements>
.endfunc
```

Everything between the header and the matching `.endfunc` is the body; those
lines are never matched as ordinary pattern lines. Parameters may be empty
(`.func name()`, or just `.func name`) — the same shape as the `.call name(...)`
that invokes it.

```
MOV a,!b,!c :: .call name(a,b,c)
```

The arguments at the call site are ordinary axx pattern expressions, so `a`,
`b` and `c` there mean the captured pattern variables. Inside the function they
become its parameters, which are local to the call. `.call` is one
comma-separated element like any other, so it can be mixed with plain values:

```
MIX !e :: 0x90,.call rep(e),0xff
```

An argument written `[e1, e2, ...]` is an **array**. An element is written the same
way as an argument: a number expression, `"..."`, the name of a string symbol,
another array, or `.call g(argument, ...)`. `[]` is the empty array. A leading `;`
leaves the element out when it is 0 or empty, and `;;` always does.

A `.call g(...)` as an argument or an element is the return value of `g`; when `g`
emitted words with `.emit`, it is an array of those words followed by the return
value. Only `,` or the end may follow it.

```
NEST !x :: .call f(.call g(x),[1,.call g(2)])
```

```
LOG !v :: .call table([0x11,0x22,v],3)
```

An argument written `"..."` is a **string** (see "Strings" below). A comma or a
parenthesis inside the string does not split the arguments.

```
MSG !n :: .call func1(n,"text")
```

**A value carries the text of its variable.** When an argument is just a pattern
variable, the text the variable captured from the source goes along with the
value. Inside the function, `.exp(v)`, `.islabel(v)`, `.islinked(v)`, `.isglobal(v)` and `.isweak(v)` examine it.
Any capture form works.

```
SPELL !x,r :: .call spell(x,r)
.func spell(x, r)
.echo(x, .exp(x), .exp(r))        /* spell 1+2*3,rb -> 7 1+2*3 rb */
.endfunc
```

- `.exp(v)` is the text as a string, the same text the template
  `{{.exp(variable)}}` emits (section 3.18).
- The text follows the value through assignments, arguments, return values and
  array elements. A computed value (`v+1`) and a literal have no text, and giving
  one to these three is an error (*'.exp' needs a value captured by a pattern
  variable; ...*). Storing a value in a global drops the text.
- Given an array, `.exp` makes an array of texts, and the other two are 1 when any
  element is.
- A parameter whose text alone is examined, and whose value the body never reads,
  is not evaluated.

`.islabel(v)` is 1 when the text names a label, and 0 when it does not. A label here is
one defined with `name:`, an external one, an `.equ` that carries a relocation
type, or a name not defined yet (a forward reference); numbers, character
constants, strings, `$$`, `#symbol`, pattern symbols and `.equ` constants do not
count. The text is scanned, not evaluated, so the answer is the same in every
pass. It is for a pseudo-instruction whose expansion is shortened for a known
value but must keep a fixed form for a symbol the linker fills in, as GNU as does
with the SPARC `set` and `setx`:

```
.reloc v = hi22 also=lo10@4
SET !v,rd :: .call setuw(rd,v)     /* set ext,%o0 -> sethi %hi + or %lo; the function tests .islabel(v) */
.clear reloc v
```

`.islinked(v)` is, under `-o`, 1 when the text names a **label whose value the
linker decides**, and 0 when it does not. Such labels are external ones (`.extern`,
`.weak`, `-i`) and labels of a section other than the one being assembled.
Under `-b` axx decides the value of every label, so it is always 0. The test is
the one by which `error_patterns` leaves a condition unjudged under `-o`
(section 3.4). Use it to check the range of a displacement only when axx decides
it, or to refuse a form that has no relocation type only when the linker does.
`c6000.axx` refuses a bnop in a compact region whose
target is a symbol the linker decides (GNU ld counts that field in 4-byte units,
section 4.10).

`.isglobal(v)` is, under `-o`, 1 when the text names a **label the source declares
`.global` (`.export`)**, and `.isweak(v)` is 1 when it names a **label declared `.weak`**;
otherwise they are 0. A label declared both ways is weak (only `.isweak` is 1). The
declaration may come after the line that uses the label (the next iteration of pass 1
sees it). Under `-b` there is no linker, so both are always 0. `.islinked` is 0 for a
`.global` or `.weak` label defined in the same section and so does not tell it from a
local label, yet the linker may replace it with another definition. Use these to give a
branch to such a target the long form, which carries a relocation (`JMP` / `Jcc` of
`x86_64.axx`).

**Named arguments and default values.** A parameter written `name=default` may be
left out by the caller, and a caller can name an argument with `name=expr` (after
the positional ones).

```
.func ins(op, len=4, tail=[0]*len)
.emit(op, len, tail)
.endfunc
A :: .call ins(1)                  /* 01 04 00 00 00 00 */
B :: .call ins(1, len=2)           /* 01 02 00 00 */
C :: .call ins(1, tail=[9])        /* 01 04 09 */
```

The defaults of the omitted parameters are evaluated in order inside the called
function, so they can read the parameters before them. A parameter after one with
a default needs a default too. A missing argument, an unknown name and an argument
given twice are errors.

**The list of a `.sub`.** When the `r` of `!S[table]r` stands for a list of values
(section 3.7.2), `.call f(r)` passes an array.

An argument that is just the name of a string symbol (section 3.6,
`.set name = "..."`) passes that **string**. It is read as if
`.call func1(10,"...")` had been written, so the same escapes are opened. The
name is case-insensitive. When the name is part of an expression, as in `msg+1`,
it is read as an expression as before; a pattern variable of the same name does
not hide it — as with `{{name}}`, the string symbol is found first.

```
.set msg = "text"
MSG :: .call func1(10,msg)          /* func1(10, "text") */
```

An argument that is just the name of an array symbol (section 3.6.1,
`.set name = [...]`) passes that **array**. Numeric items become integers;
`"..."` items and bare-name items (`AX` and so on) become strings — the same
text `{{name[i]}}` emits. A string symbol of the same name is found first.
It can be written inside an array too (`[regs]`). An argument that is just
`.global(name)` passes the whole array or string of the global.

```
.set regs = [AX,BX,0x10]
REGS :: .call func1(regs)           /* func1(["AX", "BX", 16]) */
```

The `;` modifier of [section 3.5](#35-binary_list) applies to `.call` as well:
`;.call f(a)` emits nothing when the call's whole output is a single word equal
to 0, which is how a prefix byte that is sometimes absent is written. `;;.call
f(a)` runs the call and discards its output.

#### Statements

| Statement | Meaning |
|---|---|
| `name = expression` | Assign to a local variable |
| `name[index] = expression` | Assign to an array element; `name[i][j] = …` may go any number of levels deep |
| `name[lo:hi] = expression` | Replace a range: from `lo` up to but not including `hi`, with the right side (a string for a string, an array for an array). The length may change |
| `name += expression` | `name = name + (expression)`. Any of `+ - * / % ** << >> & \| ^` may be followed by `=`; `name[i] += …` works too (not on a range) |
| `.emit(e1, e2, ...)` | Append one word per integer to the output; a string one word per byte, an array element by element (nested arrays in order) |
| `.echo(item, item, ...)` | Print strings and values to stderr — for debugging only, emits nothing |
| `.raise <expr>` | Report an error whose error code is the value of `<expr>`; an array reports each element |
| `.call name(args)` | Call another function |
| `name = .call name(args)` | Call another function and assign its return value |
| `... .call name(args) ...` | A call used as a term inside an expression — its value is the return value |
| `.if <expr> .then` / `.elif <expr> .then` / `.else` / `.endif` | Conditional; `.elif` may repeat, `.else` is optional |
| `.while(<expr>)` / `.endwhile` | Loop while the condition is true |
| `.for <name> in range(...)` / `.next` | Loop over `range(stop)`, `range(start, stop)` or `range(start, stop, step)` |
| `.for <name> in <value>` / `.next` | Loop over the elements of an array, or the bytes (numbers 0–255) of a string, from index 0. The value is copied before the loop starts, so changing it in the body does not change the elements visited |
| `.nonlocal a, b` | Bind these names to the enclosing call instead of locally |
| `.global a, b` | Bind these names to the globals made by `.let` (see "Globals" below) |
| `.return` | Return from the function. May appear anywhere in the body (top level or inside `.if`/`.while`/`.for`), any number of times |
| `.return <expr>` | Return a value from the function |
| `.endfunc` | Close the function's body (see above) |

`.emit` appends one word of `.bits` width per value — one byte at the default
width. The number of words a call emits is the instruction's length, so a
function must emit the same count in both passes for addresses to settle.

The `.if` and `.elif` lines must end with `.then`. Any number of `.elif`
branches may follow an `.if`, an `.else` may close the chain, and one `.endif`
ends the whole chain:

```
.if n > 100 .then
.emit(0xff, n & 0xff)
.elif n > 10 .then
.emit(0xfe, n & 0xff)
.else
.emit(n & 0xff)
.endif
```

`.echo` is the debugging counterpart of `.emit`: it writes to stderr and
appends nothing to the output, so adding or removing one never changes the
generated bytes. Each item is either a `"..."` string literal or an expression,
and the two may be mixed:

```
.echo("Example", n, 1)          /* -> Example 7 1 */
.echo("n=", n, "arr=", a)       /* -> n= 7 arr= [7, 14] */
```

A string prints as written, an integer as signed decimal, an array as
`[1, 2, 3]` (string elements quoted, as in `["ab", 1]`), and the items of one call share a line separated by spaces — the
same output routine the macro layer's `!echo` uses, so the two agree.
`.echo()` with no item prints an empty line. Nothing is printed while the
assembler is measuring instruction lengths or converging in pass 1, so each
line appears once per assembled instruction, not once per relaxation
iteration.

An item may also be a string built by an expression (`.echo("n=" + n)`). A
string prints as its bytes, except that a NUL (`.chr(0)`) prints as `\0`.

`.raise <expr>` reports an error whose error code is the value of `<expr>`, in
exactly the format an `error_patterns` field produces for `condition;code`
([section 3.4](#34-error_patterns)); a message registered with
`.error code = "text"` is used the same way, and an unregistered code prints
the number alone. Reporting does not stop the function — execution continues
with the next statement, so follow it with `.return` to stop there — and, like
`.echo`, it stays quiet while instruction lengths are only being measured and
during pass-1 relaxation, so each assembled instruction reports at most once.
As with a triggered `error_patterns`, the assembly fails and no output file is
written.

```
.error 3 = "immediate out of range"

MOV !n :: .call mov(n)

.func mov(n)
.if n > 255 .then
.raise 3
.return
.endif
.emit(0xb0, n)
.return
.endfunc
```

Values are 256-bit two's complement integers, the same as everywhere else in
axx. Operators, from loosest to tightest: `?:` (right associative), `||`, `&&`, `!`, comparisons
(`== != < <= > >=`), `|`, `^`, `&`, `<< >>`, `+ -`, `* / %`, unary `- + ~`,
`**`, subscript. `/` truncates toward zero and `%` takes the sign of the
dividend. `>>` is arithmetic.

A value is a number, a string or an array, and an array may hold arrays (up to 64
levels deep). The operators and built-ins follow the same rules for every kind.

- In a condition (`.if`, `.while`, `?:`, `!`, `&&`, `||`), `0`, `""` and `[]` are
  false.
- `+` is the sum of numbers, the concatenation of strings (a number is joined as
  decimal) and the concatenation of arrays (a non-array side is joined as one
  element). `*` repeats a string or an array a number of times.
- `==` and `!=` compare the contents; values of different kinds are never equal.
  `<` and the others are lexicographic for strings and arrays, and an error for
  values of different kinds.
- The other operators work on each element of an array (`[0x11,0x22] << 8` is
  `[0x1100,0x2200]`). Two arrays must have the same length.
- `.str`, `.int`, `.chr`, `.emit`, `.raise` and `.echo` take arrays too.
- `.le(v, n)` and `.be(v, n)` split `v` into an array of `n` bytes (0–32), low byte
  first / high byte first. `.emit(.le(x, 4))` emits four little-endian bytes.

Four terms are handed to the assembler's own expression evaluator instead:
`$$`, `$.`, `#name`, and a bare name that no local variable claims (read as a
label or `.equ`). Both sides are 256-bit, so the value comes back usable as it
is.

```
BR !t :: .call rel8(t)

.func rel8(target)
d = target - $.
.if d < -128 || d > 127 .then
.echo("branch out of range:", d)
.endif
.emit(d & 0xff)
.return
.endfunc
```

The bundle terms `$count`, `$slot`, `$order` and `$stop`, and `$slot(1)` and the like
(section 4.5), are read directly inside a function. Pattern variables are *not*
available there: nothing has bound them while a `.func` body runs, so pass them in
at the call site as `.call f(a,b)`. [Section 6.3](#63-what-is-available-where) has the full table.
A value derived from an undefined label comes through as 0, the same treatment
`.call` arguments get, so a huge sentinel cannot blow up a loop count.

#### Return values

`.return <expr>` returns a value, and the caller takes it with
`var = .call name(args)`:

```
.func hypot2(a,b)
.return a*a+b*b
.endfunc

.func emit_h(a,b)
v = .call hypot2(a,b)
.emit(v)
.return
.endfunc
```

The value may be a number, an array or a string; an array is passed as a copy.
The target may be an array element (`a[i] = .call f(x)`), in which case the
returned value must be a number or a string. Calling a function that returns nothing in that form is an
error.

`.call name(args)` may also appear as a term *inside* a larger expression, where
it stands for the value the function returns:

```
d = .call hypot2(a,b) + .call hypot2(c,e)
.if(.call firstdiv(n) == n)
m = t[.call idx(k)]
```

The call may be nested in the arguments of another call, and its arguments are
ordinary expressions. A function that returns nothing cannot be used this way —
it is an error, the same as in the assignment form. `.return` never closes the body — only `.endfunc` does
that — so `.return <expr>` may also be used as an early return from inside a
block, any number of times:

```
.func firstdiv(n)
i=2
.while(i<n)
.if n%i==0 .then
.return i
.endif
i=i+1
.endwhile
.return 0
.endfunc
```

When a function is called straight from `binary_list`, its return value becomes
output: a number is one word, an array is one word per element from index 0
(a string element one word per byte), and a string is one word per byte (in
text replacement mode the string also comes out as text; section 3.18).
That is in addition to whatever it passed to `.emit`, so a function that only
`.emit`s and returns nothing behaves exactly as before.

```
SEQ !n :: 0xaa,.call seq(n),0xbb

.func seq(n)
a=[]
.for i in range(n)
a[i]=0xc0+i
.next
.return a
.endfunc
```

```
seq 4                -> aa c0 c1 c2 c3 bb
```

#### Arrays

An array is written `[]`, or `[e1, e2, ...]`, or produced by slicing. An array
may also be passed as a function argument, both between functions and from a
`binary_list` call site.

```
a = []
a[3] = 5          /* a is now [0,0,0,5] — the gap is filled with 0 */
.emit(a[0])       /* 0 */
.emit(a[99])      /* 0 — reading past the end gives 0, without extending */
.emit(.len(a))    /* 4 */
b = a[1:3]        /* [0,0] — the end index is not included */
```

Assigning past the end extends the array with zeros. Reading past the end, or
at a negative index, gives `0` and leaves the array alone. Slice bounds are
clamped to the array. `.len(x)` is the length. Array elements are numbers or
strings, never arrays (`a = ["ab", 1]`, `a[i] = "x"`).

The right side of an array range replacement `a[lo:hi] = right` must be an
array. A string is not split into elements; writing one is an error. To put a
single string in as one element, wrap it in `[...]` as a one-element array.

```
a = [1, 2, 3]
a[1:2] = "qwert"       /* error: an array slice can only be given an array */
a[1:2] = ["qwert"]     /* [1, "qwert", 3] — one element replaced by one string */
a[1:2] = [7, 8, 9]     /* [1, 7, 8, 9, 3] — one element replaced by three; the length changes */
a[1:2] = []            /* [1, 3] — the element is removed */
```

(Each line shows the result when written against `a = [1, 2, 3]`.)

`+` of two arrays is a new array holding both in order; neither operand
changes. An array cannot be added to a number or a string (an error). The
length limit is the array limit, 1,048,576.

```
a = [1, 2]
c = a + [3] + [] + ["xy"]   /* [1, 2, 3, "xy"]; a stays [1, 2] */
r = r + [x]                 /* append one element */
```

#### Strings

Besides integers and arrays, a value can be a **string**. It is written `"..."`
and can be used anywhere: in an expression, assigned to a variable, as an
argument and as a return value. From a `binary_list` it is passed as in
`.call func1(10,"text")`.

A string is **a sequence of bytes**. The characters written in the source go in
as their UTF-8 bytes, so `"あ"` has length 3. Lengths and subscripts count bytes,
and both implementations give the same values.

| Written | Result |
|---|---|
| `"ab" + "cd"` | `"abcd"` (concatenation) |
| `"n=" + 7`, `7 + "!"` | `"n=7"`, `"7!"` (an integer is joined as signed decimal) |
| `"ab" * 3`, `3 * "ab"` | `"ababab"` (repetition; `""` for 0 or less) |
| `s == t`, `s != t` | Whether the contents are the same; a string never equals an integer |
| `s < t` and so on | Byte-wise lexicographic order; a string and an integer cannot be ordered (error) |
| `s[i]` | The value (0–255) of byte `i`; `0` when out of range or negative |
| `s[lo:hi]` | Substring, clamped like an array slice; `hi` is not included |
| `s[i] = v` | Rewrites byte `i`; `v` is an integer 0–255 or a one-byte string. Past the end, the string is extended with NUL (0) bytes |
| `s[lo:hi] = t` | Replaces the range with the string `t`; the length may change (`s[1:2] = "10000"` on `"abc"` gives `"a10000c"`). The bounds are clamped as for `s[lo:hi]`; `lo == hi` inserts |
| `.len(s)` | Number of bytes |
| `.str(v)` | An integer as a signed decimal string; a string is returned as is |
| `.chr(n)` | The one-byte string of value `n` (0–255) |
| `.int(s)` | Reads a string as an integer: surrounding blanks, `+` `-`, `0x` `0b` and `_` are accepted; anything else is an error |

```
.func label(n, s)
t = s + ":" + n           /* "loop:3" */
.emit(.len(t))
.emit(t)                  /* one word per byte */
.return t[0:1] * 2        /* "ll" */
.endfunc
```

Both `.emit(s)` and a string returned by a function called from `binary_list`
output each byte as one word, in order. A string can be rewritten a byte at a
time (`s[i] = 65` and `s[i] = "A"` mean the same; strings are passed as copies,
so other variables are unaffected), can be an array element, and is not usable as a
condition or in arithmetic (`.if s .then`, `s - 1`). The escapes are `\\`,
`\"`, `\n` and `\t`; any other `\` is an error. A NUL is made with `.chr(0)`.
A string may contain both `/*` and `::` (section 3.1, "Inside strings"). The
length limit is the same as for arrays.

#### Scope and nesting

Each call gets its own variables. A name read before it is set is an error, so
a typo does not silently read zero.

Functions may be defined inside other functions. An inner function is visible
to its enclosing function and resolves names outward; `.nonlocal` lets it
assign to a variable of an enclosing call rather than creating its own:

```
.func outer()
n=7
.func inner()
.nonlocal n
n=n+1
.emit(n)
.return
.endfunc
.call inner()
.call inner()
.emit(n)
.return
.endfunc
```

```
-> 08 09 09
```

`.nonlocal` must appear before the name is otherwise used in that function.

#### Globals (`.let` / `.global`)

Local variables disappear when the call returns, so on their own they cannot
carry a value from one line to the next. Make a **global** with `.let` at the
top level of the pattern file and declare it with `.global` inside a function;
reads and writes of that name then go to the global:

```
.let n=0
.func cnt()
.global n
n = n + 1
.return n
.endfunc
CNT :: .call cnt()
```

```
cnt          -> 01
cnt          -> 02
cnt          -> 03
```

- `.let name=expression` is written at the top level (like `.func`, it is not
  run by the matching scan). The expression is a mini-language expression:
  numbers, strings, arrays, earlier `.let` names and function calls. Labels,
  `$$` and `#symbol` cannot be read (the expressions are evaluated in order when
  the pattern file is read, after all the functions). A second `.let` of the
  same name replaces the value. `.let` cannot be written inside `.sub`.
- `.global a, b` inside a function binds the names to the globals instead of
  making them local. As with `.nonlocal`, it must come before the name is set
  in that function (a parameter name cannot be declared). A name with no
  `.let`, or one already declared `.nonlocal`, is an error. A global array can
  be changed in place with `a[i] = v` or `a[lo:hi] = ...`.
- A function that does not declare the name does not see the global; a local
  variable of the same name is a different variable.

**The order in which values advance.** Globals advance **one line (one slot of
a bundle) at a time in source order**. The assembler evaluates a line several
times, but every evaluation starts from a fixed value, so the result does not
depend on how many times it runs:

- At the start of each pass 1 iteration and of pass 2, the globals go back to
  their `.let` values.
- The length probe of a line and its real assembly both start from the value
  before the line. Only the real assembly carries over to the next line; a line
  that hits its `error_patterns` leaves the values unchanged.
- When the `pack` mode re-lays a bundle at the next fetch packet (section 4.6),
  the padding NOPs and the bundle are assembled again from the value before the
  bundle.
- When interactive mode (section 2.5) re-assembles a packet from a line that
  starts with `!!`, the values go back to those before the line it joins.
- If a `.call` stops with an error, its changes so far remain (the assembly
  fails).

**Reading them in pattern-file expressions (`.global(name)`).** In the expressions of
`binary_list`, `error_patterns` and directives (such as `.set X = .global(n)*16`),
`.global(name)` reads a global. An array global is read element by element with
`.global(name)[index]` (0 out of range, like `a[i]` in the mini language).

```
.let n=0
.let w=[10,20,30]
.func cnt()
.global n
n = n + 1
.endfunc
CNT :: :: .call cnt(),.global(n)      /* the value after the .call (later in the same binary_list) */
W !e :: .global(n)>2;7 :: .global(w)[e]
ALL :: .global(w)                     /* 0a 14 1e */
```

- `#name` reads only `.set` symbols. With the name of a global it is an error that
  points to `.global(name)`.
- The value is the current one. `binary_list` is evaluated from left to right,
  so an element after a `.call` reads what the call wrote. A directive's
  expression is evaluated for each source line before that line's patterns
  are tried, so it reads the value before the line changes it. The same holds
  under `.unordered` (section 3.19): `.let` is not a directive but, like
  `.func`, is evaluated in file order when the pattern file is read, so
  `.unordered` changes neither the initial values nor how they advance. A
  `.set` written before the `.let` can read it too.
- When a `binary_list` element or a `.call` argument is just `.global(name)`, a
  string or an array is used whole. A string, or an array without an index, in the
  middle of an expression is an error.
- An assembly source expression cannot read a global.

**Reading a later line's value (look-ahead `.global(name, k)`).** `.global(name, k)`
reads the global `name` as it is just after the line **k lines ahead** (k is an
expression, 1 or more) has been assembled. This is for machines such as TriMedia
that write the format of the next instruction into the current one.

```
.let fmt=0
.func setfmt()
.global fmt
fmt = $count
.endfunc
.epic 0,0 => (.global(fmt,1)<<4)|2     /* the high 4 bits: the count of the next line's bundle */
A !a :: .call setfmt(),a               /* the count of its own bundle into fmt */
```

- Lines are the source lines that are not empty after their labels
  (instructions, bundles, and data lines such as `.db`); a line with only a
  label does not count. With no such line ahead, the value is 0 (an array's
  elements are all 0).
- The values come from the previous pass. Pass 1 repeats until, besides the
  addresses of the labels, the per-line values of the globals read ahead
  equal those of the previous iteration (the first iteration reads 0), and
  pass 2 reads the last iteration's values. A look-ahead value may change the
  length of an instruction. Values that oscillate stop with an error, like
  oscillating labels.
- An array element is read as `.global(name, k)[index]`. A name with no `.let` and
  a k under 1 are errors.
- It is used only in pattern file expressions. In interactive mode (no source
  file) there are no passes and it reads 0.

`vliwahead.axx` with `vliwahead.s`, `vliwaheadr.axx` (instructions whose length
changes) with `vliwaheadr.s`, and the errors `vliwaheaderr.axx` with
`vliwahead_err.s` are bundled as examples.

The bundled `letread.axx` (and `letreadu.axx`, the same contents reordered
under `.unordered`) is assembled with `letread.s`. `itanium.axx` uses globals
to remember the sizes of `alloc` and map `in0`, `loc0` and `out0` to register
numbers (section 4.11).

So a later slot of a bundle can read what an earlier slot did. The bundled
`letglobal.axx` records the register each slot writes in a global array and,
like Hexagon's new-value operands, encodes "the distance to the earlier slot
that wrote this register":

```
.let wr=[-1,-1,-1,-1]
.func slot(r)
.global wr
wr[$slot] = r
.endfunc
.func use(r)
.global wr
k = $slot
j = k - 1
.while(j >= 0)
.if wr[j] == r .then
wr[k] = -1
.return 0x80 | (k - j)
.endif
j = j - 1
.endwhile
.raise 9
.return 0x80
.endfunc
SET r :: .call slot(r),0x40|r
USE r :: .call use(r)
```

```
set r3 !! nop !! use r3   -> 43 00 82
```

`letglobal.s` checks that a serial number advances exactly once per line,
including a forward reference whose length is fixed by the pass 1 iterations and
a bundle re-laid by `pack`. The error examples are `letglobal_err.axx`
(`.global` at run time) and `letdecl_err.axx` (`.let` when the file is read).

#### Example

A sieve, and an instruction whose encoding is a Collatz step count:

```
PRIMES !n  :: .call sieve(n)
COLLATZ !n :: .call collatz(n)

.func sieve(n)
mark=[]
mark[n]=0
i=2
.while(i*i<n)
.if mark[i]==0 .then
j=i*i
.while(j<n)
mark[j]=1
j=j+i
.endwhile
.endif
i=i+1
.endwhile
.for k in range(2,n)
.if mark[k]==0 .then
.emit(k)
.endif
.next
.return
.endfunc

.func collatz(n)
c=0
.while(n!=1)
.if n%2==0 .then
n=n/2
.else
n=3*n+1
.endif
c=c+1
.endwhile
.emit(c)
.return
.endfunc
```

```
primes 50            -> 02 03 05 07 0b 0d 11 13 17 1d 1f 25 29 2b 2f
collatz 27           -> 6f
```

The same material is kept as a standalone document in `MINI.md` (Japanese) and
`mini_en.md` (English).

#### A worked example from a real ISA

`aarch64_logical_mini.axx` encodes the AArch64 logical-immediate group
(AND / ORR / EOR / ANDS / TST, 32- and 64-bit) this way. ARM's `DecodeBitMasks`
run in reverse is split across four functions — `highbit`, `find_e`, `pack_rs`
and `emit_logical` — which leaves each instruction line short:

```
AND  d,n,#!v ::v==0;3,v==0xFFFFFFFFFFFFFFFF;3 :: .call emit_logical(v,1,0,n,d,64)
```

[Appendix A.3](#a3-aarch64-logical-immediate) gives the same encoding written
instead as a single chained-ternary `binary_list`, which is what the mini
language is there to replace. Both compute in the same 256-bit arithmetic; what
the function form gains is that each call has its own local scope, so its
working variables cannot collide with the pattern layer's captured ones, and
that one body serves both widths — the 32-bit forms only bound the element-size
search to 32 instead of 64, where the `binary_list` version needs the width
folded into the expression.

#### Functions called while writing the ELF

Besides `.call` in a `binary_list`, two declarations have axx call a function
while it writes the `-o` ELF (section 3.7.10).

| Declaration | Arguments | Return value |
|---|---|---|
| `.elftype <type> encode=<function>[,<0\|1>]` | (the field's value, the addend) | the new field written back under REL |
| `.elf rinfo=<function>` | (symbol index, type number) | the `r_info` of a relocation entry |

They take two arguments and return a number (not an array or a string); anything else is an
error. The addend may be negative (it arrives as a 256-bit two's complement
value, so `>>` and `&` pick out the bits needed). Values passed to `.emit` here
produce no output words.

#### Limits

The language is Turing complete, so a buggy pattern file could otherwise hang
the assembler. These caps stop that and report the offending line instead:

| Cap | Value |
|---|---|
| Statements executed per `.call` | 4,000,000 |
| Call nesting | 128 |
| Words emitted per `.call` | 1,048,576 |
| Array length, string bytes | 1,048,576 |
| Expression nesting (parentheses, `[ ]`, unary `-` `+` `~` `!`) | 1,000 |
| Statement nesting (`.if` `.elif` `.while` `.for`) | 1,000 |

The last two are syntax limits and are reported when the pattern file is read.

An argument that came from an undefined label is passed as `0`, so a
forward reference cannot blow a loop count up during the first pass.

### 3.16 `.passthru` — letting unmatched lines through

By default a source line that matches no pattern is a `Syntax error` (code 1)
and the output is discarded. `.passthru` switches that to **emitting the line as
text, unchanged, instead of failing**. It is meant for translator use (the text
templates of section 3.5.2): write patterns for the lines you want to rewrite
and let the rest through.

```
.passthru          /* the same as on */
.passthru on      /* let lines through */
.passthru off     /* stop letting lines through (the default) */
```

The newline at the end of a line is not this directive's business. Write `.eol`
(section 3.17) alongside it when you want one source line to become one output
line.

A line let through is treated exactly as if a pattern whose encoding field was
`"<that line>"` had matched: one UTF-8 byte becomes one output word, the
location counter advances by that much, and, with `-V`, the text goes to
standard output.
The same text is produced in both passes, so labels after such a line still get
the right address.

```
.bits 8
.passthru
.eol
.map r = AX,BX,CX
.set rn = [AX,BX,CX]
MOV r,!e::"LD {{rn[r]}},0x{{.hex(e)}}"
```

```
	mov	bx,5        ->  LD BX,0x5
	xyzzy	foo, bar    ->  xyzzy foo, bar     /* let through */
	r1 = r2 + r3        ->  r1 = r2 + r3       /* let through */
```

What comes out is **the line as it was offered to the matcher**: tabs and runs of
spaces squeezed to one space, a `;` comment removed, and a leading label
definition removed (the label is still defined). In text replacement mode
(section 3.18) that comment and that label definition come back into the output
spelled as they were written, and so does the line's leading indentation (spaces
and tabs).

The pattern file is scanned in full for every source line, so `.passthru` acts as
a setting for the whole file (the last one in the file wins).

Built-in assembly directives such as `.ascii` and `.resb` (section 5.3) are
handled before this, so they keep their meaning. A **misspelling** such as
`.aling`, on the other hand, is let through — with pass-through on, a typo flows
into the output instead of being reported.

### 3.17 `.eol` — a newline per line

A setting for text conversion: it **appends one newline word (`\n`) to every line
that produced output**. One source line becomes one output line without writing
`\n` into every text template.

```
.eol          /* the same as on */
.eol on      /* append a newline per line */
.eol off     /* do not (the default) */
```

```
.bits 8
.eol
.map r = AX,BX,CX
.set rn = [AX,BX,CX]
MOV r,!e::"LD {{rn[r]}},0x{{.hex(e)}}"
NOP::"NOP"
```

```
	mov	ax,0x10     ->  LD AX,0x10\n
	nop                 ->  NOP\n
```

- Only the **output words** get it. The text sent to standard output (the
  translator's own output under `-V`) does not, because that is already printed
  one line at a time — so a `-b`/`-o` file gains the newlines while standard
  output looks exactly as before.
- A line that produced no output word gets nothing (a comment-only line, a
  pattern that emits nothing, a directive line such as `.section`). Bytes written
  directly by `.ascii` and friends, and the lines of `.db` / `.dw` / `.dd` / `.dq` /
  `.do` / `.dy` / `.dz` (section 5.3), are not affected either. In text
  replacement mode (section 3.18) a comment-only line and a directive line do
  emit text, so those do get the newline.
- With `.vliw` on it does nothing, so packets stay intact.
- Lines let through by `.passthru` (section 3.16) get the newline the same way.

The pattern file is scanned in full for every source line, so this acts as a
setting for the whole file (the last one in the file wins).

### 3.18 `.textmode` — text replacement mode

The setting for rewriting a source into text in another notation (using axx as a
translator). It does five things at once.

```
.textmode          /* same as on */
.textmode on      /* text replacement mode */
.textmode off     /* off (the default) */
```

1. Turns `.passthru` (3.16) on — lines that match nothing are let through.
2. Turns `.eol` (3.17) on — one source line becomes one output line.
3. An **undefined label inside what `!L` captured is not an error**. Its value
   becomes 0, and `{{.exp()}}` still emits the text as written.
4. A `;` comment in the source is **not dropped: it comes out after the rewritten
   text** (below).
5. The line's **leading indentation (spaces and tabs) is not dropped: it comes out
   before the rewritten text** (below).

`.passthru` and `.eol` move together, so to set one of them differently write that
directive after this line (directives take effect in the order written).

In text replacement mode **`-V` writes exactly the bytes `-b` writes**, to standard
output instead of a file. That is the rewritten text and the newline `.eol` adds,
and also any output that is not text, such as the words a mini-language function
passed to `.emit` or a number it returned (section 3.15). The bytes of each word
follow `.bits` (width and byte order) as in the `-b` file. With `.eol` turned off,
no newline is added on standard output either. Outside text replacement mode `-V`
prints the text built from string templates, one line per source line, as before.

#### `!L<variable>` — the expression/label capture

Reads one expression and binds its value exactly as `!<variable>` does (3.3), and
**in addition remembers the text as written in the source**. The text template
`{{.exp(<variable>)}}` emits that text verbatim. Every capture remembers its text,
not only `!L` (see "Every capture remembers its text" below); what sets `!L` apart
is that in text replacement mode it does not reject a label defined nowhere in
the source.

```
.textmode
LXI H,!La :: "LD HL,{{.exp(a)}}"
JMP  !La  :: "JP {{.exp(a)}}"
```

```
	lxi	h,msg       ->  LD HL,msg
	lxi	h,0x1234+2  ->  LD HL,0x1234+2
	jmp	loop        ->  JP loop
```

(The right of the arrow leaves the leading indentation out; the real output carries
the same indentation as the left — see "Leading indentation" below.)

This is the case where the spelling matters and the value does not. Written with
`{{.hex(a)}}`, a label collapses into a number such as `0x122` and the label is
gone from the rewritten text. With `{{.exp(a)}}`, `msg` stays `msg` and
`0x1234+2` stays `0x1234+2`. The operand is captured with `!La` rather than `!a`
because the source being translated often names labels defined nowhere in that
file (ones defined in another file, for example). `!a` would reject such a label
as an error; `!La` reads the value as 0 and carries on. A forward reference to a
label defined later in the same file is fine with either.

- The value side keeps working. One line may use both `{{.exp(a)}}` and
  `{{.hex(a)}}`, and `error_patterns` may still test `a>0xffff;2`.
- The extent read is the same as `!<variable>`, and `!La\,` gives it a stop
  character with `\` in the same way. Surrounding blanks are trimmed off the
  remembered text.
- When the capture sat inside `[[ ]]` (3.8) and was not taken that time,
  `{{.exp()}}` is empty. A name that is not used as a variable at all is a
  mistake and is reported as an error.
- Outside text replacement mode `!L` behaves exactly like `!` (an undefined label
  is an error). The text is remembered either way.

#### Every capture remembers its text

`!L` is not the only capture that remembers its text. A variable captured by any
form of the `instruction` field keeps both its value and its text, as `!L` does,
and `{{.exp(<variable>)}}` emits that text. Written as an argument of the mini
language's `.call`, `.exp(<variable>)` passes the same text to the function as a
string (section 3.15). The only difference left in `!L` is
that it lets an undefined label through in text replacement mode.

| Form | Text emitted by `{{.exp()}}` |
|---|---|
| lowercase variable | The name of the symbol that matched (`b`, `cx` and so on) |
| `!x` | The integer expression read |
| `!Px` | The integer factor read |
| `!Fx` `!Dx` `!Qx` | The floating-point expression read |
| `!Ex` | The whole enumerated list (`a0-a2` and so on) |
| `!S[name]x` | The whole extent matched by the entry's pattern |
| `!Lx` | The expression or label read |
| `!Y[x]z` | The item name read (`z` remembers it) |

```
.textmode
.check r = B,C,D
MOV r,r2       :: "mov {{.exp(r)}}<-{{.exp(r2)}} ; {{.hex(r)}},{{.hex(r2)}}"
EXPR !a        :: "expr [{{.exp(a)}}] = {{.hex(a)}}"
LD!S[sz]s !a :: "ld [{{.exp(s)}}] = {{.hex(s)}} [{{.exp(a)}}]"
.sub sz
.B::1
.W::2
.endsub
```

```
	mov	c , b      ->  mov c<-b ; 1,0
	expr	1+2*3      ->  expr [1+2*3] = 7
	ld.b	0x10+1     ->  ld [.b] = 1 [0x10+1]
```

- Surrounding blanks and a stop character such as `\,` are not part of the text.
- `!S[name]` may be nested; the outer variable's text contains the inner extent
  (when an entry `X!S[inner]i` matches `x2`, the outer text is `x2` and the
  inner one is `2`).
- A variable inside `[[ ]]` that was not taken that time, and a lowercase variable
  left out because `.check` allows omitting it, have empty text.
- The bundled `expcap.axx` / `expcap.s` pair is the test that covers every form.

#### Leading indentation

In text replacement mode the **leading indentation (spaces and tabs) of the source
line comes out at the head of the line, spelled as it was written**. The shape of
the source is kept in the translation, so the result stays readable and still goes
through an assembler.

```
	lxi	h,msg
here:	nop
	nop
	; an indented comment-only line
```

```
	LD HL,msg
here: NOP
	NOP
	; an indented comment-only line
```

- What comes out are the tabs and spaces exactly as written (a tab stays a tab).
  Runs of spaces are squeezed to one for the matcher (section 3.16), but the
  indentation is put back as it was here.
- It is attached at the head of the whole line, after the `label:` and the `;`
  comment have been put back, so no extra blank creeps in between the indentation
  and what follows. A line with a label at its head has no indentation, so it comes
  out from column one as before.
- An empty line and a line of nothing but whitespace still emit nothing (no line of
  bare indentation is ever made).
- The indentation is attached to a line that emitted text. A line that emitted
  numbers rather than text (`.ascii` and the other built-in directives of section
  5.3) is left alone, so data is not corrupted. With `.vliw` on it does nothing, as
  `.eol` does not, so packets stay intact.
- Outside text replacement mode `.passthru` (section 3.16) is unchanged: the
  indentation is not kept.
- The label's value points at the **start of what the line emits, the indentation
  included**. Both passes emit the same text, so the size of the line and the value
  of the label agree across the two passes.

The examples in this section that use an arrow (`->`) show only the rewritten part,
with the leading indentation left out. The real output carries the same indentation
as the left of the arrow.

#### A leading `label:`

In text replacement mode a label definition at the start of a line **is emitted
at the start of the output**. The label is registered as a label and also stays
in the output spelled as written, so the rewritten text can be assembled as it
is.

```
	lxi	h,msg
here:	nop
msg:
```

```
	LD HL,msg
here: NOP
msg:
```

A line holding nothing but a label comes out as its own line. A line that emitted
numbers rather than text (`.ascii` and the other built-in directives of section
5.3) is left alone, so data is not corrupted. With `.vliw` on it does nothing, as
`.eol` does not, so packets stay intact.

The label's value points at the **start of what the line emits, the indentation and
the label's own spelling included**. Both passes emit the same text, so the size of
the line and the value of the label agree across the two passes.

#### `;` comments

In text replacement mode a `;` comment in the source **stays in the output spelled
as written**. It comes after the rewritten text with a single blank between them.

```
	mvi	c,9		; BDOS function 9    ->  LD C,9 ; BDOS function 9
	.org	0x100		; loaded at 0x100    ->  .org 0x100 ; loaded at 0x100
here:	; a comment after a label only       ->  here: ; a comment after a label only
; a whole-line comment                       ->  ; a whole-line comment
```

- A line holding nothing but a comment comes out as **its own line**. Outside text
  replacement mode nothing is emitted for it, as before.
- A `;` inside a string `"..."` or a character literal `'x'` is real data, so it
  does not start a comment. A `;` written as `\;` becomes a plain `;` with the
  backslash taken off and does not start one either (section 3.2).
- The comment is attached to a line that emitted text and to a comment-only or
  label-only line. A line that emitted numbers rather than text is left alone, so
  data is not corrupted. With `.vliw` on it does nothing, as `.eol` does not, so
  packets stay intact.
- The comment on an `.include` line is not echoed: the lines it pulls in are
  translated first, and a comment coming out after them would read out of order.
- The label's value points at the start of the line, the comment included. Both
  passes emit the same text, so the size of the line and the value of the label
  agree across the two passes.

#### Built-in directive lines

In text replacement mode a line holding one of axx's own built-in assembly
directives (section 5) **also comes out as text**, so that lines such as `.org`
and `.section` do not vanish from the translation.

```
	.org	0x100        ->  .org 0x100
	.section .text       ->  .section .text
	.global	start        ->  .global start
buf:	.resb	16           ->  buf: .resb 16
msg:	.ascii	"Hello"      ->  msg: .ascii "Hello"
val:	.equ	0x1234       ->  val: .equ 0x1234
```

- `.org`, `.align`, `.zero`, `.ascii`, `.asciz`, `.resb`, `.resw`, `.resd`,
  `.resq`, `.db`, `.dw`, `.dd`, `.dq`, `.do`, `.dy` and `.dz` come out as text and **emit nothing of their own**. Emitting padding or
  raw data as well as the text of the line would put the content in twice and mix
  it into the rewritten text. What text replacement mode emits *is* the rewritten
  text, so a `-b` file is exactly the translated text.
- `.section`, `.endsection`, `.labelc`, `.extern`, `.reloctype`, `.export`,
  `.global` and `label: .equ <expr>` do their job as before and come out as text
  as well.
- `.include` alone is not echoed: the lines it pulls in are translated in place,
  so echoing it too would duplicate them.

The pattern file is scanned in full for every source line, so this acts as a
setting for the whole file (the last one in the file wins).

#### A string returned by `.call`

In text replacement mode, when a `.call` written in `binary_list` (section 3.15)
returns a **string**, that string **comes out as text as well**: its bytes go to
the `-b` file and the same string is printed by `-V`, exactly as a `"..."` text
template would. The leading `label:`, the `;` comment and the indentation are put
around it in the same way, and it joins up with `"..."` templates on the same line.

```
.textmode
.func ld(d,s)
.return "LD " + .exp(d) + "," + .exp(s)
.endfunc
.func id(x)
.return .exp(x)
.endfunc
MOV r,r2  :: .call ld(r,r2)
MVI r,!La :: "LD ",.call id(r),",",.call id(a)
```

```
start:	mov	a,b	; copy   ->  start: LD a,b ; copy
	mvi	c,msg+1      ->  	LD c,msg+1
```

- Only the returned string becomes text (what the `-v` listing shows as text, and
  what the label and the comment are put around). Words passed to `.emit` and a
  number or an array returned are not text, but they still come out on `-V`,
  because `-V` writes the same bytes as `-b` in text replacement mode (above).
- `;.call` emits nothing when the string is empty, and `;;.call` discards it, as
  with `"..."`. An empty string returned without `;` still counts as text, so the
  label and the comment of the line come out.
- A string holding a NUL (`.chr(0)`) goes to `-b` in full, but the text stops just
  before the first NUL.
- Outside text replacement mode a returned string is output to `-b` only, as before.
- The bundled `callstr.axx` / `callstr.s` pair is the test of this.

#### Example: 8080 to Z80

The bundled `8080toz80.axx` is this mode at work: it reads Intel 8080 source and
writes Zilog Z80 source text for the same program.

```sh
axx 8080toz80.axx hello8080.s -V > helloz80.s
```

`hello8080.s`, the bundled input (its comments are written in Japanese):

```
        .org 0x100        ; .COM は 0x100 にロードされる
start:
        mvi c,9          ; BDOS function 9 = print $-terminated string
        lxi d,msg        ; DE = アドレス of msg
        call 0x0005      ; BDOS entry at 0005h
        ret              ; CP/M に戻る

msg:    db 'Hello, world$'
```

and the `helloz80.s` that comes out:

```
        .org 0x100 ; .COM は 0x100 にロードされる
start:
        LD C,9 ; BDOS function 9 = print $-terminated string
        LD DE,msg ; DE = アドレス of msg
        CALL 0x0005 ; BDOS entry at 0005h
        RET ; CP/M に戻る
msg: db 'Hello, world$'
```

Its operands are captured with `!L` and emitted with `{{.exp()}}`, so `msg` stays
a label and `0x0005` keeps the spelling it was written with, every comment stays
where it was written, and the leading indentation is the source's own. Sending
the text to standard output is `-V`'s job, so without it nothing appears on
screen (`-b` still writes the same text to a file).

The last line, `msg: db 'Hello, world$'`, is the one line that is not
translated. `8080toz80.axx` has no `DB` pattern, so it is let through as `db`,
and `z80.axx` does not define `DB` either -- handing the `helloz80.s` that comes
out straight to `z80.axx` reports `Syntax error` on that line. To assemble the
translation as it is, write the data line as a built-in directive in the input
(`msg: .db "Hello, world$"` or `msg: .ascii "Hello, world$"`, section 5.3): lines holding a built-in directive
come out as text unchanged (see "Lines holding a built-in directive" below), so
`z80.axx` takes them as they are. The passthrough itself is `.textmode` working
as designed -- it is what makes the translated and untranslated lines tell
themselves apart in the output.

#### Example: Intel syntax to AT&T syntax

The bundled `intel2att.axx` is a larger example of the same mode: it rewrites
x86-64 source written in Intel syntax into AT&T syntax that GNU as takes as it
is.

```sh
caxx intel2att.axx intel2att.s -V > att.s
caxx intel2att.axx intel2att.s -V | as --64 -o att.o -
```

It does five things:

- swaps the operand order (`dst,src` to `src,dst`);
- puts `%` on registers and `$` on immediates;
- rewrites `[base+index*scale+disp]` as `disp(%base,%index,scale)`;
- derives the `b`/`w`/`l`/`q` suffix from the size override (`QWORD PTR` and
  friends) or from the register width;
- substitutes the mnemonics whose spelling differs (`cqo` to `cqto`, `cdq` to
  `cltd`, `stosd` to `stosl` and so on).

Immediates and memory operands are told apart the NASM and axx way: a bare label
operand, as in `mov rdi, msg`, is the address itself as an immediate (`movq $msg,
%rdi`). In GNU as's Intel syntax (`.intel_syntax`) the same spelling means the
memory at msg, the opposite. When translating source written for GNU as, write
`[msg]` for the memory and `offset msg` for the address; those mean the same in
both conventions and are translated as intended.

```
        mov     rsi, offset msg          ->  movq $msg, %rsi
        mov     eax, 4                   ->  movl $4, %eax
        add     rsp, 8*4                 ->  addq $8*4, %rsp
        mov     rax, [rbx+rcx*8+32]      ->  movq 32(%rbx,%rcx,8), %rax
        mov     byte ptr [rdi+rcx], 0x41 ->  movb $0x41, (%rdi,%rcx)
        lea     rsi, [rip+msg]           ->  leaq msg(%rip), %rsi
        movzx   eax, byte ptr [rsi]      ->  movzbl (%rsi), %eax
        push    qword ptr [rbx+8]        ->  pushq 8(%rbx)
        jne     start                    ->  jne start
        cqo                              ->  cqto
```

Three things carry the weight of how it is written. Register names and mnemonics
are declared with `.set` as sets of names, and `!Y[set]variable`
([section 3.6.3](#363-symbol-capture-y)) captures the *index* of the one that
matched. Because it is an index, looking another set up with the same index
yields the AT&T spelling directly. Labels and expressions are captured with `!L`
and emitted with `{{.exp(…)}}`, so both `8*4` and `msg` keep the spelling they
were written with. And writing out the 28 memory-operand shapes (`[B]`, `[B+D]`,
`[B+I*S+D]`, `[RIP+D]`, …) for four operand sizes and three ways of spelling the
size override is not something to do by hand, so the macro layer's `!def` and
`!while` ([section 7](#7-macro-layer)) generate them. The expanded pattern table
can be read with `caxx intel2att.axx -p out.axx`.

Forms it does not cover (a `lock` prefix on a two-operand instruction,
`push word ptr`, …) come through unchanged by `.textmode` passthrough, so what
was translated and what was not is visible in the output.

#### Example: AArch64 to x86_64 — porting a bf interpreter

The bundled `a64tox64_axx.axx` translates AArch64 assembly into x86_64
assembly. The output is in the notation axx's own `x86_64.axx` assembles, so the
whole path from translation to linking stays inside axx. As a worked example it
turns `bf_aarch64.s`, a Brainfuck interpreter written for AArch64, into an
x86_64 executable.

```sh
caxx a64tox64_axx.axx bf_aarch64.s -V | cat a64ext.s - > bf_x64.s
caxx x86_64.axx bf_x64.s --osabi FreeBSD -o bf.o
caxx x86_64.axx a64rt_axx_freebsd.s --osabi FreeBSD -o a64rt.o
ld -static -e __a64_start bf.o a64rt.o -o bf
./bf mandelbrot.bf
```

On Linux, build `a64rt_axx.s` with `--osabi Linux` and link with `-e _start`.
`a64ext.s` is one line that declares the runtime's names with `.extern`; it goes
in front of the translated text.

The bundled scripts `bfsh/bf_x64_freebsd.sh` and `bfsh/bf_x64_linux.sh` run these steps
and build `build_bf_freebsd/bf` or `build_bf_linux/bf`. Given a `.bf` file as an
argument, they run it afterwards; given just `run`, they run the bundled
`mandelbrot.bf`. `AXX=paxx` makes them use the Python
implementation. The Linux build also runs under FreeBSD's Linuxulator
(`linux64.ko`). FreeBSD's `ld` brands its output as FreeBSD, so when
`bf_x64_linux.sh` runs on FreeBSD it re-brands the result with
`brandelf -t Linux` after linking. These and the scripts that run the bf
interpreters for the other CPUs are described in
[Appendix A.4](#a4-running-the-bf-interpreters--bfsh).

```
        ldr x19, [sp]               ->  mov rbx, [rsp]
        cmp x19, #2                 ->  cmp rbx, 2
        b.ge open                   ->  jge open
        adrp x1, usage              ->  lea rsi, [RIP+usage]
        add  x1, x1, :lo12:usage    ->  ; :lo12:usage (adrp で計算済み)
        ldrb w9, [x20, x21]         ->  movzx r10, [r12+r13*1]
                                        mov [RIP+__a64_x9], r10
        cbz  w9, done               ->  mov r11, [RIP+__a64_x9]
                                        test r11d, r11d
                                        jz done
        svc  #0                     ->  call __a64_svc
        bl   putc                   ->  call putc
                                        mov rdi, rax
        ret                         ->  mov rax, rdi
                                        ret
```

It does four things.

- **Register mapping.** The argument registers `x0`–`x5` go to `rdi` `rsi` `rdx`
  `rcx` `r8` `r9` in SysV order, `x8` to `rax`, and the callee-saved `x19`–`x23`
  to `rbx` and `r12`–`r15`. The ones x86 has no room for (`x6`, `x7`, `x9`–`x18`,
  `x24`–`x28`) live in 8-byte slots in the runtime (`__a64_x9` and so on), with
  `r10` and `r11` as scratch registers.
- **Calling-convention glue.** `ret` moves the return value from `rdi` (x0) to
  `rax`, and `bl` moves it from `rax` back to `rdi`. Frame entry and exit such as
  `stp x29, x30, [sp, #-N]!` are mapped too.
- **System calls.** `svc #0` calls the runtime's `__a64_svc`, which looks the
  AArch64 Linux number up in a table and issues `syscall`; the FreeBSD runtime
  also turns FreeBSD's carry-flag error convention into Linux's negative return
  value.
- **Process entry.** The source reads argc from `[sp]` at entry. The FreeBSD/amd64
  kernel passes the address of argc in `rdi` and moves `rsp` 8 bytes off it to
  keep 16-byte alignment, so the FreeBSD runtime's `__a64_start` sets `rsp` to
  `rdi` before it jumps to `_start`.

Its 133 lines expand into 1,884 patterns through the macro layer
([7](#7-macro-layer)). Register names are sets, `!Y`
([3.6.3](#363-symbol-capture-y)) captures which register matched by number, and
the same number picks the x86 spelling, the same technique as `intel2att.axx`.
The translated bf runs `mandelbrot.bf` and gives the same output (48 lines,
6,240 bytes) as a reference interpreter written in C; this was checked on
FreeBSD/amd64.

#### Example: structured assembly to imperative assembly

The bundled `structx64.axx` lowers x86_64 **structured assembly** into
**imperative assembly** that `x86_64.axx` assembles as it is. Only the lines of
structured constructs are rewritten, into `cmp`, a conditional jump and
generated labels; every other line (ordinary instructions, labels, directives,
comments) passes through unchanged by the `.textmode` passthrough.

```sh
caxx structx64.axx sample.sx -V > sample.s
caxx x86_64.axx sample.s -o sample.o
ld sample.o -o sample && ./sample ; echo $?     # 163
```

The bundled `sample.sx` is a Linux program that sums the multiples of 3 from 1
to 20, adds 100 when the sum exceeds 15, and returns the result as its exit
code (its comments are written in Japanese). To run it under the FreeBSD
Linuxulator, add `brandelf -t Linux sample` after linking.

**Syntax** (case-insensitive):

| Construct | Meaning |
|---|---|
| `IF a op b` … `ELSEIF a op b` … `ELSE` … `ENDIF` | Conditional. Any number of `ELSEIF`s; `ELSE` is optional |
| `WHILE a op b` … `ENDW` | Loop tested at the top |
| `REPEAT` … `UNTIL a op b` | Loop tested at the bottom; exits when the condition holds |
| `BREAK` / `CONTINUE` | Leave the innermost loop / go on to its next iteration |
| `BREAK IF a op b` / `CONTINUE IF a op b` | Conditional `BREAK` / `CONTINUE` |

- `op` is a signed comparison `==` `!=` `<` `<=` `>` `>=` or an unsigned one
  `u<` `u<=` `u>` `u>=`.
- `a` and `b` are written in the notation of `x86_64.axx`: registers,
  immediates, label expressions, `[...]`, `[...]B` and
  `BYTE` / `WORD` / `DWORD` / `QWORD [...]`. They go into `cmp a, b` spelled as
  written.
- Blocks nest to any depth. `BREAK` / `CONTINUE` skip over any `IF`s in between
  and refer to the innermost `WHILE` / `REPEAT`. `CONTINUE` inside `REPEAT` goes
  on to the `UNTIL` test.

**Example of the translation** (part of `sample.sx`; the lines between `endw`
and `repeat` are left out). The input

```
	while ecx <= 20			; i が 20 以下の間
	  if edx != 0			; 3 の倍数でなければ
	    inc	ecx
	    continue
	  endif
	  add	ebx, ecx
	  inc	ecx
	endw
	repeat
	  inc	edi
	  break if edi u>= 1000
	until DWORD [rsi] u< 1
```

becomes

```
	
_S1_cont:
	cmp ecx, 20
	jg _S1_end ; i が 20 以下の間
	  cmp edx, 0
	je _S2_0 ; 3 の倍数でなければ
	    inc ecx
	    jmp _S1_cont
	  
_S2_0:
_S2_end:
	  add ebx, ecx
	  inc ecx
	jmp _S1_cont
_S1_end:
	
_S4_top:
	  inc edi
	  cmp edi, 1000
	jae _S4_end
	
_S4_cont:
	cmp DWORD [rsi], 1
	jae _S4_top
_S4_end:
```

`IF` / `WHILE` / `UNTIL` jump over a clause on the **inverted** condition (`jg`
for `<=`), and `BREAK IF` / `CONTINUE IF` jump on the condition **as written**.
Labels have the form `_S<block number>_<name>`, where the name is the clause
number of an `IF` (`0`, `1`, …) or `end`, and `cont`, `top` or `end` for a
loop. The source comments and indentation stay before and after the rewritten
text.

**How it is written:**

- **The block stack is mini-language globals.** The arrays `sid` (block
  number), `skind` (kind: IF, WHILE, REPEAT, IF after ELSE) and `spart` (which
  clause of an IF), declared with `.let` (3.15), keep their values from line to
  line, so `IF` pushes a block and `ENDIF` pops it.
- **One line produces several lines.** The `binary_list` of each construct
  calls a function with `.call`, and the function returns a string containing
  `"\n"`. In text replacement mode the returned string becomes the text (see
  "A string returned by `.call`" above). An axx label can only stand at the
  start of a line, so output that begins with a label begins with a newline;
  that is why empty lines appear in the output.
- **Operands keep their spelling.** The sub table `.sub opd` (3.7.2) lists the
  operand shapes (`!La`, `[!La]` and `[!La]` with a size keyword), and
  `!S[opd]a` captures the whole operand and passes it to the functions,
  where `.exp(a)` returns the spelling as written for any capture.
- **The per-operator patterns are generated by the macro layer.** The pairs of
  10 operators and 6 conditional constructs are generated with `!def` / `!while`
  (7). Its 23 lines expand into 77 patterns (`caxx structx64.axx -p out.axx`
  shows them).
- **Mismatched blocks are errors.** `.error` (3.14) attaches messages to codes
  90 to 94, and the functions `.raise` them.

```
Line 1 Error code 91 ENDIF without IF:
Line 2 Error code 94 BREAK/CONTINUE outside loop:
```

| Code | Message | When |
|---|---|---|
| 90 | `ELSEIF/ELSE without IF` | `ELSEIF` / `ELSE` outside an `IF` (or after its `ELSE`) |
| 91 | `ENDIF without IF` | `ENDIF` whose innermost block is not an `IF` |
| 92 | `ENDW without WHILE` | `ENDW` whose innermost block is not a `WHILE` |
| 93 | `UNTIL without REPEAT` | `UNTIL` whose innermost block is not a `REPEAT` |
| 94 | `BREAK/CONTINUE outside loop` | `BREAK` / `CONTINUE` outside any loop |

A block still open at the end of the file is not detected. If an `ENDIF` or
the like is missing, that block's labels are never written, and the next stage,
`x86_64.axx`, reports an undefined label.

To carry this to another ISA, replace the `cmp` in the function `cj`, the
conditional jumps in the arrays `jinv` / `jpos`, and the spelling of `jmp`. The
block stack and the labelling scheme stay as they are.

### 3.19 `.unordered` — order-independent directives

```
.unordered
```

Patterns do not depend on the order they are written in (3.2). In an ordinary
pattern file the directives do — a later `.set` overrides an earlier one and
`.check` applies from where it appears. In a pattern file that contains the one
line `.unordered`, **the directives no longer depend on order either**. Every
directive holds for the whole file, so it means the same whether it is written
before or after the patterns, and however the directives are arranged among
themselves. The declaration itself may go anywhere (an included file counts too).

**Rules.**

- All directives are processed before the patterns are tried for each source
  line, in this order: (1) the settings (`.symbolc`, `.bits`, `.padding`,
  `.vliw`, `.epic`, `.passthru`, `.eol`, `.textmode`), (2) `.set`, (3) the rest
  (`.check`, `.map`, `.enum`, `.reloc`, `.error`, `.echo`, the ELF description and
  so on), (4) `.as` (3.7.12).
- When a `.set` value reads the name of another `.set`, the one it reads is
  processed first, so `.set HI = #BASE+1` works when written above
  `.set BASE = 0x40`. Names are picked up as runs of letters, digits and `_`.
  Definitions that read each other are reported as a cycle.
- Each thing has one definition. Writing a `.set` of the same name, a `.check` /
  `.map` of the same variable, an `.enum` of the same variable, a `.reloc` of the
  same variable, an `.error` of the same code, or the same setting twice **with
  different contents** is an error. Repeating it word for word is fine. A
  variable on the left of an `.as` counts as defined by that `.as` (3.7.12).
  `.epic` lines are entries of a table, so any number of different ones may be
  written. Each number of a `format=` declarations (section 4.1) is a separate
  definition.
- `.clear set`, `.clear check`, `.clear map`, `.clear enum`, `.clear reloc` and `.free`, which only mean
  "from here on", cannot be used (error).
- The ELF description (`.elf*`) can be written as many times as before.

**`.map` builds a table per variable.** In an ordinary pattern file `.map`
defines the names as symbols (3.7.3). In an `.unordered` file the names and
values go into **a table of that variable alone**, and take those values only when
that variable captures them. Different variables can hold the same name with
different values, so there is no need to redefine a name with `.set`. On the
Z80, `C` is 1 as a register and 3 as a condition (carry):

```
.unordered
LD r,r2 :: 0x40|r<<3|r2
JP cc,!nn :: 0xc2|cc<<3,nn&0xff,nn>>8
RET cc :: 0xc0|cc<<3
.map r = B,C,D,E,H,L,A => 0,1,2,3,4,5,7
.map r2 = B,C,D,E,H,L,A => 0,1,2,3,4,5,7
.map cc = NZ,Z,NC,C,PO,PE,P,M
```

```
ld a,c          -> 79
jp c,0x1234     -> da 34 12
ret c           -> d8
```

The names in such a table are not visible to `#C` in an expression; define a name
with `.set` when an expression needs its value. `.check` takes its candidates
from the `.set` symbols as before.

**Existing pattern files.** A file without `.unordered` is read from top to bottom
as before, and its output does not change.

The bundled `unordered.axx` / `unordered.s` test this section. The patterns come
first, the directives after them, and the directives are in no particular order.


---

## 4. VLIW and EPIC processors

### 4.1 `.vliw`

```
.vliw <name>=<value> <name>=<value> ...
.vliw bits=128 insn=41 template=5 nop=00
```

`.vliw` lists its attributes as `name=value`, separated by spaces, in any
order; the case of the names does not matter. A value with spaces in it goes in
`"..."` (`bits="64 + 64"`). The example is an Itanium-style EPIC: a 128-bit
bundle holding three 41-bit instructions (123 bits) plus 5 template bits, with
NOP `0x00`.

| Attribute | Meaning | When left out |
|---|---|---|
| `bits=` | The bits of the bundle | (required) |
| `insn=` | The bits of an instruction | (required) |
| `template=` | The bits of the template; with `slots=`, the template mask | `0` (no template) |
| `nop=` | The code of the NOP that fills empty slots. In quotes, as in `nop="nop"`, that instruction | `0` |
| `mode=` | The mode: `fixed`, `var` or `pack` (section 4.6) | `fixed` |
| `first=` | The side of slot 0: `high` (the top) or `low` (the bottom, only in `fixed`) | `high` |
| `side=` | The side of the template: `right` (the low end) or `left` (the high end) | `right` |
| `slots=` | Scattered fields: the list of slot masks (below) | |
| `reloc=`, `pc=`, `reltype=` | The rule for relocations inside a bundle (section 4.7) | |
| `format=n` | This line is format n, chosen per bundle (below). Goes with `bits=`, `template=` and `slots=` only | |
| `nest=n` | This line is the shape of the level-n nested bundle (section 4.4). Goes with `bits=`, `insn=`, `template=`, `slots=` and `func=` only | |

- The attributes of the bundle's size (`bits=`, `insn=` and the like) go on one
  line. `slots=` (with its `template=`) and `reloc=` may follow on the same line
  or have `.vliw` lines of their own.
- An unknown attribute, one that does not belong to the kind of line, and a
  value without a name are errors (*.vliw: unknown or misplaced attribute
  '...'.*).
- `first=high` places slot 0 at the top and slots 1, 2, ... below it (with the
  template at the right end, slot 0 is the farthest from it). `first=low` places
  slot 0 at the bottom and the others above it (with the template at the right
  end, slot 0 sits just above it). Intel Itanium (IA-64) is
  `.vliw bits=128 insn=41 first=low template=5 nop=0x8000000`: the low 5 bits
  are the template, and slots 0, 1 and 2 follow above them (section 4.11).
- `.bits big` reverses the byte order of the output relative to the default
  `little`.
- Quoting the NOP, as in `nop="nop"`, makes the NOPs that fill empty slots be
  assembled from that instruction through the patterns.

The number of bytes a pattern emits must match
`(bundle bits − template bits) ÷ 8`, rounded up.

Sizes are counted in words (the bits of `.bits`, 8 by default). A one-slot
instruction takes the instruction bits rounded up to words, and the bundle is
emitted as its bits rounded up to words (16-bit words with `.bits 16`). The
NOP code that fills an empty slot is the slot's value, placed in words in the
byte order of `.bits` like an instruction (with `.bits big`, the NOP `0x1234`
of a 16-bit slot is `12 34`). The bundle is built from the instructions' words, not as an
expression, so the bundle bits may exceed 256 (the width of an expression's
integer), up to 8192. The NOP code of `.vliw` and the masks of `slots=`
may be written up to 8192 bits when written as a plain number (hex `0x...` or
decimal); as an expression they stay within the 256 bits of an expression's
integer. Template values are expressions and stay within 256 bits (section 6.4).

**Where the declarations go.** The VLIW declarations (`.vliw` and `.epic`) apply to the whole pattern file
wherever they are written. axx processes them in file order before assembling
a line and skips them while matching. When every field is a constant
(numbers, hex, operators and commas; `{}` and `$stop` in `.epic`; the mode
word; a quoted NOP; a function name; the template expression of `.epic` and
the position of `reloc=` can be anything) they are processed once. When a field is not constant (a
`.set` name, `#name`, for one), they are processed in file order together
with `.set`, `.clear set`, `.clear map` and `.free`, evaluated with the symbols' values at
their position (again for every line). An `.unordered` file follows section
3.19.

**Scattered fields (`slots=`).** For machines whose template or slots are
not contiguous fields, masks give where the fields go.

```
.vliw template=<template mask> slots=<slot 0 mask>,<slot 1 mask>,...
.vliw bits=32 insn=8 template=8 nop=0x00
.vliw template=0xf000000f slots=0x0ff00000,0x000ff000,0x00000ff0
```

- The template value goes into the set bits of the template mask, and the
  instruction in slot k into the set bits of the slot k mask, both filled from
  the lowest bit up. In the example, the low 4 bits of the template land in
  bits 3-0 and the high 4 bits in bits 31-28.
- With `slots=`, the placement by `first=` and `side=` is not used. The number of slots is the number of slot
  masks, and the template width is the number of set bits in the template
  mask. A zero template mask assembles without looking up `.epic`.
- Each slot mask has 1 to the instruction bits set, and no two masks (the
  template mask included) overlap. At most 256 slot masks. An `-o`
  relocation is always placed at the bundle's address plus the slot number
  (section 4.7).
- **Slots of different widths.** The width of slot k is the number of set
  bits in its mask, and the slot takes an instruction of `(width + 7) ÷ 8`
  bytes (the instruction bits are an upper bound, at least the widest slot).
  An instruction must start and end on slot boundaries (*an instruction of N
  byte(s) does not end on a slot boundary of the slots= bundle*); one of
  two slots or more emits the sum of their bytes. An empty slot is filled with
  that many low bytes of the NOP code, in the byte order of `.bits` (or a NOP instruction that emits that
  many bytes).

```
.vliw bits=32 insn=12 nop=0xabc
.vliw template=0xf0000000 slots=0x0fff0000,0x0000ff00,0x000000ff  /* slots of 12, 8 and 8 bits */
```

**A format per bundle (`format=`).** For machines whose fields
move or whose bundles change size from bundle to bundle (the formats of Xtensa
FLIX, TriMedia's compressed instructions), forms numbered with `format=` may be written many times.

```
.vliw format=<number> template=<template mask> slots=<slot masks> [bits=<bundle bits>]
.vliw format=1 template=0xf slots=0xfffffff0,0xffffffff00000000  /* format 1: two slots */
.vliw format=2 template=0xf slots=0xff0,0xff000,0xff00000,0xffffffff00000000
.vliw format=3 bits=32 template=0xff slots=0xffffff00      /* format 3: a 32-bit bundle */
.epic 0,0 format=1 => 0x1                                   /* two instructions: format 1 */
.epic 0 format=3 => 0x33
```

- Numbers are 1 to 255. Number 0, or `slots=` without `format=`, is the default
  format.
- A bundle chooses its format by the number in `format=` of `.epic`
  (section 4.2): its fields are filled through the masks of that format, and a
  format with bundle bits (1 to 8192) makes a bundle of that size (otherwise
  the bits of `.vliw`). Number 0 is the default format. A number with no
  declaration is an error (*no .vliw format=N*). With numbered formats,
  `.epic` is looked up even when the template mask is 0.
- In a nested bundle, the masks of the matched `.epic` line's format replace
  the masks of that level's `nest=` (section 4.4). Numbers are used only by
  fixed bundles and nested bundles; a numbered line matching a `var` or `pack`
  bundle is an error.
- `-o` relocations go to the slots of the chosen format's masks (section 4.7).

`vliwfmt.axx` (outer formats 1 to 3 and a nested format 4) with `vliwfmt.s`,
`vliwfmto.axx` (relocations in formats) with `vliwfmto.s`, `vliwlongn.axx` and
`vliwlonge.axx` (a 128-bit NOP) with `vliwlongn.s`, `vliwlongl.axx` (masks over
256 bits) with `vliwlongl.s`, and the errors `vliwfmterr.axx` to
`vliwfmterr3.axx` with `vliwfmt_err.s` and `vliwfmt_err2.s` are bundled as
examples.

**Expressions in the declarations.** As with binary_list elements
(section 3.5), an expression in a value of `.vliw` or in `.epic` is an error when text is left after it
(`.vliw template=0xf slots="0xff0 x,0xff000"`, `.epic {0},{0} => 5 7`) or an operand is
missing (`.vliw bits=32 insn=8 template=8+`). (Before, the rest was silently dropped, and
the `slots=` above lost its whole second mask.) Blanks inside and around
an expression, an empty field (0), and blanks between `}` and `,` in index
sets (`{0,1} , {0}`) are fine. The template expression and the `reloc=`
position are read when a bundle is built, so they are reported then.
`vliwjunk.axx` and `vliwjunk2.axx` with `vliwjunk.s`, `vliwjunk3.axx` with
`vliwjunk3.s`, and the blank example `vliwjunkok.axx` with `vliwjunkok.s` are
bundled as examples.

### 4.2 EPIC

EPIC patterns take a **fourth** field: the index code.

```
// VLIW
.set R1 = 1
.set R2 = 2
.set R3 = 3
.set R4 = 4
.vliw bits=128 insn=41 template=5 nop=00
.epic 1,2 => 0x8|$stop
.epic 1 => 0x01
AD a,b,c:: ::0x01,0,0,a,b,c::1
LOD d,[!e]:: :: 0x00,0x01,0,d,e,e>>8::2
```

- `.epic 1,2 => 0x8|$stop` describes a bundle of the instructions with index codes
  1 and 2, with template `0x8`, OR'd with the stop bit.
- `$stop` denotes the stop bit (the stop at the end of the bundle). In a source it is written `!!!!`.
- `AD a,b,c` has index code 1; `LOD d,[!e]` has index code 2.
- An index code is compared as a 32-bit signed integer. A value outside
  -2147483648..2147483647 (`1<<32`, `1<<64`, …) matches no index code that is in
  that range; all such values are alike, in `.epic` and in a pattern's fourth
  field. (The implementations used to cut the value to their own width, so
  `1<<64` matched index code 0 in some of them.)

**In EPIC patterns the error field must be written explicitly**, even when
empty — hence the `:: ::`.

**Stops inside a bundle.** A `$stop` written after an index in `.epic` makes
the line match only bundles with a stop (an instruction-group boundary) after
that instruction (section 4.4). It is for machines whose template depends on
where the stop is, like Itanium's M;;MI (`0x0a`) and MI;;I (`0x02`). Stops are
kept as a list of positions, so there is no limit on the number of
instructions.

```
.epic 1,2,2 => 0x00|$stop          /* MII (a stop only at the end: the value of $stop) */
.epic 1,2$stop,2 => 0x02|$stop      /* MI;;I (a stop after the second instruction) */
.epic 1$stop,1,2 => 0x0a|$stop      /* M;;MI (a stop after the first instruction) */
```

- A line matches when both the index list and the positions of the stops inside
  the bundle are the same. A `.epic` line without inner stops does not match
  a bundle that has one.
- The stop at the end of the bundle is not matched; it is the value of `$stop`
  in the template expression. A `$stop` after the last index is an error.

(The values above are a test fixture and do not correspond to real Itanium
encodings.)

**Index sets.** A position written `{a,b,...}` matches when the instruction's
index is any of the set. One line covers every list that gives the same
template (`itanium.axx` writes all its templates in 30 table lines,
section 4.11).

```
.epic {1,5,7,8,11},{2,5,7,8},{2,5,7,8} => 0x0|$stop     /* MII (A-type and nop fit too) */
```

**Index names.** The indices in a list can be given names.

```
.epic M=1,5,7,8,11 I=2,5,7,8 F=3,7,8
.epic M,I,I => 0x0|$stop                    /* MII: the same as {1,5,7,8,11},{2,5,7,8},{2,5,7,8} */
.epic M,F,{I,9} => 0xc|$stop                /* inside { }, a set together with other indices */
```

- A line `.epic Name=index,... Name=index,...` (one without
  `=>`) declares names. In an index list a name becomes its set in `{ }`; inside
  `{ }` it becomes the list itself.
- A name starts with a capital letter and goes on with letters, digits and `_`;
  case matters (a word that starts with a lowercase letter is a pattern
  variable).
- A value may use names given before it (`M2=1,5,7,8 M=M2,11`). A name is given
  before the lines that use it, and giving it again takes effect from the next
  line on. Names are shared with files brought in by `.INCLUDE`.

**Order.** `order=` of `.epic` says which slot each instruction goes to.

```
.epic {1,2},{1,2} order=sort => 0x11       /* by index, smallest first (ties keep the written order) */
.epic 3,{1,2} order=1,0 => 0x33            /* the first to slot 1, the second to slot 0 */
```

- Without it, the written order is kept. `sort` reorders by index value,
  smallest first. A list of numbers gives, for the i-th written instruction,
  the slot it goes to; it names each of 0 to (number of instructions − 1)
  once.
- An instruction that takes two slots or more (Itanium's `movl`, for one)
  moves as a whole. A list of numbers then gives the order in which the
  instructions are placed, each from the slot after the one before; when every
  instruction takes one slot, the order is the slot number.
- The `-o` relocations of a reordered instruction go to the slot it moved to
  (section 4.7).
- The table is searched from the top, and the first matching line is used.

**Format number.** `format=` of `.epic`
(`.epic <indices> format=<number> => <template>`, separated by a space from an
`order=`) is the number (0 to 255) of the format of the bundles that match the
line: they are built with the masks and bundle bits of
`.vliw format=<number>` (section 4.1). Omitted or 0, it is the default format.

**Templates that read operands.** In a template expression (the second field
of `.epic`), `variable[k]` reads the value the variable had just after the
k-th instruction of the bundle **in the written order** was assembled (the
same number as that instruction's `$slot`, from 0). An order that reorders the
instructions does not change k.

```
.epic {1,2},{1,2} order=sort => (r[0]<<4)|r[1]
.epic {1,2},{1,2},{1,2} => 0xb000|(w[$count-1]<<8)
LD r,!v :: :: 0x10|r,v,;;w:=v>>4 :: 2
```

- The value is the variable after the instruction's `binary_list` was
  evaluated, so a value computed and not emitted, such as `;;w:=…`, can be
  read too: an instruction can hand values to the template. A variable the
  instruction did not bind reads as 0.
- It is read like an ordinary variable (a variable holding an undefined label
  reports *Label undefined*).
- `k` is an expression, so `$count` and the like can be used. A k outside the
  bundle's instructions (negative, or `$count` or more) is an error and reads as
  0; a missing `]` is an error too.
- For the slot of a nested bundle (section 4.4) the variables are those just
  after its last instruction. In the template of a `.epic` line used inside
  a nested bundle, k counts its instructions in the written order.
- It works in the `fixed`, `var` and `pack` modes and in the templates of
  `nest=`.

**Instructions that read other instructions' operands.** In the pattern
expressions of an instruction inside a bundle (`binary_list` and
`error_patterns`), `variable[k]` reads the variable just after the k-th
instruction in the written order of the same bundle (of the same nested bundle
inside one) was assembled.

```
P !b :: :: b,a[0]          /* reads a of instruction 0 */
F !c :: :: c,a[2]          /* reads a of instruction 2 (a later one: the bundle is assembled again) */
```

- Reading an instruction not assembled yet (itself or a later one) reads 0
  the first time and assembles the bundle again from its start; the second
  time every `variable[k]` reads the values of the first time (mini-language
  globals and `-o` references go back to before the bundle; inside a nested
  bundle only that nested bundle is assembled again).
- A k outside the bundle's instructions is an error (*'a[5]' is out of range
  (the bundle has N instruction(s)).*) and reads as 0.
- Outside a bundle, `variable[` is an error as before. `name[…]` inside a
  mini-language function is an array, not this.

### 4.3 Non-EPIC VLIW

```
// VLIW
.set R1 = 1
.set R2 = 2
.set R3 = 3
.set R4 = 4
.vliw bits=128 insn=32 nop=0x00
AD a,b,c::0x01,a,b,c
LOD d,[!e]::0x02,d,e,e>>8
JMP !a ::0x03,a,a>>8,0
```

### 4.4 Bundling in the source

Instructions are bundled with `!!`:

```
ad r1,r2,r3 !! lod r4,[0x1234]
```

In `binary_list`, `$count` is the number of instructions joined by `!!`, and
`!!!!` at the end of a bundle sets the stop bit. `$slot` reads the position of
the instruction being assembled within its bundle (section 4.5).

The instruction in every slot of a bundle (and every instruction of a nested
bundle) is matched, like a line, from the directive state at the start of a
line (the `.check`, `.reloc`, `.enum` and `.free` declarations and the
pattern file's symbols). Declarations processed while matching an earlier
slot (a `.reloc` just before the row it hit, say) do not carry over to the
next slot (they used to).

**Stops inside a bundle.** When an instruction follows `!!!!`, or `!!`
follows it directly, the `!!!!` is a stop after the instruction before it, and
the bundle goes on. Which instructions are followed by a stop takes part in
the `.epic` match (section 4.2); the value of `$stop` is only the stop after
the last instruction of the bundle.

```
ld8 r1 = [r2] !!!! ld8 r3 = [r1] !! add r5 = r6, r7 !!!!     ; an M;;MI bundle (itanium.axx)
ld8 r1 = [r2] !!!! !!                                       ; !!!! !! at the end of a line: the stop, and the bundle goes on
ld8 r3 = [r1] !!
add r5 = r6, r7 !!!!
```

An instruction after `!!!!` used to be dropped silently. `$count` (the number of
instructions) does not count a separator holding only blanks (between
`!!!! !!`).

A bundle may be split over several lines. A line whose code (the part before
any `;` comment) ends with `!!` continues on the next line, and the bundle
closes at a line that does not end with `!!` (normally the one ending with
`!!!!`):

```
ad r1,r2,r3 !!
lod r4,[0x1234] !!          ; each line may carry a comment
jmp 0x9999 !!!!
```

This is the same as the single line
`ad r1,r2,r3 !! lod r4,[0x1234] !! jmp 0x9999 !!!!`. The `!!` may also open
the next line instead: a line continues when the next line with code starts
with `!!` (a line ending with `!!!!` does not continue, and a line starting
with `!!!!` does not start with `!!`):

```
ad r1,r2,r3
!!lod r4,[0x1234]
!!jmp 0x9999 !!!!
```

This is the same single line again, and trailing and leading `!!` may be mixed.
`;` comments are dropped, and blank or comment-only lines in between are
skipped. A line may join several instructions with `!!` before it continues,
and the first line may carry a label. The joined bundle counts as the last physical line, and the
earlier physical lines stay as blank lines, so line numbers in diagnostics and
in the `-v` listing are those of the file (as with `\` continuation). A
continuation stays inside one source file (it does not reach into a
`.include`d file) and applies to the lines after macro expansion. Interactive
mode (started without a source file, section 2.5) continues lines in the same
way: a line ending with `!!` is held, not assembled, and joined to the next
line; a line starting with `!!` is joined to the previous line with code (one
not ending with `!!!!`), and the bundle is assembled again from that line's
address and label table (the listing of the joined bundle appears once more,
at the same address, after the listing of the previous line).

These are errors (they used to drop instructions without a word): an empty
slot, with nothing before or after a `!!` (a line starting with `!!` that
follows the first code line of the file or a line ending with `!!!!`,
`ad r1,r2,r3!! !!!!`, `!!!!` alone, a line ending with `!!` followed by a line
that starts with `!!` or is `!!!!` alone, and a last line of the file that ends
with `!!`); instructions that take more bytes than the packet's slots hold;
`!!` after an instruction when the pattern file has no `.vliw`; and a directive
(anything starting with `.`) written as a slot of a bundle or as an instruction
of a nested bundle (below): `.org 6 !! ad r1,r2,r3`, `ad r1,r2,r3 !! .org 6`,
`x 1 !!& .db 2` (*directives ... are not allowed inside VLIW slots*). The
directive is refused before it is assembled, so it does not take effect (until
2026-12-10 a directive in the first slot or in a nested bundle was silently run
and left as an empty slot, and `.org` took effect only after the bundle). `!!` inside a
string is just text, and so is `\!!` (an escaped `!` followed by `!`,
chapter 5), so a line ending with either does not continue.

**Nested bundles (`!!&` and `nest=`).** Instructions joined with `!!&` in a
slot are assembled into one word, a nested bundle (Hexagon's duplex,
section 4.9).

```
.vliw nest=<level> bits=<bits> insn=<instruction bits> template=<template mask> slots=<slot masks>,... [func=<function>]
.vliw nest=1 bits=32 insn=13 template=0xe0002000 slots=0x1fff0000,0x1fff func=dxw
r5 = add(r6,r7) !! r0 = add(r0,#1) !!& r1 = memw(r2+#4)
```

- The instructions between `!!&` are assembled only from pattern lines with
  an index (the fourth field). With `nest=`, lines without an index are the
  only ones tried outside a nested bundle, so the same spelling can have one
  line as an ordinary instruction and another inside a nested bundle.
- The index list (with no inner stops) looks up `.epic` for the template and
  the order; the instructions go into the slot masks and the template into
  the template mask, filled from the lowest bit up (as with `slots=`).
- Without a function, the value is emitted as `(bits + 7) ÷ 8` bytes in the
  `.bits` byte order. With one, `function(value)` is called (it reads `$slot` and `$count` itself) and the
  words of `.emit` and the return value become the slot's words
  (section 3.15).
- The instruction in slot s takes `(width + 7) ÷ 8` bytes, the width being the
  number of set bits in the slot's mask, and there are at most as many as slot
  masks (a slot mask has 1 to the instruction bits set, at most 256 of them;
  slots may differ in width, and an instruction whose bytes differ from the
  slot the order puts it in is an error). An empty instruction and `!!&`
  when the pattern file has no `nest=` are errors. It works in the
  `fixed`, `var` and `pack` modes.
- The instructions inside carry `-o` relocations too; section 4.7 describes
  where they go.
- The VLIW declarations (`.vliw` and `.epic`) apply to the whole pattern file wherever they are
  written (section 4.1).

**Nested bundles of two levels or more.** `!!&(2)` separates the instructions
of the second level, `!!&(3)` of the third, and so on; a deeper level binds
tighter. `!!&(1)` is the same as `!!&`. The level is written in decimal with
no leading zero, from 1 to 255. A `(digits)` right after `!!&` is read as the
level, so a first-level instruction that starts with `(` is written with a
space, as in `!!& (5)`. The old `!!&&` and a wrong level such as `!!&(0)`,
`!!&(256)` or `!!&(02)` are errors (*a nested bundle separator is written
'!!&' (level 1) or '!!&(n)' (level n, 1 to 255).*). The shape of each
level is declared by a line with `nest=1` to `nest=255`.

```
.vliw nest=1 bits=32 insn=14 template=0xf0000000 slots=0x0fffc000,0x00003fff
.vliw nest=2 bits=14 insn=6 template=0x3000 slots=0x0fc0,0x003f
w 1 !! p 5 !!& q 3 !!&(2) r 9      /* [w] [ level 1 {p, level 2 {q, r}} ] */
```

- An instruction of a level-n nested bundle can itself be a deeper nested
  bundle joined with the level-(n + 1) separator. Seen from the shallower
  level, it is one instruction with index 0, and its word (or its function's
  output) is the instruction's bytes, which must number the bytes of its slot
  in the shallower level.
- A slot with no separator of a shallower level (`q 1 !!&(2) r 2`) holds the
  deeper nested bundle directly.
- A separator of a level with no declaration is an error (*... a nested bundle
  of level N, but the pattern file has no .vliw nest=N*). Nesting needs the
  first-level declaration `nest=1`.
- When the `.epic` line matched by a nested bundle has a `format=`,
  the masks of `.vliw format=` with that number replace the template and slot masks of the
  level's `nest=` (and its bundle bits, if written, the bits; a nested
  bundle stays within 256 bits, the masks within the bits, and a slot mask
  within the instruction bits, or it is an error *.vliw format=N does not fit a nested bundle*). The function is the level's `nest=`'s.
- A field-type `-o` relocation sits at the start of the outermost word, and
  its field is read and written through the slots of every level
  (section 4.7).

### 4.5 The slot number `$slot`

`$slot` in `binary_list` is the position of the instruction being assembled
within its bundle, counted from 0. In
`ad r1,r2,r3 !! lod r4,[0x12] !! jmp 0x34 !!!!`, `ad` is 0, `lod` is 1 and
`jmp` is 2. Together with `$count` (the number of instructions) it writes bits
that depend on where the instruction sits:

```
// Hexagon-style parse bits (11 on the last instruction, 10 on the others)
AD a,b,c::0x01,($slot==$count-1?0xC0:0x80)|$slot,a<<4|b,c<<1|($slot+1<$count)
```

- `$slot==$count-1` is 1 on the last instruction (the shape of Hexagon's parse bits).
- `$slot+1<$count` is 1 when the next instruction is in the same bundle (the shape of
  TI C6000's p bit).
- The number follows the order of the instructions joined by `!!`, and stays the
  same when the bundle is split over several lines with a trailing or a leading
  `!!` (section 4.4). Interactive mode counts again when a leading `!!`
  reassembles the bundle.
- On a line with no `!!` (one that is not a bundle) it is 0.
- The NOPs that fill the empty slots stay the `.vliw` NOP code; `$slot` does not
  reach them. When the NOPs are assembled from a NOP instruction instead,
  `$slot` works in them too (section 4.6).
- Inside an EPIC template expression (the value of a `.epic` line) it is 0.
- Like `$count` / `$stop`, it is available in pattern-line expressions and inside
  mini-language functions (section 6.3).

**The position after reordering, `$order`.** `$slot` is the number in the written
order. `$order` reads the position (from 0) **after** a `.epic` order
(section 4.2) reorders the instructions.

```
A !r :: :: ($order<<4)|r,($slot<<4)|0xa :: 2
B !r :: :: ($order<<4)|r,($slot<<4)|0xb :: 1
.epic {1,2},{1,2} order=sort => 0xa000|$count
a 1 !! b 2          /* b moves first: a has $slot 0 and $order 1, b has $slot 1 and $order 0 */
```

- The order is known only once the indices of the bundle's instructions are
  in, so when an instruction reads `$order` and the order changes the sequence,
  the bundle is assembled again from its first slot with the positions after
  reordering (the mini-language globals and the `-o` references go back to
  the state at the start of the line). Write the indices so that they do not
  depend on `$order`.
- When the sequence does not change (no order, or an order that keeps it),
  `$order` equals `$slot`.
- Inside a nested bundle it is the position after reordering within that
  nested bundle (by the `.epic` order of its level).
- In a bundle with an instruction of two slots or more it is the instruction's
  place in the new order (not a slot number).
- It equals `$slot` in the NOP instructions that fill a bundle, and is 0 in a
  template expression.

`vliwpos.axx`, assembled with `vliwpos.s`, is bundled as an example.

**Count, number and position of each level: `$count(n)`, `$slot(n)`, `$order(n)`.**
In the expressions of an instruction inside a nested bundle and in a template
expression, `$count` and `$slot` are the outer bundle's. The values of level n are
read with the level in parentheses.

```
R !a :: :: ($count(2)<<4)|$slot(2),($order(2)<<4)|$order(1) :: 3     /* level 2's count and number, positions of levels 2 and 1 */
w 1 !! p 0x10 !!& r 5 !!&(2) s 6 !!& q 0x20
```

- Level 0 is the outermost bundle (`$count(0)` is `$count`, `$slot(0)` is `$slot`), and
  level n is the `!!&(n)` nesting (level 1 is `!!&`). n is an expression from
  0 to 255 (an error otherwise).
- `$count(n)` is the number of instructions of the level-n nested bundle,
  `$slot(n)` the written-order number at level n, and `$order(n)` the position
  after reordering at level n. A level that is not being assembled (one that
  does not contain the current instruction) reads 0. In the template expression
  of level n, `$slot(n)` and `$order(n)` are 0.
- When `$order(n)` reads an outer level's position and that level's order moves
  the instructions, the level is assembled again at the reordered positions
  (as with `$order`).

`vliwlevel.axx` with `vliwlevel.s` and the errors `vliwlevelerr.axx` with
`vliwlevel_err.s` are bundled as examples.

`vliwslot.axx` (non-EPIC) and `vliwslote.axx` (EPIC), assembled with
`vliwslot.s`, are bundled as examples.

### 4.6 Modes (fixed / var / pack) and the NOP instruction

`mode=` of `.vliw` chooses how bundles are laid out. Left out, it is
`fixed` (case does not matter).

| Mode | Layout of a bundle | Fits |
|---|---|---|
| `fixed` | Every bundle is the bundle bits long and its empty slots are filled with NOPs (sections 4.1 to 4.3) | Itanium, fixed-length VLIW |
| `var` | The instructions are placed in source order from the lowest address, with no padding; a bundle is as long as its instructions | Hexagon (packets of 1 to 4 words), TI C64x / C64x+ (execute packets may span fetch packets) |
| `pack` | Placed as in `var`, with the bundle bits as the size of a fetch packet; only when a bundle would cross a fetch-packet boundary is the rest filled with NOPs and the bundle placed at the start of the next fetch packet | TI C62x / C67x (fetch packets of 8 words) |

- In `var` and `pack` the bundle bits and the instruction bits must be
  positive multiples of 8 and the template bits a multiple of 8 (anything
  else is an error). They must also be multiples of the word bits (`.bits`),
  and sizes are counted in words (*... multiples of the word bits (N).*).
- In `var` and `pack` the template is a word of (template bits ÷ 8) bytes, placed
  **before the instructions** (at the lower address, as a header) with
  **`side=left`** and **after them** (at the higher address) with
  **`side=right`** (the default). The bytes of the word follow `.bits`.
  The value and the order come from the `.epic` table as in `fixed` (looked
  up by the index list and the inner stops; in the template expression `$slot`
  is 0, `$count` the number of instructions and `$stop` the final stop; no
  matching line is an error). The template word counts in the bundle's
  length, so whether a `pack` bundle crosses a boundary includes it, and `$$`
  is the start of the bundle (the start of the template word when it comes
  first). With template bits 0, `.epic` is not looked up and the written
  order is kept, as before.
- When the template comes before the instructions, the `-o` relocations move
  past it as well.
- In `var` and `pack` the bytes of the instructions come out in the order the
  `binary_list` writes them, as on an ordinary line (`.bits big` does not
  reverse them).
- Instructions that take more than the bundle bits (in `pack`, the size of a
  fetch packet) are an error.
- Fetch-packet boundaries are found from the address modulo the bundle size in
  bytes.
- When `pack` pads, the bundle is assembled again at the start of the next
  fetch packet, so `$$` inside it is the address after the padding. Labels just
  defined at the current address (a label on the same line, and lines that hold
  only a label right before it) move past the padding too.
- Padding is put only before a bundle joined with `!!`. A line with no `!!` is
  placed as it is.
- When a bundle starts in the middle of a word (after an `.org`, for example),
  the odd bytes are filled with the bytes of the NOP code before the NOPs.

**The NOP instruction.** Quoting the NOP, as in `nop="nop"`, makes the
NOPs that fill the empty space be assembled from that instruction through the
patterns (the NOP code bytes become 0):

```
.vliw bits=256 insn=32 mode=pack nop="nop"
NOP::0x80|($slot+1<$count),$slot,$count,0x00
```

- `$slot` and `$count` in the padding NOPs:
  - `fixed`: `$slot` continues the numbers of the bundle's instructions, and
    `$count` is the number of instructions after padding.
  - `pack`: `$slot` counts from 0 among the padding NOPs, and `$count` is the
    number of padding NOPs. The example gathers the padding NOPs into one
    execute packet and clears the p bit of the last one.
- For the instructions in the bundle, `$count` stays the number of instructions
  joined by `!!`. Note that in `fixed` NOPs follow the last real instruction
  when the bundle is padded.
- The NOP instruction must produce the bytes of one slot (the instruction
  bits). It is an error when it does not assemble or has another length.
- An empty instruction, a directive (one starting with `.`) and an instruction
  longer than 255 bytes are errors.

`vliwvar.axx` (Hexagon-style), `vliwpack.axx` (C62x-style) and `vliwnop.axx`
(`fixed` with a NOP instruction), assembled with `vliwmode.s`, are bundled as
examples.

### 4.7 Relocations inside bundles (`-o`)

Under `-o`, a field in any slot of a bundle gets a relocation by the same rules
as on an ordinary line (chapter 8). The relocation's position (`r_offset`) and
the base of a PC-relative field come from the slot's position within the
bundle, by the rule declared with `reloc=` (below).

- `var` and `pack` bundles can always have them. A bundle that `pack` padded
  gets them at its position after the padding.
- Without `reloc=` the rule is:
  - `var` and `pack` bundles, and a `fixed` bundle whose slots are laid out
    byte by byte in source order — a template-bit count of 0, instruction bits
    that are a multiple of the word bits, bundle bits equal to the number of
    slots times the instruction bits, and `.bits big` with `first=high` or little-endian
    with `first=low` — get the
    field's byte position, as on an ordinary line (the same as
    `.vliw reloc=word pc=offset`).
  - Any other `fixed` layout (an EPIC template, slots packed at the bit level,
    a slot order opposite to the byte order, a `slots=` bundle) follows
    the Intel Itanium psABI: **the address of the bundle plus the slot
    number** (0, 1, 2, ...), a PC-relative field counts from the start of the
    bundle, and the addend is "operand − label" (the same as
    `.vliw reloc=$order pc=bundle`; the Itanium linker takes `r_offset & ~3`, the
    bundle's address, as P).
- RELA clears the field within the bytes the pattern emitted for that slot
  (the instruction bits rounded up to bytes), so `mask=` and `offset=`
  count within the slot. In a bundle whose position is an expression, REL
  writes the addend back by taking the slot's instruction out of the bundle's
  value, writing the field inside it and depositing it back (the same handling
  as a field in a nested word). An instruction spanning two slots (Itanium's
  `movl`) uses the number of the slot where the reference first appears.
- Fields that read the same label in different slots stay separate fields.
- To make a distance from the start of the packet (`label-$$`) a PC-relative
  type, use `.elf pcguess=1` or a `.reloc` type, as on an ordinary line. The
  addend is chosen so that after linking the field holds the value the
  pattern computed.
- The same holds for PC-relative types with `mask=` (instruction fields).
  The pattern counts the field's value from `$$` (the start of the packet), so
  when the field is not at the start of the packet (a later slot, or a field
  in a later word through `offset=` or an extra `@4` relocation),
  the difference is added to the addend (inside a bundle, when the PC base is
  `offset`; the difference is then that between the relocation's position and
  the start of the bundle). When `resolve` lets axx resolve
  a local label of the same section, the field gets the same value. On an
  ordinary machine, whose field is at the start of the line, the difference
  is 0.
- In a pattern file with `.vliw`, a data directive line such as `.dd ext` gets
  relocations like an ordinary line (and appears in the `-g` line table and
  the `-v` listing).

**Declaring the rule (`reloc=`).** The position, PC base and type of the
relocations inside a bundle are declared in the pattern file to match the
machine's psABI.

```
.vliw reloc=<position> [pc=<PC base>] [reltype=<function>]
.vliw reloc=$order pc=bundle         /* IA-64 (the same as the default Itanium layout) */
.vliw reloc=0 pc=bundle reltype=slotty  /* Xtensa FLIX (the bundle's address; the slot in the type) */
.vliw reloc=word                  /* the field's real byte position */
```

- A position of `word` is the field's real byte (word) position. The slot's
  instruction must sit on whole words of the bundle (its bits contiguous,
  starting at a word boundary, a whole number of words wide); then bundles
  with a template or with a slot order opposite to the byte order can use it
  too. A field in a slot that does not is an error (*slot k of the bundle does
  not lie on whole words, so 'word' cannot place a relocation in it.*).
- Any other position is an expression, and the relocation sits at **the
  bundle's address plus the expression's value** (in bytes). In the
  expression `$order` (and `$slot`) is the number of the slot that holds the field
  (in `var` and `pack`, the instruction's number after reordering). The
  expression is evaluated per bundle, so it can read symbols and `.global(name)`
  globals.
- The PC base is where the linker counts a PC-relative field from: `bundle`
  is the start of the bundle (the addend is the value the pattern counted
  from `$$`), `offset` is the relocation's position (the addend gains
  "position − start of the bundle", truncated to words on a machine whose
  words are not 8 bits). Omitted, it is `offset` for `word` and `bundle` for
  an expression.
- With a function, the type of every relocation in the bundle becomes the
  number the mini-language function returns for (type number, slot number),
  for machines whose types change with the slot, such as Xtensa's
  `R_XTENSA_SLOT0_OP` to `SLOT14_OP`. REL writes the addend back with the
  `mask=` and `encode=` of the returned type, so declare the same field
  for the types it returns. A function that is not defined is an error (*no
  function named*).
- `reloc=` with an empty value restores the default rule. Like `.vliw`,
  the declaration applies to the whole file wherever it is written (section
  4.1).
- In a bundle whose position is an expression, REL writes the addends back
  through the slot's bits in the bundle's value (whatever the bundle's size,
  including `slots=` masks over 256 bits). A field that crosses slots (one
  starting in the first slot of a two-slot instruction) cannot be written back
  and is an error (*a relocated field crosses slot k of the bundle*).
- A field of a nested bundle (`nest=`) sits at the position of the word's
  first word, by the outer bundle's rule.

```
.vliw bits=128 insn=32 nop=0x7f000000
.vliw reloc=0 pc=bundle reltype=slotty
.func slotty(t, k)
.return t + 16 * k                 /* the type in slot k is the type + 16k */
.endfunc
```

**Reordered bundles.** In a bundle whose instructions a `.epic` order
reorders, a relocation goes to the slot its instruction moved to (an
instruction of two slots or more moves as a whole). Such a bundle has a
template, so the default position is the bundle's address plus the slot
number.

**Inside a nested bundle (`nest=`).** The references of the instructions
inside are moved into the word of the nested bundle.

- A field type (a `.reloc` type with `mask=`) has its field counted from
  the instruction's word that holds the reference (`mask=`, or
  the mask in `mask=` of `.reloc`). The relocation sits at the start
  of the word (the way llvm-mc puts `R_HEX_6_X` and the like on a
  sub-instruction of a Hexagon duplex), and the field is read and written by
  taking the slot's instruction bytes out of the word level by level, working
  on the instruction's window (the field's words) and depositing them back.
  RELA clears the field, REL writes the addend back into it, a
  `resolve` type is resolved and filled in by axx, and an `encode=`
  type is written by its function from the window's value, all as for an
  ordinary instruction, whatever the word's width (up to 256 bits). The field
  must lie within the instruction's bits.
- `offset=` is taken as the distance from the head of the
  instruction to the field, and an extra relocation of `.reloc`
  (`<type>@<k>`) sits k − offset bytes from the start of the word. That must
  be a word the function puts before the word (outside the function's output
  it is an error), so the same `.reloc` line as for an ordinary instruction
  works. With `.reloc ii = 6_x mask=0x3f0 also=32_6_x@0` in a Hexagon duplex, for
  example, the offset of `6_x` is 4, so `R_HEX_32_6_X` goes on the extender
  word the function `dxw` puts just before the duplex. In a nested bundle of
  the second or deeper level, the words a function puts before its word lie
  inside an instruction of the shallower level, so an extra relocation
  becomes a field type inside that instruction and sits at the start of the
  outermost word (`anchor` types cannot be used there).
- A reference without a field type (a type chosen by width) can be used only
  when a word of the instruction moves to a byte of the word unchanged (the
  slot mask lines up with that byte), and then sits on that byte. Otherwise
  it is an error; give it a field type (a relocation without a field writes
  whole bytes only, and ELF has no way to write part of a byte, so this rule
  stays).
- When a function emits the word and the word is the last `(bits + 7) ÷ 8`
  words of its output with the bits of the fields unchanged, the relocations
  sit at the word's start as before (words added in front are fine). This is
  checked as below, by calling the function with each bit of the fields changed
  in turn and seeing every bit come out at the same bit of the word (until
  2026-12-10 only the values were compared, so other bits the function inserted
  that happened to have the same values were mistaken for the word).
- **When the function moves the bits of a field** (swapping the halves of the
  word, adding words between or after its parts, repacking into an Xtensa FLIX
  format, putting a field after the word like the trailing literals of Elbrus
  and R600), axx calls the function again with each bit of the fields flipped
  (the mini-language globals start from their values before the call) and
  finds where each bit goes in the output. A field-type relocation sits at the
  start of the run of output words that holds the field, and the REL addend,
  RELA's zero, `resolve` and `encode=` read and write those bits. A
  relocation without a type moves only when the bits of one word of the bundle
  word go unchanged to one word of the output.
  - Every bit of a field must go to exactly one bit of the output (not two
    places, not mixed with other bits: *must move each bit of a relocated field
    to one bit of its output*).
  - A byte of a relocation without a type that spreads over output words is an
    error (*must move a relocated byte of the bundle word to one word of its
    output*). The bits of one field lie within 256 bits of the output.

`vliwrelocr.axx` (a reordered bundle, with a two-slot instruction) and
`vliwsubr.axx` and `vliwsubrf.axx` (nested bundles; the latter emits the word
with a function), assembled with `vliwrelocr.s` and `vliwsubr.s`, are bundled
as examples. `vliwsubw.axx` and `vliwsubwr.axx` (its REL version) assemble
`vliwsubw.s`: fields in a 128-bit nested word, `encode=` and
`resolve` types, and an extra relocation from a second-level nested
bundle. Functions that move the bits of fields are `vliwprobe.axx` (swapping
the word's halves, RELA) and `vliwprober.axx` (bytes before and between the
parts, REL), assembled with `vliwprobe.s` together with the errors
`vliwprobeerr.axx` and `vliwprobeerr2.axx`. REL in bundles over 256 bits is
`vliwrelbig.axx` and `vliwrelbigl.axx` (scattered masks) with `vliwrelbig.s`.

`vliwreloc.axx` (var), `vliwrelocp.axx` (pack), `vliwrelocf.axx` (fixed) and
`vliwrelocx.axx` (a little-endian fixed layout: the bundle's address plus the
slot number), assembled with
`vliwreloc.s`, are bundled as examples. A real machine is `itanium.axx`
(section 4.11). The `reloc=` examples are `vliwrelocw.axx` (`word` in a
bundle with a template and a slot order opposite to the byte order),
`vliwrelocs.axx` (the bundle's address and a function choosing the type),
`vliwrelocl.axx` (REL write-back in the default Itanium layout) and
`vliwrelocv.axx` (REL in `var`, an expression position and `offset`),
assembled with `vliwrelpos.s`; `vliwsubwq.axx` (REL fields of a nested word)
with `vliwsubw.s`; and the errors `vliwrelocerr.axx` to `vliwrelocerr4.axx`
with `vliwrelpos_err.s` (the bundle over 256 bits of `vliwrelocerr4.axx` is now
written back, not an error). `vliwslotdir.axx`, assembled with `vliwslotdir.s`,
checks under `-b` and `-o` that the directive state is reset for each slot
(section 4.4).

### 4.8 Endianness

Determined by the order in which you write the values in `binary_list`.

### 4.9 Example: Qualcomm Hexagon (`hexagon.axx`)

`hexagon.axx` is a pattern file for practical use covering the Hexagon V5 to
V73 scalar instructions (not HVX). It was generated mechanically from the LLVM
19 instruction tables (`HexagonDepInstrInfo.td`, and `HexagonDepMappings.td`
for the aliases), and every row of its 1,688 instructions, 147 aliases and 21
pseudo instructions that llvm-mc expands itself was checked byte for byte
against llvm-mc 19 (`-triple=hexagon -mattr=-duplex`) with random operands.
Its `-o` ELF32 objects (RELA, `R_HEX_*`) link with ld.lld 19 to the same result
as llvm-mc's objects. The syntax follows llvm-mc, with these differences:

| llvm-mc | `hexagon.axx` |
|---|---|
| `{ r0 = r1; r2 = memw(r3) }` | `r0 = r1 !! r2 = memw(r3)` |
| `{ a; b }:endloop0` (`:endloop1`, `:endloop01`) | `endloop0 !! a !! b` (the first slot of the packet) |
| a compound instruction `p0 = cmp.eq(r1,#1); if (p0.new) jump:t L` | write the `;` as `\;` (`;` starts a comment) |
| a number as a branch target (`jump 0x40`) is a distance from the PC | an address (a label works the same in both) |
| a conditional branch to an external symbol is extended automatically | not extended (write `##` for the same result) |
| `immext(#x)` | not written (use `##x`) |

- Packets are laid out by the `var` mode of `.vliw` (section 4.6), 1 to 4
  words with no padding. Parse bits are set per word: 11 on the last word,
  and 10 on the first word for `endloop0` (on the second for `endloop1`). Too
  few words are filled with `nop`, as llvm-mc does.
- An extendable immediate gets a constant-extender word in front when it does
  not fit its field or contains a label; `##` always extends.
  `combine(#a,#b)` chooses which operand to extend by value, as llvm-mc does.
- A new-value operand (`memw(r0) = r1.new`, `if (cmp.eq(r1.new,r2)) jump
  ...`) gets the distance to the earlier slot of the same packet that wrote
  `r1`, found by recording each slot's register in a mini-language global
  (section 3.15). It is an error when there is no such slot.
- Three things differ from llvm-mc on purpose. `r0 = add(pc,##sym)` gives
  R_HEX_6_PCREL_X (llvm-mc gives R_HEX_6_X, and the linked value is wrong). An
  immediate that is not aligned (`memw(r0+#2)`) is put in exactly with an
  extender (llvm-mc silently drops its low bits). An immediate wider than 32
  bits is an error (llvm-mc silently truncates it).
- The instructions of a packet are laid out in the order written. llvm-mc
  reorders them to meet the slot constraints, so a packet may come out in a
  different order (with the same meaning).
- ld.lld 19 cannot handle the GP-relative R_HEX_GPREL16_0 to _3.
- Register names such as `sa0`, `gp`, `usr` and `elr` cannot be labels.
- **Duplexes (written explicitly).** A 32-bit word of two sub-instructions
  (SUBINSN) is written `sub-instruction !!& sub-instruction` in the last slot
  of a packet (`r5 = add(r6,r7) !! r0 = add(r0,#1) !!& r1 = memw(r2+#4)`).
  llvm-mc with `-mattr=+duplex` picks pairs by itself; axx makes a duplex only
  of what is written. It is the nested bundle
  `.vliw nest=1 bits=32 insn=13 template=0xe0002000 slots=0x1fff0000,0x1fff func=dxw` (section 4.4): the
  ICLASS (bits 31-29 and 13) is the `.epic` template for the classes of the
  two sub-instructions (A, L1, L2, S1, S2), and the upper (slot 0, bits 28-16)
  and lower (slot 1, bits 12-0) halves are chosen by the `.epic` order `sort`
  whatever the written order (a sub-instruction's index is its class rank × 64
  plus its rank within the class by the encoding with the fields zeroed, so
  the halves come out as in llvm-mc; two stores keep the written order). A
  `jumpr r31` with a store, and two stores whose order would change, cannot be
  a duplex, as in llvm-mc; no `.epic` line matches them, so they are errors.
  Sub-instruction registers are r0-r7 and r16-r23. The parse bits of an endloop go on the words before the duplex,
  and when there are too few, the function `dxw` adds nops before it, as
  llvm-mc does. Every pair (4,932 packets) has been checked byte by byte
  against llvm-mc (`+duplex`).
- **Constant extenders in a duplex.** The extendable sub-instructions
  `r = #u6` (SA1_seti) and `rx = add(rx,#s7)` (SA1_addi) are extended as
  ordinary instructions are: always with `##`, and with `#` when the value
  has a label (the field gets the low 6 bits of the value). The
  sub-instruction's function `dxs` leaves the value and `dxw` puts the
  extender word just before the duplex word (it counts as a word for the
  parse bits of an endloop). With `-o` the extender word gets `R_HEX_32_6_X`
  and the duplex word `R_HEX_6_X` (seti) or `R_HEX_8_X` (addi), as in
  llvm-mc (the extra relocations inside a nested bundle, section 4.7). Only
  one sub-instruction, the one in the upper half (slot 0), can be extended,
  as in llvm-mc (error 14 otherwise). A `#` value without a label that does
  not fit the field is error 12. ld.lld 19 writes `R_HEX_8_X` on a duplex
  with the mask of a non-duplex instruction, so the linked value of addi is
  wrong (the same with llvm-mc's object).

The tests are `hexagon.s` (an even sample of the instruction table; the whole
file matches llvm-mc), `hexagon_reloc.s` (`-o`), `hexagon_err.s` (lines to
refuse), `hexagon_dup.s` (duplexes; matches llvm-mc) and `hexagon_dup_err.s`
(duplexes to refuse).

### 4.10 Example: Texas Instruments TMS320C6000 (`c6000.axx`)

`c6000.axx` is a pattern file for practical use covering the 32-bit
instructions of the C674x (C62x, C64x, C64x+, C67x and C67x+) and the compact
16-bit instructions of the C64x+. It was generated
mechanically from the 415 32-bit entries (235 mnemonics, 62 of them aliases) of
the GNU binutils 2.43.1 instruction table (`tic6x-opcode-table.h`), with the
encoding rules of gas's `tic6x_try_encode`. All 5,080 instruction pattern lines were checked
with random operands against tic6x-elf-as 2.43.1 (the default
`-march=c674x`): the `.text` bytes and the type, place and addend of every
relocation match, also for instructions bundled into execute packets, for the
1,574 instructions of the gas test `insns-c674x.s` and for
`insns-c674x-pcrel.s`. Its `-o` ELF32 objects (RELA, `R_C6000_*`) link with
tic6x-elf-ld to the same result as gas's objects. The syntax follows gas, with
these differences:

| gas | `c6000.axx` |
|---|---|
| `\|\| add .l2 b1,b2,b3` (the parallel mark) | `!! add .l2 b1,b2,b3` (at the head of the line; `a !! b` on one line works too) |
| `.word`, `.short`, `.byte` | `.dd`, `.dw`, `.db` |
| `.global sym` with no definition | `.extern sym` |
| rounds the size of `.text` up to a multiple of 32 with zeros | does not (write `.align 32` at the end for the same size) |
| `\|\|^` (the SPMASK shorthand) | not available |
| `$PCR_OFFSET(sym,lab)+4` (gas drops the addend silently) | not available |
| cannot assemble compact 16-bit instructions (written with `.short` and a header `.word`) | uses the 16-bit forms and builds the headers between `.compact` and `.endcompact` |

- Execute packets are laid out by the `var` mode of `.vliw` (section 4.6),
  with no padding. The p bit (bit 0) is 1 when the next instruction is in the
  same packet (`$slot+1<$count`, section 4.5). As on the C674x, a packet may cross a
  fetch-packet (32-byte) boundary (the C62x/C67x layout, which adds NOPs to an
  earlier packet to avoid the boundary, is not done).
- The unit (`.L1`, `.S2X`, `.D1T2` and so on) is always written, except for
  instructions without one such as `nop` and `idle`. Predicates are written
  `[a1] add .l1 ...` and `[!b0] ...` (A0 to A2, B0 to B2). Predicated lines are
  narrowed by the mnemonic after the `]` (section 3.2).
- When one syntax has two encodings (the short form and the B14/B15 long form
  of `ldw .d2t2 *+b14[c],b1`, the ucst5 and scst5 forms of `add .d1 a1,c,a3`,
  and so on), the form with the higher PREFER rank is tried first and the next
  one is used when the value does not fit, as in gas. A label relative to
  B14/B15 (`*+b14(sym)`, `addaw .d2 b14,sym,b1`) takes the long form and the
  DP-relative R_C6000_SBR_U15_B/H/W. Under `-b` a label's value is treated like
  a constant.
- A branch target is the distance in words from the head of the branch's own
  fetch packet (`address & ~31`). A branch to a local label of the same section
  is resolved in place, as gas does (`resolve` and
  `encode=<function>,1`, sections 3.7.7 and 3.7.10); a branch to a global or external
  symbol gets a relocation such as R_C6000_PCR_S21, whose addend is the operand
  minus the label — 0 in a later slot of a packet too, as with gas (the linker
  subtracts the fetch-packet head).
- SPLOOP: the ii of `sploop`, `sploopd` and `sploopw` is kept in a
  mini-language global (section 3.15). As in gas, a nested loop and a
  `spkernel` or `spkernelr` outside a loop are errors, and the field of
  `spkernel fstg,fcyc` is filled according to ii.
- The unit lists of `spmask` and `spmaskr` (`spmask l1,s2,d1`) are read with
  `.enum` (section 3.7.1); `L1` to `M2` are symbols only within those lines.
- The `$` operators of gas are available. The long forms of `*+B14(...)`,
  `*+B15(...)` and `addaw` take `$GOT(sym)` (R_C6000_SBR_GOT_U15_W) and
  `$DSBT_INDEX(__c6xabi_DSBT_BASE)` (R_C6000_DSBT_INDEX); `mvk`, `mvkl`,
  `mvkh`, `mvklh` and `addk` take `$DPR_GOT(sym)` (SBR_GOT_L16_W / H16_W),
  `$DPR_BYTE(sym)` (SBR_S16, SBR_L16_B, SBR_H16_B), `$DPR_HWORD(sym)` and
  `$DPR_WORD(sym)` (SBR_L16_H/W, SBR_H16_H/W) and `$PCR_OFFSET(sym,lab)`
  (R_C6000_PCR_L16 / PCR_H16). As in gas's `tic6x_fix_new_exp`, the type
  follows from the type of the instruction, and an operator on another
  instruction is a syntax error. All but `$DSBT_INDEX` and `$PCR_OFFSET` take a
  `+addend` or `-addend`. `$DSBT_INDEX` refuses any name other than
  `__c6xabi_DSBT_BASE`, as gas does. The addend of `$PCR_OFFSET` is, as in gas,
  the head of this instruction's fetch packet minus lab, and the linker fills
  in sym minus the head of lab's fetch packet; an undefined lab is an error.
  Under `-b`, the fields of GOT and DSBT_INDEX are 0 (the linker decides the
  value), `$DPR_*` takes sym as the distance from DP (with the shifts of gas's
  `md_apply_fix`), and `$PCR_OFFSET` gives sym - (lab & ~31). gas accepts only
  a name inside `$DPR_BYTE(...)`; axx accepts an expression
  (`$DPR_BYTE(sym+4)` is `$DPR_BYTE(sym)+4`).
- The execute-packet constraints are checked as in gas. A line using a
  functional unit twice (`.L1`, the S2 of `.S2X` and so on; the cross path `X`
  and the data side `T1`/`T2` do not count) and a `sploop`, `sploopd`,
  `sploopw`, `spkernel`, `spkernelr`, `spmask` or `spmaskr` not at the head of
  its packet are errors. The units used in the current packet are kept in a
  mini-language global (section 3.15). A packet of nine or more instructions is
  an error too. A packet that continues
  across a `.section` switch (gas continues the earlier packet with a `||`
  after the switch) cannot be written.

- **Compact** (the header-based fetch packets of the C64x+). Between `.compact`
  and `.endcompact`, an instruction with a 16-bit form takes it, and the last
  word of every 32-byte fetch packet holds a header (the layout, the expansion
  bits and the p bits of the 16-bit instructions). gas cannot assemble compact
  instructions (it writes them with `.short`), so they are checked against the
  binutils disassembler round trip: the 16-bit forms come from the 174 entries
  of the binutils 2.43.1 table, and every text objdump gives for all 16-bit
  words under all 64 combinations of the expansion bits (188,760 texts) was
  assembled again by axx; each one became 16-bit and disassembled back to the
  same text.
  - After `.compact` come the expansion bits of the header: `PROT`, `RS`, `BR`,
    `SAT` and `DSZ0` to `DSZ7` (`.compact br,dsz4`; one `DSZ` at most). An
    instruction takes its 16-bit form when it can be expressed under those bits
    (`SAT` for `sadd`, `BR` for the S-unit forms, `DSZ` for the load sizes, `RS`
    for A16-A31 and B16-B31).
  - `.compact` goes at the head of a fetch packet (after `.align 32`). Data such
    as `.dd`, `.align`, `.org` or `.section` inside the region is an error.
    Write `.endcompact` before the end of the file (without it the last packet
    gets no header).
  - A 32-bit instruction starts on a word boundary, so when a 16-bit
    instruction fills only half a word before it, a 16-bit `nop` is added in
    parallel with that instruction (no extra cycle); a label on that line points
    at the added `nop`. `.endcompact` fills the rest of the packet with `nop`s,
    added to the last execute packet when it ends with a 16-bit instruction, or
    as an execute packet of `nop`s (one cycle) after a 32-bit one.
  - An execute packet may cross a fetch-packet boundary (a header can fall in
    the middle of a packet). The real address of each slot is tracked in a
    mini-language global, and branch fields count from that address's fetch
    packet. In a header-based packet the field of `bnop` is in 2-byte units;
    GNU ld always counts it in 4-byte units, so under `-o` a `bnop` to a symbol
    the linker decides (external or of another section) is an error inside a
    compact region (`.islinked`, section 3.15). `$PCR_OFFSET` cannot be used in a
    region either.
  - Labels (operands that get a relocation), branches, the SPLOOP family,
    SPMASK and `spkernel` stay 32-bit.

The tests are `c6000.s` (an even sample of the instruction table and lines
for packets, predicates, addressing forms, SPLOOP, SPMASK and branches; the
whole file matches gas), `c6000_reloc.s` (`-o`), `c6000_op.s` (the `$`
operators; the `-o` object matches gas, and `-b` is compared too) and
`c6000_err.s` (lines to refuse, under `-b` and `-o`), `c6000_compact.s` (compact
regions; the `-b` image disassembles back to the source with objdump and the
`-o` object links with GNU ld) and `c6000_compact_err.s` (lines to refuse in a
region). The `$` operators also
match the operator lines of the gas tests `pcr-relocs.s`, `got-reloc.s` and
`insns-c674x-reloc.s`. The generator and the checker are not bundled.

### 4.11 Example: Intel Itanium (`itanium.axx`)

`itanium.axx` is a practical pattern file for all the Itanium (IA-64)
instructions. It is generated mechanically from the GNU binutils 2.43.1
instruction tables (`opcodes/ia64-opc-*.c`, in the order gas looks them up)
and operand fields (`bfd/cpu-ia64-opc.c`), and every pattern line (over 6,900,
including predicated forms, aliases and pseudo-ops) has been checked with
random operands against ia64-linux-gnu-as 2.43.1: the bundle bytes agree.
The `-o` ELF64 (RELA, `R_IA64_*`) agrees with gas in `.text` and in the type,
position and addend of every relocation for all the lines assembled with an
external symbol, and linking it with ia64-linux-gnu-ld gives the same result
as linking gas's `.o`. The syntax follows gas, with these differences.

| gas | `itanium.axx` |
|---|---|
| `{ .mii` `a` `b ;;` `c ;;` `}` (an explicit bundle) | `a !! b !!!! c !!!!` (the template comes from the instructions' units) |
| a stream of instructions without bundles (gas packs them) | not available (write the bundles) |
| `;;` (a stop) | `!!!!` at the end of a bundle; inside a bundle, `!!!!` followed by the next instruction (section 4.4) |
| a number as a branch target (`br 0x40`) is a distance from IP | an address (the same with a label) |
| `@nat\|@qnan` (combined constants) | `@nat` for one; a combination as `#nat\|#qnan` or a number |
| `hint.b` is an error by default | assembled |

- **Bundles.** `.vliw bits=128 insn=41 first=low template=5 nop=0x8000000`: the low 5 bits of the 128-bit
  bundle are the template, with slots 0, 1 and 2 above them (section 4.1).
  The template is looked up in `.epic` from the units of the instructions
  (M, I, F, B, A, L+X and so on) and the positions of the stops inside the
  bundle (section 4.2). An A-type instruction (`add` and so on) may go to an M
  or an I slot; when several templates fit the same list, MII, MMI, MFI, MMF,
  MIB, MMB, MFB, MBB, BBB and MLX are chosen in that order. With fewer than
  three instructions, the remaining slots are filled with the encoding shared
  by `nop.m`, `nop.i` and `nop.f` (a template that would need a B slot filled
  is not chosen).
- **The same bundle rules as gas.** `alloc`, `flushrs` and `loadrs` go at the
  start of a bundle or after a stop; as the second instruction of an MMI
  without a stop they make it M;;MI. An M that must end an instruction group
  (`itc.d` and so on) gets a stop after it, making M;;MI. `cover`, `rfi` and
  the like go last in the bundle and get a stop. `br.ctop` and the like are
  slot 2 only. A unitless `nop` or `hint` may go to M, I or F, and `break` also
  to B. A unitless `chk.s`, and a `mov` of an AR found in both M and I, is M in
  slot 0 and I elsewhere.
- **Registers.** `r0`-`r127`, `gp`, `sp`, `tp`, `ret0`-`ret3`, `in0`-`in95`,
  `loc0`-`loc95` and `out0`-`out95` (taken from the sizes of the latest
  `alloc`, as gas does; an error without one), `f0`-`f127`, `farg`, `fret`,
  `p0`-`p63`, `b0`-`b7`, `rp`, `ar0`-`ar127` and names such as `ar.lc`,
  `cr0`-`cr127` and names such as `cr.ifa`, and `dahr0`-`dahr7`. `in`, `loc`
  and `out` are mapped through mini-language globals (section 3.15). A
  predicate is written `(p6) add r1 = r2, r3`, and the index looks up the
  mnemonic after the `)` (section 3.2).
- **The same choices as gas.** An instruction with two encodings of the same
  syntax is chosen in gas's order (a unitless `add r1 = imm, r3` is `addl`
  when r3 is r0-r3 and `adds` otherwise; the r0 position of pseudo-ops such as
  `cmp.lt.and p1, p2 = r3, r0`). An AR used by the wrong unit
  (`mov.i r1 = ar.unat`), an addend in `@fptr()`, the sizes of `alloc` and so
  on are errors, as in gas.
- **`-o`.** `@gprel`, `@ltoff`, `@ltoffx`, `@pltoff`, `@fptr`, `@pcrel`,
  `@tprel`, `@dtprel` and `@dtpmod` on immediates, nestings such as
  `@ltoff(@fptr(x))`, LDXMOV for `ld8.mov`, the branch types PCREL21B, 21M, 21F
  and 60B, and data (`data1`-`data8`, `.ua` too) with `@segrel`, `@secrel`,
  `@ltv` and the others get the same types as gas. The position is the
  bundle's address plus the slot number (section 4.7). A branch (also `brl`) to
  a local label of the same section is resolved on the spot, as gas does.
  `data2`-`data8` without `.ua` are aligned to their size, as gas does.
- **Differences from gas.** A `movl` that reads a label of the same section,
  and a `brl` to a global label, leave part of the value in the X slot's field
  (gas leaves 0; the linker clears that field before writing it, so the linked
  result is the same). A relocation refers to the label by name (gas uses the
  section symbol plus an offset). `.regstk`, `.rotr`, the unwind directives
  (`.proc`, `.prologue`, `.save`, `.body`, `.endp`), `.pred.rel`, `.xdata`,
  `data16 @iplt`, `real4` and the like are not available.

The tests are `itanium.s` (bundles from one in twelve of all the pattern lines,
plus the bundle rules; the whole file agrees with gas), `itanium_reloc.s` (`-o`;
`.text`, `.data` and the relocations agree with gas) and `itanium_err.s` (lines
to refuse, under `-b` and `-o`). The generator and the checker are not bundled.

### 4.12 How far the generalization reaches — almost complete

The generalization of axx's VLIW/EPIC handling is **almost complete** (about
95% completeness).

What differs between VLIW and EPIC machines — the order of the instructions
and where their fields lie, whether there is a template and where, reordering
of slots, how empty slots are filled (with NOPs, or packed), nested bundles,
the position, PC base and type of `-o` relocations, a format per bundle, and
look-ahead that writes information about a later bundle into an earlier one —
can all be written as declarations in a pattern file (the attributes of `.vliw`, `.epic`,
`.global(name, k)`). The assembler itself has no
per-machine branches.

This has been checked against the bundle shapes of real machines:

| Machine | How it is checked |
|---|---|
| Intel Itanium (IA-64) | Every instruction checked against ia64-linux-gnu-as 2.43.1, linked with ia64-linux-gnu-ld (section 4.11) |
| Qualcomm Hexagon (packets, duplex, constant extenders) | Checked against llvm-mc 19, linked with ld.lld 19 (section 4.9) |
| TI TMS320C6000 (execute packets, compact instructions, header-based fetch packets) | Checked against tic6x-elf-as 2.43.1, linked with tic6x-elf-ld (section 4.10) |
| NVIDIA Maxwell control words, Xtensa FLIX, trailing constants of Elbrus and R600, TriMedia look-ahead | Bundle shapes reproduced in test pattern files (`testpat/vliw*.axx`) |

**Most of the remaining 5% or so comes from the expressiveness of ELF, not of
axx.** An ELF relocation can only point to a field as "a byte address
(`r_offset`) plus a type fixed per machine", so slots that do not lie on whole
words of the bundle, REL write-back of a field crossing slots, and a field
scattered to two places by a function cannot be expressed on the ELF side.
axx reports these as explicit errors instead of writing wrong output. Outside
ELF (the binary output of `-b` and so on) these shapes are built as they are.

What remains apart from ELF is small: values handled as expressions, such as
template values, are limited to 256 bits (outer bundles, masks and NOPs go up
to 8192 bits); axx does not add NOPs to the previous execute packet as C62x and
C67x do; and machines whose encoding depends on run-time state, such as the
Mill CPU, are out of scope in principle (section 1.3).

The full breakdown and the list of tests are in chapters 12 and 13 of
`vliw_epic_generalization_en.md`.

---

## 5. Assembly source reference

Lines read from a source file or from stdin are called **assembly lines**.
Comments start with `;`. A comment is dropped, except in text replacement mode
(section 3.18), where it stays in the output spelled as written.

- **Line ends.** A line ends at LF, CR LF or CR (a file that breaks its lines
  with CR alone is split into lines as well). Pattern files are read the same
  way.
- **After a directive's argument.** `.org`, `.align`, `.zero`, `.resb` / `.resw`
  / `.resd` / `.resq`, `.ascii` / `.asciz`, `.db` / `.dw` / `.dd` / `.dq` / `.do` /
  `.dy` / `.dz`, `.equ` and `.section` report an error
  when anything but white space and a comment is left after the argument (the
  rest of `.ascii "a","b"` or `.section .data,"aw"` is not dropped quietly).
- **Line continuation.** A line whose last character before the line end is
  `\` is joined to the next line, without the `\`. The joined line counts as
  the last physical line of the run and the ones before it stay as empty
  lines, so the line numbers in diagnostics and in the `-v` listing match the
  file as it looks. A blank or a comment after the `\` stops it from being a
  continuation; the other way round, a `;` comment that ends in `\` takes the
  next line into the comment as well (`; C:\` and the like). Only an odd
  number of `\` at the end makes a continuation: a line ending in `\\` ends
  with a literal `\` (see the escapes below) and is not joined. Pattern files
  (section 3.1) and files taken in with `!include` follow the same rule.
  A VLIW bundle can also go on to the next line with a `!!` at the end of the
  line or at the start of the next one, and no `\` (section 4.4).
- **Statements joined with `::` (multi-statement lines).** One line can hold
  several statements separated by `::`. `ld a,1 :: ld b,2 :: halt` gives the
  same bytes as the three statements written on three lines.
  - The statements are assembled from left to right exactly as if each stood
    on a line of its own. They all share the line number; the `-v` listing
    shows one row per statement, and diagnostics are made per statement (the
    same mistake in two statements of a line is reported twice).
  - Leading blanks of the second and later statements are dropped, so they can
    start with a `label:` (`nop :: next: nop :: jp next`).
  - Only a `::` outside a string `"..."`, a character constant (`':'`, `'\x3a'` and the
    like) and a `\` escape, and before the `;` comment, separates statements.
    `.db "a::b"`, `cp ':'::nop` and `; a::b` are not split, nor is `\::`.
  - Empty statements are dropped (`:: nop ::`, `nop :: :: halt`).
  - Lines are split after the macro layer has expanded them, and continued
    lines (a trailing `\`, a VLIW `!!`) after they are joined. A statement can
    be a bundle (`a !! b !!!! :: c !! d !!!!`). Statements of the macro layer
    (`!def` and the like) cannot be joined with `::`, but a `::` in a line a
    macro writes does split it.
  - A statement that starts with a directive using `::` in its own syntax —
    `.extern`, `.global` (`.export`), `.type`, `.size`, `.other`, `.comm`
    (section 5.6) and `label: .equ expr::type` (section 5.1) — runs to the end
    of the line and is not split at a later `::`. Put such a directive last on
    the line (`nop :: .extern f::pc32` is two statements; `.extern f::pc32 ::
    nop` is one `.extern` statement and the `nop` is not assembled).
  - Under `.textmode` (section 3.18) each statement comes out as a line of its
    own, and the second and later statements get the indentation of the line
    as well. The `;` comment goes with the last statement.
  - Examples are `multistmt.s` (which includes `multistmt_inc.s`),
    `multistmt_elf.s`, `multistmt_text.s` and `multistmt_err.s`.
- **Escapes.** Outside a string `"..."` and a character constant `'c'`, `\` is
  the escape character of an assembly line: `\c` stands for the one character
  `c` itself, with whatever special meaning `c` would have taken away.

  | Written | Read as |
  |---|---|
  | `\;` | a `;` that does not start a comment |
  | `\\` | a literal `\` (matched by `\\` in a pattern) |
  | `\ ` | a literal space: it is not merged with the blanks around it and not skipped by the matcher, so it matches only `\ ` in a pattern |
  | `\!` | a `!` that does not make `!!` / `!!!!` a VLIW separator (section 4.4) |
  | `\:` | a `:` that does not make `::` a statement separator (`\::` is a literal `::`) |
  | `\c` (any other) | the character `c` (`\l\d \a,\2` is `ld a,2`) |

  A `\<TAB>` is a literal tab in the same way. `.passthru` and `.textmode`
  (sections 3.16 and 3.18) write escaped characters out as the characters
  themselves (`hello\ \ world\;` comes out as `hello  world;`). Inside
  `"..."` and `'c'` the escapes of the string or the constant apply instead
  (section 5.3). A `\` at the very end of the last line of a file, with
  nothing after it, stays a `\`.
- **White space.** Only spaces and tabs separate words. `\f` (form feed),
  `\v`, the no-break space (U+00A0), the ideographic space (U+3000) and the
  like are read as ordinary characters, so inside a mnemonic or at the start or
  the end of a line they make the match fail.
- **Encoding.** A source is read as UTF-8. Bytes that are not valid UTF-8 are
  carried as they are: `.ascii` puts those bytes in the output, and the `-v`
  listing writes them unchanged.

### 5.1 Labels

```
label1:
label2: .equ 0x10
label3: nop
label4: .equ label1
```

A label is a sequence of letters, digits and some symbols, starting with a
non-digit. A label defined with `.equ` loses its relocation information and is
treated as a constant.

A `name:` at the start of a line is a label only when the `:` is followed by
the end of the line, a space, a tab or a `;` comment. A line where any other
character follows (`r1:0 = combine(r2,r3)`, `a:b`) defines no label and is
matched as an instruction as a whole, so an instruction cannot follow a label
without a space (`label:nop`). The example is `labelcolon.axx` /
`labelcolon.s`.

`.equ` may refer to a label defined further on. Forward references are settled
by the pass 1 iterations (relaxation), so a chain such as `a: .equ b+1` /
`b: .equ c+1` / ... is settled one link per iteration. The iterations are capped
at sixteen, but an iteration in which fewer labels change value than ever before
is not counted, so a chain more than sixteen deep still assembles (it gives up
once sixteen iterations without that progress have gone by, and reports an
oscillating layout as such).

`.labelc <characters>` (a source directive) extends the label
character set. The default is letters, digits, `_` and `.`. It rewrites the
characters added to letters and digits, so list `_` and `.` too if you want to
keep them (`.labelc _.@`). It takes effect from its line onward and is counted
afresh from the default in every pass, so it does not reach labels written
above it.

### 5.2 Location counter

```
.org 0x800
.org 0x800,p
```

`.org` sets the location counter. With `,p`, if the counter is currently below
the target, the gap is padded.

In a raw binary (`-b`), `.org` may move the counter back and overwrite what was
written before. In an ELF object (`-o`) and in the export with sections (`-E`),
a `.org` that moves backwards is an error (as in GNU as): each section is held
as ranges from where it was entered to where it was left, and moving backwards
would make a range negative or let what was written fall outside it.
A range ends at the location counter where the section was left, so what a
`.org` at the end of a section skips is part of the section, and a label after it
points at the very end of the section. The same holds for a source that never
writes `.section` (the implicit `.text`): `.text` runs from 0 to the last location
counter.

When the argument of `.org`, `.align`, `.zero`, `.resb` and the like contains an
undefined label (including the value of an `.equ` that contains one), the line
reports "argument contains undefined label" and does nothing.

```
.align 16
```

Aligns to a multiple of 16, padding with the `.padding` byte. With no argument,
the previous (or default) alignment is used. Under `-o` and `-E` the multiple is
counted from the start of the section (the linker places the section at an
aligned address); under `-b` alone it is counted in the flat image.

### 5.3 Data

```
.ascii "sample1"        ; string bytes
.asciz "sample2"        ; string bytes plus a trailing 0x00
.zero 65536             ; 65536 zero bytes
```

Reserve storage without emitting bytes — the location counter simply advances:

```
.resb n     ; n bytes
.resw n     ; n words       (n*2 bytes)
.resd n     ; n doublewords (n*4 bytes)
.resq n     ; n quadwords   (n*8 bytes)
```

Data directives that emit the values of expressions as words:

```
.db   1, 2, 'A', "Hi\n", 0      ; 1 word each; only .db also takes strings
.dw   0x1234, -2, label         ; 2 words each
.dd   0x12345678, end-start     ; 4 words each
.dq   0x1122334455667788        ; 8 words each
.do   0x112233445566778899aabbccddeeff00   ; 16 words each
.dy   1                         ; 32 words each
.dz   -2                        ; 64 words each
```

- **Size.** Each value takes 1 word for `.db`, 2 for `.dw`, 4 for `.dd`, 8 for
  `.dq`, 16 for `.do`, 32 for `.dy` and 64 for `.dz` (the names are NASM's
  `DO` / `DY` / `DZ`: o for octoword, y and z for the width of the YMM / ZMM
  registers). Like `.resb` and
  friends they count words, so with `.bits 8` they are 8 / 16 / 32 / 64 / 128 /
  256 / 512 bits, and with `.bits 16` a `.db` is 16 bits and a `.dw` 32 bits.
  The names are case-insensitive.
- **Order.** They follow the byte order of `.bits` (section 3.10): the low word
  first for `little` (the default), the high word first for `big`. Pattern files
  that say `.bits 8 big`, such as `68000.axx`, `mips.axx`, `ppc64.axx` and
  `sparc.axx`, get the high byte first without adding anything.
- **Values.** Comma-separated expressions. The value is read as a 256-bit signed
  integer (section 6.4); a value that fits the field neither as signed nor as
  unsigned is an error (`.db 256`, `.db -129`). Every value fits a `.dy` or
  `.dz` field, and `.dz` fills the bits above 256 by sign extension. Forward
  references to labels are allowed.
- **Strings.** Only `.db` accepts `"..."` as a value; it becomes words by the same
  rules as `.ascii` (escapes and UTF-8 bytes). A character constant `'A'` is an
  expression and works in all of them.
- **Errors.** An out-of-range value, an undefined label, a `,` with no value, a
  string in anything but `.db`, and text left after a value are errors. A value in
  error still emits its words as 0, so the addresses of later lines do not move.
- **`-o`.** The values are written out through the same path as pattern output, so
  a value that contains a label gets a relocation. A field whose value is "label +
  constant" gets the absolute type of the same width (on x86-64, `R_X86_64_64`
  for `.dq` and `R_X86_64_32` for `.dd`; the same for symbols of an untyped
  `.extern`). A type chosen with `.reloctype` and the type of a typed label are
  used as they are. A value containing `$$` (`.dd ext-$$`) goes through the
  PC-relative guess just as in a pattern. Values on one line that refer to the
  same label (`.dq L1, L1`) get one relocation each. A field whose width has no
  relocation type (such as `.do` on x86-64) gets no relocation, with a warning.
- **In text replacement mode** (section 3.18) the line is passed through as text,
  like the other built-in directives, and emits nothing itself. `.eol` (section
  3.17) adds no newline to it. Inside `.vliw` the words are written out directly,
  outside the packet, as `.ascii` does.

Patterns such as `DB !v :: v` in the bundled pattern files (`8048.axx`,
`4004.axx` and others) have a different name without the dot, so they do not
collide with the built-in `.db`. The data directives that are always available
regardless of the pattern file are `.ascii`, `.asciz`, `.zero`, the
`.resb`/`.resw`/`.resd`/`.resq` family, and `.db`/`.dw`/`.dd`/`.dq`/`.do`/
`.dy`/`.dz`.

### 5.4 Floating point

`!F` / `!D` / `!Q` capture a floating-point operand at a position in the
instruction:

```
VMOV.F32 S!n,#!Fd :: 0x80|n,d>>24,d>>16,d>>8,d
```

`vmov.f32 s0,#3.14` emits `0x80,0xc3,0xf5,0x48,0x40`.

To write a floating-point value inside an ordinary integer expression — to give
it a name with `.equ`, for instance — use the brace forms. Each evaluates its
body as floating point and yields the IEEE-754 bit pattern as an integer:

```
flt{expr}     ; 32-bit  (binary32) bit pattern
dbl{expr}     ; 64-bit  (binary64) bit pattern
qad{expr}     ; 128-bit (binary128) bit pattern
```

The inverse functions are usable inside those bodies:

```
enfloat(v)  / enflt(v)     ; read v's low 32 bits back as a float
endouble(v) / endbl(v)     ; read v's low 64 bits back as a double
```

Which makes a named floating-point constant work, since the stored label holds
a bit pattern that can be decoded and recomputed:

```
c1: .equ flt{3.14}
    LDF A,flt{enfloat(:c1)*2}
```

`:label` inside such an expression refers to the label's value directly, read
as a 256-bit signed integer (in `-o` it is the section-relative value; no
relocation is made). `inf`, `-inf` and `nan` are accepted.

**The body follows Python's number rules** (both implementations share one
small parser; it is not Python's `eval`):

- Numbers are spelled as Python literals: decimal, `0x`, `0o`, `0b`, `_` between
  digits, and floating point with a point and/or an exponent (`.5`, `5.`,
  `1e-3`). A decimal integer may not start with `0` (`0` itself and `00` are
  fine), so `01` is an error.
- The operators, from lowest precedence, are `|`, `^`, `&`, `<< >>`, `+ -`,
  `* / // %`, unary `+ - ~`, and `**` (right-associative and binding tighter
  than a unary operator on its left, so `-2**2` is `-4`). There are no
  comparisons, logical operators or conditional expressions.
- Integers stay exact: `+ - * // % ** << >> & | ^ ~` on integers give an
  integer, so `dbl{2**70+1-2**70}` is `1.0`. When an integer result does not fit
  in 256-bit signed, that one operation is redone in double (`dbl{2**300}`);
  only `<<` is an error then. An integer literal that does not fit is read as a
  double.
- `/`, and any operation with a double operand, works in double. Integers are
  converted with correct rounding; integer `/` integer rounds the exact
  quotient (as Python does). `//` and `%` round toward minus infinity and `%`
  takes the sign of the divisor, for doubles too.
- `<< >> & | ^ ~` take integers only. Division by zero, a negative shift count,
  `0` to a negative power, a negative number to a non-integer power, and any
  intermediate value that is not finite are errors.
- `enfloat` / `enflt` / `endouble` / `endbl` take one argument; a double
  argument is truncated toward zero to an integer first, and its low 32 / 64
  bits are read back.

Outside the braces, `enflt{v}` / `endbl{v}` read `v` (evaluated as an integer
expression) back as a float / double. In a floating-point context the result is
that value; in an integer context it is truncated toward zero to an integer
(`enflt{c}*2` with `c` = `flt{-2.5}` is `-4`), and a value that is not finite or
whose magnitude is at least 2**255 is an error.

**A value that overflows the width is an error.** In `!F` / `!D` / `!Q` and in
`flt{}` / `dbl{}` / `qad{}` alike, a finite computation whose result leaves the
range of that width is reported as "cannot convert" and stops the assembly; no
infinity is emitted quietly. `flt{1e39}`, `dbl{1e309}` and `qad{1e4933}` are all
errors. An **explicitly written `inf` / `-inf` / `nan` still passes**: when the
braces contain exactly that spelling it is taken as a value, so `qad{inf}` is the
infinity bit pattern. Mixed into arithmetic, as in `qad{inf+2}`, it is an
expression and therefore an error.

**`!Q` and `qad{}` arithmetic rounds to binary128 after every operation.** Numbers
are read correctly rounded to binary128, and every `+ - * /` rounds to binary128
(ties to even) — the `__float128` arithmetic of Caxx, which Paxx reproduces with
exact rationals. The grammar is numbers, parentheses, unary `+ -` and `+ - * /`
only; on division by zero, a non-finite result or unreadable trailing text, the
value computed in double is written out with `%.17g` and converted to binary128.
Both implementations produce the same bits on either path. Under `!Q`, dividing by a
number that is zero in double is no error when the binary128 path yields a value
(`1/1e-4000` is near 1e4000), and a product or quotient that rounds to zero keeps
its sign (`qad{1e-4960*-1e-10}` is `-0`).

**Integers are read as 256-bit signed values.** When a `!F` / `!D` / `!Q`
expression yields an integer, it is converted to floating point as a 256-bit
two's complement value; a 64-digit `0xfff…f` is `-1` and becomes `-1.0`. In a
floating-point context comparisons return `1.0` / `0.0`, and `-0.0` is false.

### 5.5 Sections

```
.section .text
.segment .text          ; currently identical in meaning
.endsection
.endsegment
```

Section names are matched against `.text`, `.data`, `.rodata` and `.bss` when
deriving ELF section flags for `-o` and `-E` output.

> **Note.** `.section` (or `.segment`) is the only way to switch sections.
> There is no bare `.text` / `.data` / `.rodata` / `.bss` shorthand — writing
> one of those on its own line is a syntax error in both Paxx and Caxx.

#### 5.5.1 `.reloctype`

Overrides the machine's default width-guess relocation type for auto-detected
label references in the current source file:

```
.reloctype name8,name16,name32,name64
```

It takes effect from its line onward (counted afresh in every pass), and a
position left empty keeps the guess for that width. It overrides the guess from
the width and the default type of an untyped `.extern`, not a type fixed by the
pattern's `.reloc`, and a type it chose is not passed through the guess that
looks at the field's value to pick absolute or PC-relative.

#### 5.5.2 Section ordering

Sections are laid out exactly in the order written, so this:

```
.section .text
ld a,9
.section .data
.asciz "test1"
.section .text
ld b,9
.section .data
.ascii "test2"
```

does not group by section. Run `secsort.py` to get:

```
.section .text
ld a,9
ld b,9
.section .data
.asciz "test1"
.ascii "test2"
```

### 5.6 Linkage

```
.export label
.export label1,label2,label3
.global label1,label2
.global label1::pc32             ; references to label1 use relocation type pc32
.extern label1,label2
.extern label1:2,label2          ; label1 uses relocation type 2
.extern label2::gotpcrel         ; a type name works too
```

- `.export` marks labels for `-e` / `-E` output, together with their
  section/segment. Only labels named here are exported.
- `.global` passes a label externally; it is written out by `-e` / `-E` as well.
- `.global` and `.extern` both take `::<type name>` after a name to set the
  relocation type used for references to that name. The name is one from the
  name table of the machine selected with `-m` (section 8.3) or one defined with
  `.elftype` in the pattern file (section 3.7.6). An unrecognised name is
  warned about and ignored. Write the declaration before the references. To
  type a single reference, write `name@type` in the expression (section 5.6.2).
- `.extern` declares that a name is resolved elsewhere. A relocation type may
  be attached to an individual name with `:`. The default type used when no name
  is written is fixed per machine, and `.elf extern=` in the pattern file
  (section 3.7.7) changes it. On a machine with no default type (one missing
  from the built-in tables, with no `.elf extern=`), the type is guessed from the
  field's width, as for an untyped reference (until 2026-12-10 an instruction
  field used type 0 and dropped the relocation without a word; the fields of
  the data directives were already guessed by width).

`.extern` and `-i` are designed to be used together: `-i` supplies the actual
address of an external label and `.extern` declares that the name is resolved
elsewhere. When both name the same label, the value brought in by `-i` wins.

`.global` and `.extern` are consumed by the ELF object writer.

#### 5.6.1 ELF symbol attributes

Besides a name and an address, the symbol table `-o` writes carries a **type, a
size, a binding and a visibility**. A linker changes what it does based on them
— no ARM / AArch64 veneer is built for a symbol that is not `STT_FUNC`, a symbol
with no size cannot be kept by `--gc-sections`, and a weak symbol loses to any
other definition. A complete machine description (section 3.7.7) is therefore
not enough to make a linkable `.o` if these fields stay at their defaults; the
source fills them in.

| Declaration | What it sets |
|---|---|
| `.type <name>::<kind>` | the type field of `st_info` (`STT_*`) |
| `.size <name>::<expr>` | `st_size` |
| `.weak <name>` | makes the binding `STB_WEAK` |
| `.hidden <name>` / `.protected <name>` / `.internal <name>` | the visibility in `st_other` (`STV_*`) |
| `.other <name>::<value>` | the `st_other` byte itself |
| `.comm <name>::<size>[::<align>]` | an `SHN_COMMON` symbol |

- Each takes a comma-separated list: `name1::…, name2::…`. The `::` after a name
  is the same separator as in `.extern name::type` (section 5.6).
- A declaration may be written anywhere, though as with `.extern` it is safest
  before the references. The attributes affect the output only, so no address
  moves.
- A symbol with no declaration is written as before: `STT_NOTYPE`, size 0,
  visibility `STV_DEFAULT`.

**The kinds `.type` takes.** Either a name or a number (0-15). Names are matched
without regard to case.

| Kind | `STT_*` | Where it is used |
|---|---|---|
| `notype` | 0 | says nothing about the type (the default) |
| `object` | 1 | data |
| `func` (`function`) | 2 | the entry point of a function |
| `section` | 3 | a section symbol |
| `file` | 4 | a file-name symbol |
| `common` | 5 | a common symbol |
| `tls` (`tls_object`) | 6 | thread-local data |
| `gnu_ifunc` (`ifunc`) | 10 | a GNU indirect function |

**The value of `.size` is a word count.** Like a label's value it is multiplied
by the bytes per word before it goes into `st_size`. On an 8-bit machine (the
`.bits` default) the multiplier is 1, so the number goes in as written. The usual
form is the difference against a label placed at the end of the function, as in
`.size func::func_end-func`.

**`.weak` passes the name out.** If the name is defined in this file, it is
exported exactly as `.global` does, with only the binding weakened. A name not
yet known is registered exactly as an `.extern` with no type name, so writing
`.weak maybe` alone gives a weak reference — one that becomes 0 if it is never
resolved. A symbol declared `.weak` always lands in the global part of the
symbol table, so a local symbol cannot be made weak (ELF does not allow it).

**`.other` replaces the whole byte.** Its low 2 bits are the visibility
(`STV_*`) and its high 6 bits have a machine-specific meaning (the PowerPC64
ELFv2 local-entry offset lives in bits 5-7). A visibility declaration such as
`.hidden` rewrites only the low 2 bits, so writing a visibility after `.other`
keeps the high bits; written the other way round, `.other` overwrites the
visibility.

**`.comm` writes an `SHN_COMMON` symbol.** The linker creates the storage, so
this object holds none itself. `st_value` becomes the alignment (in bytes, 1 if
not written, and 0 or a power of two) and `st_size` the size (the word count
times the bytes per word). The type is made `STT_OBJECT` unless `.type` says
otherwise, as in GNU as. The name is registered as an external symbol just as
`.extern` does, so it can be referenced directly and relocations are emitted
against that name.

```
        .extern printf                  ; an ordinary external reference
        .weak   maybe                   ; a weak reference: undefined is ok
        .comm   sharedbuf::64::8        ; 64 words, aligned to 8 bytes

        .global func
        .type   func::func
        .other  func::0x60              ; st_other written out as a byte

        .global datum
        .type   datum::object
        .size   datum::4
        .protected datum

        .section .text
func:
        nop
        dd      printf
        ret
func_end:
        .size   func::func_end-func
```

```
   Num:    Value  Size Type    Bind   Vis        Ndx Name
     6: 00000000     0 NOTYPE  WEAK   DEFAULT    UND maybe
     7: 00000000     0 NOTYPE  GLOBAL DEFAULT    UND printf
     8: 00000008    64 OBJECT  GLOBAL DEFAULT    COM sharedbuf
    10: 00000000     4 OBJECT  GLOBAL PROTECTED    2 datum
    11: 00000000    12 FUNC    GLOBAL [<other>: 60]  1 func
```

The bundled `elfsym.axx` / `elfsym.s` are a worked example.

#### 5.6.2 Per-reference relocation types (`name@type`)

In a source expression, `@type` written right after a label name sets the
relocation type of that reference (the counterpart of GNU as's `puts@PLT`):

```
        .extern puts
        .section .text
start:  call puts               ; the .extern default (plt32 on x86-64)
        call puts@pc32          ; R_X86_64_PC32 for this reference only
        call puts               ; the next statement is back to plt32
        lea  rdi,[rip+msg@plt32]
        .section .data
msg:    .db  1
        .dq  start@abs64
```

- The type name is, as with `::type` on `.global` / `.extern` (section 5.6), a
  name from the name table of the machine selected with `-m` (section 8.3) or
  one defined with `.elftype` in the pattern file (section 3.7.6). Case does
  not matter.
- The type applies to the references to that name in that statement (each of
  the statements joined with `::` on its own). It beats `::type` on `.global` /
  `.extern`, the type a pattern's `.reloc` decides, the default type of an
  untyped `.extern`, and `.reloctype`. In a field with no `.reloc`, a type whose
  width differs from the field's falls back to the guess from the width, as
  `::type` on `.extern` does.
- Two different types on one name in one statement are an error (*'puts' has
  two relocation types in one statement*). Two names of one type number
  (`pc32` and `rel32` on x86-64) are not.
- `@` is read as a type only when there is no blank between the label name,
  `@` and the type name, and the name after it is a type name. Otherwise the
  `@` stays in the source text for the pattern match (`puts @plt32`, or
  `puts@nosuch` with a name that is not a type, is a syntax error unless a
  pattern matches it).
- **Telling it from a pattern's `@`.** Where a pattern writes `@` right after
  an expression variable (`LDX !a@!b`, or PowerPC's `!v@L` and `!d@HA(ra)`,
  the "mnemonic label @ symbol" form), the expression that variable captures
  does not read `@type`. The `@` is matched as a pattern character and the
  name after it means what the pattern makes of it (a label or a symbol).
  `name@type` sets a type only where the pattern writes no `@` after the
  expression.
- The type affects only the relocations of `-o`. The `-b` output and the
  others are the same as without `@type`.

```
/* refrtype.axx (includes x86_64.axx) */
LDX !a@!b :: 0x90,@@[4,*(a,%%)],@@[4,*(b,%%)]
```

```
        ldx start@pc32          ; the pattern's @: pc32 is a label, not a type
        call ext@pc32           ; the call pattern has no @, so type pc32
```

The bundled `refrtype.s` and `refrtype_err.s` (`x86_64.axx`) and
`refrtype.axx` / `refrtypep.s` are worked examples.

### 5.7 Include

```
.include "file.s"
```

On the source side this **bypasses the macro layer**; use `!include` (section
7) to bring in macro definitions.

---

## 6. Expressions and operators

The assembly line and the pattern data call the same expression evaluator, so
the two behave almost identically. The one restriction is that **lowercase
pattern variables cannot be referenced from an assembly line.**

### 6.1 Special terms

| Term | Meaning |
|---|---|
| `$count` | Number of instructions joined by `!!` |
| `$slot` | Position of the instruction being assembled within its bundle (from 0, section 4.5) |
| `$order` | Position of the instruction being assembled after a `.epic` order reorders the bundle (from 0, section 4.5) |
| `$count(n)`, `$slot(n)`, `$order(n)` | The count, number and position of nesting level n (0 is the outermost bundle, section 4.5) |
| `variable[k]` | In a template expression (the right side of `=>` in `.epic`) and in the expressions of an instruction inside a bundle: the variable's value just after the k-th instruction of the bundle in the written order was assembled (section 4.2) |
| `%%` | Number of times `%%` has appeared so far (index from 0) |
| `$$` | Current location counter |
| `$.` | Start address of the following instruction |
| `'c'` | Character constant. `c` is a one-byte character (ASCII, or a single byte that is not valid UTF-8) and the value is that byte; the escapes `'\n'` `'\t'` `'\xHH'` ... work too. A multi-byte UTF-8 character such as `'é'` is not a character constant |

### 6.2 Operators

Precedence mostly follows Python, loosest last. It differs from Python in that
`|` binds more tightly than `^` (Python is the other way round), `**` is
left-associative (`2**3**2` is 64, not 512), unary `-` binds more tightly than
`**` (`-2**2` is 4) and comparisons do not chain (`5>3>1` is `(5>3)>1`, which
is 0). Both implementations read the table below as it stands.

```
(expr)          parenthesized expression
#               value of the following symbol
*(x,y)          x shifted right by y bytes (y>=0); its low 8 bits are byte y
-, ~            negation, bitwise NOT
@               position of the most significant set bit, counted from the right
'c'             character code
:=              assignment
**              exponentiation
*, /, //, %     multiplication, division, integer division, remainder
+, -            addition, subtraction
<<, >>          shifts
&               bitwise AND
|               bitwise OR
^               bitwise XOR
'               sign extension
<=, <, >, >=, !=, ==     comparison
not(x)          logical NOT
&&              logical AND
||              logical OR
x?a:b           ternary
```

- `d:=24` assigns 24 to `d` and evaluates to 24.
- `#name` yields the value of the `.set` symbol `name`.
- `@v` gives the bit position of the highest set bit of `v` counted from the
  right. (The Hebimarumatta operator.)
- `a'24` takes the low 24 bits of `a` and sign-extends them, treating bit 23
  (the width minus one) as the sign bit (`0xff'8 == -1`, `0x80'7 == 0`). (The
  SEX operator.)
- `*(x,y)` is `x >> (8*y)`; the higher bits are kept (`*(0x123456,1) == 0x1234`).
  Put into a one-byte field, its low 8 bits -- byte y of x, counting from the
  low end -- remain. With a repetition such as `@@[2,*(v,%%)]` it lays out a
  multi-byte value from the low end.
- `/` truncates toward zero (`-7/3 == -2`). `%` follows Python: the result takes
  the sign of the **divisor** (`-7%3 == 2`, `7%-3 == -2`). `a == (a/b)*b + a%b`
  does not hold between the two.
- The sign of `%` here is **not** the sign of `%` in the mini language (3.15) or
  the macro layer (7.3). Those follow C and take the sign of the dividend, so the
  same `-7%3` is `-1` there. Watch negative values when moving an expression from
  one layer to another.
- Inside a `binary_list`, `%0` is not a remainder: it is the term that resets the
  `@@[]` repeat index to 0 (3.5.1). Writing `x%0` therefore reports no
  division-by-zero. Write `x % 0` with a space, or parenthesize, when a remainder
  is what you mean.
- `&&` and `||` short-circuit. When the left side decides the result (false for
  `&&`, true for `||`), the right side is not evaluated: it is skipped as the
  unchosen side of `?:` is, so an error only the right side would raise (a
  division by zero and the like) is not reported and a `:=` there does not run.
  A guard such as `x!=0 && 100/x>3;3` therefore works when x is 0. When the left
  side involves an undefined label the result cannot be decided, and the right
  side is evaluated too.
- The exponent of `**` is 0..1024, and a result whose absolute value reaches
  `2**256` is an error and reads as 0 (`2**255` and `(-2)**129` are computed;
  section 6.4 covers values of `2**192` and above).

### 6.3 What is available where

The same evaluator is called from three places — an assembly line, a pattern
file's fields, and (by delegation) the macro layer and the mini language — and
not every term means something in every one of them. A capability descriptor
decides, so the feature set changes with the moment of the call:

| Term | Pattern line | Assembly line | Mini language | Macro layer |
|---|---|---|---|---|
| Label / `.equ` | yes | yes | yes | previous iteration's value |
| `$$` / `$.` | yes | yes | yes | `$` / `$$`, previous iteration |
| `#symbol` | yes | yes | yes | — |
| `.global(name)` (a mini-language global) | yes | no | no (bind it with the `.global name` statement) | — |
| `.global(name, k)` (look-ahead) | yes | no | no | — |
| Pattern variables | yes | uppercase only | no | no |
| `$count` / `$slot` / `$order` / `$stop` | yes | no | yes | no |
| `@`, `'`, `*(x,y)` | yes | yes | no | yes |

Pattern variables are dropped for the mini language because nothing has bound
them while a `.func` body runs — pass them in at the call site instead. In a pattern file the macro layer
runs before any source is assembled, so it has no labels and no location
counter to read at all.

`@`, `'` and `*(x,y)` are implemented once and called from both the assembler's
evaluator and the macro layer, so they mean the same thing in either. In the
macro layer `'` binds looser than the bitwise operators and tighter than `&&`;
the position differs from the assembler's, where it sits between `^` and the
comparisons, because macro-layer precedence follows C and there comparisons
bind tighter than the bitwise operators.

The mini language does not have these three. The operators listed in
[section 3.15](#315-mini-language-func--call) are all of them: `@` and `'`
are syntax errors there and `*(` reads as multiplication. Write the same thing
at the `.call` site (on a pattern line) and pass the result in as an argument.

### 6.4 Very large values and the UNDEF sentinel

An undefined label carries a sentinel value through ordinary arithmetic, so
that `label+4` stays recognisably undefined instead of raising. Paxx can put
that sentinel out of band — its integers are arbitrary-precision, so the
sentinel lives above `2**768` where no real value reaches. Caxx has no headroom
above 256 bits, so it treats any magnitude of `2**192` or more as
sentinel-derived, and says so once in a warning.

Keep computed values below `2**192` and the two implementations agree exactly.
Above it they part company, each in its own way:

| Value | Paxx | Caxx |
|---|---|---|
| magnitude ≥ `2**192` | a normal value | reported as an undefined-label reference |
| bit 255 set | positive, so `>>` shifts in zeros | negative, so `>>` shifts in ones |
| ≥ `2**256` | kept as-is | wrapped to 256 bits |

Both implementations warn when a value enters the band they cannot judge. Caxx
(and Faxx) warn once when a value at or above `2**192` is judged as possibly
undefined (*a value whose signed absolute magnitude is >= 2\*\*192 was computed
and is being treated as UNDEF-derived ...*), and once more when a value is
wrapped past `2**256`; Paxx warns once when a value from `2**256` up to its
sentinel is judged (*a value larger than 2\*\*256 was computed ...*). A value
is judged where it is used as an operand, an address or a pattern variable,
not where an `.equ` merely holds it, so `y: .equ 2**200` alone draws no
warning while `ld bc,y` does. The warning comes out on the pass that reports
diagnostics (it used to be swallowed by the passes that do not, and never
appeared). This is a property of the sentinel design, not of any one operator:
giving Caxx an out-of-band sentinel would mean widening its value type beyond
256 bits.

The sentinel has a different size in each implementation, but **what happens
after an undefined label has been read is the same in both**, by these rules:

- **Poisoning.** When either operand of an operator (`+ - * / // % ** << >> & | ^ '`,
  the comparisons, `&& ||`, unary `- ~ @`, `*(x,y)`) is undefined, the result is
  undefined itself. Arithmetic on undefined values never turns into different
  values because of the sentinels' different sizes, and the diagnostics such a
  value would otherwise trigger (division by zero, an oversized shift count) are
  not issued.
- **`error_patterns`.** A condition whose evaluation touched an undefined label or
  variable is not judged (no error code is reported); the undefined label has
  already been reported.
- **Text output.** Templates `{{ }}` (including `.hex` and friends) and `.echo` on
  a body line write an undefined value as `UNDEF` rather than as a number. An
  undefined array-symbol subscript is not reported as out of range; the lookup
  simply fails.
- **Floating-point captures.** A value captured by `!F` / `!D` / `!Q` that is
  undefined becomes 0 instead of a conversion error.
- An undefined value passed as a `.call` argument of the mini language arrives
  as 0, as before.

In every case the assembly ends with an undefined-label error and no output file
is written; the rules only make the diagnostics and the `-V` text on the way
there identical between the two implementations.

---

## 7. Macro layer

The same material is kept as a standalone document in `MACRO.md` (Japanese) and
`macro_en.md` (English).

This is a source-to-source transformation that runs **before** the assembler
proper. Macros in source files can nonetheless read label values, `.equ`
definitions and the `$` / `$$` location counter: what they see is the value from
the *previous* relaxation iteration (0 / undefined on the first one). Because
expansion can then change from iteration to iteration, convergence is enforced
by the relaxation loop itself — it caps iterations, detects oscillation, and
aborts without writing an output file rather than emitting a wrong binary.
Pattern-file macros run before any source is assembled and so have no access to
either. See `MACRO.md` / `macro_en.md` for the details.

Both `axx.py` and `caxx.c` implement the same specification. The only
difference is numeric representation: Paxx uses arbitrary-precision integers,
Caxx uses `int64`. Results diverge only when a macro-time calculation exceeds
64 bits, and since the macro layer emits source text, this does not affect the
assembler's own 256-bit expression evaluation.

### 7.1 Statements

Every statement starts with `!` at the beginning of a line (leading whitespace
is ignored).

| Syntax | Meaning |
|---|---|
| `!def name(p1, p2, p3 = default) { ... }` | Macro / compile-time function |
| `!return expr` | Return a value; also an early exit |
| `!if expr !then { ... } !elif expr !then { ... } !else { ... }` | Conditional |
| `!while expr { ... }` | Loop |
| `!break` / `!continue` | Loop control |
| `!set name = expr` | Assign, searching scopes inner to outer; create in current scope if not found |
| `!local name [= expr]` | Declare in the current scope |
| `!undef name` | Delete a variable or macro |
| `!name(a, b)` | Expand a macro as a statement |
| `!include "file"` | Include text at expansion time |
| `!error expr` | Abort expansion with an error |
| `!warning expr` / `!echo expr` | Write to stderr (`!echo` shares its layout with the mini language's `.echo`, [section 3.15](#315-mini-language-func--call)) |

The opening `{` must be the last thing on the header line, and the closing `}`
must start a line. `; comment` may follow a statement.

### 7.2 Interpolation

| Notation | Meaning |
|---|---|
| `!{expr}` | Expand the value as text |
| `!{expr:04x}` | Apply a Python-style format spec |
| `\!{` | A literal `!{` |

The format spec is Python's format mini-language. Both implementations accept
the same specs, reject the same specs, and agree on the error wording.

```
[[fill]align][sign][z][#][0][width][grouping][.precision][type]
  align     ::= "<" | ">" | "=" | "^"
  sign      ::= "+" | "-" | " "
  grouping  ::= "," | "_"
  type      ::= b c d e E f F g G n o s x X %
```

`!{255:#06x}` gives `0x00ff`, `!{1234567:,d}` gives `1,234,567`, `!{255:*^10b}`
gives `*11111111*`, `!{255:.2f}` gives `255.00`. Python's restrictions apply
too: no precision on integer types, no `,` with `x`/`X`/`o`/`b`/`c`/`n`, no
sign or `#` on a string.

Two known divergences from Python:

- Both implementations strip whitespace around the spec before interpreting it,
  so the space-as-sign form (`!{5: d}`, which Python renders as `' 5'`) cannot
  be expressed; it behaves like `!{5:d}`.
- `!{0:c}` yields a NUL character from Paxx, but an empty string from Caxx,
  which cannot carry a NUL inside a C string.

### 7.3 Values, operators, built-ins

Values are integers and strings. Operators are C-compliant:

```
?:  ||  &&  |  ^  &  ==  !=  <  <=  >  >=  <<  >>  +  -  *  /  %
unary:  -  +  ~  !
```

`/` and `%` truncate toward zero as in C (`-7/2 == -3`). `+` concatenates if
either operand is a string; `"ab" * 3` repeats. Integer literals: `10`,
`0x1f`, `0b1010`, `0o17`, underscores permitted. `'A'` is a character code if
it is one byte, a string if more.

As in the mini language (section 3.15), a string is **a sequence of UTF-8
bytes**: `len("あ")` is 3, the start and length of `substr()` count bytes,
`upper()` / `lower()` change only the ASCII letters, and `<` and the other
comparisons order the byte sequences. `'é'` is two bytes, so it is a string,
not a character code. Names and numbers take ASCII characters only. Only the
width and precision of a format spec (section 7.2) count characters, as in
Python.

Three more come across from the assembler's own evaluator, sharing one
implementation with it so that they mean the same thing in either place:
`@v` (position of the highest set bit), `v'bits` (sign extension) and
`*(v, n)` (byte extract) — `!{@255}` is 8, `!{0xff'8}` is -1, `!{*(0xabcd,1)}`
is 171. `'` binds looser than the bitwise operators and tighter than `&&`;
see [section 6.3](#63-what-is-available-where) for why the position differs
from the assembler's. Only a `*(` where a value is expected is a byte extract;
an infix `*` is still multiplication.

Built-in functions:

```
len(s)  hex(v[,digits])  str(v)  int(s[,base])  upper(s)  lower(s)
substr(s,start[,length])  abs(v)  min(...)  max(...)  uid()  label(name)
defined(name)
```

`substr()` clamps start and length to the string. A negative start means the
beginning (0), **not** Python-style indexing from the end; a negative length is
treated as 0.

`label(name)` reads an assembler-side label or `.equ` value for a name that
cannot be written as a macro identifier, such as `label(".L1")`. A name that
*is* a valid identifier is read by writing it bare — a bare identifier resolves
to a macro variable first, and to a label only if no variable is found. Both
forms work in source files only; in a pattern file no labels exist yet, so a
bare identifier resolves only as a macro variable. What either form reads is
the value from the previous relaxation iteration, as described at the top of
this section.

Implicit variables inside a macro:

| Name | Content |
|---|---|
| `__id__` | Integer unique to each invocation — for generating local labels |
| `__name__` | Macro name |

### 7.4 Macros in pattern files

Pattern files go through the same macro layer. An instruction table tends to be
rows of the same shape differing only in a register number or an opcode, so the
rows can be generated:

```
!def alu(name, base) {          /* pattern-file comment syntax, on a statement line */
!local r = 0
!while r < 8 {
!{name} A,R!{r} :: 0x!{base + r:02x}
!set r = r + 1
}
}
!alu("ADD", 0x80)
!alu("SUB", 0x90)
```

The error field can be generated too, so a range check written once applies to
every generated row:

```
!def imm(name, op) {
!{name} A,!v :: v>0xff;2,v<0;2 :: 0x!{op:02x},v
}
!imm("ADDI", 0xc6)
!imm("SUBI", 0xd6)
```

Three things differ from the source side; the syntax, built-ins and runaway
guards are identical.

1. **Separate namespace.** The pattern side and source side have independent
   macro environments and cannot see each other's macros or variables. A
   pattern file's macros can therefore never change how a source file expands,
   and the per-pass reset the source side performs during relaxation can never
   wipe macros defined while reading the pattern file.
2. **Comments on statement lines are written `/* */`,** as in the rest of a pattern file.
   `;` is not a comment marker there, because it introduces the error-code
   suffix in an error field (`v>0xff;2`).
3. **Stricter engage condition.** In a pattern file `!` is the pattern-variable
   sigil (`ADD A,!d`) and appears on nearly every line, so the layer engages
   only when a line would really be taken as a macro statement, contains an
   unescaped `!{...}`, or starts with `}`. A pattern file that uses no macros
   skips the layer entirely: every bundled pattern file without `.include`
   expands to itself byte-for-byte and assembles in the same time as before.

Use `-p` to inspect the generated pattern text without assembling. `-p` follows
`.include` as reading the pattern file does and writes each included file's
expanded lines in place of the `.include` line, so its output is one file that
assembles on its own. A macro defined in one file is seen by the files it
includes (`mips.axx` defines `BE()` / `N64()` / `R6()` and `mips_isa.axx` uses
them), so the output used to fail when the `.include` was left as it was. A
`.include` inside a comment or a `.func` body is not followed, as when reading.

### 7.5 Compatibility and limits

Backward compatibility:

- A line starting with `!` is intercepted only if it contains a keyword, names
  a defined macro, or is immediately followed by `(`. The VLIW `!!` and the
  `!F` / `!D` / `!Q` forms are untouched.
- A `}` at the start of a line closes a block only when a block is open.
- Source containing no macros produces identical output to before the macro
  layer existed.

Limitations:

- Source-side `.include` bypasses the macro layer; use `!include` for macro
  definition files. (Pattern-side `.include` *does* run through the layer.)
- `!{a ? b : c:04x}` — a ternary combined with a format spec — cannot currently
  be parsed.
- Prompt mode bypasses the macro layer.

Runaway protection: 200 levels of recursion, 1,000,000 `!while` iterations,
2,000,000 generated lines, `!include` nesting depth 64. Exceeding any limit
raises an error and aborts expansion for the rest of the pass.

### 7.6 Example

```asm
!include "lib.inc"

!def table(name, from, to) {
!{name}:
!set v = from
!while v <= to {
DB !{v}
!set v = v + 1
}
}

!def loopblk(n) {
!if n == 0 !then {
!return
}
L!{__id__}_top:
LD A,!{n}
LD HL,L!{__id__}_top
}

!def sq(x) {
!return x * x
}

start:
LD HL,end
!table("mytab", 1, 5)
!loopblk(2)
LD HL,!{sq(16)}
end:
NOP
```

---

## 8. Object output, export and import

### 8.1 File format

The files handled by `-e`, `-E` and `-i` are **tab-separated**. Fields must be
separated by a real tab; a line separated by spaces is silently ignored.

Two record shapes exist. A section record has three fields (four with `-E`); a
label record has two:

```
sectionname   startaddress   size   [flags]
labelname     value
```

### 8.2 Export (`-e`, `-E`)

Addresses, sizes and values are written with a `0x` prefix. `-E` adds a fourth
field to section records holding the ELF section flags (`AX`, `WA`, …); `-e`
omits them. Labels appear in the order `.export` / `.global` declared them.

`axx x86_64.axx hello.s -E hello.tsv`:

```
.text	0x401000	0x39	AX
_hello	0x401000
_start	0x401000
len	0xd
```

### 8.3 Import (`-i`)

The import file uses the same two record shapes and may mix them.
**Values are read as hexadecimal.** A `0x` prefix, a sign (`+` / `-`) and spaces
around the value are optional; the digits are `0-9`, `a-f` and `A-F` only (no
underscores, no full-width digits). The magnitude must be below `2**192`
(section 6.4). A file written by `-e` / `-E` (with values such as `-0x5` or wider
than 64 bits) therefore reads back as it is. A line whose value cannot be read is
silently dropped.

- A three-field line declares the address range of a section.
- A two-field line defines an imported label. Its section is inferred by
  finding which declared range the address falls into, trying the range lines in
  the order the file gives them; if none matches, `.text` is assumed.

A relocation type can be attached to an imported label with `::`:

```
.text	401000	39
mylabel	401010
otherlabel::pc32	401020
```

The names accepted after `::` are the short names in the `named` table of the
selected machine in `ELF_MACHINES`. For x86-64: `abs64`, `abs32`, `abs32s`,
`abs16`, `abs8`, `pc32`, `rel32`, `plt32`, `pc16`, `pc8`, `pc64`, `got32`,
`gotpcrel`, `got64`. A name defined with `.elftype` in the pattern file
(section 3.7.6) may be written here too. An unrecognized name produces a warning
and is ignored. On the write-out side an `.elftype` name is used for a type
number the name table has no name for.

The pattern file's `.reloc` (section 3.7.5) takes the same names. An
instruction-field type such as AArch64's `call26` only means anything there,
because a per-symbol spelling cannot say which operand position it applies to.

Section records are optional. If you only need label values:

```
label1	0
label2	1
label3	2
```

---

## 9. Errors

Diagnostics raised by the assembler itself:

| Condition | Message |
|---|---|
| A label collides with a pattern-file symbol | *is a pattern file symbol* |
| A label is defined more than once | *label 'name' is already defined.* |
| A line cannot be parsed | *Syntax error* (let through instead when `.passthru` is on — section 3.16) |
| A referenced label is never defined | *Label undefined* |
| One name given two different `@type` in one statement (5.6.2) | *'name' has two relocation types in one statement ('@type' and '@type').* |
| Malformed assembler or pattern line | *Illegal syntax in assemble line or pattern line.* |
| An EPIC template is not set | *No vliw instruction-set defined.* |
| A malformed VLIW pattern file | reported during interpretation |
| An unknown attribute of `.vliw` or `.epic`, one that does not belong to the kind of line, or a value without a name (sections 4.1 and 4.2) | *.vliw: unknown or misplaced attribute '...'.* |
| `.vliw` without `bits=` or `insn=` (section 4.1) | *.vliw: bits= and insn= are required.* |
| `first=` other than high or low, `side=` other than right or left, `first=low` in `var` or `pack` (section 4.1) | *first= must be high or low, got 'X'.* / *side= must be right or left, got 'X'.* / *first=low works only in the fixed mode.* |
| The `.vliw` mode is not fixed, var or pack | *the mode must be fixed, var or pack* |
| In var / pack, template bits that are not a multiple of 8, or bundle / instruction bits that are not positive multiples of 8, or any of them not a multiple of the word bits (`.bits`) | *the var and pack modes need ...* |
| The NOP instruction does not assemble or is not one slot long | *the NOP instruction '...' does not assemble* / *takes N byte(s) but a slot holds M* |
| A slot mask of `slots=` or `nest=` with more set bits than the instruction bits, or more than 256 slot masks (sections 4.1 and 4.4) | *a slot mask must have 1 to N bits set (the instruction bits).* / *at most 256 slot masks.* |
| A `reloc=` PC base other than `bundle` or `offset`, a function that is not a name, or an undefined function (section 4.7) | *the PC base must be bundle or offset, got 'X'.* / *the function must be a name, got 'X'.* / *no function named 'X'.* |
| Under `.vliw reloc=word` a slot not on whole words of the bundle; in a REL bundle whose position is an expression, a field crossing slots (section 4.7) | *slot k of the bundle does not lie on whole words, so 'word' cannot place a relocation in it.* / *a relocated field crosses slot k of the bundle, so REL cannot write its addend back.* |
| Text left after an expression, or a missing operand, in a VLIW declaration (`.vliw`, `.epic`) (section 4.1; the template expression and the `reloc=` position are read when a bundle is built) | *.vliw slots: unexpected text after a slot mask: 'x,0xff000'.* / *.vliw: an operand is missing in the expression '8+'.* |
| A `slots=` number outside 0 to 255, bundle bits outside 1 to 8192, a mask beyond the bundle bits or beyond 8192 bits; a `.vliw` NOP over 8192 bits; an `.epic` number outside 0 to 255 (sections 4.1 and 4.2) | *the number must be 0 to 255.* / *the bundle bits must be 1 to 8192.* / *a mask has bits beyond the bundle bits.* / *a mask has bits beyond 8192.* / *the nop value has more than 8192 bits.* / *the format number must be 0 to 255.* |
| No `slots=` for the number of the matched `.epic` line, a format that does not fit a nested bundle, a numbered line matching a `var` or `pack` bundle (sections 4.1 and 4.4) | *no .vliw format=N.* / *.vliw format=N does not fit a nested bundle of .vliw nest=1 ...* / *a slot mask of .vliw format=N must have 1 to M bits set ...* / *format= of .epic works only in the fixed mode and in nested bundles.* |
| The level of `$count(n)`, `$slot(n)` or `$order(n)` outside 0 to 255, or a missing `)` (section 4.5) | *the level of '$count(n)' must be 0 to 255.* / *'$count(': missing ')'.* |
| A directive in a slot of a bundle (the first slot too) or in an instruction of a nested bundle (section 4.4) | *directives (e.g. .section/.endsection/.INCLUDE) are not allowed inside VLIW slots ...* |
| `.global(name)` with no `.let` named so, k under 1, an array without an index or a string inside an expression, misplaced parentheses or arguments (section 3.15) | *'.global(name)': no .let global named 'name'.* / *'.global(name, k)': the number of lines ahead must be 1 or more.* / *.global: write '.global(NAME)' or '.global(NAME, LINES)'.* |
| An instruction of a `slots=` bundle that does not end on a slot boundary, or a nested instruction whose bytes differ from its slot (sections 4.1 and 4.4) | *an instruction of N byte(s) does not end on a slot boundary of the slots= bundle.* / *a nested bundle holds at most N instruction(s), each of the bytes of its slot (...).* |
| A nested-bundle separator of a level with no declaration (`!!&(2)` without `nest=2`, for one; section 4.4) | *'!!&(2)' joins the instructions of a nested bundle of level 2, but the pattern file has no .vliw nest=2.* |
| The k of `variable[k]` in a template expression or an instruction inside a bundle is outside the bundle's instructions, or `]` is missing (section 4.2) | *'...[k]' in the template is out of range ...* / *'...[k]' is out of range ...* / *'...[': missing ']'.* |
| A reference without a field type inside a nested bundle does not move to a whole byte of the word (section 4.7) | *the relocation to '...' inside a nested bundle (.vliw nest=1) must take whole bytes of the bundle word, or a field type ...* |
| A field type inside a nested bundle goes beyond the instruction, an extra relocation of `.reloc` outside the function's output, or an `anchor` type for an extra relocation of a second or deeper level (section 4.7) | *the field of the relocation to '...' goes beyond the instruction ...* / *the extra relocation of .reloc to '...' ... must fall on the words that the function '...' puts before the bundle word* / *an extra relocation of .reloc with an anchor type cannot be used inside a nested bundle of the second or deeper level ...* |
| The `nest=` function does not move each bit of a relocated field to exactly one bit of its output, moves a byte of a relocation without a type over output words, or spreads a field over more than 256 bits of its output (section 4.7) | *the function '...' of .vliw nest=1 must move each bit of a relocated field to one bit of its output ...* / *... must move a relocated byte of the bundle word to one word of its output ...* / *... spreads a relocated field over more than 256 bits of its output.* |
| The output (`-b` raw binary, or the contents of the `-o` ELF) exceeds 1 GiB | *output size ... exceeds maximum* (usually a wrong `.org`) |

When a label cannot be defined (the first two rows above), the instruction written
after it on the same line is not assembled either. Both implementations handle this
the same way, so the diagnostics that follow the error agree as well.

A one-line `error -` / `warning -` raised while a source line is being assembled
ends with its place, `  [file:line]` (a division by zero, a negative shift or a
`**` out of range in an expression, an undefined label in `.equ` or `.org`, and
so on). The line is counted as in the `-v` listing: in a file pulled in by
`.include` it is the line of that file, and on a line produced by a macro it is
the line of the macro body. When a file named by `.include` cannot be opened, the
place is the line of the `.include`. Diagnostics raised while the pattern file is
read, and those about the whole run, such as the output size or the relaxation,
carry no place. Neither do those of the macro layer, which begin with `file:line:`
already. Within one line, a diagnostic identical down to its place is printed only
once (an expression is evaluated many times while the patterns are tried, so the
same line used to be repeated).

Errors raised by `error_patterns`, selected by the code after `;`:

| Code | Message |
|---|---|
| 1 | Invalid syntax. |
| 2 | Address out of range. |
| 3 | Value out of range. |
| 4 | *(none)* |
| 5 | Register out of range. |
| 6 | Port number out of range. |
| 7 and above | *(none)* |

A code with no text still raises the error and still prevents the output file
from being written; only the message is blank. To add or override messages
from a pattern file, without touching either implementation's source, use
`.error n = "Message"` (section 3.14).

A `.raise n` directive in axx mini language raises an error with an error code n.

---

## 10. Design notes and background

*This section is background. Nothing here is needed to use axx.*

### 10.1 Origin

`axx` abbreviates "Arbitrary eXtended X(cross) assembler". The name also comes
from superimposing an X — an unknown CPU — onto "ASM". Since the reference
implementation is Python, its nickname is Paxx.

The core idea, the name, and a prototype in C existed in 1986, conceived during
university while working part-time at Tokyo Denshi Sekkei. The original listing
resurfaced 38 years later, and the working code released today is a 2024
rewrite of it in Python. The C implementation, Caxx, followed in 2026, and the
Forth implementation, Faxx, later the same year; both were written to produce
the same bytes as the Python one.

### 10.2 The metalanguage

The `instruction` field is a metalanguage for imperative assembly languages.
It is a DSL without a fixed grammar — a free-syntax pattern language in which
you build your own grammar out of string literals, symbols and expressions.

Reduced to its minimum, an imperative assembly language is
`instruction :: binary_list`; error checking is an addition, and axx's
`binary_list` adds expression evaluation, alignment and the `;` modifier for
practical use rather than out of necessity.

What axx does is extract the common structure of the von Neumann architecture,
metamodel the ISA, and formalize the result as pattern matching.

### 10.3 Why the pattern language is not Turing-complete

A processor architecture can be made arbitrarily complex if one chooses to make
it so. A Turing-complete pattern language could follow it anywhere; axx's
cannot, which is what makes it a general rather than a universal assembler.

The reason for the restriction is that a Turing-complete DSL would make the
pattern file a *program*, and pattern matching would no longer be guaranteed to
terminate. That guarantee was judged worth more than the extra reach. The macro
layer is a separate stage and is not restricted this way.

While the pattern file is not Turing-complete, when computation is required, you can invoke a Turing-complete function (a mini-language) from the `binary_list` using `.call func()`.

Because a pattern file has no explicit structure, it suits unstructured
instruction encodings well; `.check` (section 3.6) is what lets you impose
structure — such as an instruction `MOV a b c r,s` where `a`, `b`, `c` each range
over a fixed set — when you want it.

---

## Appendix A. Examples

### A.1 Z80

```
.set BC = 0x00
.set DE = 0x10
.set HL = 0x20
LD s,!d:: (s&0xf!=0)||(s>>4)>3;9 :: s|0x01,d&0xff,d>>8
```

`ld bc,0x1234`, `ld de,0x1234` and `ld hl,0x1234` emit `0x01,0x34,0x12`,
`0x11,0x34,0x12` and `0x21,0x34,0x12`.

### A.2 Fragments of several processors

A test fixture; the encodings are not the real ones.

```test.axx
// test
.set a = 7
.set b = 1
.set %% = 7
.set || = 8
LDF A,!Fx :: 0x1,x,*(x,1),*(x,2),*(x,3)
LDD A,!Dx :: 0x1,@@[8,*(x,%%)]
LDQ A,!Qx :: 0x1,@@[16,*(x,%%)]
LDR A,[ [ !x ] ]:: ~~0x3?3:0,x,x>>8
LD\! A,B::0xcd

// ARM64
.set r1 = 2
.set r2 = 3
.set r3 = 4
.set lsl = 6
VMOV.F32 S!n,#!Fd::0x80|n,d>>24,d>>16,d>>8,d
ADD w, x, y z #!d :: 0x88,d
.check q = r1,r2
ADD q, y, !e :: 0x91,q,y,e
.clear check q

// A64FX
.set v0 = 0
.set x0 = 1
ST1 {x.4S},\[y\] :: 0x01,x,y,0

// MIPS
.set $s5 = 21
.set $v0 = 2
.set $a0 = 4
ADDI x,y,!d :: @@[4,*(e:=(0x20000000|(y<<21)|(x<<16)|d&0xffff),(3-%%))]

// x86_64
.set rax = 0
.set rbx = 3
.set rcx = 1
.set rep = 1
.set per = 2
.clear set per

MMX A,B ::  ,0x12,0x13
LEAQ r,\[s,t,!d,!e\] :: 0x48,0x8d,0x04,((@d)-1)<<6|t<<3|s,e
LEAQ r, ( s+t*!h\+!i) :: 0x48,0x8d,0x04,((@h)-1)<<6|t<<3|s,i
[[z]]MOVSB :: ;z?0xf3:0,0xa4
TEST !a:: a==3?0xc0:4,0x12,0x13

// ookakko test
LD (IX[[+!d]]),(IX[[+!e]]):: 0xfd,0x04,d,e 
NOP :: 0x01
LOAD A,[B] :: 0x43
REPEAT !n::@@[n,%%],%0@@[n,0x10+%%]
```

```test.s
ldf a,3.14
ldf a,3.14*2+1
ldd a,3.14
ldd a,-inf
ldq a,3.14*2+1
leaq rax , [ rbx , rcx , 2 , 0x40]
leaq rax , ( rbx + rcx * (2+2) + 0x40 )
addi $v0,$a0,5
vmov.f32 s0,#3.14
st1 {v0.4s},[x0]
add r1, r2, r3 lsl #20
rep movsb
movsb
load a,[b]
repeat 10
ldf a,label
label: .equ flt{3.14}
ldf a,flt{enfloat(:label)*2}
```

```
$ axx test.axx test.s -v
0000000000000000 test.s 1 ldf a,3.14 // 0x01 0xc3 0xf5 0x48 0x40
0000000000000005 test.s 2 ldf a,3.14*2+1 // 0x01 0xc3 0xf5 0xe8 0x40
000000000000000a test.s 3 ldd a,3.14 // 0x01 0x1f 0x85 0xeb 0x51 0xb8 0x1e 0x09 0x40
0000000000000013 test.s 4 ldd a,-inf // 0x01 0x00 0x00 0x00 0x00 0x00 0x00 0xf0 0xff
000000000000001c test.s 5 ldq a,3.14*2+1 // 0x01 0x1f 0x85 0xeb 0x51 0xb8 0x1e 0x85 0xeb 0x51 0xb8 0x1e 0x85 0xeb 0xd1 0x01 0x40
000000000000002d test.s 6 leaq rax , [ rbx , rcx , 2 , 0x40] // 0x48 0x8d 0x04 0x4b 0x40
0000000000000032 test.s 7 leaq rax , ( rbx + rcx * (2+2) + 0x40 ) // 0x48 0x8d 0x04 0x8b 0x40
0000000000000037 test.s 8 addi $v0,$a0,5 // 0x20 0x82 0x00 0x05
000000000000003b test.s 9 vmov.f32 s0,#3.14 // 0x80 0x40 0x48 0xf5 0xc3
0000000000000040 test.s 10 st1 {v0.4s},[x0] // 0x01 0x00 0x01 0x00
0000000000000044 test.s 11 add r1, r2, r3 lsl #20 // 0x88 0x14
0000000000000046 test.s 12 rep movsb // 0xf3 0xa4
0000000000000048 test.s 13 movsb // 0xa4
0000000000000049 test.s 14 load a,[b] // 0x43
000000000000004a test.s 15 repeat 10 // 0x00 0x01 0x02 0x03 0x04 0x05 0x06 0x07 0x08 0x09 0x10 0x11 0x12 0x13 0x14 0x15 0x16 0x17 0x18 0x19
000000000000005e test.s 16 ldf a,label // 0x01 0xec 0x91 0x80 0x4e
0000000000000063 test.s 17 label: .equ flt{3.14} //
0000000000000063 test.s 18 ldf a,flt{enfloat(:label)*2} // 0x01 0xec 0x91 0x81 0x4e
```

### A.3 AArch64 logical immediate

Probably the most complex thing expressible in a single pattern. Encodings like
this can be folded into one macro (section 7.4).

The bundled `aarch64_logical_mini.axx` covers this same instruction group with
the mini language of [section 3.15](#315-mini-language-func--call) instead, and
is the form to start from if you are writing something like this yourself; the
one-liner below is kept here as a demonstration of the declarative core's
reach.

```
AND d,n,#!v ::v==0;3,v==0xFFFFFFFFFFFFFFFF;3 ::;(e:=((v&3)*0x5555555555555555==v)?2:((v&0xf)*0x1111111111111111==v)?4:((v&0xff)*0x0101010101010101==v)?8:((v&0xffff)*0x1000100010001==v)?16:((v&0xffffffff)*0x100000001==v)?32:64)*0,;(m:=(1<<e)-1)*0,;(y:=v&m)*0,;(t:=@(y^(y-1))-1)*0,;(u:=y>>t)*0,;(w:=(y^m)==0?1:y^m)*0,;(p:=@(w^(w-1))-1)*0,;(q:=w>>p)*0,;(c:=((u+1)&u)==0)*0,;(b:=c?@u:e-@q)*0,
 ;(r:=c?(e-t)&(e-1):(e-(p+@q))&(e-1))*0,;(s:=((-2*e)&0x7f)|(b-1))*0,;(z:=(1<<31)|(0x24<<23)|((((s>>6)&1)^1)<<22)|(r<<16)|((s&0x3f)<<10)|(n<<5)|d)*0,@@[4,z>>(%%*8)]
```

The line is folded in two here to fit the page. Join the two lines into one,
dropping the leading blank of the second, or put a `\` at the end of the first
and write the second without indenting it (line continuation, section 3.1;
copied as two lines, the second is warned about as a line with no `::`).
`d` and `n` are register symbols (`.set x0 = 0` and so on). The encodings of
`#0x5555555555555555`, `#0xff`, `#0xf0f0f0f0f0f0f0f0`, `#0x7ffffffffffffffe`
and the like agree with llvm-mc.

### A.4 Running the bf interpreters — `bfsh/`

The bundled Brainfuck interpreters (`bf_*.s` in `asmsrc/`) can be assembled with
axx, linked into executables and run as they are. `bfsh/` holds one shell script
per build that does all of it. The names are `bf_<CPU>_<OS>.sh`.

| Script | Source | Pattern file | Runs under |
|---|---|---|---|
| `bf_x86_64_freebsd.sh` | `bf_x86_64.s` (`!set OS = "freebsd"`) | `x86_64.axx` | directly |
| `bf_x86_64_linux.sh` | `bf_x86_64.s` (`!set OS = "linux"`) | `x86_64.axx` | directly (the Linuxulator on FreeBSD) |
| `bf_mips_freebsd.sh` | `bf_mips_freebsd.s` | `mips.axx` / `mipsel.axx` | qemu-mips / qemu-mipsel (bsd-user) |
| `bf_mips_linux.sh` | `bf_mips.s` | `mips.axx` / `mipsel.axx` | qemu-mips / qemu-mipsel (linux-user) |
| `bf_riscv64_freebsd.sh` | `bf_riscv64_freebsd.s` | `riscv64full.axx` | qemu-riscv64 (bsd-user) |
| `bf_riscv64_linux.sh` | `bf_riscv64.s` | `riscv64full.axx` | qemu-riscv64 (linux-user) |
| `bf_aarch64_linux.sh` | `bf_aarch64.s` | `aarch64.axx` | qemu-aarch64 (linux-user) |
| `bf_ppc64_linux.sh` | `bf_ppc64.s` | `ppc64.axx` | qemu-ppc64 (linux-user) |
| `bf_sparc_freebsd.sh` | `bf_sparc.s` (`!set OS = "freebsd"`) | `sparc.axx` | qemu-sparc64 (bsd-user) |
| `bf_sparc_linux.sh` | `bf_sparc.s` (`!set OS = "linux"`) | `sparc.axx` | qemu-sparc64 (linux-user) |
| `bf_x64_freebsd.sh` / `bf_x64_linux.sh` | `bf_aarch64.s` translated to x86_64 | `a64tox64_axx.axx`, `x86_64.axx` | directly (section 3.18) |

`bf_aarch64.s` and `bf_ppc64.s` exist for Linux only, so they have no `_freebsd`
script. `bf_x86_64.s` and `bf_sparc.s` pick the OS with the macro layer's
`!set OS`, so the scripts build a copy with that line rewritten.

**Usage.** The argument decides what runs after the build.

```sh
./bfsh/bf_riscv64_freebsd.sh                # build only: build_bf_riscv64_freebsd/bf
./bfsh/bf_riscv64_freebsd.sh run            # build, then run the bundled mandelbrot.bf
./bfsh/bf_riscv64_freebsd.sh run hello.bf   # build, then run the .bf given
./bfsh/bf_riscv64_freebsd.sh hello.bf       # the same without `run`
```

The build goes to `build_bf_<CPU>_<OS>/` in the current directory
(`build_bf_mipsel_<OS>/` for mipsel, `build_bf_freebsd/` / `build_bf_linux/` for
`bf_x64_*.sh`). The scripts can be called from any directory: they look for the
pattern files and sources one level above the script, so they work both with the
repository's `patfile/` / `asmsrc/` layout and with everything in one directory.

**Environment variables.**

| Variable | Meaning |
|---|---|
| `AXX` | The assembler. Default `caxx`; `AXX=paxx` uses the Python implementation. If it names a directory, the `caxx` in it is used |
| `LD` | The linker. Default `ld.lld` (`ld` for x86_64) |
| `QEMU` | The qemu to run under. Empty (`QEMU=`) runs the executable directly. The default follows the rules below |
| `ENDIAN` | `bf_mips_*.sh` only: `eb` (default, `mips.axx`) or `el` (`mipsel.axx`) |

**Which qemu.** On a host with the same CPU nothing goes through qemu. Otherwise
the choice is as follows; qemu's user mode runs executables of its own OS only.

- The `_freebsd` scripts: FreeBSD's `qemu-<CPU>-static` (bsd-user), or
  `qemu-<CPU>` if that is missing. On a host other than FreeBSD they stop after
  the build.
- The `_linux` scripts on Linux: `qemu-<CPU>-static` (qemu-user-static on Debian
  and others), or `qemu-<CPU>` if that is missing.
- The `_linux` scripts on FreeBSD: the qemu in `/usr/local/bin` is bsd-user and
  does not run Linux executables, so they use the Linux qemu-user installed for
  the Linuxulator (`linux64.ko`), `/compat/linux/usr/bin/qemu-<CPU>`. With a
  Rocky Linux 9 based `/compat/linux`, unpack the el9 qemu-user rpm into it with
  `rpm2cpio | bsdtar -x`; qemu 11.1.1 also needs `libcapstone.so.4` (capstone)
  and `libnuma.so.1` (numactl-libs). The x86_64 Linux build needs no qemu and
  runs directly under the Linuxulator.

**Brands.** The FreeBSD kernel looks at the OS/ABI byte of the ELF header.
ld.lld leaves a RISC-V executable as System V, so the `_freebsd` scripts brand
the result with `brandelf -t FreeBSD` (or `elfedit --output-osabi FreeBSD`) after
linking. The other way round, FreeBSD's `ld` brands x86_64 output as FreeBSD, so
`bf_x86_64_linux.sh` and `bf_x64_linux.sh` re-brand it with `brandelf -t Linux`
on FreeBSD.

On FreeBSD 14.3/amd64 the executable of every script runs `mandelbrot.bf` to the
end, and all the outputs are identical (under qemu one run takes two to five
minutes).

---

## Appendix B. Bundled pattern files

`x86_64.axx`, `x86_64m.axx`, `aarch64.axx`, `ppc64.axx`, `ppc64le.axx`,
`68000.axx`, `z80.axx`, `8080.axx`, `8048.axx`, `8051.axx`, `6502.axx`,
`6800.axx`, `6809.axx`, `4004.axx`, `riscv64full.axx`, `mips.axx`, `mipsel.axx`,
`mips64.axx`, `mips64el.axx`, `mipsr6.axx`, `mipsr6el.axx`, `mips64r6.axx`,
`mips64r6el.axx`, `sparc.axx`, `hexagon.axx` and `c6000.axx` are for practical use;
`riscv64.axx` within the RV64I base integer subset, and `aarch64_logical.axx` and
`aarch64_logical_mini.axx` within the one instruction group they cover. The rest
are test fixtures.

The x86_64 pattern file is also maintained separately at
<https://github.com/fygar256/x86_64_pattern_file_for_axx>.

| Pattern file | Size | `::` lines | Source | Notes |
|---|---|---|---|---|
| **x86_64.axx** | 4.7 MB | 23,420 | **hello.s**, **bsection.s**, **x86_64_reloc.s**, **x86_64_short.s**, **x86_64_rex.s**, **x86_64_avx.s**, **x86_64_err.s**, **reloctype.s**, **multistmt_elf.s**, **refrtype.s**, **refrtype_err.s** | x86_64-v3: segment addressing, AVX/AVX2, BMI1/BMI2, x87, EVEX/AVX-512. From AVX on checked against llvm-mc (see the note after the table) |
| **x86_64m.axx** | 1.1 MB | 5,388 (23,420 expanded) | **hello.s**, **x86_64_reloc.s**, **x86_64_short.s**, **x86_64_rex.s**, **x86_64_avx.s**, **x86_64_err.s** | x86_64-v3 written with macros. Also used by the Brainfuck demo. Expands to the same set of rows as `x86_64.axx` (identical once duplicate rows are dropped) |
| **aarch64.axx** | 352 KB | 1,789 (8,497 expanded) | **aarch64.s**, **aarch64_reloc.s**, **aarch64_edge.s**, **aarch64_err.s** | AArch64 (A64): data processing, branches, exception generation, hints, barriers, system registers and SYS aliases, loads and stores, LSE atomics, scalar floating point, Advanced SIMD (vector and scalar) including the LD1-LD4 / ST1-ST4 structure accesses, cryptography, and the scalar extensions (PAuth, MTE, MOPS, FCMA, dot product, BFloat16, matrix multiply, LS64), and the GNU-style relocation modifiers `:lo12:`, `:pg_hi21:`, `:abs_g0:`-`:abs_g3:`, `:prel_g0:`-`:prel_g3:` and `:got:` / `:got_lo12:`, which with `-o` are emitted as relocations for the linker to fill in (`R_AARCH64_ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, the `LDST*_ABS_LO12_NC` family, `MOVW_UABS_G*` / `MOVW_PREL_G*`, `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC`) and which with `-b` axx resolves itself, reading the GOT pair as naming the slot. With `-o` it is an AArch64 object without `-m`; a branch, `adr` or literal `ldr` to a local label of the same section is resolved in place, and the data directives (`.byte` `.hword` `.word` `.quad` `.xword` ...) take ABS / PREL relocations (`aarch64_reloc.s`, checked against llvm-mc 19). Also SVE and SVE2 -- arithmetic, shifts, compares, predicates, element counts, permutes, reductions, the whole load/store family (contiguous, replicating, non-fault, first-fault, gather, scatter, prefetch), the widening and narrowing groups, complex arithmetic and the SVE2 cryptography -- SME: streaming mode, the ZA array, and the integer, floating-point and BFloat16 outer products -- and SME2: the predicate-as-counter registers, the ZT0 lookup table, the multi-vector operations on Z registers, accumulation into the ZA array, and the multi-vector loads and stores in both their consecutive and strided forms |
| **aarch64_logical.axx** | 9.3 KB | 4 (10 expanded) | **aarch64_logical_mini_demo.s** | The macro-layer version of the same AArch64 logical (immediate) group: the rows are generated with `!def`, and the bitmask immediate is encoded in a `binary_list` expression |
| **aarch64_logical_mini.axx** | 9.0 KB | 10 | **aarch64_logical_mini_demo.s** | AArch64 logical (immediate): AND/ORR/EOR/ANDS/TST, 32- and 64-bit. Encodes the bitmask immediate with the mini language (section 3.15) |
| **ppc64.axx** | 2.6 KB | 0 (plus `ppc64_isa.axx`) | **ppc64.s**, **ppc64_reloc2.s** and others | PowerPC64 big-endian (ELFv1): sets the byte order and the ELF description (`.elf` / `.elftype` / `.elfsection`), then includes `ppc64_isa.axx` |
| **ppc64le.axx** | 2.5 KB | 0 (plus `ppc64_isa.axx`) | **ppc64.s**, **ppc64_reloc2.s** and others | The same for little-endian PowerPC64 (ELFv2) |
| **ppc64_isa.axx** | 96 KB | 256 (2,747 expanded) | -- | The PowerPC64 instruction set (Power ISA v3.1, POWER10) shared by `ppc64.axx` and `ppc64le.axx`; not passed to axx directly. Fixed point, branches with the extended mnemonics, floating point, decimal floating point, VMX, VSX, quad precision, MMA including the prefixed masked forms, and the prefixed instructions, with a nop inserted before one that would cross a 64-byte boundary. Written with the macro layer and the mini language |
| **mips.axx** | 917 B | 0 (plus `mips_isa.axx`) | **mips.s**, **mips_ase.s**, **mips_reloc2.s**, **mips_err.s** | MIPS big-endian, o32 (ELF32, REL), up to Release 5: sets the byte order, the ABI and the release, then includes `mips_isa.axx` |
| **mipsel.axx** | 925 B | 0 (plus `mips_isa.axx`) | **mips.s**, **mips_ase.s**, **mips_reloc2.s** | The same for little-endian, o32 |
| **mips64.axx** | 926 B | 0 (plus `mips_isa.axx`) | **mips.s**, **mips_ase.s**, **mips64_reloc2.s** | MIPS64 big-endian, n64 (ELF64, RELA) |
| **mips64el.axx** | 934 B | 0 (plus `mips_isa.axx`) | **mips.s**, **mips_ase.s**, **mips64_reloc2.s** | The same for little-endian, n64 |
| **mipsr6.axx** | 929 B | 0 (plus `mips_isa.axx`) | **mipsr6.s** | MIPS32 Release 6, big-endian, o32 |
| **mipsr6el.axx** | 937 B | 0 (plus `mips_isa.axx`) | **mipsr6.s** | The same for little-endian, o32 |
| **mips64r6.axx** | 936 B | 0 (plus `mips_isa.axx`) | **mipsr6.s** | MIPS64 Release 6, big-endian, n64 |
| **mips64r6el.axx** | 944 B | 0 (plus `mips_isa.axx`) | **mipsr6.s** | The same for little-endian, n64 |
| **mips_isa.axx** | 79 KB | 25 (about 2,560 expanded, about 1,970 under Release 6) | -- | The MIPS instruction set shared by the eight files above; not passed to axx directly. MIPS I to MIPS64 Release 6: the whole integer set (with the Release 2 bit-field and byte-swap instructions), the privileged instructions (COP0, TLB), the FPU (the S, D, W, L and PS formats, the sixteen `c.cond` compares, COP1X), COP2, the coprocessor 3 forms of MIPS I, the GNU pseudo-instructions that need no `$at` (`li`, `dli`, `la`, `dla`, `move`, `b` ...) and the relocation modifiers (`%hi`, `%lo`, `%higher`, `%highest`, `%gp_rel`, the `%got` and `%call16` families, the TLS ones, `%pcrel_hi` / `%pcrel_lo`). The extensions DSP (Release 1 and 2, Release 3 under R6), MSA, MT, VZ, EVA, MIPS-3D, SmartMIPS, MCU, XPA, CRC and GINV. When the front file sets `R6()` to 1, the instructions Release 6 removes (branch likely, multiply and divide on HI / LO, the `lwl` family, the `movz` family, the FP condition codes, PS, COP1X ...) are left out, `clz`, `ll` / `sc`, `cache` / `pref`, the `lwc2` family, `jr` ... take their Release 6 encodings, and the new instructions are added (the compact branches, the `aui` family, the PC-relative `lwpc` / `auipc` family, the three-register multiply and divide, `cmp.cond.fmt`, `maddf` and the other FPU ones). The syntax is that of GNU as under `.set noreorder` / `.set noat`. No microMIPS / MIPS16e (the compressed encodings), MDMX or vendor extensions. Under `-o`, o32 is REL (the addend written back into the field) and n64 is RELA (three types per `r_info`), with the PC-relative relocations of Release 6 (`R_MIPS_PC21_S2`, `PC26_S2`, `PC19_S2`, `PC18_S3`, `PCHI16`, `PCLO16`). Written with the macro layer and the mini language |
| **sparc.axx** | 55 KB | 34 (3,336 expanded) | **sparc.s**, **sparc_reloc.s**, **sparc_reloc2.s**, **bf_sparc.s**, **sparc_err.s** | SPARC V7 / V8 / V9 and VIS 1-3: the integer set, the shifts and `sethi`; Bicc / BPcc / FBfcc / FBPfcc / BPr and the V8 CBccc (with `,a` and `,pt` / `,pn`), `call`, `jmpl`, `return` and Tcc; movcc / movr / fmovcc / fmovr; every integer and floating point load and store (the alternate space forms with an ASI number, a `#ASI_*` name or `%asi`, `casa` / `casxa`, `prefetch`); every FPop1 / FPop2 (s, d, q, the conversions, `fcmp`, the UltraSPARC Architecture 2007 `fnadd` family) and the fused multiply-add (`fmadd` ...); `rd` / `wr`, `rdpr` / `wrpr`, the V8 `%psr` family and the UA2005 `rdhpr` / `wrhpr`; `membar` (with the `#StoreLoad` ... names); the V8 coprocessor; the LEON `umac` / `smac` / `pwr`; the synthetic instructions (`cmp`, `mov`, `set` / `setuw` / `setsw` / `setx`, the `clr` family, the `inc` family ...); the operand modifiers (`%hi`, `%lo`, `%hh`, `%hm`, `%h44`, `%m44`, `%l44`, `%hix`, `%lox`, `%pc22`, `%pc10`, the GOT and TLS ones). `-o` writes ELF64 SPARCV9 (RELA). Checked byte-for-byte against llvm-mc 19, and the rows llvm-mc does not have against the encodings of the manuals. Written with the macro layer and the mini language |
| **6809.axx** | 138 KB | 1,881 | **6809.s**, **6809_edge.s**, **6809_err.s** | Motorola 6809 |
| **68000.axx** | 59 KB | 391 | **68000.s**, **68000_reloc.s**, **68000_err.s** | Motorola 68000. `-o` writes ELF32 M68K (RELA) without `-m`. An `.extern` with no type is `R_68K_32`; 16 / 8 bit PC relative references within the section are resolved by axx |
| **6800.axx** | 20 KB | 271 | **6800.s**, **6800_edge.s**, **6800_err.s** | Motorola 6800 |
| **6502.axx** | 15 KB | 202 | **6502.s**, **6502_edge.s**, **6502_err.s** | MOS 6502 |
| **z80.axx** | 8.7 KB | 239 | **z80.s**, **z80_err.s**, **import_test.s**, **import_test_err.s**, **listinc.s**, **labelc_err.s**, **dirjunk_err.s**, **multistmt.s**, **multistmt_err.s**, **charhex.s**, **bigexport.s**, **bigorg_err.s** | Zilog Z80 |
| **8051.axx** | 9.1 KB | 111 | **8051.s**, **8051_err.s** | Intel 8051 |
| **8080.axx** | 6.3 KB | 91 | **8080.s**, **8080_err.s** | Intel 8080 |
| **8048.axx** | 6.5 KB | 95 | **8048.s**, **8048_edge.s**, **8048_err.s** | Intel 8048 |
| **4004.axx** | 5.6 KB | 53 | **4004.s**, **4004_edge.s**, **4004_err.s** | Intel 4004 |
| **test.axx** | 1011 B | 19 | **test.s** | Fragments of several ISAs; test only |
| **8080toz80.axx** | 5.7 KB | 91 | **hello8080.s** | Intel 8080 to Zilog Z80 source translator; `.textmode`, `!L` and `{{.exp()}}` (3.18) at work |
| **textmode.axx** | 2.0 KB | 9 | **textmode.s**, **multistmt_text.s** | `.textmode`, `!L`, `{{.exp()}}` and `;` comments (3.18); test only |
| **callstr.axx** | 2.0 KB | 10 | **callstr.s** | A string returned by `.call` comes out as text in `.textmode`, and `-V` writes the same bytes as `-b`, `.emit` included (3.18); test only |
| **expcap.axx** | 2.8 KB | 21 | **expcap.s** | `{{.exp()}}` emits the text of every kind of capture (3.18); test only |
| **exprmiss.axx** | 1.1 KB | 7 | **exprmiss.s** | A line with no expression or factor where one belongs (empty, `1+`, `-`, `~`, `()`) matches none of `!`, `!P`, `!L` and `!F`/`!D`/`!Q`, and is let through by `.passthru` (3.3); test only |
| **arrindex.axx** | 841 B | 6 | **arrindex.s** | Array symbols: bare names as items, a name as a subscript, `.index` (3.6.1); test only |
| **passthru.axx** | 682 B | 3 | **passthru.s** | `.passthru` and `.eol` (3.16 / 3.17); test only |
| **datadir.axx** | 1.0 KB | 2 | **datadir.s**, **datadir_err.s** | `.db` / `.dw` / `.dd` / `.dq` / `.do` / `.dy` / `.dz` (5.3); 8-bit, little, with `.eol`; test only |
| **datadirbe.axx** | 611 B | 2 | **datadir.s** | the same source with 8-bit words, big-endian; test only |
| **datadirw.axx** | 763 B | 2 | **datadir.s** | the same source with 16-bit words; test only |
| **as.axx** | 1.7 KB | 12 | **as.s** | `.as` copies `.check` / `.enum` / `.reloc` where the line stands (3.7.12); test only |
| **as_unord.axx** | 970 B | 2 | **as_unord.s** | `.as` in an `.unordered` file: copying in dependency order and the per-variable `.map` table (3.7.12); test only |
| **as_err.axx** | 560 B | 1 | **as_err.s** | the errors of `.as` (3.7.12); test only |
| **as_uerr.axx** | 753 B | 1 | **as_err.s** | duplicate definitions and cycles of `.as` in an `.unordered` file (3.7.12); test only |
| **unordered.axx** | 1.6 KB | 15 | **unordered.s** | `.unordered` and per-variable `.map` (3.19): the Z80 `C` as a register and as carry; test only |
| **symcap.axx** | 1.1 KB | 5 | **symcap.s** | the `!Y[<set>]<var>` symbol capture (3.6.3); test only |
| **echo.axx** | 1.1 KB | 5 | **echo.s** | `.echo` on a body line (3.14.1); test only |
| **ministr.axx** | 6.4 KB | 19 | **ministr.s** | Strings, arrays of strings and `.for ... in <array>` in the mini language (3.15); test only |
| **islinked.axx** | 559 B | 2 | **islinked.s** | `.islinked(variable)` of the mini language (3.15), compared in the `-o` ELF and the `-b` image; test only |
| **isbind.axx** | 495 B | 1 | **isbind.s** | `.isglobal(variable)` and `.isweak(variable)` of the mini language (3.15), compared in the `-o` ELF and the `-b` image; test only |
| **regress.axx** | 5.2 KB | 22 | **regress.s**, **regresserr.s**, **regresscr.s** (and **regresself.s** with `z80.axx`) | Regression test for the disagreements between Paxx and Caxx found by differential fuzzing and fixed (nested `?:`, long numeric literals, pow() special cases, the macro layer's `int()`, `hex()` and format specs, the diagnostics after an error, an `.equ` of a label at the end of a section, the value of an `.equ` that contains an undefined label, the rules for white space and character constants, the byte strings of the macro layer, CR line ends, the listing of bytes that are not UTF-8, a `.org` that moves backwards under `-o`, the integer evaluation of `error_patterns`, the size of a `**` result, case folding of non-ASCII letters, text after an expression and missing operands); test only |
| **textesc.axx** | 461 B | 2 | **textesc.s** | The escapes of a text template (`\n` `\t` `\r` `\\` `\"` and any other character itself) and the warning for an unclosed string (section 3.5); test only |
| **refrtype.axx** | 528 B | 2 | **refrtypep.s** | Per-reference relocation types `name@type` and how they are told from a pattern's `@` (5.6.2); includes `x86_64.axx` and adds patterns with `@` right after an expression variable; test only |
| **regress2.axx** | 1014 B | 3 | **regress2_err.s** | Disagreements found by fuzzing the pattern files: `.call.call`, a pattern that ends in `\`, a negative mini-language global read in an expression, a `.set` union with an undefined set; test only |
| **vliwnop_err.axx** | 432 B | 1 | **vliwlongn.s** | An error in the `.vliw` NOP expression is reported (section 4.1); test only |
| **minithen_err.axx** | 340 B | 1 | **minidiag_err.s** | The diagnostic of an `.if` that does not end with `.then` quotes the word (section 3.15); test only |
| **epicidx_err.axx** | 490 B | 1 | **vliwunord.s** | `.epic` index codes are compared as 32-bit signed integers; `1<<64` matches no index code (section 4.2); test only |
| **elfattr.axx** | 2.2 KB | 2 | **elfpair.s** | ELF declarations with several attributes on a line (section 3.7.7): the description of `elfpair.axx`, which writes one item to a line, giving the same `.o`; includes `riscv64.axx`; test only |
| **elfattr_err.axx** | 608 B | 1 | **elfattr_err.s** | Unknown or misplaced attributes and bad values in the ELF declarations (section 3.7.7); test only |
| **elfold_err.axx** | 742 B | 4 | **elfattr_err.s** | Unknown ELF directives (the former names) and left-over fields that are not attributes (section 3.7.7); test only |
| **elftnum_err.axx** | 733 B | 1 | **elfattr_err.s** | Spellings of a type number (numbers out of range, spellings that are not numbers) and `.elftype` rows with the same error (section 3.7.7); test only |
| **elfextra.axx** | 488 B | 1 | -- | Two or more companion relocations on one type (section 3.7.7), seen with `--elfdesc`; test only |
| **elfdecl_err.axx** | 611 B | 1 | **elfdecl_err.s** | Text after the expression or a missing operand in a number field of an ELF declaration, and an undefined name there (section 3.7.7); test only |
| **subval_err.axx** | 398 B | 5 | **subval_err.s** | Text after an element or a missing operand in a `.sub` value list (section 3.7.2); test only |
| **minichar_err.axx**, **miniif_err.axx** | 313 B, 322 B | 1, 1 | **minidiag_err.s** | The mini language quotes an unreadable character or a word that cannot be used in an expression as Python's `repr()` does (section 3.15); test only |
| **elftype.axx** | 1.5 KB | 8 | **elftype.s** | type names defined with `.elftype`, written in `.reloc` / `.extern` / `.global` (3.7.6); test only |
| **elfgen.axx** | 2.7 KB | 8 | **elfgen.s** | the ELF description of a machine outside the built-in table (EM_MSP430) (3.7.7); test only |
| **elfprio.axx** | 1.7 KB | 6 | **elfprio.s** | the relocation type priority: default < pattern file < source file (3.7.8); test only |
| **elfsec.axx** | 1.4 KB | 2 | **elfsec.s** | section attributes and `sh_addralign` declared with `.elfsection` (3.7.7); test only |
| **elfpair.axx** | 4.7 KB | 2 (+ `riscv64.axx`) | **elfpair.s** | paired and companion relocations (`extra=`, `diff=`, with expressions of several labels and typed differences), a section group (`.elfgroup`), `sh_link` (`link=`) and CFI on a relaxing machine, on RISC-V. The relocations, the group and the section headers match llvm-mc (3.7.10, 3.7.11); test only |
| **elfcfi.axx** | 1.9 KB | 12 | **elfcfi.s**, **cfiptr.s** | call frame information (`.cfi_*` to `.eh_frame`; `.elfcfi`, `.elfcfi init`, `.elfcfi reg`) on x86-64. The `.eh_frame` rows match llvm-mc (3.7.11); test only |
| **elfmips.axx** | 3.1 KB | 7 | **elfmips.s** | a REL write-back function (`encode=`, `R_MIPS_HI16`) on MIPS32. The words, relocations and linked `.text` match llvm-mc / ld.lld (3.7.10); test only |
| **elfmips64.axx** | 2.5 KB | 6 | **elfmips64.s** | a function that lays out `r_info` (`.elf rinfo=`), MIPS64 n64 (3.7.10); test only |
| **elfword.axx** | 1.6 KB | 4 | **elfword.s** | the unit of addends and symbol values (`.elf unit=word`) on a toy machine with 16-bit words (3.7.10); test only |
| **elfrel.axx** | 4.1 KB | 6 | **elfrel.s** | ARM (EM_ARM) described with `.elf builtin=0`, without the built-in table, and the REL instruction-field types (`mask=` with `shift=` and `bias=`; 3.7.7, 3.7.9). The instruction words and relocations match llvm-mc; test only |
| **elfsym.axx** | 2.8 KB | 7 | **elfsym.s** | the ELF symbol attributes written from the source (`.type`, `.size`, `.weak`, `.hidden`, `.protected`, `.internal`, `.other`, `.comm`; 5.6.1), together with a field width that is not a power of two (`data3=`) and a section element size (`entsize=` of `.elfsection`; 3.7.7). The machine is EM_MN10300, which is not in the built-in table; test only |
| **riscv64.axx** | 12 KB | 57 | **riscv64.s**, **riscv64_reloc2.s** | RV64I, the base integer instruction set (U/I/S/B/J/R formats, loads and stores, branches, jumps, `call`, `li`/`mv`/`j`/`ret`/`nop`, `ecall`/`ebreak`). No C, M, A or F/D extension, no CSR instructions, no fence group. It is also the worked example of declaring what axx has no built-in numbers for: the built-in EM_RISCV table holds only the data types, so `CALL_PLT`, `BRANCH`, `JAL`, `HI20`, `LO12_I`/`_S` and the `PCREL` pair come from `.elftype` lines with `mask=` and `.reloc` (3.7.5-3.7.7). It links with `ld -m elf64lriscv` and runs |
| **riscv64full.axx** | 77 KB | 100 (3,102 expanded) | **riscv64full.s**, **riscv64full_reloc.s**, **riscv64full_reloc2.s**, **riscv64full_edge.s**, **riscv64full_err.s** | RISC-V RV64 in full: I, M, A (with Zabha, Zacas, Zawrs), F, D, Q, Zfh, Zfa, C (Zca, Zcd, Zcb, Zcmp, Zcmt, Zcmop), Zba / Zbb / Zbc / Zbs, Zbkb / Zbkc / Zbkx, Zknd / Zkne / Zknh / Zksed / Zksh, Zicond, Zicbom / Zicboz / Zicbop, Zihintntl, Zimop, Zicfiss / Zicfilp, Zicsr with the CSR names, the privileged and H instructions, and V 1.0 with Zvbb, Zvbc, Zvkg, Zvkned, Zvknh, Zvksed, Zvksh and the bf16 parts; the GNU pseudo-instructions (`li` of any 64-bit constant, `call`, `tail`, `la`, the global loads and stores ...); optional rounding modes and `v0.t` masks. A superset of `riscv64.axx` that declares the RISC-V psABI relocations the instructions carry. Checked against llvm-mc 18 byte for byte, its `-o` relocations and linked images against LLVM's; the part of the ISA that LLVM 18 does not have (Q, Zabha, `vwsll`, `mnret`, `c.ntl.*`, `c.sspush`) is from the specifications. `riscv64full.s` exercises the rows; `riscv64full_reloc.s` and `riscv64full_reloc2.s` (`la` / `lla` and the global loads and stores, PC-relative data and label differences, checked against llvm-mc 19) are for `-o` |
| **endsub.axx** | 1.2 KB | 14 | **endsub.s** | closing a `.sub` block with `.endsub` (3.7.2); test only |
| **intel2att.axx** | 12 KB | 45 (3,422 expanded) | **intel2att.s** | x86-64 Intel to AT&T source translator; `.textmode`, `!Y`, `!L` and macro-layer pattern generation (3.18). The translated text assembles with GNU as |
| **a64tox64_axx.axx** | 32 KB | 133 (1,884 expanded) | **bf_aarch64.s** | AArch64 to x86_64 source translator whose output `x86_64.axx` assembles; uses the runtimes `a64rt_axx.s` (Linux) and `a64rt_axx_freebsd.s` (FreeBSD) and the declaration file `a64ext.s` (3.18) |
| **structx64.axx** | 7.5 KB | 23 (77 expanded) | **sample.sx**, **structx64.sx**, **structx64_err.sx** | x86_64 structured assembly (`IF`, `WHILE`, `REPEAT`, `BREAK`, `CONTINUE`) to imperative assembly translator whose output `x86_64.axx` assembles; keeps the block stack in mini-language globals and writes multi-line strings returned by `.call` (3.18). `structx64.sx` lays out every construct, the 10 operators, the operand forms and nesting; `test1` compares the translated text of `-V` and the `-b` image `x86_64.axx` assembles from it. `structx64_err.sx` holds the diagnostics of mismatched blocks (codes 90 to 94) |
| **epicsketch.axx** | 555 B | 4 | **vliw.s**, **vliwcont.s**, **vliwint.s** | Sketch of an Itanium-style EPIC (`.epic` indexes and templates); test only (formerly `itanium.axx`) |
| **hexagon.axx** | 543 KB | 2,373 | **hexagon.s**, **hexagon_reloc.s**, **hexagon_err.s**, **hexagon_dup.s**, **hexagon_dup_err.s** | Qualcomm Hexagon V5 to V73 scalar instructions (not HVX): 1,688 instructions, 147 aliases and 21 pseudo instructions, packets with `!!`, parse bits, constant extenders, new-value operands, `:endloop` and explicit duplexes `!!&` through `nest=` with their constant extenders (section 4.9). `-o` gives ELF32 (RELA, `R_HEX_*`). Generated from the LLVM 19 instruction tables, every row checked against llvm-mc 19, linked with ld.lld 19 |
| **c6000.axx** | 1.4 MB | 5,241 | **c6000.s**, **c6000_reloc.s**, **c6000_op.s**, **c6000_err.s**, **c6000_compact.s**, **c6000_compact_err.s** | TI TMS320C6000 (C674x: the 32-bit instructions of the C62x, C64x, C64x+, C67x and C67x+, and the compact 16-bit instructions of the C64x+): 415 entries and 235 mnemonics, execute packets with `!!`, the p bit, predicates, PREFER ranks, the SPLOOP ii and SPMASK, gas's operators such as `$GOT`, the check for a functional unit used twice, and the header-based fetch packets of `.compact` (section 4.10). `-o` gives ELF32 (RELA, `R_C6000_*`). Generated from the binutils 2.43.1 instruction table, every line checked against tic6x-elf-as 2.43.1, linked with tic6x-elf-ld |
| **itanium.axx** | 1.0 MB | 7,439 | **itanium.s**, **itanium_reloc.s**, **itanium_err.s** | All the Intel Itanium (IA-64) instructions. `first=low` in `.vliw` puts slot 0 at the bottom, and `.epic` index sets with stops inside a bundle choose the template (30 lines). Predicates `(p6)`, `in`/`loc`/`out` (the sizes of `alloc` kept in mini-language globals), gas operators such as `@gprel`, `data1`-`data8` (section 4.11). `-o` is ELF64 (RELA, `R_IA64_*`), positioned at the bundle's address plus the slot number. Generated from the binutils 2.43.1 tables, every line checked against ia64-linux-gnu-as 2.43.1, linked with ia64-linux-gnu-ld |
| **vliw.axx** | 189 B | 4 | **vliw.s**, **vliwcont.s**, **vliwint.s**, **vliw_err.s** | Non-EPIC VLIW; test only |
| **vliwslot.axx** | 821 B | 4 | **vliwslot.s** | The slot number `$slot` (section 4.5) in a non-EPIC VLIW, with Hexagon-style parse bits and a TI C6000-style p bit; test only |
| **vliwslote.axx** | 892 B | 4 | **vliwslot.s** | The EPIC version of the `$slot` test; `$slot` is 0 in the template expression; test only |
| **vliwvar.axx** | 616 B | 3 | **vliwmode.s** | The var mode of `.vliw` (section 4.6): Hexagon-style packets of 1 to 4 words with no padding; test only |
| **vliwpack.axx** | 838 B | 3 | **vliwmode.s** | The pack mode of `.vliw` and a NOP instruction (section 4.6): C62x-style packing into 256-bit fetch packets; test only |
| **vliwpackt.axx** | 991 B | 3 | **vliwmode.s** | `vliwpack.axx` with a 32-bit template after the instructions and a `.epic` list of numbers (section 4.6); test only |
| **vliwpos.axx** | 801 B | 3 | **vliwpos.s** | The position after reordering, `$order` (section 4.5): a bundle assembled again when its sequence changes, a list of numbers, a line with no order; test only |
| **vliwsub2.axx** | 1.4 KB | 5 | **vliwsub2.s**, **vliwsub2_err.s** | Two-level nested bundles (`!!&(2)` and `nest=2`, section 4.4), `$order` inside a nested bundle, a field-type relocation through two levels (section 4.7), and their errors; test only |
| **vliwsubx.axx** | 1.6 KB | 4 | **vliwsubx.s**, **vliwsubx_err.s** | Extra relocations of `.reloc` (`type@k`) inside a nested bundle, on the words a function puts before the word (section 4.7), and their errors; test only |
| **vliwsubw.axx** | 2.0 KB | 4 | **vliwsubw.s** | `-o` fields inside nested bundles: a 128-bit word, `encode=` and `resolve` types, an extra relocation of a second-level nested bundle (section 4.7); test only |
| **vliwsubwr.axx** | 2.0 KB | 4 | **vliwsubw.s** | The REL version of `vliwsubw.axx` (addends written back into the fields); test only |
| **vliwsubwq.axx** | 1.4 KB | 4 | **vliwsubw.s** | `vliwsubwr.axx` with `.vliw reloc=$order*16 pc=offset`: the addends of fields in a nested word are written back by taking the instruction and each level's word out of the bundle's value (section 4.7); test only |
| **vliwwidth.axx** | 1.1 KB | 4 | **vliwwidth.s**, **vliwwidth_err.s** | `slots=` slots of different widths (12, 8 and 8 bits), the order, NOPs and `-o` positions (section 4.1), and their errors; test only |
| **vliwwidthn.axx** | 731 B | 3 | **vliwwidthn.s**, **vliwwidthn_err.s** | A nested bundle with slots of different widths (16 and 4 bits, section 4.4), and its errors; test only |
| **vliwmany.axx** | 568 B | 1 | **vliwmany.s** | A `slots=` with more than 16 slots (20, section 4.1); test only |
| **vliwlate.axx** | 752 B | 3 | **vliwsub.s** | `vliwsub.axx` with the VLIW declarations after the ordinary instruction lines (section 4.1); test only |
| **vliwword.axx** | 1004 B | 4 | **vliwword.s** | Fixed bundles and nested bundles with words that are not 8 bits (`.bits 16`), and an `-o` field (sections 4.1 and 4.4); test only |
| **vliwwordv.axx** | 445 B | 3 | **vliwwordv.s** | A var bundle with 16-bit words (a template word in front, section 4.6); test only |
| **vliwwordp.axx** | 413 B | 2 | **vliwwordp.s** | A pack bundle with 16-bit words and a NOP instruction (section 4.6); test only |
| **vliwwordl.axx** | 563 B | 1 | **vliwwordl.s** | A `slots=` with 12-bit words (section 4.1); test only |
| **vliwbig.axx** | 530 B | 1 | **vliwbig.s** | A fixed bundle wider than 256 bits (520 bits, section 4.1); test only |
| **vliwopr.axx** | 885 B | 7 | **vliwopr.s**, **vliwopr_err.s** | `variable[k]` in the expressions of instructions inside a bundle (assembling again for a later instruction, inside a nested bundle; section 4.2), and its errors; test only |
| **vliwlated.axx** | 845 B | 3 | **vliwsub.s** | Non-constant VLIW declarations (with `.set` names) after the ordinary instruction lines (section 4.1); test only |
| **vliwdeep.axx** | 1.2 KB | 2 | **vliwdeep.s** | Nested bundles of twelve levels (`nest=2` to `nest=12`, section 4.4); test only |
| **vliwstop.axx** | 793 B | 1 | **vliwstop.s** | A stop in the middle of an 80-instruction bundle (after the 71st, section 4.2); test only |
| **vliwtplop.axx** | 983 B | 3 | **vliwtplop.s**, **vliwtplop_err.s** | Template expressions that read operands with `variable[k]` (a fixed bundle; values handed over with `;;w:=`, and k in the written order after reordering), and their errors (section 4.2); test only |
| **vliwtplopn.axx** | 999 B | 3 | **vliwtplopn.s** | The same in a var bundle (a template before the instructions) and a nested bundle (section 4.2); test only |
| **vliwvart.axx** | 1.1 KB | 3 | **vliwvart.s** | A 16-bit template before the instructions in the var mode, ordered by index, and the `-o` relocations that move past it (section 4.6); test only |
| **vliwnop.axx** | 610 B | 3 | **vliwmode.s** | A NOP instruction filling the empty slots of fixed bundles (section 4.6); test only |
| **vliwmode_err.axx** | 645 B | 2 | **vliwmode_err.s** | Errors of the `.vliw` modes and NOP instructions; test only |
| **vliwreloc.axx** | 906 B | 3 | **vliwreloc.s** | Relocations inside bundles (section 4.7) in the var mode; test relocation numbers; test only |
| **vliwrelocp.axx** | 935 B | 4 | **vliwreloc.s** | The same in the pack mode, with a bundle moved past the padding; test only |
| **vliwrelocf.axx** | 930 B | 3 | **vliwreloc.s** | The same in a fixed bundle whose slots are laid out byte by byte in source order; test only |
| **vliwrelocx.axx** | 1.1 KB | 3 | **vliwreloc.s** | The same in a little-endian fixed bundle; the position is the bundle's address plus the slot number (section 4.7); test only |
| **vliwrelocw.axx** | 1.3 KB | 4 | **vliwrelpos.s** | `.vliw reloc=word`: relocations at the fields' real byte positions in a fixed bundle with a template and a slot order opposite to the byte order (section 4.7); test only |
| **vliwrelocs.axx** | 1.0 KB | 4 | **vliwrelpos.s** | `reloc=` with the bundle's address as the position and a function choosing the type from the slot (the Xtensa FLIX way, section 4.7); test only |
| **vliwrelocl.axx** | 1.0 KB | 4 | **vliwrelpos.s** | REL in the default layout (the bundle's address plus the slot number), addends written back into the fields inside the slots (section 4.7); test only |
| **vliwrelocv.axx** | 1.0 KB | 4 | **vliwrelpos.s** | REL in a var bundle with an expression position, the PC base `offset` and a type function (section 4.7); test only |
| **vliwrelocerr.axx**, **vliwrelocerr2.axx**, **vliwrelocerr3.axx**, **vliwrelocerr4.axx** | 813 B, 759 B, 657 B, 682 B | 3, 3, 3, 3 | **vliwrelpos_err.s** | `reloc=` errors: a slot not on whole words under `word`, a wrong PC base or function name and an undefined function, a REL field crossing slots; `vliwrelocerr4.axx` is REL in a bundle over 256 bits (now written back, not an error; section 4.7); test only |
| **vliwslotdir.axx** | 1.0 KB | 5 | **vliwslotdir.s** | Later slots of a bundle and instructions of a nested bundle are matched from the directive state at the start of a line (`.reloc`, `.set` and so on, section 4.4); test only |
| **vliwlevel.axx**, **vliwlevelerr.axx** | 1.1 KB, 290 B | 6, 4 | **vliwlevel.s**, **vliwlevel_err.s** | The count, number and position of each level, `$count(n)`, `$slot(n)` and `$order(n)`, and their errors (section 4.5); test only |
| **vliwlongn.axx**, **vliwlonge.axx** | 382 B, 411 B | 1, 1 | **vliwlongn.s** | A NOP filling 128-bit slots (any length as a number, up to 256 bits as an expression; section 4.1); test only |
| **vliwlongl.axx** | 816 B | 1 | **vliwlongl.s** | `slots=` masks over 256 bits (section 4.1); test only |
| **vliwfmt.axx** | 969 B | 5 | **vliwfmt.s** | A format per bundle: `format=` declarations chosen by the number of `.epic` (outer and nested bundles; sections 4.1, 4.2 and 4.4); test only |
| **vliwfmto.axx** | 1.1 KB | 4 | **vliwfmto.s** | Relocations in per-bundle formats (section 4.7); test only |
| **vliwfmterr.axx**, **vliwfmterr2.axx**, **vliwfmterr3.axx** | 4.6 KB, 905 B, 345 B | 1, 3, 1 | **vliwfmt_err.s**, **vliwfmt_err2.s** | Errors of formats and long numbers (declarations, an undeclared number, a format that does not fit a nested bundle, a var bundle; section 4.1); test only |
| **vliwrelbig.axx**, **vliwrelbigl.axx** | 515 B, 1.3 KB | 1, 1 | **vliwrelbig.s** | REL in a 512-bit bundle (the latter with scattered masks over 256 bits; section 4.7); test only |
| **vliwprobe.axx**, **vliwprober.axx**, **vliwprobeerr.axx**, **vliwprobeerr2.axx** | 1.0 KB, 938 B, 888 B, 865 B | 3, 3, 3, 3 | **vliwprobe.s** | Relocations when the `nest=` function moves the bits of fields (swapped halves, trailing bytes, REL), and the errors (section 4.7); test only |
| **vliwahead.axx**, **vliwaheadr.axx**, **vliwaheaderr.axx** | 694 B, 540 B, 349 B | 2, 2, 6 | **vliwahead.s**, **vliwaheadr.s**, **vliwahead_err.s** | Look-ahead `.global(name, k)` (the next bundle's format in the template, instructions whose length changes, errors; section 3.15); test only |
| **vliwunord.axx** | 552 B | 1 | **vliwunord.s** | Several `.epic` lines and `format=` declarations in an `.unordered` pattern file (section 3.19); test only |
| **vliwunorderr.axx** | 398 B | 1 | **vliwunord.s** | Numbered `slots=`s under `.unordered` are compared by value (`1` and `0x1` clash; section 3.19); test only |
| **vliwjunk.axx**, **vliwjunk2.axx**, **vliwjunk3.axx** | 540 B, 294 B, 473 B | 1, 1, 1 | **vliwjunk.s**, **vliwjunk3.s** | Text left after an expression and missing operands in the fields of VLIW declarations (`slots=` and `.epic`, `.vliw`, `nest=` and `reloc=`; section 4.1); test only |
| **vliwjunkok.axx** | 582 B | 3 | **vliwjunkok.s** | Blanks in the fields of VLIW declarations (inside and around expressions, empty fields, between `}` and `,` of index sets; section 4.1); test only |
| **vliwsub2fn_err.axx** | 682 B | 5 | **vliwsub2.s** | `nest=2` naming a function that does not exist: the diagnostic names `nest=2` (section 4.4); test only |
| **vliwrange_err.axx**, **vliwrange2_err.axx** | 461 B, 323 B | 1, 1 | **vliwrange_err.s** | The number fields of `.vliw` are checked on the whole value (`0xffffffffffffffff` is out of range), and the diagnostic shows the value itself, not its low 64 bits (section 4.1); test only |
| **vliwlongj_err.axx** | 1.4 KB | 1 | **vliwrelbig.s** | Text after the long masks of a `slots=` is reported promptly (section 4.1); test only |
| **vliwsubtpl.axx** | 836 B | 4 | **vliwsubtpl.s** | `$slot` and `$count` (the outer bundle's values) read in the template of a nested bundle, and `$slot(1)`, `$order(1)` and `$count(1)` in the template of a level-2 nested bundle (section 4.5); test only |
| **vliwprobebr.axx** | 977 B | 2 | **vliwprobebr.s** | Adjacent untyped references in a nested bundle whose function swaps the bytes of the word (`-o`; two one-byte fields even in the second slot of the outer bundle, section 4.7); test only |
| **vliwprobeins.axx** | 1.1 KB | 3 | **vliwprobeins.s** | A field type in a nested bundle whose function inserts a byte into the word (`-o`, RELA; the destination of the field's bits is checked even when the inserted byte happens to equal them, section 4.7); test only |
| **vliwmaskerr.axx** | 546 B | 2 | **vliwmaskerr.s** | A `slots=` mask beyond the bundle bits of `.vliw` (section 4.1); test only |
| **vliwlow.axx** | 838 B | 3 | **vliwlow.s** | `first=low` in `.vliw` (slot 0 at the bottom), stops inside a bundle and `$stop` after a `.epic` index (sections 4.1, 4.2 and 4.4); test only |
| **vliwgen.axx** | 728 B | 3 | **vliwgen.s**, **vliwgen_err.s** | `.epic` index sets and orders (`sort` and slot numbers), stops inside a bundle, and `slots=` scattered fields (sections 4.1 and 4.2); test only |
| **vliwdir_err.axx** | 663 B | 3 | **vliwgen_err.s** | Errors in `.epic`, `slots=` and `nest=` declarations; test only |
| **vliwname.axx** | 749 B | 3 | **vliwgen.s** | Index names of `.epic` (names in names, a name given again) and `.vliw` attributes on separate lines; the bundles of `vliwgen.axx` (sections 4.1 and 4.2); test only |
| **vliwattr_err.axx** | 781 B | 5 | **vliwattr_err.s** | Unknown and misplaced attributes of `.vliw` and `.epic` (sections 4.1 and 4.2); test only |
| **vliwval_err.axx** | 717 B | 1 | **vliwattr_err.s** | Bad values of `.vliw` and `.epic` attributes (out of range, not a choice, a required one missing; sections 4.1 and 4.2); test only |
| **manyvars.axx** | 27 KB | 128 | **manyvars.s** | 2048 lowercase variables, the limit (section 3.3); test only |
| **gram.axx** | 1.2 KB | 18 | **gram.s** | The spellings the pattern-file grammar allows (comments, blanks, each directive such as `.set`, captures; [GRAMMAR_en.md](GRAMMAR_en.md)); test only |
| **gramerr.axx** | 1.1 KB | 39 | **gram.s** | Diagnostics of grammar errors and of the old notation, with file name and line number; test only |
| **clrmap.axx** | 1.2 KB | 15 | **clrmap.s**, **clrmap_err.s** | `.clear map` (section 3.7.3); `clrmap_err.s` has the lines that must not match once the names are gone; test only |
| **clrmap_err.axx** | 235 B | 1 | **clrmap.s** | Errors of `.clear map` (the kind misspelt, not a variable name, inside `.unordered`); test only |
| **minisym.axx** | 3.8 KB | 18 | **minisym.s** | Data in the mini language (section 3.15): the text a value carries, named arguments and defaults, `.global(name)`, `$slot` in a function, nested arrays, operators common to numbers, strings and arrays; test only |
| **sublist.axx** | 1.8 KB | 13 | **sublist.s** | The value list of a `.sub` entry as an array (section 3.7.2); test only |
| **sublistr.axx** | 590 B | 3 | **sublistr.s** | Relocations of references inside the value list of a `.sub` entry (section 3.7.2), compared in the `-o` ELF; test only |
| **subcall.axx** | 1.1 KB | 5 | **subcall.s** | A `.call` inside a `.sub` list or an argument (sections 3.7.2 and 3.15); test only |
| **subcall_err.axx** | 539 B | 8 | **subcall_err.s** | Its errors, and a list used in an expression; test only |
| **minisymerr.axx** | 1.7 KB | 18 | **minisymerr.s** | Errors of arguments, arrays and `.sub` lists (sections 3.7.2 and 3.15); test only |
| **vliwsub.axx** | 863 B | 3 | **vliwsub.s**, **vliwsub_err.s** | Nested bundles `!!&` with `nest=` and a function that emits the word (section 4.4); test only |
| **vliwsubn.axx** | 716 B | 3 | **vliwsub.s** | `vliwsub.axx` without the function (the word emitted as bytes); test only |
| **vliwrelocr.axx** | 1.3 KB | 3 | **vliwrelocr.s** | Relocations in a fixed bundle that a `.epic` order reorders, with a two-slot instruction (sections 4.2 and 4.7); test only |
| **vliwsubr.axx** | 1.3 KB | 4 | **vliwsubr.s** | Relocations inside a nested bundle (`nest=`): references without a type, and field types turned into a mask in the word (section 4.7); test only |
| **vliwsubrf.axx** | 1.2 KB | 4 | **vliwsubr.s**, **vliwsubr_err.s** | `vliwsubr.axx` with the word emitted by a function (a word added in front), and the errors of relocations inside a nested bundle; test only |
| **letglobal.axx** | 1.6 KB | 6 | **letglobal.s** | Mini-language globals `.let` / `.global` (section 3.15): a serial number and the distance to an earlier slot of the bundle (Hexagon new-value style); test only |
| **letglobal_err.axx** | 439 B | 5 | **letglobal_err.s** | Errors of `.global` at run time; test only |
| **letdecl_err.axx** | 268 B | 2 | **letglobal_err.s** | Errors of `.let` and an empty `.global` found when the file is read; test only |
| **letread.axx** | 643 B | 2 | **letread.s** | `.global(name)` reading mini-language globals in pattern-file expressions (section 3.15): `binary_list`, `error_patterns` and `.set`; test only |
| **letreadu.axx** | 412 B | 2 | **letread.s** | The same contents reordered under `.unordered` (`.set` and `.let` last); test only |
| **arrcat.axx** | 483 B | 3 | **arrcat.s** | `+` of two arrays in the mini language (section 3.15); test only |
| **arrcat_err.axx** | 332 B | 4 | **arrcat_err.s** | Errors of `+` between an array and a number or string; test only |
| **labelcolon.axx** | 301 B | 4 | **labelcolon.s** | When a `name:` at the start of a line is a label (section 5.1); test only |
| **bf.axx** | 128 B | 9 | **bf.s** | Brainfuck virtual CPU; hello-world demo |

The `::` lines column counts the pattern lines (the lines containing `::`) in the file as written.
For files whose rows are generated by the macro layer the expanded count follows
in brackets (`caxx <pattern file> -p <out>` writes the expansion out).

Note that `x86_64.axx` pairs with `hello.s`, not with a file named `x86_64.s`,
and with `bsection.s` (branches in a section placed after another, under `-b`).
`epicsketch.axx` also uses `vliw.s`, and `aarch64_logical_mini.axx` pairs with
`aarch64_logical_mini_demo.s`. `ppc64.axx` and `ppc64le.axx` pair with
`ppc64.s` (one line per pattern row, checked against GNU as byte-for-byte),
`ppc64_reloc_test.s` (the relocations under `-o`), `ppc64_reloc2.s` (the DS /
DQ-form fields with addends whose bits 2-3 are set, and data written as
`label-$$`; checked against llvm-mc 19 and ld.lld 19) and `hello_ppc64.s` (the
big-endian hello world); `ppc64_isa.axx` is included by those two and is never
passed to axx itself. `mips.axx`, `mipsel.axx`, `mips64.axx` and `mips64el.axx`
all pair with `mips.s` (every row of the base set, checked byte-for-byte against
the n64 output of GNU as 2.42) and with `mips_ase.s` (every row of the
extensions, checked byte-for-byte against llvm-mc 19); `mipsr6.axx`,
`mipsr6el.axx`, `mips64r6.axx` and `mips64r6el.axx` pair with `mipsr6.s` (the
re-encoded and the new instructions of Release 6, checked against llvm-mc 19
down to the relocations). `mips_reloc2.s` (o32) and `mips64_reloc2.s` (n64) are
for `-o`: `la` / `dla` and the PC-relative data, checked against llvm-mc 19 and
ld.lld 19 in all eight front files. `mips_isa.axx` is included by those eight and is never
passed to axx itself. `sparc.axx` pairs with `sparc.s` (one line per pattern
row, checked against llvm-mc 19 byte-for-byte), `sparc_reloc.s` (the relocations
under `-o`, checked against llvm-mc 19), `sparc_reloc2.s` (`set` / `setx` of a
label, branches resolved within a section and PC-relative data, checked against
llvm-mc 19 and ld.lld 19) and `bf_sparc.s` (the Brainfuck
interpreter, run under qemu-sparc64).

`x86_64.axx` and `x86_64m.axx` have been checked by instantiating every pattern
row with random operands and comparing against the llvm-mc 19 disassembler
(the notation of `x86_64.axx` differs from GNU as, so the bytes axx writes are
disassembled and compared). The VEX and EVEX rows (AVX, AVX2, FMA, F16C, AES,
PCLMUL, BMI1 / BMI2, the K mask registers and AVX-512) were rebuilt from the
encoding fields llvm-mc gives for each instruction (map, pp, W, L, the opcode,
which operand goes to ModRM.reg / VEX.vvvv / ModRM.rm, and the N of the EVEX
disp8*N); `x86_64_avx.s` is an excerpt. The general registers, x87 and SSE
agree, apart from the REX errors fixed with `x86_64_rex.s`. The conventions:

- `*256` is the 256-bit (YMM) form, `*512` the 512-bit EVEX (ZMM) form and
  `*_E` a scalar instruction written with EVEX. XMM16-31 are spelled with the
  names ZMM16-31.
- `[b+!o]` (and the SIB forms) picks the length of the displacement: none for 0
  (one byte when the base is RBP / R13), one byte for -128 to 127, four bytes
  otherwise. An EVEX form is shortened when the displacement is a multiple of N
  and the quotient fits in one byte. A displacement with a label in it is always
  four bytes. `[b+!o]B` is always one byte.
- `JMP !a` and `Jcc !a` take the 2-byte short form when the target is in the
  same section and within an 8-bit displacement, and a 32-bit displacement
  otherwise. To fix the length, write `JMP32` / `Jcc32` (`JE32` and so on, always
  32 bits) or `JMP8` / `Jcc8` (always 8 bits). Under `-o` a branch to a
  `.global` or `.weak` label takes 32 bits with `R_X86_64_PLT32` even when it is in
  the same section and in reach (`.isglobal` and `.isweak`, section 3.15), as in
  GNU as and llvm-mc.
- The displacement of `[b+!o]B` in an EVEX form is the byte offset; axx scales
  it to disp8*N. It is "Value out of range" when it is not a multiple of N or
  does not fit.
- The fourth operand of `VBLENDVPS` / `VBLENDVPD` / `VPBLENDVB` is a register.
- A gather is written `x,y,[b+index*s+!o]`, with `y` the mask and a vector
  register as the index.
- `REP` / `REPE` / `REPNE` of the string instructions are the optional prefix
  `[[rep]]` (section 3.8).
- Forms VEX does not have (the memory forms of the shifts by an immediate, a
  gather without an index, `VMOVSS` / `VMOVSD` with three operands and memory)
  are not provided.

Immediates are range checked: an 8-bit one takes -128 to 255 (-128 to 127 when
it is sign-extended, as with `ADD8`, `IMUL8` and `PUSH8`), a 16-bit one -32768
to 65535, a 32-bit one -2**31 to 2**32-1 (-2**31 to 2**31-1 when it is
sign-extended to 64 bits); beyond that it is "Value out of range". AH, CH, DH
and BH cannot be used where the instruction needs a REX prefix (paired with
R8-R15 or SPL-DIL, or with REX.W), which is "Register out of range". The
boundary values are at the end of `x86_64_rex.s`, and the lines that must be
refused are in `x86_64_err.s`.

The relocations under `-o` are the types GNU as and llvm-mc give. A 32-bit
immediate against a symbol is `R_X86_64_32` (`R_X86_64_32S` when sign-extended
to 64 bits), and a 32-bit memory displacement `R_X86_64_32S` (a `.reloc` on the
line). ADD / OR / ADC / SBB / AND / SUB / XOR / CMP of a register and an
immediate pick the imm8 form for a number from -128 to 127, and the 0x81 /r
imm16 / imm32 form for a symbol (`.islabel`) whatever its value (the
mini-language `alulab()` / `alunum()` / `alub()`; a `.call` that emits nothing
drops the label references it read, so for a symbol only the bytes of the
immediate field read the label, and the relocation lands on that field). The three-operand `IMUL` with an
immediate and `MOV` with `[RIP+...]` have their 32 / 16 / 8-bit forms too.

`test1` runs all one hundred and fifty-four pairs through Paxx and Caxx and
compares the `-b` raw binaries. For the seven pairs that use `.textmode`
(`textmode.axx`, `8080toz80.axx`, `intel2att.axx`, `a64tox64_axx.axx`, `expcap.axx`, `callstr.axx` and `structx64.axx`),
and for `exprmiss.axx`, which looks at lines let through by `.passthru`, it also compares the translated text each
implementation writes to standard output under `-V`. The `elftype.axx` /
`elftype.s` and `elfgen.axx` / `elfgen.s` pairs are about relocations and the
ELF header, the `elfprio.axx` / `elfprio.s` pair is about which of the three
ranks types a relocation, the `elfsec.axx` / `elfsec.s` pair is about the
section headers, the `elfsym.axx` / `elfsym.s` pair is about the symbol
table attributes, the `riscv64.axx` / `riscv64.s` pair is about declared
instruction-field types, the `elfrel.axx` / `elfrel.s` pair is about REL
instruction-field types, and the `elfpair`, `elfmips`, `elfmips64` and `elfword`
pairs are about the declarations of section 3.7.10, and the `elfcfi` pair is about
CFI, so for those twelve the `-o` ELF objects are compared (`elfcfi` under ELF32,
`-m 3 -f 32`, REL, too). For `aarch64.axx` (`-m 183`), `elfpair.axx` and
`riscv64full.axx` the `--elfdesc` output (the description rewritten as
declarations) is compared too.
For the
`echo.axx` / `echo.s` and `ministr.axx` / `ministr.s` pairs the `.echo` lines written to standard error are
compared as well. The `islinked.axx` / `islinked.s` and `isbind.axx` / `isbind.s` pairs are compared in the `-o` ELF and the `-b` image. The `regress.axx` regression test compares `regress.s` by its `-V` text and
`regresserr.s` (only lines that end in an error) by its diagnostics on standard error;
`regresscr.s` (a file whose lines end in CR alone) is compared by its `-v` listing, and
`regresself.s`, assembled with `z80.axx`, by the diagnostics of `-o` on standard error. The twelve MIPS pairs (`mips.axx`, `mipsel.axx`, `mips64.axx`
and `mips64el.axx` with `mips.s` and with `mips_ase.s`, the four Release 6 files
with `mipsr6.s`) also compare their `-o` ELF objects (ELF32 REL for o32, ELF64
RELA for n64) besides the `-b` binaries. Of the SPARC pairs with
`sparc.s`, `sparc_reloc.s` and `bf_sparc.s`, the last two compare their `-o` ELF objects. The two
PowerPC64 pairs (`ppc64.axx` and `ppc64le.axx` with `ppc64_reloc2.s`) compare their
`-o` ELF objects: the DS / DQ-form fields (the mask field of `.reloc`) and the
PC-relative data of `.elf pcguess=`. The two RISC-V pairs (`riscv64full.axx` with
`riscv64full_reloc2.s`, `riscv64.axx` with `riscv64_reloc2.s`) compare their `-o`
ELF objects too: the extra relocations of `.reloc` and `anchor`, `label-$$`
data, and the label differences of `.elf relax=0`. The two MIPS pairs
(`mips.axx` with `mips_reloc2.s`, o32 REL big-endian, and `mips64el.axx` with
`mips64_reloc2.s`, n64 RELA little-endian) compare their `-o` ELF objects: the
`la` / `dla` relocations and the PC-relative data. The SPARC pair `sparc.axx` with
`sparc_reloc2.s` compares its `-o` ELF objects too: `.islabel`, `resolve` and
the PC-relative data. The AArch64 pair `aarch64.axx` with `aarch64_reloc.s` compares
its `-o` ELF objects (no `-m`), and `x86_64.axx` with `bsection.s` its `-b` image.
The two x86-64 pairs (`x86_64.axx` and `x86_64m.axx`, each with `x86_64_reloc.s`)
compare their `-o` ELF objects too: `PLT32` / `PC32` / `PC8` / `ABS32` / `ABS32S`
(including 32-bit immediates and displacements against a symbol) and the
resolution of a local branch or RIP-relative reference within a section. The two
pairs of the same pattern files with `x86_64_rex.s` compare the `-b` image: the
REX prefixes for R8-R15 (`[disp+index]`, CR / DR, `VMREAD` / `VMWRITE`,
`PEXTRB` / `PEXTRD` / `PEXTRQ`, `MOVDG` / `MOVQG`) and the 8-bit range of
`LOOP*` / `JRCXZ`. The two pairs with `x86_64_avx.s` compare the `-b` image
too: every VEX / EVEX mnemonic and the string instructions with `[[rep]]`.
The two pairs with `x86_64_err.s` compare the diagnostics on standard error:
an immediate out of range, and AH / CH / DH / BH where the instruction needs a
REX prefix, are errors.
The `68000.axx` / `68000_reloc.s` pair compares the `-o` ELF32 M68K objects:
`R_68K_32` for an `.extern` with no type, `R_68K_PC16` / `R_68K_PC8` told apart
by value, the reference on the field of a bare branch, branches resolved within
the section, and the addends after `.org 0x10000`. The nine pairs of
`68000_err.s`, `z80_err.s`, `6502_err.s`, `6800_err.s`, `6809_err.s`,
`8080_err.s`, `8051_err.s`, `8048_err.s` and `4004_err.s` compare the diagnostics on standard
error: with each pattern file, an immediate, address or displacement that does
not fit its field is an error instead of being cut down. The five pairs of
`6502_edge.s`, `6800_edge.s`, `6809_edge.s`, `8048_edge.s` and `4004_edge.s`
compare the `-b` image of lines at the edges of the ranges that must assemble:
negative addresses (16-bit two's complement), the lower limit of immediates
(-0x80 / -0x8000), the `<` / `>` forced forms, and the page of the conditional
jumps of the 8048 and the 4004 (the 8048 jumps within the page of its second
byte, `$$+1`; the 4004 within the page of the next instruction, `$$+2`).
The `import_test.s` pair (with `-i import_test.tsv`) compares the `-b` image of
how `-i` reads its values (a sign, `0x`, spaces around the value, values wider than
64 bits), and the `import_test_err.s` pair (with `-i import_test_err.tsv`) the
diagnostics when unreadable values are dropped and their labels stay undefined.
The `listinc.s` pair compares the `-v` listing, where the line of an `.include`
and the lines of the included file come out one per line, and the `-o` object,
whose implicit `.text` reaches the `.org` at the end.
The `multistmt.s` pair (`z80.axx`) compares statements joined with `::`
(chapter 5) by the `-b` image and the `-v` listing (one row per statement),
the `multistmt_elf.s` pair (`x86_64.axx`) the relocations of joined statements
and the `.extern` / `.equ` that run to the end of the line by the `-o` object,
the `multistmt_text.s` pair (`textmode.axx`) the line and indentation of each
statement by the `-V` text, and the `multistmt_err.s` pair (`z80.axx`) the
diagnostics made per statement on standard error.
The `elfpair.s` pairs with `elfattr.axx` compare ELF declarations with
several attributes on a line (section 3.7.7) by the `-o` object, by `--elfdesc`, and against the object of
`elfpair.axx`, which writes the same description one item to a line; the
`elfattr_err.s` pairs compare the diagnostics of errors in the declarations (`elfattr_err.axx`),
of unknown directives (`elfold_err.axx`) and of the spellings of a type number (`elftnum_err.axx`). `elfextra.axx` compares two or more
companion relocations on one type by `--elfdesc`.
The `refrtype.s` pair (`x86_64.axx`) compares the per-reference relocation types
`name@type` (5.6.2) by the `-o` object and the `-b` image, the `refrtypep.s`
pair (`refrtype.axx`) checks by the `-o` object that an `@` a pattern writes
right after an expression variable stays a pattern character, and the
`refrtype_err.s` pair (`x86_64.axx`) compares the diagnostics for two types in
one statement and for an `@` that is not a type on standard error.
The `charhex.s` pair (`z80.axx`) compares the source character constant `'\xHH'`
(the table in 6.1) by the `-b` image and the `-v` listing: the `\x` must not be
taken as a source escape, and the closing `'` must not be read as the opening of
another character constant, which squeezed the blanks in a following `"..."` and
kept a `::` from splitting.
The `bigexport.s` pair (`z80.axx`) compares the `-e` and `-E` files: labels
whose absolute value is `2**192` or more (below `2**255`, where the
implementations agree) are written as well.
The `aarch64_edge.s` and `riscv64full_edge.s` pairs compare the `-b` image of
lines at the edges of the ranges, checked against llvm-mc 19, that must assemble
(the SVE `dup` / `mov` / `mul` / `smax` immediates, `c.lui` with -32 / 0xfffe0 and
so on), and the `aarch64_err.s` pair the diagnostics of PC-relative targets that
are not a multiple of 4, `adrp` out of range and SVE signed bytes out of range.
The `riscv64full_err.s`, `mips_err.s` and `sparc_err.s` pairs compare the
diagnostics of data directives (`db`, `half`, `word`, `quad` and the like) whose
value does not fit, which used to be cut down without a word. The
`relaxchain.s` pair (`z80.axx`) compares the `-b` image and the `-d` count of a
chain of forward-referencing `.equ` more than sixteen deep, and the
`relaxosc_err.s` pair (`6502.axx`) the diagnostics that report an oscillating
layout with the same period and iteration numbers when such a chain stretches
pass 1. The `contin.s` pair (`z80.axx`, given as a `./` path) compares the `-v`
listing of `\` line continuation (in a file taken in with `!include` too) and the
names of the `.include` / `!include` files. The `/dev/full` pair compares the report
when standard output cannot be written, under `-v` and `-P`. The `cfiptr.s` pair
(`elfcfi.axx`) compares `-o` objects whose `.cfi_personality` / `.cfi_lsda` use
absolute and PC-relative pointer encodings of 2, 4 and 8 bytes (an absolute one
takes an absolute data relocation, as llvm-mc does), and the last pair reads
`regresscr.s` from standard input (the source name `stdin`) and compares the
`-v` listing, so lines ending in CR alone and bytes that are not UTF-8 read as
they do from a file. The `reloctype.s` pair (`x86_64.axx`) compares
the `-o` relocations of the types chosen with `.reloctype`. The `labelc_err.s` pair
(`z80.axx`) compares the diagnostics showing that `.labelc` does not reach the
labels above it. The `vliw_err.s` pair (`vliw.axx`) compares the
diagnostics of empty slots and of a packet whose instructions do not fit. The `vliwcont.s` pairs (`vliw.axx` and `epicsketch.axx`) compare bundles split over several lines with trailing and leading `!!` (section 4.4) in the `-b` image and the `-v` listing. The `vliwint.s` pairs (the same two) feed the same continuations to interactive mode on standard input and compare the output and the diagnostics. The `vliwslot.s` pairs (`vliwslot.axx` and `vliwslote.axx`) compare the slot number `$slot` (section 4.5) in the `-b` image. The `vliwmode.s` pairs (`vliwvar.axx`, `vliwpack.axx` and `vliwnop.axx`) compare the `.vliw` modes and NOP instructions (section 4.6) in the `-b` image, and for `vliwpack.axx` also the labels and `$$` moved past the padding in the `-v` listing; the `vliwmode_err.s` pair (`vliwmode_err.axx`) compares their diagnostics. The `vliwpos.s` pair (`vliwpos.axx`) compares the position after reordering, `$order` (section 4.5), in the `-b` image, the `vliwsub2.s` pairs (`vliwsub2.axx`) compare two-level nested bundles (section 4.4) in the `-b` image and the `-o` ELF, and the `vliwsub2_err.s` pair their diagnostics. The `vliwsubx.s` pair (`vliwsubx.axx`) compares extra relocations of `.reloc` inside a nested bundle (section 4.7) in the `-o` ELF, and the `vliwsubx_err.s` pair their diagnostics. The `vliwsubw.s` pairs compare `-o` fields inside nested bundles (section 4.7) in the `-o` ELF and the `-b` image of `vliwsubw.axx` (RELA) and the `-o` ELF of `vliwsubwr.axx` (REL); the `vliwwidth.s` pairs (`vliwwidth.axx`) compare slots of different widths (section 4.1) in the `-b` image and the `-o` ELF, and the `vliwwidth_err.s` pair their diagnostics; the `vliwwidthn.s` pair (`vliwwidthn.axx`) compares a nested bundle with slots of different widths (section 4.4) in the `-b` image, and the `vliwwidthn_err.s` pair its diagnostics; the `vliwmany.s` pair (`vliwmany.axx`) compares twenty slots in the `-b` image; and `vliwsub.s` also runs with `vliwlate.axx` (declarations written last, section 4.1) and `vliwlated.axx` (non-constant declarations written last) in the `-b` image. The `vliwword.s` pairs (`vliwword.axx`) compare bundles and nested bundles of 16-bit words in the `-b` image and the `-o` ELF; the `vliwwordv.s`, `vliwwordp.s` and `vliwwordl.s` pairs compare var and pack bundles of 16-bit words and a `slots=` of 12-bit words; the `vliwbig.s` pair a 520-bit bundle; the `vliwstop.s` pair a stop in the middle of an 80-instruction bundle; the `vliwdeep.s` pair twelve levels of nesting; and the `vliwopr.s` pair (`vliwopr.axx`) `variable[k]` in instruction expressions, all in the `-b` image, with the `vliwopr_err.s` pair its diagnostics. The `vliwtplop.s` (`vliwtplop.axx`) and `vliwtplopn.s` (`vliwtplopn.axx`) pairs compare templates that read operands (section 4.2) in the `-b` image, and the `vliwtplop_err.s` pair their diagnostics. The `vliwmode.s` pair also runs with `vliwpackt.axx` (a template after the instructions) in the `-b` image, and the `vliwvart.s` pairs (`vliwvart.axx`) compare a template before the instructions in the `-o` ELF and the `-b` image (section 4.6). The `vliwreloc.s` pairs compare relocations inside bundles (section 4.7) in the `-o` ELF of `vliwreloc.axx`, `vliwrelocp.axx`, `vliwrelocf.axx` and `vliwrelocx.axx` (the bundle's address plus the slot number), and the `vliwlow.s` pair compares negative instruction-bit counts and stops inside a bundle (sections 4.1, 4.2 and 4.4) in the `-b` image. The `vliwgen.s` pair (`vliwgen.axx`) compares `.epic` index sets and orders and `slots=` (sections 4.1 and 4.2) in the `-b` image, and the `vliwgen_err.s` pairs compare the diagnostics of `vliwgen.axx` and of the declaration errors in `vliwdir_err.axx`. The `vliwsub.s` pairs compare nested bundles `!!&` (section 4.4) in the `-b` image of `vliwsub.axx` (with a function) and `vliwsubn.axx` (without one), and the `vliwsub_err.s` pair their diagnostics. The `vliwrelocr.s` pairs (`vliwrelocr.axx`) compare relocations in a reordered bundle (sections 4.2 and 4.7) in the `-o` ELF and the `-b` image, the `vliwsubr.s` pairs compare relocations inside a nested bundle (section 4.7) in the `-o` ELF of `vliwsubr.axx` (the word as is) and `vliwsubrf.axx` (the word from a function), and the `vliwsubr_err.s` pair (`vliwsubrf.axx`) their errors. The `vliwrelpos.s` pairs compare the rule for relocations inside bundles, `reloc=` (section 4.7), in the `-o` ELF of `vliwrelocw.axx`, `vliwrelocs.axx`, `vliwrelocl.axx` and `vliwrelocv.axx`, the `vliwsubw.s` pair also runs with `vliwsubwq.axx` in the `-o` ELF, and the `vliwrelpos_err.s` pairs compare the diagnostics of `vliwrelocerr.axx` to `vliwrelocerr4.axx`. The `vliwslotdir.s` pairs (`vliwslotdir.axx`) compare the directive state reset for each slot (section 4.4) in the `-b` image and the `-o` ELF. `vliwlevel.s` compares `$count(n)`, `$slot(n)` and `$order(n)` (section 4.5); `vliwlongn.s` and `vliwlongl.s` long NOPs and masks; `vliwfmt.s` and `vliwfmto.s` per-bundle formats (section 4.1) in the `-b` image and the `-o` ELF; `vliwrelbig.s` REL in bundles over 256 bits and `vliwprobe.s` nested relocations through functions that move the bits of fields (section 4.7) in the `-o` ELF; `vliwahead.s` and `vliwaheadr.s` the look-ahead `.global(name, k)` (section 3.15) and `vliwunord.s` `.epic` under `.unordered` in the `-b` image; and `vliwlevel_err.s`, `vliwfmt_err.s`, `vliwfmt_err2.s`, `vliwahead_err.s` and `vliwprobe.s` the diagnostics of the errors. The `letglobal.s` pair compares the mini-language globals (section 3.15) in the `-b` image and the `-v` listing, and the `letglobal_err.s` pairs compare the diagnostics of `letglobal_err.axx` and `letdecl_err.axx`. The `arrcat.s` pair compares `+` of two arrays in the `-b` image, the `arrcat_err.s` pair its errors, and the `labelcolon.s` pair the label rule in the `-v` listing. The `hexagon.s` pair compares a sample of the Hexagon instructions in the `-b` image, the `hexagon_reloc.s` pair the `-o` ELF, the `hexagon_err.s` pair the diagnostics of the lines to refuse, the `hexagon_dup.s` pair duplexes in the `-b` image, and the `hexagon_dup_err.s` pair the diagnostics of duplexes to refuse. The `c6000.s` pair compares a sample of the TI C6000 instructions in the `-b` image, the `c6000_reloc.s` pair the `-o` ELF, the `c6000_op.s` pairs the `$` operators in the `-o` ELF and the `-b` image, the `c6000_err.s` pairs the diagnostics of the lines to refuse under `-b` and `-o`, the `c6000_compact.s` pairs compact regions under `-b` and `-o`, and the `c6000_compact_err.s` pairs the diagnostics of the lines to refuse in a region under `-b` and `-o`. The `itanium.s` pair compares a sample of the Itanium instructions and the bundle rules in the `-b` image, the `itanium_reloc.s` pair the `-o` ELF, and the `itanium_err.s` pairs the diagnostics of the lines to refuse under `-b` and `-o`. The `letread.s` pairs compare `#name` reading globals (section 3.15) in the `-b` image of `letread.axx` and of `letreadu.axx` under `.unordered`. The `dirjunk_err.s` pair (`z80.axx`)
compares the diagnostics of text left after the argument of a directive. `datadir.s`
compares the data directives such as `.db` (section 5.3): the `-v` listing built
with three pattern files of different byte order and word width (`datadir.axx`,
`datadirbe.axx`, `datadirw.axx`) and the `-o` ELF built with `datadir.axx`;
`datadir_err.s` (`datadir.axx`) compares their diagnostics. `as.s` compares the
declarations copied by `.as` (3.7.12) in the `-b` image and in the `-m 62 -o` ELF,
`as_unord.s` compares `.as` in an `.unordered` file in the `-b` image, and
`as_err.s` compares the diagnostics of the `.as` errors built with `as_err.axx`
and `as_uerr.axx`.

The sixteen core pairs (`4004` `z80` `6502` `6800` `6809` `8080` `8048` `8051`
`68000` `vliw` `epicsketch` `x86_64` `x86_64m` `bf` `8080toz80` `aarch64`) are run
under `-o` (the ELF of the pattern's machine; x86-64 ELF64 when it has no `.elf machine=`), `-m 3 -f 32 -o` (ELF32), `-g -o` (with DWARF), `-v` (the
listing) and `-V` (the text output) as well, to exercise the paths `-b` alone
never compares, for four hundred and forty-six comparisons in all.

When comparing under `-g`, run both implementations in the same directory: DWARF
records the working directory in `DW_AT_comp_dir`, so running them in different
places makes identical output compare unequal.

The `aarch64.axx` / `aarch64.s` pair and the eight MIPS pairs of `mips.s` and
`mips_ase.s` are much the slowest of them: each run takes the Python
implementation about twenty seconds, against about a second for the C one,
because every source line is matched against a large pattern set (each MIPS pair
runs under both `-b` and `-o`, sixteen runs in all). The `sparc.axx` /
`sparc.s` pair is slower still: about ninety seconds in Python, about four
in C. They dominate the running time of `test1`.
`test.axx` / `test.s` is the only bundled pair `test1` does not cover.

x86_64 and legacy CPUs make up most of what is currently implemented, but that
reflects where the work has gone, not the limit of what axx can describe.

---

## Appendix C. Related resources

### C.1 Documents in this repository

| File | Contents |
|---|---|
| `MACRO.md` / `macro_en.md` | Macro layer reference (Japanese / English). Same material as section 7 |
| `MINI.md` / `mini_en.md` | Mini language reference (Japanese / English). Same material as section 3.15 |
| `axx_introduction_paper.md` / `_en.md` | Introduction paper: the design rationale behind the free-syntax pattern language, the specificity score, and the separation of computational power from the declarative core |
| `elf_generalization.md` / `_en.md` | The generalization of the ELF output (Japanese / English): how `-o` builds a linkable object for any CPU, the machine half declared in the pattern file and the symbol half declared in the source, with worked examples. Same material as sections 3.7.5-3.7.11 and 5.6 |
| `coff_generalization.md` / `_en.md` | The generalization of the COFF output (Japanese / English): how `--objfmt coff` works, every attribute of `.coff`, `.cofftype`, `.coffsection` and `.coffsymbol`, and worked examples. A fuller version of sections 2.2.1 and 3.7.13 |
| `axx_ai_pattern_guide_ja.md` / `_en.md` | Step-by-step guide to writing pattern files with AI (Japanese / English): AI does the copying of the instruction tables, people set the scope and check the result byte for byte against another assembler |
| `axxsemantics` | A denotational-semantics formalization of axx, including relaxation read as a fixed point over the label environment. The formulas in it are that document's own construction, not an official specification |
| `README.md` | Overview, quick start and demos |
| `FILE_DESCRIPTION` | Description of every file, by directory |
| `format_of_exp_imp_file` | Export/import file format |
| `axx.1.gz` | Man page |

`test1` assembles all two hundred and seventy-nine bundled pattern/source pairs
with Paxx and Caxx and compares the results, four hundred and forty-six comparisons
in all (Appendix B lists what each pair compares).

### C.2 External

**Test environment:** FreeBSD, Linux terminal.

- Original article (Japanese): <https://qiita.com/fygar256/items/1d06fb757ac422796e31>
- Relocatable ELF generation: <https://github.com/fygar256/axx_relocatable_elf_generation>
- Brainfuck interpreter demonstration:
  <https://github.com/fygar256/brainfuck_interpreter_for_axx_on_freebsd_of_x86_64>

---

## Appendix D. Roadmap

### D.1 Not implemented

Structured assembly is realized for x86_64 by the translator `structx64.axx`
(3.18). It lowers `IF` / `ELSEIF` / `ELSE` / `ENDIF`, `WHILE` / `ENDW`,
`REPEAT` / `UNTIL` and `BREAK` / `CONTINUE` (also conditional) into imperative
assembly. It extends to other ISAs in the same shape by replacing the spelling
of the comparison and the conditional jumps.

What remains is a translator that lowers functional assembly constructs into
imperative form, and optimization. With these it would become a still more
capable system. If someone wants to take it on, I would be glad to see it.

### D.2 The axx2 concept

A more descriptive metalanguage for pattern files would improve readability,
remove the dependence on evaluation order, make control statements easier to
write, and make processor description files easier to debug. Pattern data is
more intuitive, so this is a trade rather than a straight win.

Generalizing further — a descriptive metalanguage, string literals and string
operations in what is currently `binary_list`, plus control statements — would
allow intermediate-language generation and conversion between assembly
languages. `binary_list` would become `object_list` and the pattern file would
become a *processor specification file*, described in a multi-line language
rather than as pattern data. This is feasible; apparently someone is working on
it based on axx.

Even in the current pattern files, macros can be written by assigning command
strings to variables — `a='MOV b,c'` — and referring to them in `binary_list`.
Extending single-character lowercase variables to full symbols, adding
`expand(a)` for expansion (with `a='b ; c'`, `b='MOV AX,d'`, `c='JMPC e'`
giving `'MOV AX,d ; JMPC e'`), `expression(a)` for evaluation, and `label:` for
definitions would go a long way.

Loop structures inside axx itself would make an infinite loop hard to debug;
confining evaluation to the pattern file keeps debugging tractable while still
permitting loops and branches, with self-reference checks. Turing completeness
would allow any processor architecture — LISP machines included, in principle.
Keeping the pattern file's labels separate from the assembly file's removes any
concern about the same label appearing in both. EPIC-style meta-processing is
solved by enumerating variables.

The cost is a drastic rewrite, and a more complex processor description file
makes compatibility with a general disassembler harder.

---

## Appendix E. Project notes

### E.1 Notes

- Apologies for the unconventional notation.
- axx does not support quantum computers or LISP machines. What quantum
  computers run is quantum assembly, and what LISP machines run is not assembly
  language at all.
- From homemade processors to supercomputers, please feel free to use it.
- Please evaluate, extend and modify axx. The structure is complex, but the
  reference implementation is Python, so extending it is easy; the C and Forth
  implementations follow it.
- Constants are currently limited to quadruple precision, which is a Python 3
  limitation. It would be good if Python 4 handled quad precision natively.
- The macro layer is built in. Structured assembly can be lowered into
  imperative form by a `.textmode` translator (`structx64.axx`, 3.18). One that
  lowers functional assembly constructs is still to come.
- Assemblers were originally built to make machine code readable by humans. Now
  that AI writes code, a generalized assembler covering both assembly language
  and the machine seems worth having — and generating pattern files for large
  ISAs is exactly the kind of work AI should be doing. Recent AI can do it.

### E.2 Bug reports

If you find a bug, please let me know what is not working.
