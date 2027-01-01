# Generalization of COFF — how `--objfmt coff` works in axx

With `--objfmt coff`, the `-o` option of axx writes a COFF relocatable object (a Windows
`.obj`) for **any CPU**. The idea is the one behind the generalization of ELF
(`elf_generalization_en.md`): whatever differs between machines and linkers is declared in
the **pattern file**.

- `.coff` — the file header and the rules for the whole file (section 2.1)
- `.cofftype` — relocation types and how an addend is stored in its field (section 2.2)
- `.coffsection` — section attributes, alignment and COMDAT (section 2.3)

Whatever differs between programs (symbol binding and type, `.cfi_*`) goes in the
**source file**, written as for ELF. The instruction lines are also the ones used for ELF.

The code that writes COFF has no branches on the machine number. It exists in `axx.py`
(Paxx) and `caxx.c` (Caxx), and both write the same bytes for the same input.

---

## 1. How it works

`-o` builds a COFF object in four steps.

1. **Build the machine description.** The `.cofftype` mapping is laid over the effective
   ELF table (section 1.1 of `elf_generalization_en.md`). A type name ELF does not have
   becomes a COFF-only type.
2. **Track references and choose types and addends.** This is the same work as for ELF
   (sections 1.2 to 1.4 there).
3. **Store the addends in the fields.** A COFF relocation has no addend, so the addend goes
   into the instruction or data field. `.cofftype` says how.
4. **Write the file**: header, section headers, contents and relocations, symbol table,
   string table.

These follow from the contents and need no declaration:

- **Many relocations** — from 65,535 in one section, the first record holds the real count
  and `IMAGE_SCN_LNK_NRELOC_OVFL` is set.
- **Many sections** — above 65,279 sections, the bigobj header is used.
- **Long names** — names over 8 bytes go in the string table.

---

## 2. Declarations (pattern file)

### 2.1 `.coff` — the header and file-wide rules

```
.coff machine=0x8664 secrel=secrel32
```

| Attribute | Meaning | Default |
|---|---|---|
| `machine=number` | machine number (0 to 65535) | none: required |
| `flags=number` | Characteristics of the file header (0 to 65535) | 0 |
| `time=number` | time stamp (32 bits) | 0 |
| `endian=little` / `big` | byte order of the headers, relocations and symbol table | `little` |
| `align=number` | alignment of sections that declare none (a power of two up to 8192) | 16 |
| `prefix=string` | put in front of the names of symbols visible outside the file | nothing |
| `weak=number` | how a weak external is searched for (1 to 4) | 3 |
| `secrel=type` | type for a position counted from the start of a section, used by `-g` | not used |
| `bigobj=0` / `1` | whether to write the bigobj header | automatic |
| `builtin=0` / `1` | whether to use the built-in section rows (section 2.4) | 1 |

- With `prefix=_`, names given to `.global`, `.extern`, `.weak` and `.comm` come out as
  `_main` and so on. Names local to the file are left alone. This suits C names on i386.
- The values of `weak=` mean: do not search libraries (1), search libraries (2), alias (3),
  anti-dependency (4).
- `endian=` is the byte order of the headers and tables. Code and data follow `.bits`.
- `.coff` may be split over several lines. If an attribute is repeated, the later one counts.

### 2.2 `.cofftype` — relocation types

```
.cofftype type-name = number [attribute ...]
```

References of the type on the left are written with the COFF number on the right. The left
side is an ELF type name, built in or defined with `.elftype`. A name ELF does not have
becomes a COFF-only type, used in the source as `dd func@imgrel32`.

The value stored in the field is the addend plus `add`.

| Attribute | Meaning |
|---|---|
| `width=width` | bytes of the field (1 to 8). Without it, the width of the ELF type, and failing that the width of the reference |
| `add=number` | added to the value. `REL32` on x86-64 counts from the end of the field, hence `add=4` |
| `mask=number shift=number` | shifts the value right by `shift` and puts it into the set bits of `mask`, lowest first |
| `encode=function` | the new field is what `function(field, value)` returns; the function reports a value out of range with `.raise 3` |
| `noadd` | the type takes no addend; one that is not 0 is an error |
| `pair=number[,function]` | writes a second, paired relocation at the same position |

A value that does not fit its field is an error, and no file is written.

**`pair=`.** When an instruction holds only the upper 16 bits, the linker also needs the
lower part to work out the carry. COFF keeps it in the **symbol field** of a paired
relocation (PAIR). `pair=18` stores the addend itself there; `pair=18,low16` stores
`low16(original field, addend)`. The low 32 bits are written.

Types added with `extra=` in `.elftype`, and `diff=` pairs, are also written to COFF if they
have a `.cofftype`.

### 2.3 `.coffsection` — sections

```
.coffsection name    [attribute ...]
.coffsection prefix* [attribute ...]
```

| Attribute | Meaning |
|---|---|
| `flags=number` | sets the Characteristics to this value |
| `set=number` | bits to set |
| `clear=number` | bits to clear |
| `align=number` | alignment (a power of two up to 8192) |
| `comdat=symbol` | makes the section a COMDAT, led by this symbol |
| `select=rule` | `any` (default), `noduplicates`, `same_size`, `exact`, `largest` or `newest` |
| `assoc=section` | kept or dropped together with the named section (associative COMDAT) |

**Which row applies.** An exact name comes first, then longer prefixes, then shorter ones.
Declared rows come before built-in ones. Upper and lower case are not distinguished. If a
name is declared twice, the later row replaces the earlier one.

**Attributes.** The starting value comes from the attributes chosen by the same rules as for
ELF, `.elfsection` declarations included. Then the strongest row that has any of `flags=`,
`set=` and `clear=` is applied, in the order `flags=`, `clear=`, `set=`.

**Alignment.** The first of these that exists is used:

1. `align=` of `.coffsection`
2. the alignment bits inside `flags=` or `set=`
3. `align=` of `.elfsection`
4. the built-in row
5. `align=` of `.coff` (16 if absent)

**COMDAT.** The `comdat=` symbol must be defined in that section. The checksum that linkers
compare is written too. `comdat=` and `assoc=` are for rows with a full name only, and one
row cannot have both.

An `.elfgroup` with `flags=1`, written for ELF, becomes a COMDAT as it is: the section with
the signature symbol leads (`select=any`) and the other members are associative. COFF has
nothing for a group with `flags=0`, so it is left out with a warning.

### 2.4 Built-in rows

Sections with a fixed meaning on Windows work without declarations, as if these rows had
been written first:

```
.coffsection .drectve flags=0xa00 align=1
.coffsection .debug*  set=0x02000000 align=1
.coffsection .idata*  set=0x80000000 align=4
.coffsection .tls*    set=0x80000000
.coffsection .pdata*  align=4
.coffsection .xdata*  align=4
.coffsection .crt$*   align=8
```

`.coff builtin=0` removes them all. Removing them and declaring the same rows gives a file
that is identical to the byte.

The `set=` of a built-in row is not applied to a section whose attributes are declared with
`.elfsection`.

---

## 3. `-g` and `.cfi_*`

- **`-g`** writes the same DWARF as for ELF (`.debug_abbrev`, `.debug_info`,
  `.debug_line`). The type given by `.elf dwarf=`, or the machine's default, needs a
  `.cofftype`.
- **`secrel=`** turns the positions that link the DWARF tables to one another into
  relocations, so they stay right when the tables of several objects are joined. Declare it
  on any machine where `-g` is used.
- **`.cfi_*`** becomes `.eh_frame`. On machines where the linker shortens code (those with a
  type marked `relax=`) it is not available and gives an error.

The `.pdata` / `.xdata` tables read by Windows exception handling can be written in the
source with `@imgrel32`.

---

## 4. Checking with `--elfdesc`

```
axx patternfile source --elfdesc --objfmt coff
```

This prints the ELF description followed by the COFF declarations. The output can be read
back as declarations.

---

## 5. Examples

### 5.1 i386 — name prefix

```
.bits 8 little
.elf machine=3 data=abs8,abs16,abs32
.coff machine=0x14c prefix=_ secrel=secrel32
.cofftype abs32 = 6 width=4
.cofftype pc32 = 20 width=4 add=4
.cofftype imgrel32 = 7 width=4
.cofftype secrel32 = 11 width=4
.reloc e = pc32
CALL !e :: 0xe8,@@[4,*(e-$.,%%)]
.clear reloc e
RET :: 0xc3
DD !e :: @@[4,*(e,%%)]
```

```
        .extern puts
        .global main
        .section .text
main:   call puts
        ret
        .section .data
        dd main+4
```

`llvm-readobj -r` shows that `puts` in the source has become `_puts`:

```
Section (1) .text {
  0x1 IMAGE_REL_I386_REL32 _puts (4)
}
Section (2) .data {
  0x0 IMAGE_REL_I386_DIR32 _main (5)
}
```

### 5.2 An invented big-endian machine — paired relocations

```
.bits 8 big
.elf builtin=0 machine=40000 class=32 data=,,w32 extern=w32
.elftype w32 = 1 width=4
.elftype hi16 = 2 width=4 mask=0xffff shift=16
.coff machine=0x01f2 endian=big
.cofftype w32 = 2
.cofftype hi16 = 16 width=4 encode=put_hi pair=18,low16
.func put_hi(f, v)
    .return (f & 0xffff0000) | (((v + 0x8000) >> 16) & 0xffff)
.endfunc
.func low16(f, a)
    .return a & 0xffff
.endfunc
.reloc e = hi16
LUI !e :: @@[4,(0x3c000000|(e>>16&0xffff))>>(8*(3-%%))]
.clear reloc e
```

`lui ext+0x12348` becomes the instruction `3c 00 00 01` and two relocations:

| Position | Symbol field | Type |
|---|---|---|
| `00 00 00 00` | `00 00 00 02` (`ext`) | `00 10` |
| `00 00 00 00` | `00 00 23 48` (low part of the addend) | `00 12` |

### 5.3 x86-64 — COMDAT

```
.include "patfile/x86_64.axx"
.coffsection .text$pick comdat=pick
.coffsection .rdata$pick assoc=.text$pick
```

```
        .global pick
        .section .text$pick
pick:   lea rax,[rip+tab]
        ret
        .section .rdata$pick
tab:    dq 1
```

However many objects containing `pick` are linked, one copy remains. `.rdata$pick` stays or
goes with it.

`testpat/coffgen.axx` (x86-64) and `testpat/coffbe.axx` (big-endian) between them use every
part of these declarations.

---

## 6. When a declaration is missing

These are errors, and no file is written:

- there is no `.coff machine=`
- the type of a reference has no `.cofftype`
- an addend does not fit its field, or a `noadd` type has one
- the `comdat=` symbol is not in that section
- the `assoc=` section is not in the output
- the `secrel=` type, or an `encode=` or `pair=` function, does not exist
- an alignment is not a power of two, or is above 8192
- a section without contents (`.bss`) has relocations

---

## 7. Scope

- `axx.py` and `caxx` support COFF. `faxx` skips the three declarations, so the same pattern
  file still gives ELF and binary output there.
- COFF has no field for `.size`, visibility or the alignment of `.comm`, so they are not
  written. The linker derives the alignment of `.comm` from its size.
- axx writes object files. The linker makes the `.exe` or `.dll`.
- CodeView (`.debug$S`, `.debug$T`) is not generated. It can be written as data in the source.
- Take relocation numbers and their meaning from the specification of the linker you use.

---

## 8. Tests

`./testcoff` checks that

- `axx.py` and `caxx` write the same bytes
- `llvm-readobj` can read the objects (big-endian headers are checked byte by byte instead)
- `lld-link` can link them, one copy of a COMDAT remains, and the DWARF is valid
- replacing the built-in rows with declarations gives the same file
- a wrong declaration gives the same diagnostic in both implementations

Where the LLVM tools are not installed, only the checks that need them are skipped.

---

## 9. Where it is implemented

| Part | `axx.py` | `caxx.c` |
|---|---|---|
| reads `.coff` | `coff_processing` | `dir_coff` |
| reads `.cofftype` | `cofftype_processing` | `dir_cofftype` |
| reads `.coffsection` | `coffsection_processing` | `dir_coffsection` |
| built-in rows | `_COFF_SECS` | `COFF_SECS` |
| writes COFF | `_coff_write` | `coff_write` |
| `--elfdesc` | `coff_desc_text` | `coff_desc_print` |
