# Generalization of COFF — how `--objfmt coff` works in axx

With `--objfmt coff`, the `-o` option of axx writes a COFF relocatable object (a Windows
`.obj`) for **any CPU**. The idea is the one behind the generalization of ELF
(`elf_generalization_en.md`): whatever differs between machines and linkers is declared in
the **pattern file**.

- `.coff` — the file header and the rules for the whole file (section 2.1)
- `.cofftype` — relocation types and how an addend is stored in its field (section 2.2)
- `.coffsection` — section attributes, alignment, COMDAT and output names (section 2.3)
- `.coffsymbol` — output names, storage classes, types and auxiliary records of symbols
  (section 2.5)

Whatever differs between programs (symbol binding and type, `.cfi_*`) goes in the
**source file**, written as for ELF. The instruction lines are also the ones used for ELF.
`.coffsection` and `.coffsymbol` may also be written in the source file when they concern
one program only (section 2.6).

The code that writes COFF has no branches on the machine number. It exists in `axx.py`
(Paxx), `caxx.c` (Caxx) and `faxxsrc/coff*.fs` (Faxx), and all three write the same bytes
for the same input.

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
- **Long names** — names over 8 bytes go in the string table. When the position of a
  section name does not fit 7 digits, it is written as `//` and 6 base-64 digits.

---

## 2. Declarations (pattern file)

### 2.1 `.coff` — the header and file-wide rules

```
.coff machine=0x8664 secrel=secrel32
```

| Attribute | Meaning | Default |
|---|---|---|
| `machine=number` | machine number (0 to 65535) | none: required |
| `flags=number` | Characteristics of the file header (0 to 65535); the Flags field with bigobj | 0 |
| `time=number` | time stamp (32 bits) | 0 |
| `endian=little` / `big` | byte order of the headers, relocations and symbol table | `little` |
| `align=number` | alignment of sections that declare none (a power of two up to 8192) | 16 |
| `prefix=string` | put in front of the names of symbols visible outside the file | nothing |
| `weak=number` | how a weak external is searched for (1 to 4) | 3 |
| `secrel=type` | type for a position counted from the start of a section, used by `-g` | not used |
| `bigobj=0` / `1` | whether to write the bigobj header | automatic |
| `builtin=0` / `1` | whether to use the built-in section rows (section 2.4) | 1 |
| `file=string` | name of a `.file` symbol put first; `*` becomes the name of the source file | none |
| `aligncomm=0` / `1` | whether to write the alignment of `.comm` in `.drectve` | 0 |
| `filealign=number` | alignment, within the file, of contents, relocations and the symbol table (a power of two up to 8192) | 4 |
| `weakname=text` | name given to the body of a weak symbol; `*` becomes the name of the symbol | `.weak.*.default` and the name of the first global symbol of the file |
| `opthdr=hex` | contents of an optional header after the file header; its size field is set too | none |

- With `prefix=_`, names given to `.global`, `.extern`, `.weak` and `.comm` come out as
  `_main` and so on. Names local to the file are left alone. This suits C names on i386.
- The values of `weak=` mean: do not search libraries (1), search libraries (2), alias (3),
  anti-dependency (4).
- `aligncomm=1` turns the alignment in `.comm name::size::align` into the linker option
  ` -aligncomm:"name",5` (a power of two), because a COFF symbol has no alignment field.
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
| `offset=number` | moves the position recorded in the relocation away from the field that holds the value (may be negative) |
| `encode=function` | the new field is what `function(field, value)` returns; the function reports a value out of range with `.raise 3` |
| `noadd` | the type takes no addend; one that is not 0 is an error |
| `pair=number[,function]` | writes a second, paired relocation at the same position |
| `index` | writes no relocation; the field gets the number of the symbol in the symbol table |

A value that does not fit its field is an error, and no file is written.

**`pair=`.** When an instruction holds only the upper 16 bits, the linker also needs the
lower part to work out the carry. COFF keeps it in the **symbol field** of a paired
relocation (PAIR). `pair=18` stores the addend itself there; `pair=18,low16` stores
`low16(original field, addend)`. The low 32 bits are written.

**`index`.** This is for sections that list symbols by number instead of address, such as
`.gfids$y` (the control flow guard table) and `.sxdata`. The value written is the number plus
the addend plus `add`. As no relocation is written, the number of the `.cofftype` is not used
(write 0). `index` cannot be combined with `noadd`, `pair=` or `offset=`.

**`offset=`.** This is for machines whose relocations point at the start of the instruction, or
anywhere else than the field. If the field begins at the third byte of the instruction and the
COFF relocation points at the first, write `offset=-2`. A paired relocation gets the same position.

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
| `align=number` | alignment (a power of two up to 8192); `0` leaves the alignment field empty |
| `vaddr=number`, `vsize=number` | the VirtualAddress and VirtualSize fields of the section header (0 if not given) |
| `checksum=number` | the CheckSum field of the auxiliary record. Without it, a COMDAT gets one computed from its contents and other sections get 0 |
| `symclass=number` | storage class of the section symbol (3 if not given) |
| `comdat=symbol` | makes the section a COMDAT, led by this symbol |
| `select=rule` | `any` (default), `noduplicates`, `same_size`, `exact`, `largest` or `newest` |
| `assoc=section` | kept or dropped together with the named section (associative COMDAT) |
| `name=name` | the section name written in the object |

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

**Address.** With `vaddr=`, the positions of the relocations of the section are also counted from
that address. The Microsoft specification gives 0 as the address in an object, and the LLVM tools
do not read a section that has relocations and another address.

**COMDAT.** The `comdat=` symbol must be defined in that section. The checksum that linkers
compare is written too. One row cannot have both `comdat=` and `assoc=`.

**Output names.** Inside axx a section is known by its name, but a COFF object may hold any
number of sections with the same name. `name=` writes different sections under one name.

**Rows with `*`.** A `*` in the value of `comdat=`, `assoc=` or `name=` is replaced by the
text the `*` of the row matched. Two rows turn one section per function into COMDATs:

```
.coffsection .text$fn_*  name=.text$mn comdat=*
.coffsection .rdata$fn_* name=.rdata assoc=.text$fn_*
```

`.text$fn_f1` is written as `.text$mn` and is the COMDAT of `f1`. In a row with `*`,
`comdat=` takes effect only if the symbol is in that section, and `assoc=` only if the other
section is a COMDAT. Otherwise the section is an ordinary one.

**Contents.** A section whose only content kind in the Characteristics is uninitialized data
(`0x80`) is written with its size and no contents. Contents that are not 0 are an error.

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

### 2.5 `.coffsymbol` — symbols

```
.coffsymbol name    [attribute ...]
.coffsymbol prefix* [attribute ...]
.coffsymbol name = value [attribute ...]
```

The first two forms say how symbols of the source are written.

| Attribute | Meaning | Default |
|---|---|---|
| `name=name` | the name written; `*` is the text the `*` of the row matched | the name in the source (with `prefix=` if visible outside) |
| `class=number` | storage class (0 to 255) | 2 if visible outside the file, 3 if local, 105 for a weak external |
| `type=number` | type (0 to 65535) | 0x20 with `.type name::func`, otherwise 0 |
| `aux=contents` | contents of the auxiliary records (hexadecimal and `{...}`), filled with 0 to a whole record | none, except for weak externals |
| `weak=number` | how this weak external is searched for (1 to 4) | `.coff weak=` |
| `omit=0` / `1` | leave out a symbol local to the file when no relocation refers to it | 0 |
| `default=symbol` | the symbol used in place of a weak symbol with no definition | an absolute symbol of value 0 |

- Upper and lower case are distinguished. Rows are ranked as for sections (exact name, longer
  prefix, shorter prefix), and each attribute comes from the strongest row that has it.
- `prefix=` is not added to a name given by `name=`. C++ names that cannot be axx labels
  (`?f@@YAXXZ`) can be written this way.
- The `default=` symbol must be in the symbol table of the same object.
- `omit=1` has no effect on symbols visible outside the file, weak symbols and the leading
  symbol of a COMDAT. `.coffsymbol * omit=1` removes every label that no relocation
  refers to. Write `omit=0` for a label named only in `default=` or `aux={symbol}`.

**`{...}` in `aux=`.** Some fields of an auxiliary record hold numbers that are not known until
the file is assembled. Written in their place, `{...}` becomes a 4-byte number.

| Form | Value |
|---|---|
| `{symbol}` | its number in the symbol table. Names of the source are tried first, then names added with `.coffsymbol`, then section names |
| `{label-label}` | the distance in bytes between two labels of one section |

In a `prefix*` row, a `*` inside `{...}` is also replaced by the text the `*` of the row matched.
These rows give every function whose name begins with `fn_` a function-definition record that
holds the number of its `.bf` symbol and the size of the function.

```
.coffsymbol fn_* type=0x20 aux={bf_*}{end_*-fn_*}
.coffsymbol bf_* name=.bf class=101
```

The third form adds a symbol that is not in the source.

| Attribute | Meaning | Default |
|---|---|---|
| `name=name` | the name written; any number of added symbols may share one | the name of the row |
| `class=number` | storage class | 3 |
| `type=number` | type | 0 |
| `section=number` | the section field: `-1` absolute, `-2` debug, `0` undefined | -1 |
| `aux=contents` | contents of the auxiliary records, written as above | none |

```
.coffsymbol @feat.00 = 0x800
```

Spaces are needed around `=`. The added symbols come first in the table, after `.file`.

### 2.6 In the source file

`.coffsection` and `.coffsymbol` can be written the same way in the source file.

```
        .coffsection .pick$one comdat=one select=largest
        .coffsymbol  f name=?f@@YAXXZ
```

A row of the source is stronger than every row of the pattern file. Its place does not
matter. It is ignored when ELF is written.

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

`testpat/coffgen.axx` (x86-64), `testpat/coffbe.axx` (big-endian), `testpat/coffsym.axx`
(symbols and names) and `testpat/coffraw.axx` (the optional header, addresses, numbers in
auxiliary records and so on) between them use every part of these declarations.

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
- a section declared uninitialized has contents that are not 0
- a `default=` symbol is not in the symbol table, or the weak symbol with `default=` is
  defined
- the name of a `.coffsymbol` with a value is also in the source
- `offset=` moves a relocation outside its section
- a `{symbol}` in `aux=` is not in the table, or the labels of `{label-label}` are not two
  labels of one section
- `opthdr=` is given for a bigobj file, whose header has no field for its size

---

## 7. Scope

- `axx.py`, `caxx` and `faxx` support COFF. `faxx` handles up to 4,096 sections.
- COFF has no field for `.size` or visibility, so they are not written. The alignment of
  `.comm` is written only with `aligncomm=1`; otherwise the linker derives it from the size.
- The obsolete COFF line-number table (PointerToLinenumbers) is not written; its fields are 0.
- The order of the symbol table is fixed: `.file`, added symbols, sections, symbols of the source.
- axx writes object files. The linker makes the `.exe` or `.dll`.
- CodeView (`.debug$S`, `.debug$T`) and the SEH tables (`.pdata`, `.xdata`) are not generated.
  They can be written as data in the source.
- Take relocation numbers and their meaning from the specification of the linker you use.

---

## 8. Tests

`./testcoff` checks that

- `axx.py`, `caxx` and `faxx` write the same bytes
- `llvm-readobj` can read the objects (big-endian headers are checked byte by byte instead)
- `lld-link` can link them, one copy of a COMDAT remains, and the DWARF is valid
- the linker accepts COMDATs written under one name, the alignment of `.comm`, `default=` of a
  weak symbol and `.gfids$y`
- replacing the built-in rows with declarations gives the same file
- the header, address and auxiliary-record fields hold the declared values (read byte by byte)
- a wrong declaration gives the same diagnostic in every implementation

Where the LLVM tools are not installed, only the checks that need them are skipped.

---

## 9. Where it is implemented

| Part | `axx.py` | `caxx.c` | `faxxsrc/` |
|---|---|---|---|
| reads `.coff` | `coff_processing` | `dir_coff` | `de-coff` in `coff1.fs` |
| reads `.cofftype` | `cofftype_processing` | `dir_cofftype` | `de-cofftype` |
| reads `.coffsection` | `_coffsection_put` | `coffsection_put` | `co-sec-put` |
| reads `.coffsymbol` | `_coffsymbol_put` | `coffsymbol_put` | `co-sym-put` |
| rows of the source | `coffdecl_processing` | `adir_coffdecl` | `co-src-dir` |
| built-in rows | `_COFF_SECS` | `COFF_SECS` | `co-builtin-rows` |
| stores addends | `_coff_patch` | `coff_patch` | `co-patch` in `coff2.fs` |
| writes COFF | `_coff_write` | `coff_write` | `co-write` in `coff3.fs` |
| `--elfdesc` | `coff_desc_text` | `coff_desc_print` | `coff-desc` in `elf4.fs` |
