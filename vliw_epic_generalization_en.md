# The generalization of VLIW and EPIC — how axx builds bundles

axx assembles not only one instruction per line but also machines that
**pack several instructions into one word (a bundle)**: VLIW (Very Long
Instruction Word) machines and the EPIC (Explicitly Parallel Instruction
Computing) of Intel Itanium are the typical ones. How a bundle is built differs
from machine to machine:

- how many bits each instruction takes and in what order they go (from the
  top, from the bottom, or into scattered fields)
- whether there is a "template" field chosen from the kinds of the
  instructions, and where it is
- whether the instructions stay in the written order or move to the slot their
  kind requires
- what fills the empty slots, or whether the bundle is packed without filling
- whether a bundle holds a smaller bundle inside (Hexagon's duplex)
- where an `-o` relocation in a bundle goes, where its PC counts from, and which
  type it has
- whether the format (the places of the fields, the bundle's size) changes
  from bundle to bundle, and whether a bundle carries information about a later one

axx writes all of these as **declarations in the pattern file**; the assembler
itself has no per-machine branches. This document gathers the declarations and
the steps that build a bundle from them.

There are three implementations, `axx.py` (Paxx), `caxx.c` (Caxx) and
`faxxsrc/` (Faxx, Forth), and they give byte-identical bundles for the same
input.

---

## 1. Overview of the notation

### 1.1 In the source

| Notation | Meaning |
|---|---|
| `a !! b !! c` | put instructions a, b and c in one bundle |
| `a !! b !!!!` | the stop at the end of the bundle (Itanium's `;;`); it is the value of `!!!!` in the template expression |
| `a !!!! b !! c` | a stop inside the bundle (after a); used to match `.epic` |
| `a !!& b` | a nested bundle (Hexagon's duplex) in one slot |
| `a !!& b !!&(2) c` | a second-level nested bundle (`!!&(2)`; `!!&(1)` is the same as `!!&`); a deeper level binds tighter, so {a, {b, c}}; up to the 255th level |
| `!!` at the end or the start of a line | continue the bundle on the next line |

In pattern expressions, `!!!` is the number of instructions in the bundle,
`!!#` the slot number of the instruction being assembled (in the written
order), `!!@` its position after an order reorders the bundle, and `!!!!` the
stop at the end of the bundle (0 or 1). `!!!(n)`, `!!#(n)` and `!!@(n)` are the
values of nesting level n (0 is the outermost bundle; section 5.5). `#>name` is
a global's value just after the next line is assembled (section 9).

The instruction in every slot (and every nested instruction) is matched, like a
line, from the directive state at the start of a line (`.check`, `.reloc`,
`.enum`, `.free` and the pattern file's symbols); declarations processed for an
earlier slot do not carry over.

### 1.2 In the pattern file

| Declaration | Role |
|---|---|
| `.vliw::<bundle bits>::<instruction bits>::<template bits>::<NOP>[::<mode>]` | the bundle size, the instruction width, the template width and position, the NOP that fills empty slots, and the mode (`fixed`, `var`, `pack`) |
| `.vliwlayout::<template mask>::<slot mask>,...[::<number>[::<bundle bits>]]` | put the template and the slots in scattered fields; numbered ones are formats per bundle (section 4.5) |
| `.epic::<index list>::<template expression>[::<order>[::<number>]]` | the table from the list of instruction indexes to the template, the slot order and the bundle's format |
| the fourth field of a pattern line | the instruction's index (the key for `.epic`) |
| `.vliwsub::<bits>::<instruction bits>::<template mask>::<slot mask>,...[::<function>]` | the shape of a nested bundle joined with `!!&` |
| `.vliwsub2::…` to `.vliwsub255::…` | the shapes of the second to the 255th level, joined with `!!&(2)` to `!!&(255)` (written like `.vliwsub`) |
| `.vliwreloc::<position>[::<PC base>[::<function>]]` | the rule for the position, PC base and type of `-o` relocations inside a bundle (section 6) |

---

## 2. The steps that build a bundle (`fixed`)

In the `fixed` mode a bundle has a fixed number of slots and a template field.
axx builds it in this order.

1. **Assemble each slot.** The instructions between `!!` are assembled from the
   patterns as ordinary lines. Each instruction has the **index** in the
   fourth field of its pattern line. The positions of inner `!!!!` are kept as
   a mask, bit k meaning "after slot k".
2. **Look up the `.epic` table.** The first line whose index list and
   inner-stop mask both match is used (section 3). Without a template field
   (template bits 0 and a zero `.vliwlayout` template mask) the table is not
   used, and the bundle is built with template 0 in the written order. No
   matching line is the error "No vliw instruction-set defined."
3. **Evaluate the template expression.** The matching line's expression is
   evaluated with `!!#` = 0 and `!!!!` = the stop at the end of the bundle, and
   cut to the template width.
4. **Reorder.** If the matching line has an order, it decides which
   instruction goes to slot k (section 3.3).
5. **Fill the empty slots** with the `.vliw` NOP (bytes, or a quoted
   instruction). Instructions that do not fit are an error.
6. **Place the fields.** The value of each slot's instruction and the template
   value go into the fields of the bundle (section 4).
7. **Emit the bytes** of the bundle value in the `.bits` byte order. `-o`
   relocations are attached at this step (section 6).

---

## 3. The `.epic` table

### 3.1 Index lists

```
.epic::1,2::0x8|!!!!
.epic::1,2!!!!,2::0x02|!!!!
```

Indexes are separated by `,`. A `!!!!` after an index means "there is a stop
inside the bundle after that instruction"; a line matches only when both the
index list and the positions of the inner stops are the same. The stop at the
end of the bundle is not matched; it is the value of `!!!!` in the template
expression.

### 3.2 Index sets

```
.epic::{1,5},2::0x10
```

`{a,b,...}` is an **index set**: it matches when the instruction's index at
that position is any of the set. Without sets, every list that gives the same
template had to be written out. On Itanium the A-type instructions (which fit
an M or an I slot) and the unitless nop, hint and break made 578 `.epic`
lines; with sets they are 30 (section 7.1).

### 3.3 Order

```
.epic::{1,2},{1,2}::0x11::sort
.epic::3,{1,2}::0x33::1,0
```

The third field is the **order**.

- Without it, the instructions go to slots 0, 1, ... in the written order.
- `sort` places them by index value, smallest first (ties keep the written
  order).
- A list of numbers gives, for the i-th written instruction, the slot it goes
  to. `1,0` puts the first one in slot 1 and the second one in slot 0. It
  names each of 0 to (number of instructions − 1) once.

Reordering is for hardware that fixes "this kind of instruction goes to this
slot" while the writer should not have to care about the order. In a Hexagon
duplex, which of the two sub-instructions goes to the upper half depends on
their kinds (section 7.2).

An instruction that takes two slots or more (Itanium's `movl`, for one) moves
as a whole. A list of numbers then gives the order in which the instructions
are placed, each from the slot after the one before; when every instruction
takes one slot, the order is the slot number. The `-o` relocations of a
reordered instruction go to the slot it moved to (section 6).

### 3.4 The position after reordering, `!!@`

`!!#` is the number in the written order. An encoding expression reads the
position (from 0) **after** an order reorders the bundle with `!!@`.

```
A !r :: :: (!!@<<4)|r,(!!#<<4)|0xa :: 2
.epic::{1,2},{1,2}::0xa000|!!!::sort
```

- The order is known only once the indices of the bundle are in, so when an
  instruction reads `!!@` and the order changes the sequence, the bundle is
  assembled again from its start with the positions after reordering (the
  mini-language globals and the `-o` references go back to the start of the
  line). Write the indices so that they do not depend on `!!@`.
- When the sequence does not change, `!!@` equals `!!#`. Inside a nested
  bundle it is the position after reordering within that nested bundle.
- In a bundle with an instruction of two slots or more it is the
  instruction's place in the new order. It is 0 in a template expression.

### 3.5 Templates that read operands

In a template expression, `variable[k]` reads the value the variable had just
after the k-th instruction of the bundle **in the written order** (the same
number as that instruction's `!!#`) was assembled. An order that reorders the
instructions does not change k.

```
.epic::{1,2},{1,2}::(r[0]<<4)|r[1]::sort
LD r,!v :: :: 0x10|r,v,;;w:=v>>4 :: 2       /* w is computed, not emitted, for the template
.epic::{1,2},{1,2},{1,2}::0xb000|(w[!!!-1]<<8)
```

- The value is the variable after the `binary_list` was evaluated; a variable
  not bound reads as 0. It is read like an ordinary variable.
- k is an expression. A k outside the bundle's instructions and a missing `]`
  are errors.
- For the slot of a nested bundle the variables are those just after its last
  instruction. In the template of a nested bundle, k counts its instructions
  in the written order.
- It works in `fixed`, `var`, `pack` and `.vliwsub`.
- The pattern expressions of an instruction inside a bundle (`binary_list`,
  `error_patterns`) can read the variables of the k-th instruction in the
  written order of the same bundle (or nested bundle) too. Reading one not
  assembled yet (itself or a later one) reads 0 the first time; the bundle is
  then assembled again, reading the values of the first time.

---

## 4. Placing the fields

### 4.1 The default placement of `.vliw`

```
.vliw::128::41::5::00          /* slots 0, 1, 2 from the top, the template at the right (bottom)
.vliw::128::-41::5::00         /* from the bottom (slot 0 just above the template); IA-64
.vliw::128::41::-5::00         /* the template at the left (top)
```

A positive instruction-bit count puts slot 0 at the top, a negative one at the
bottom. A positive template-bit count puts the template at the right end, a
negative one at the left end. The number of slots is
`(bundle bits − template bits) ÷ instruction bits`.

Sizes are counted in words (the bits of `.bits`). A one-slot instruction takes
the instruction bits rounded up to words, and the bundle its bits rounded up to
words: 16-bit words with `.bits::16`. The bundle is built from the
instructions' words as a list of bits, so it can be wider than an
expression's 256 bits (up to 8192). Masks and template values are expressions
and stay within 256 bits. Stops in the middle of a bundle are kept as a list
of positions, so there is no limit on the number of instructions.

### 4.2 Scattered fields (`.vliwlayout`)

```
.vliw::32::8::8::0x00
.vliwlayout::0xf000000f::0x0ff00000,0x000ff000,0x00000ff0
```

This declaration is for machines whose template or slots are not contiguous
fields. The template value goes into the set bits of the template mask, and
the value of the instruction in slot k into the set bits of the slot k mask,
both **filled from the lowest bit up**. In the example, the low 4 bits of the
template land in bits 3-0 of the bundle and the high 4 bits in bits 31-28.

- With `.vliwlayout`, the placement of section 4.1 (the signs of the
  instruction and template bit counts) is not used. The number of slots is the
  number of slot masks, and the template width is the number of set bits in
  the template mask.
- Each slot mask has 1 to the instruction bits set (the number of set bits is
  the slot's width, so slots may differ in width). No two masks (the template
  mask included) overlap. At most 256 slot masks.
- Slot k takes an instruction of `(width + 7) ÷ 8` bytes, and instructions
  start and end on slot boundaries (one of two slots or more takes the sum of
  their bytes). Empty slots are filled with NOPs of their own size, and the
  "slot number" of an `-o` relocation's position is looked up from the byte
  position by the slots' starts.
- A zero template mask builds the bundle without looking up `.epic`.
- Masks (and the NOP code of `.vliw`) may be written up to the bundle limit of
  8192 bits as a plain number (hex `0x...` or decimal); as an expression they
  stay within the 256 bits of an expression's integer. Template values are
  expressions and stay within 256 bits.

### 4.3 The deposit operation

Depositing a value v into a mask m walks the set bits of m from the lowest one
up and places the bits of v there, lowest first.

```
deposit(m, v):
    out = 0; k = 0
    for b in 0 .. 8191:
        if bit b of m is 1:
            if bit k of v is 1: set bit b of out
            k = k + 1
    return out
```

The bundle value is
`deposit(template mask, template) | deposit(slot 0 mask, instruction 0) | ...`.

### 4.4 Templates in `var` and `pack`

A `var` or `pack` bundle is not one integer but the bytes of its instructions
in address order. The template is a word of (|template bits| ÷ 8) bytes, placed
**before the instructions** (at the lower address, as a header) when the bit
count is **negative** and **after them** (at the higher address) when it is
**positive**, matching "negative at the left end, positive at the right end"
in `fixed`.

```
.vliw::256::32::-16::0::var        /* address -> [template 2 bytes][insn][insn]
.vliw::256::32::32::"nop"::pack    /* address -> [insn][insn][template 4 bytes]
```

- The template bits are a multiple of 8 and of the word bits (`.bits`). The words follow `.bits`.
- The value and the order come from the `.epic` table as in `fixed`
  (section 3).
- The template word counts in the bundle's length, so whether a `pack` bundle
  crosses a boundary includes it.
- When the template comes first, the `-o` relocations move past it as well.
- With template bits 0, `.epic` is not looked up and the written order is
  kept.

### 4.5 A format per bundle (numbered `.vliwlayout`)

For machines whose fields move or whose bundles change size from bundle to
bundle (the formats of Xtensa FLIX, TriMedia's compressed instructions),
`.vliwlayout` may carry a number (1 to 255) and be written many times; the
fourth field of `.epic` chooses one.

```
.vliwlayout::0xf::0xfffffff0,0xffffffff00000000::1          /* format 1: two slots
.vliwlayout::0xf::0xff0,0xff000,0xff00000,0xffffffff00000000::2
.vliwlayout::0xff::0xffffff00::3::32                        /* format 3: a 32-bit bundle
.epic::0,0::0x1::::1
.epic::0,0,0,0::0x2::::2
.epic::0::0x33::::3
```

- The fields are deposited through the masks of the format whose number the
  matched `.epic` line gives. A format with bundle bits makes a bundle of that
  size (otherwise the bits of `.vliw`). Number 0, or no number, is the default
  format (the unnumbered `.vliwlayout`, or else the placement of section 4.1).
- When a line with a number matches a nested bundle, that format's masks
  replace the masks of the level's `.vliwsub` (within 256 bits). Numbers are
  not used by `var` or `pack` bundles.
- The format is known only after `.epic` is looked up, so with numbered formats
  `.epic` is looked up even when the template mask is 0.
- `-o` relocations go to the slots of the chosen format's masks.

---

## 5. Nested bundles (`!!&` and `.vliwsub`)

### 5.1 Notation

```
.vliwsub::32::13::0xe0002000::0x1fff0000,0x1fff::dxw
```

```
r5 = add(r6,r7) !! r0 = add(r0,#1) !!& r1 = memw(r2+#4)
```

Instructions joined with `!!&` in a slot are assembled into one word, a
**nested bundle**. Seen from the outer bundle, a nested bundle is an ordinary
slot.

### 5.2 The steps

1. The instructions between `!!&` are assembled one by one, trying **only
   pattern lines with an index (the fourth field)**. Conversely, outside a
   nested bundle only lines without an index are tried. This lets the same
   spelling (Hexagon's `r0 = add(r0,#1)` and so on) have one line as an
   ordinary instruction and another as a sub-instruction.
2. The index list (with no inner stops) looks up the `.epic` table for the
   template and the order.
3. The reordered instructions are deposited into the `.vliwsub` slot masks and
   the template into the template mask, giving a value w of `<bits>` bits.
4. Without a function, w is emitted as `(bits + 7) ÷ 8` bytes in the `.bits`
   byte order. With one, `function(w, !!#, !!!)` is called and the words of
   `.emit` and the return value become the slot's words. The function is
   written in the mini language (`.func`) and can keep state across packets in
   globals (`.global`).

### 5.3 Rules

- The instruction in slot s takes `(width + 7) ÷ 8` bytes for the width of
  its mask, and there are at most as many as slot masks (slots may differ in
  width).
- The instructions inside carry `-o` relocations too (section 6).
- `!!&` in a pattern file without `.vliwsub` is an error (the rest of the line
  is not silently dropped).
- It works in the `fixed`, `var` and `pack` modes.
- The VLIW declarations (`.vliw`, `.vliwlayout`, `.vliwsub` to `.vliwsub255`
  and `.epic`) apply to the whole pattern file wherever they are written
  (axx processes them in file order before assembling a line and skips them
  while matching; when a field is not constant, a `.setsym` name for one, they
  are processed in file order with `.setsym`, `.clearsym` and `.free` and
  evaluated with the symbols' values at their position). A
  `.check` that narrows the sub-instruction variables goes after the ordinary
  instruction lines (`.check` applies by position).

### 5.4 Nested bundles of two levels or more

```
.vliwsub::32::14::0xf0000000::0x0fffc000,0x00003fff
.vliwsub2::14::6::0x3000::0x0fc0,0x003f
```

```
w 1 !! p 5 !!& q 3 !!&(2) r 9      /* [w] [ level 1 {p, level 2 {q, r}} ]
```

- `!!&(2)` separates the second level, `!!&(3)` the third, and so on (the
  level is decimal, 1 to 255, with no leading zero; the old `!!&&` is an
  error). A deeper
  level binds tighter, so an instruction of a level-n nested bundle can be a
  nested bundle joined with the level-(n + 1) separator. The shape of level n
  is declared with `.vliwsub` / `.vliwsub<n>`.
- Seen from the shallower level, a deeper nested bundle is one instruction
  with index 0, and its word (or its function's output) is the instruction's
  bytes; they must number the bytes of its slot in the shallower level.
- A slot with no separator of a shallower level (`q 1 !!&(2) r 2`) holds the
  deeper nested bundle directly.
- A separator of a level with no declaration is an error. Nesting needs the
  first-level declaration `.vliwsub`.
- A field-type relocation is deposited into the slot masks level by level,
  which gives its mask in the outermost word (section 6).

### 5.5 Count, number and position of each level: `!!!(n)`, `!!#(n)`, `!!@(n)`

In the expressions of an instruction inside a nested bundle and in a template
expression, `!!!` and `!!#` are the outer bundle's. The values of level n are
read with the level's number in parentheses; level 0 is the outermost bundle
and level n the `!!&(n)` nesting.

```
R !a :: :: (!!!(2)<<4)|!!#(2),(!!@(2)<<4)|!!@(1) :: 3
```

- `!!!(n)` is the number of instructions of level n, `!!#(n)` the
  written-order number, and `!!@(n)` the position after reordering. A level
  not being assembled reads 0, and in the template expression of level n,
  `!!#(n)` and `!!@(n)` are 0.
- When `!!@(n)` reads an outer level's position and that level's order moves
  the instructions, the level is assembled again at the reordered positions.

---

## 6. `-o` relocations

Where a relocation of a field in a bundle goes (`r_offset`), where a
PC-relative field counts from, and which type it has differ with each
machine's psABI. Intel Itanium puts it at "the bundle's address plus the slot
number" with the PC at the start of the bundle; Xtensa FLIX puts it at the
bundle's address and tells the slot by the type (`R_XTENSA_SLOT0_OP` and on);
machines whose slots lie on bytes, such as Hexagon and C6000, put it on the
field's bytes. axx declares this with `.vliwreloc`.

```
.vliwreloc::<position>[::<PC base>[::<function>]]
```

- **Position** — `word` is the field's real byte (word) position (the slot
  must sit on whole words of the bundle; then bundles with a template or with
  a slot order opposite to the byte order can use it too). Anything else is an
  expression, and the position is "the bundle's address + the expression's
  value (in bytes)". In the expression `!!@` (and `!!#`) is the number of the
  slot holding the field (in `var` and `pack`, the instruction's number after
  reordering). IA-64 is `!!@`, FLIX `0`.
- **PC base** — `bundle` (the start of the bundle; the addend is the value the
  pattern counted from `$$`) or `offset` (the relocation's position; the addend
  gains "position − start of the bundle"). Omitted, it is `offset` for `word`
  and `bundle` for an expression.
- **Function** — a mini-language function given (type number, slot number)
  whose result becomes the type of the bundle's relocations (FLIX's
  `R_XTENSA_SLOTn_OP`). REL writes back with the field declaration of the
  returned type.

Without the declaration the defaults stay as they were:

- `var` and `pack` bundles, and a `fixed` bundle whose slots are laid out byte
  by byte in source order (no template, instruction bits a multiple of the
  word bits, no spare bits, and the position of slot 0 matching the byte
  order), use the field's word position, as an ordinary line does (the same
  as `.vliwreloc::word::offset`).
- Any other `fixed` bundle (a `.vliwlayout` bundle too) follows the IA-64
  psABI: the bundle's address plus the slot number, with a PC-relative field
  counted from the start of the bundle (the same as `.vliwreloc::!!@::bundle`).

RELA clears a field within the bytes the pattern emitted for its slot under
any rule. In a bundle whose position is an expression, REL writes the addend
back by the same mechanism as a field of a nested bundle (below): it takes the
slot's instruction out of the bundle's value, writes the field and deposits it
back. The relocation record carries "the slot's mask in the bundle and the
bytes from the relocation's position to the start of the bundle" as an outer
level. The write-back works bit by bit, so the bundle may be of any size
(including `.vliwlayout` masks over 256 bits), and the field must lie within
one slot (a field crossing the slots of a two-slot instruction is an error).
A field of a nested word sits at the position of the word's first word by the
outer bundle's rule, and its write-back record gains that outer level.

- In a reordered bundle a relocation goes to the slot its instruction moved to
  (an instruction of two slots or more moves as a whole). Such a bundle has a
  template, so the default position is the bundle's address plus the slot
  number.
- The references inside a nested bundle are moved into its word. A field type
  (a `.reloc` type with `.elffield`) sits at the start of the word (as llvm-mc
  puts `R_HEX_6_X` and the like on a sub-instruction of a Hexagon duplex), and
  its relocation record keeps the slot masks and word positions of every level
  and the field's window in the instruction. The field is read and written by
  taking the slot's instruction bytes out of the word level by level, working
  on the window as for an ordinary instruction, and depositing them back. So
  RELA clearing, REL addend write-back, `.elfresolve` and `.elfencode` all
  work, whatever the word's width (up to 256 bits). The field must lie within
  the instruction's bits. The `.elffield` offset is taken as the distance from
  the head of the instruction to the field, and an extra relocation of
  `.reloc`, `type@k`, sits k − offset bytes from the start of the word, that
  is, on a word the function puts before the word (the extender word of a
  Hexagon duplex). In a nested bundle of the second or deeper level that word
  lies inside an instruction of the shallower level, so the extra relocation
  becomes a field type inside it and sits at the start of the word. A
  reference without a field type sits on a byte of the word only when a word
  of the instruction moves to that byte unchanged (a relocation without a
  field writes whole bytes only). When a function emits the word and the word
  is the last `(bits + 7) ÷ 8` words of its output with the bits of the
  fields unchanged, the relocations sit at the word's start.
- **When the function moves the bits of a field** (swapping parts of the word,
  adding words between or after them, repacking into a FLIX format, the
  trailing literals of Elbrus and R600), axx calls the function again with
  each bit of the fields flipped (the mini-language globals start from their
  values before the call) and finds where each bit goes in the output. A field
  type sits at the start of the run of output words that holds the field, and
  the record gains an outer level that is "the list of positions picking the
  field's bits out of the output" (REL, RELA, `.elfresolve` and `.elfencode`
  read and write through it). A reference without a type moves only when one
  word of the bundle word goes unchanged to one word of the output. A function
  that does not move each bit of a field to exactly one bit (two places, or
  mixed with other bits) is an error.

---

## 7. Examples

### 7.1 Intel Itanium (`itanium.axx`)

```
.vliw::128::-41::5::0x8000000
.epic::{1,5,7,8,11},{2,5,7,8},{2,5,7,8}::0x0|!!!!            /* MII
.epic::{1,5,7,8,11},{2,5,7,8}!!!!,{2,5,7,8}::0x2|!!!!        /* MI;;I
.epic::{1,5,7,8,11,12}!!!!,{1,5,7,8,11},{2,5,7,8}::0xa|!!!!  /* M;;MI
.epic::{1,5,7,8,11},{2,5,7,8},10::0x10|1                     /* MIB (the B ends the group)
...
```

A 128-bit bundle holds three 41-bit instructions and a 5-bit template. The
indexes are 1 M, 2 I, 3 F, 4 B, 5 A (M or I), 6 L+X, 7 unitless nop and hint
(M, I, F), 8 unitless break (M, I, F, B), 9 B for slot 2 only, 10 B that ends
an instruction group (adds a stop), 11 M that starts an instruction group
(alloc, flushrs, loadrs), and 12 M that ends one (itc.d and others that need a
stop after them). Sets let one line say that A-type instructions and nops fit
any slot of their units.

### 7.2 Qualcomm Hexagon duplexes (`hexagon.axx`)

A Hexagon duplex packs two 13-bit sub-instructions into one 32-bit word.
Which one goes to the upper half (bits 28-16) and which to the lower half
(12-0) depends on their classes (A, L1, L2, S1, S2), and the ICLASS (bits 31-29
and 13) depends on the pair of classes.

```
.vliwsub::32::13::0xe0002000::0x1fff0000,0x1fff::dxw
.epic::{indexes of A},{indexes of A}::0x3::sort
...
```

- A sub-instruction's index is its class rank × 64 plus its rank within the
  class by the encoding with the fields zeroed. `sort` then gives the same
  halves as llvm-mc.
- The ICLASS goes into the `.vliwsub` template mask `0xe0002000` (scattered
  fields of 3 bits and 1 bit).
- Two stores keep the written order (order `0,1`); the pairs llvm-mc does not
  make into a duplex have no `.epic` line, so they give "No vliw
  instruction-set defined."
- When an endloop needs words before the duplex for its parse bits, the
  function `dxw` adds nops.
- The extendable sub-instructions (`r = #u6`, `rx = add(rx,#s7)`) are
  extended with `##` (or a label after `#`), as ordinary instructions are.
  The sub-instruction's function `dxs` leaves the value and `dxw` puts the
  extender word just before the duplex. With `-o`, the same
  `.reloc::ii::6_x::0x3f0::32_6_x@0` as for an ordinary instruction gives
  `R_HEX_6_X` on the duplex word and `R_HEX_32_6_X` on the extender word. Only
  the upper sub-instruction can be extended, as in llvm-mc.

Every pair (4,932 packets) has been checked byte by byte against llvm-mc 19
(`-mattr=+duplex`).

---

## 8. Tests

`test1` (Caxx and Paxx) and `test2` (Caxx and Faxx) compare these pairs.

| Pattern file | Source | What is compared |
|---|---|---|
| `vliwgen.axx` | `vliwgen.s`, `vliwgen_err.s` | index sets, orders, inner stops and `.vliwlayout`, and their errors |
| `vliwdir_err.axx` | `vliwgen_err.s` | errors in the `.epic`, `.vliwlayout` and `.vliwsub` declarations |
| `vliwsub.axx`, `vliwsubn.axx` | `vliwsub.s`, `vliwsub_err.s` | nested bundles (with and without a function) and their errors |
| `vliwrelocr.axx` | `vliwrelocr.s` | relocations in a reordered bundle, with a two-slot instruction (`-o`) |
| `vliwpos.axx` | `vliwpos.s` | the position after reordering, `!!@` (assembling again, a list of numbers, a line with no order) |
| `vliwsub2.axx` | `vliwsub2.s`, `vliwsub2_err.s` | two-level nested bundles (`!!&(2)` and `.vliwsub2`), `!!@` inside a nested bundle, relocations through two levels (`-o`), and their errors |
| `vliwtplop.axx`, `vliwtplopn.axx` | `vliwtplop.s`, `vliwtplop_err.s`, `vliwtplopn.s` | templates that read operands (fixed, var, nested) and their errors |
| `vliwvart.axx`, `vliwpackt.axx` | `vliwvart.s`, `vliwmode.s` | templates in `var` and `pack` (before and after the instructions) with their order, and `-o` relocations past a template in front |
| `vliwsubr.axx`, `vliwsubrf.axx` | `vliwsubr.s`, `vliwsubr_err.s` | relocations inside a nested bundle (`-o`; without and with a function) and their errors |
| `itanium.axx` | `itanium*.s` | IA-64 bundles (checked against gas) |
| `vliwsubx.axx` | `vliwsubx.s`, `vliwsubx_err.s` | extra relocations of `.reloc` inside a nested bundle (on a word the function puts before the word; `-o`) and their errors |
| `vliwsubw.axx`, `vliwsubwr.axx` | `vliwsubw.s` | `-o` fields inside nested bundles: a 128-bit word, `.elfencode` and `.elfresolve` types, an extra relocation of the second level (RELA and REL) |
| `vliwwidth.axx`, `vliwwidthn.axx` | `vliwwidth.s`, `vliwwidth_err.s`, `vliwwidthn.s`, `vliwwidthn_err.s` | slots of different widths (`.vliwlayout` and `.vliwsub`) and their errors |
| `vliwmany.axx` | `vliwmany.s` | more than 16 slots (20) |
| `vliwlate.axx` | `vliwsub.s` | a pattern file with the VLIW declarations after the ordinary instruction lines |
| `vliwword.axx`, `vliwwordv.axx`, `vliwwordp.axx`, `vliwwordl.axx` | `vliwword.s`, `vliwwordv.s`, `vliwwordp.s`, `vliwwordl.s` | words that are not 8 bits (16 and 12 bits) in fixed, var, pack, `.vliwlayout`, nested bundles and `-o` |
| `vliwbig.axx` | `vliwbig.s` | a bundle wider than 256 bits |
| `vliwstop.axx` | `vliwstop.s` | a stop in the middle of an 80-instruction bundle |
| `vliwopr.axx` | `vliwopr.s`, `vliwopr_err.s` | `variable[k]` in instruction expressions (assembling again, nested bundles) and its errors |
| `vliwlated.axx` | `vliwsub.s` | a pattern file with non-constant VLIW declarations written last |
| `vliwdeep.axx` | `vliwdeep.s` | twelve levels of nesting |
| `vliwrelocw.axx`, `vliwrelocs.axx`, `vliwrelocl.axx`, `vliwrelocv.axx` | `vliwrelpos.s` | `.vliwreloc`: `word` (a reversed bundle with a template), the bundle's address with a type function (the FLIX way), REL write-back in the default layout, REL in `var` with an expression position and `offset` (`-o`) |
| `vliwsubwq.axx` | `vliwsubw.s` | REL write-back of nested-word fields in a bundle whose position is an expression |
| `vliwslotdir.axx` | `vliwslotdir.s` | the directive state reset at the start of each slot and nested instruction (`-b`, `-o`) |
| `vliwrelocerr.axx` to `vliwrelocerr4.axx` | `vliwrelpos_err.s` | `.vliwreloc` errors (slots off whole words, declaration errors, a field crossing slots) and REL in a bundle over 256 bits (now written back) |
| `vliwlevel.axx`, `vliwlevelerr.axx` | `vliwlevel.s`, `vliwlevel_err.s` | `!!!(n)`, `!!#(n)` and `!!@(n)` of each level, and their errors |
| `vliwlongn.axx`, `vliwlonge.axx`, `vliwlongl.axx` | `vliwlongn.s`, `vliwlongl.s` | a 128-bit NOP (number and expression), `.vliwlayout` masks over 256 bits |
| `vliwfmt.axx`, `vliwfmto.axx`, `vliwfmterr.axx` to `vliwfmterr3.axx` | `vliwfmt.s`, `vliwfmto.s`, `vliwfmt_err.s`, `vliwfmt_err2.s` | formats per bundle (outer and nested, `-o`), and their errors |
| `vliwrelbig.axx`, `vliwrelbigl.axx` | `vliwrelbig.s` | REL in a 512-bit bundle (scattered masks too) |
| `vliwprobe.axx`, `vliwprober.axx`, `vliwprobeerr.axx`, `vliwprobeerr2.axx` | `vliwprobe.s` | nested relocations through functions that move the bits of fields (RELA and REL), and their errors |
| `vliwahead.axx`, `vliwaheadr.axx`, `vliwaheaderr.axx` | `vliwahead.s`, `vliwaheadr.s`, `vliwahead_err.s` | look-ahead `#>name` (instructions whose length changes too), and its errors |
| `vliwunord.axx` | `vliwunord.s` | several `.epic` lines and numbered `.vliwlayout`s under `.unordered` |
| `hexagon.axx` | `hexagon_dup.s`, `hexagon_dup_err.s` | duplexes and their constant extenders (checked against llvm-mc) |

---

## 9. Look-ahead (`#>name`)

For machines such as TriMedia that write the format of the next instruction
into the current one, a pattern expression may write `#>name` (`#>(k)name`) to
read the mini-language global `name` as it is just after the next line (k
lines ahead) is assembled.

```
.let fmt=0
.func setfmt(n)
.global fmt
fmt = n
.endfunc
.epic::0,0::(#>fmt<<4)|2          /* the high 4 bits: the count of the next bundle
A !a :: .call setfmt(!!!),a
```

- Lines are the source lines not empty after their labels. With no such line
  ahead the value is 0.
- The values come from the previous pass. Pass 1 repeats until the label
  addresses and the look-ahead values equal those of the previous iteration,
  and pass 2 reads the last iteration's values. A look-ahead value may change
  the length of an instruction.

With this, every shape that axx's VLIW/EPIC handling could not yet write as a
declaration (look-ahead, a format per bundle, `-o` on fields repacked by a
function, 256-bit masks and a 64-bit NOP, the counts of levels inside a nested
bundle) can now be written as declarations.

---

## 10. Completeness of the generalization

The generalization of axx's VLIW/EPIC handling has **reached about 95%
completeness**.

It has been tried against the bundle shapes of real VLIW and EPIC machines
(Intel Itanium, the Qualcomm Hexagon duplex, TI TMS320C6000, the NVIDIA Maxwell
control words, Xtensa FLIX, the trailing constants of Elbrus and R600, and the
TriMedia look-ahead). Every difference listed at the top of this document
(ordering, templates, reordering, filling empty slots, nesting, `-o`
relocations, a format per bundle and look-ahead) can be written as declarations
in a pattern file. Itanium is checked against gas, Hexagon against llvm-mc and
C6000 against tic6x-elf-as.

**Most of the remaining 5% or so comes from the limited expressiveness of
ELF.** The bundles themselves can be built in any shape by declarations, but
when `-o` writes an ELF object, an ELF relocation can only point to a field as
"a byte address (`r_offset`) plus a type fixed per machine". Bit positions
inside a bundle, fields scattered across words and fields written to two
places have no way to be expressed on the ELF side, so axx reports them as
explicit errors.

| Due to the limited expressiveness of ELF | Details |
|---|---|
| Slots not on whole words | `.vliwreloc::word` cannot put a relocation on a field of a slot that does not lie on whole words of the bundle (`r_offset` is a byte address, so it cannot point to a slot starting in the middle of a word) |
| REL on a field crossing slots | With an expression position, REL cannot write back the addend of a field that starts in the first slot of a two-slot instruction |
| Destinations of bits of a field repacked by a function | When probing, every bit of the field must move to exactly one bit of the output (writing it to two places or mixing it with other bits cannot be expressed by an ELF type) |
| Untyped references | They can be attached only when the field lies on bytes of the word and those bytes stay within one word of the output |

Outside ELF (the binary output of `-b` and so on), these shapes are built as
they are.

Only the following few do not depend on ELF:

| Not due to ELF | Details |
|---|---|
| The width of expression integers | Template values, the bit count of a nested bundle and the destination of a probed field are limited to 256 bits (expressions and mini-language integers are 256 bits). Outer bundles, masks and NOPs can be written up to 8192 bits |
| Adding NOPs to the previous bundle | axx does not add NOPs to the previous execute packet to avoid fetch-packet boundaries as C62x and C67x do (`pack` fills NOPs only in front of a bundle) |
| Machines that depend on run-time state | Machines such as the Mill CPU, whose operand references depend on the execution history, cannot in principle be expressed by pattern matching, which fixes the encoding of each line statically |
