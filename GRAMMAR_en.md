# The grammar of axx pattern files

This page gives the whole grammar of axx pattern files (`.axx`) in one place. Chapters 3 and 4 of
the [technical manual](Technical_Manual.md) explain the meaning in full with examples; the body
of `.func` (the mini language) is in [mini_en.md](mini_en.md) and the macro layer in
[macro_en.md](macro_en.md). Paxx (`axx.py`), Caxx and Faxx all read this grammar.

## 1. Principles

1. **There are only two kinds of line.** A line with `::` outside a string is a **pattern line**;
   a line without one that starts with `.name` is a **directive**.
2. **`::` only separates the fields of a pattern line.** It has no other meaning.
3. **Directives have one shape.** `=` gives a value, `attribute=value` is a named value whose
   order does not matter, and `=>` maps what is on its left to the expression on its right.
4. **A capture is `!` kind `[`table`]` variable.** The kind is one capital letter; the variable is
   a name that starts with a lowercase letter.
5. **The terms about bundles are words that start with `$`.**
6. The names of directives and attributes, and capital letters in the instruction field, are
   case-insensitive.

```
/* LD A,5 -> 3e 05 */
.set  A = 7
.set  B = 0
.check r = A,B
LD r,!n  ::  n>255;3  ::  0x06|(r<<3), n
```

## 2. Lexical rules

| Item | Spelling |
|---|---|
| comment | `/* ... */` (inside a line or over several lines; no nesting), or `//` at the start of a line (blanks may precede it) to its end |
| continued line | `\` at the end of the line (an even number of them, `\\`, does not continue it) |
| string | `"..."`, only when the closing `"` is on the same line. Inside, `\` escapes the next character, and `/*` and `::` are plain characters |
| variable | `[a-z][a-z0-9_]*` |
| name of a table, set or function | letters, digits and `_` |
| symbol | letters, digits and `_%$-~&\|` (`.symbolc` changes the set) |

A `//` in the middle of a line is the integer division operator.

A line is read in this order: continued lines, `//` lines, the macro layer, `/* */`, then the
kind of the line.

## 3. Grammar

`[ ]` is optional, `{ }` is zero or more times, `|` is a choice and `'...'` is literal text.

```
file         = { line }
line         = blank | pattern-line | directive | sub-table-line | function-body-line

pattern-line = instruction '::' output
             | instruction '::' [ conditions ] '::' [ output ] [ '::' index ]
index        = expr                                   ; the kind number used by .epic

instruction  = { capital | digit | sign | '\' char | capture | variable | blank | '[[' instruction ']]' }
capture      = '!' [ kind ] variable
             | '!S[' table ']' variable               ; a table of .sub
             | '!Y[' set ']' variable                 ; the position within a set
kind         = 'P' | 'F' | 'D' | 'Q' | 'L' | 'E'

conditions   = condition { ',' condition }
condition    = expr ';' expr                          ; the error code when true

output       = element { ',' element }                ; an empty element aligns
element      = [ ';' ] expr                           ; with `;`, left out when the value is 0
             | '@@[' expr ',' output ']'              ; repetition
             | string                                 ; text; {{expr}} is inserted
             | '.call' name '(' [ arg { ',' arg } ] ')'
```

### Captures

| Spelling | Reads |
|---|---|
| `x` | a symbol (a name of `.set`) |
| `!x` | an integer expression |
| `!Px` | an integer factor (an expression in parentheses, a number, a label) |
| `!Fx` `!Dx` `!Qx` | a 32-, 64- or 128-bit floating-point expression |
| `!Lx` | an integer expression (in text substitution an undefined label is allowed) |
| `!Ex` | a list of `.enum` (such as `A,C-E`) |
| `!S[table]x` | an entry of a `.sub` table |
| `!Y[set]x` | a name in a set (the value is its number) |

In conditions, output and index the captured value is written `x`, without the `!`.

### Expressions

| Tightest to loosest |
|---|
| `(expr)` `#symbol` `*(x,y)` `@x` `-x` `~x` `'c'` number label variable |
| `**`, then `*` `/` `//` `%`, then `+` `-`, then `<<` `>>` |
| `&`, then `\|`, then `^`, then `'` (sign extension) |
| `<=` `<` `>` `>=` `!=` `==`, then `not(x)`, then `&&`, then `\|\|`, then `x?a:b`, then `:=` |

Terms that only pattern files have:

| Term | Meaning |
|---|---|
| `$count` | the number of instructions in the bundle |
| `$slot` | the number of this instruction in the written order (from 0) |
| `$order` | the position of this instruction after reordering (from 0) |
| `$stop` | 1 when the bundle ends with a stop (after an index of `.epic`: a stop follows that instruction) |
| `$count(n)` `$slot(n)` `$order(n)` | the values of nesting level n (0 is the outer bundle) |
| `variable[k]` | the variable of the k-th instruction of the bundle; for a variable that received the list of a `.sub`, the k-th value of the list |
| `.global(name)` `.global(name)[index]` | a `.let` global; an element or argument that is just this uses an array or a string whole |
| `.global(name, k)` | the global just after the line k lines ahead is assembled (look-ahead) |
| `%%` `%0` | the repetition number, and its reset to 0 |

`$count`, `$slot`, `$order` and `$stop` can be read inside a `.func` too, so they are not passed as arguments.

`$$` (the current address) and `$.` (the address of the next instruction) also work in sources.

## 4. Directives

```
directive    = '.' name [ target ] [ '=' value ] { attribute } [ '=>' expr ]
attribute    = name '=' value | name                 ; no blanks around `=`
                                                     ; a value with blanks is quoted "..."
```

### Symbols and variables

| Spelling | Meaning | Manual |
|---|---|---|
| `.set name = value` | a symbol; the value is an expression, a `"string"`, an `[array]`, a list of names (a set) or a set expression | 3.6 |
| `.clear set [name]` | removes a symbol (without a name, all of them; the same for every `.clear` below) | 3.6 |
| `.check variable = name,...` | limits the symbols the variable matches | 3.7 |
| `.clear check [variable]` | takes it back | 3.7 |
| `.map variable = name,... [=> expr]` | symbol values and `.check` in one line (the variable is 0, 1, 2 ... in the expression) | 3.7.3 |
| `.clear map [variable]` | removes the values of the names `.map` gave and the limit on the variable | 3.7.3 |
| `.enum variable = name,... => expr` | the list of `!E`; the OR of the expression of each item | 3.7.1 |
| `.clear enum [variable]` | takes it back | 3.7.1 |
| `.as variable,... = variable` | copies the settings of the right variable to the left ones | 3.7.12 |
| `.free name,...` | takes names off every table | 3.7.4 |

```
.sub table
pattern :: value {, value}
...
.endsub
```

### The shape of the output

| Spelling | Meaning | Manual |
|---|---|---|
| `.bits width [big\|little]` | the width of a word and the byte order | 3.10 |
| `.padding value` | the padding value | 3.9 |
| `.symbolc "characters"` | the characters a symbol may have besides letters and digits | 3.6 |
| `.error code = "text"` | the message of an error code | 3.14 |
| `.echo(arg, ...)` | writes to the standard output | 3.14.1 |
| `.passthru [on\|off]` `.eol [on\|off]` `.textmode [on\|off]` | switches (on when omitted; the last one written wins) | 3.16-3.18 |
| `.unordered` | directives do not depend on their order either | 3.19 |
| `.include "file"` | includes a file | 3.11 |

### Relocations and ELF

| Spelling | Meaning | Manual |
|---|---|---|
| `.reloc variable = type [mask=value] [also=type@offset,...]` | the type of the variable's label | 3.7.5 |
| `.clear reloc [variable]` | takes it back | 3.7.5 |
| `.elf attribute ...` | the machine as a whole (`machine=` `class=` `rela=` `data=` ...) | 3.7.7 |
| `.elftype name = number [width=width] [pc] [attribute ...]` | defines a relocation type | 3.7.6 |
| `.elftype name attribute ...` | adds attributes to an existing type (`mask=` `resolve` `encode=` ...) | 3.7.7 |
| `.elfsection name attribute ...` | section attributes (`flags=` `type=` `align=` ...) | 3.7.7 |
| `.elfgroup name sig=signature flags=number members=name,...` | a section group | 3.7.10 |
| `.elfcfi ra=column code=number data=number [pad=number]` | the CIE of the CFI | 3.7.11 |
| `.elfcfi init instruction`, `.elfcfi reg name=number ...` | initial instructions of the CIE, register names | 3.7.11 |
| `.coff machine=number [flags=] [time=] [endian=] [align=] [prefix=] [weak=] [secrel=] [bigobj=] [builtin=] [file=] [aligncomm=] [filealign=] [weakname=] [opthdr=]` | the COFF header and file-wide rules (`--objfmt coff`) | 3.7.13 |
| `.cofftype type-name = number [width=width] [add=number] [mask=number shift=number] [offset=number] [encode=function] [noadd] [pair=number[,function]] [index]` | maps a relocation type to a COFF type | 3.7.13 |
| `.coffsection name-or-prefix* [flags=] [set=] [clear=] [align=] [vaddr=] [vsize=] [checksum=] [symclass=] [comdat=symbol [select=rule]] [assoc=section] [name=name]` | COFF section attributes, COMDAT and output names; also allowed in the source | 3.7.13 |
| `.coffsymbol name-or-prefix* [name=] [class=] [type=] [aux=] [weak=] [omit=] [default=]` | how a COFF symbol is written; also allowed in the source | 3.7.13 |
| `.coffsymbol name = value [name=] [class=] [type=] [section=] [aux=]` | adds a COFF symbol that is not in the source; also allowed in the source | 3.7.13 |

### VLIW and EPIC

| Spelling | Meaning | Manual |
|---|---|---|
| `.vliw bits=n insn=n [template=n] [nop=value] [mode=..] [first=..] [side=..]` | the size of a bundle and how it is built | 4.1, 4.6 |
| `.vliw slots=mask,... [template=mask]` | the places of the fields | 4.1 |
| `.vliw format=n slots=.. [template=..] [bits=..]` | a numbered format | 4.1 |
| `.vliw nest=level bits=.. insn=.. slots=.. [template=..] [func=name]` | a nested bundle | 4.4 |
| `.vliw reloc=expr [pc=..] [reltype=..]` | the place of relocations inside a bundle | 4.7 |
| `.epic index,... [order=..] [format=n] => expr` | the kinds of a bundle and its template | 4.2 |
| `.epic Name=index,... ...` | names for indexes | 4.2 |

In an index list `{1,2}` is a set and `$stop` a stop after that instruction.

### Functions

```
.func name(arg, arg=default, ...)  ; the () may be left out when there are no arguments
body                           ; the mini language (mini_en.md)
.endfunc

.let name = expr               ; a global, outside every body
```

## 5. Errors

Grammar errors are reported with the name of the pattern file and the line number.

```
 error - my.axx:12: .set: '=' is missing.
 error - my.axx:15: unknown directive '.bogus'.
 error - my.axx:18: .reloc: unknown attribute 'masc=1'.
 error - my.axx:21: '.set' cannot be written inside '.sub t'.
```

An instruction cannot be just the name of a directive (`.eol :: 1`). One with an operand can
(`.SET NOREORDER :: 0`).

## 6. The old notation

The notation used until 2026-12-27 is an error that shows the new spelling. `axxconv.py` rewrites
a file.

```
python3 axxconv.py old.axx > new.axx      # to the standard output
python3 axxconv.py -i file...             # in place
```

| Old | New |
|---|---|
| `.setsym::N::V` | `.set N = V` |
| `.clearsym::N` | `.clear set N` |
| `.check::x::A,B`, `.clrcheck::x` | `.check x = A,B`, `.clear check x` |
| `.map::x::A,B::E` | `.map x = A,B => E` |
| `.enum::x::A,B::E`, `.clrenum::x` | `.enum x = A,B => E`, `.clear enum x` |
| `.sub::t` ... `.return` | `.sub t` ... `.endsub` |
| `.free::A,B`, `.as::a,b::c` | `.free A,B`, `.as a,b = c` |
| `.reloc::x::type::mask::type@4`, `.clrreloc::x` | `.reloc x = type mask=mask also=type@4`, `.clear reloc x` |
| `.bits::big::12`, `.padding::0`, `.symbolc::_.` | `.bits 12 big`, `.padding 0`, `.symbolc "_."` |
| `.error::7::"text"` | `.error 7 = "text"` |
| `.vliw attributes`, `.elf attributes` | `.vliw attributes`, `.elf attributes` |
| `.epic::indexes::expr::attributes` | `.epic indexes attributes => expr` |
| `.elftype name::number::width::attributes` | `.elftype name = number width=width attributes` |
| `.elfsection name::attributes` | `.elfsection name attributes` |
| `.elfgroup::g::signature::1::names` | `.elfgroup g sig=signature flags=1 members=names` |
| `.elfcfi::16::1::-8`, `.elfcfi init::...` | `.elfcfi ra=16 code=1 data=-8`, `.elfcfi init ...` |
| `.func::f::a,b` | `.func f(a, b)` |
| `.passthru::off` | `.passthru off` (`.eol` and `.textmode` too) |
| `!!x`, `!S[t]x`, `!Yset[x]` | `!Px`, `!S[t]x`, `!Y[set]x` |
| `!!!`, `!!#`, `!!@`, `!!!!` (in pattern expressions) | `$count`, `$slot`, `$order`, `$stop` |
| `.call f(x,.exp(x),.islabel(x),.islinked(x))` | `.call f(x)`; inside the function, `.exp(x)`, `.islabel(x)`, `.islinked(x)` |
| `.call f($slot,$count)` | `.call f()`; inside the function, `$slot`, `$count` |
| `#name` (a global) / `#>name` / `#>(k)name` | `.global(name)` / `.global(name, 1)` / `.global(name, k)` |
| lines with an unclosed `/*` | `/* ... */`, or `//` at the start of the line |

The notation of assembly sources (`!!`, `!!!!`, `!!&`, `label::type` and so on) has not changed.
