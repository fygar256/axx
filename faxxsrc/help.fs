\ help.fs -- axx の使い方 (argparse の --help と同じ文面)

decimal

: help-text ( -- a u )
  s\" usage: axx [-h] [--osabi ELF_OSABI] [-b OUTFILE] [-e EXPORT_TSV]\n           [-E EXPORT_ELF_TSV] [-i IMPORT_TSV] [-o OBJ_FILE]\n           [--objfmt {elf,coff}] [-f {32,64}] [-m MACHINE] [-v] [-V] [-d"
  s\" ] [-g]\n           [--no-macro] [-P [FILE]] [--elfdesc] [-p [FILE]]\n           patternfile [sourcefile]\n\naxx general assembler programmed and designed by Taisuke Maekawa\n\npositional arguments:\n "
  s\"  patternfile           Pattern definition file (.axx)\n  sourcefile            Assembly source file (.s). Omit for interactive mode.\n\noptions:\n  -h, --help            show this help message and exi"
  s\" t\n  --osabi ELF_OSABI     ELF OSABI value (default: Linux; FreeBSD/Linux, case-\n                        insensitive)\n  -b OUTFILE            Output binary file\n  -e EXPORT_TSV         Export label"
  s\" s to TSV file (plain format)\n  -E EXPORT_ELF_TSV     Export labels to TSV file (ELF section flags format)\n  -i IMPORT_TSV         Import labels from TSV file\n  -o OBJ_FILE           Write ELF reloc"
  s\" atable object file (.o); class selected\n                        by -f (default: ELF64)\n  --objfmt {elf,coff}   Object file format for -o: elf (default), or coff for\n                        a Window"
  s\" s .obj (the pattern file declares the types\n                        with .coff, .cofftype, .coffsection and .coffsymbol)\n  -f {32,64}            ELF class for -o output: 64 for ELF64/ELFCLASS64, 32\n"
  s\"                         for ELF32/ELFCLASS32. Default: the pattern file's\n                        .elf class=, or the conventional class of the -m\n                        machine (ELF64 if that is u"
  s\" nknown too). Independent of\n                        -m/--machine; a value that does not match the\n                        machine's conventional class (e.g. -m 62 -f 32, the\n                       "
  s\"  real x32 ABI's EM_X86_64-in-ELFCLASS32 layout) is\n                        honored, with a warning. -g/--gen-debug DWARF output\n                        supports both 32 and 64.\n  -m MACHINE        "
  s\"     ELF e_machine value (default: the pattern file's\n                        .elf machine=, else 62=EM_X86_64). axx carries built-\n                        in relocation numbering for 3=i386, 4=M68K,"
  s\" \n                        20=PowerPC, 21=PowerPC64, 22=s390x, 40=ARM, 42=SuperH,\n                        43=SPARCV9, 62=x86-64, 183=AArch64, 243=RISC-V. Any\n                        other number is a"
  s\" ccepted too, but then the relocation\n                        types must come from the pattern file (.elftype / .elf\n                        data= / extern=, manual 3.7.7); references whose type\n   "
  s\"                      is unknown get no relocation entry rather than a\n                        guessed one.\n  -v, --verbose         Verbose: print assembly listing to stdout (default:\n              "
  s\"           silent)\n  -V, --text-output     Print the text built from string-template patterns to\n                        stdout (default: silent). Under .textmode it writes\n                        t"
  s\" he same bytes as -b, .emit output included. With -v\n                        the same text is shown inside the listing instead.\n  -d, --debug           Enable debug output (forward-ref fallback, rela"
  s\" xation\n                        log, etc.)\n  -g, --gen-debug       Generate DWARF debug information\n                        (.debug_info/.debug_abbrev/.debug_line) in the ELF\n                      "
  s\"   object so that gdb/lldb can do source-level debugging.\n                        Effective only together with -o.\n  --no-macro            Disable the macro preprocessor layer\n                      "
  s\"   (!if/!while/!def/!return/!set and !{...}\n                        interpolation), so the source is handed to the\n                        assembler exactly as written.\n  -P, --macro-expand [FILE]\n"
  s\"                         Macro-expand the source file and write the resulting\n                        assembly to FILE (or stdout if FILE is omitted or \"-\")\n                        without assembli"
  s\" ng it. Useful for debugging macros.\n  --elfdesc             Print the effective ELF machine description (the\n                        built-in table of the -m machine with the pattern\n              "
  s\"           file's .elf* declarations laid over it) as pattern-\n                        file declarations headed by .elf builtin=0, and exit\n                        without assembling. Pasting the out"
  s\" put into a pattern\n                        file reproduces the same ELF output with no built-in\n                        table (manual 3.7.9).\n  -p, --macro-expand-pattern [FILE]\n                  "
  s\"       The pattern-file counterpart of -P: macro-expand the\n                        pattern file and write the resulting pattern text to\n                        FILE (or stdout if FILE is omitted or "
  s\" \"-\") without\n                        assembling. Useful for debugging pattern-file macros.\n"
  sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat ;
