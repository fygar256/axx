\ help.fs -- axx の使い方 (argparse の --help と同じ文面)

decimal

: help-text ( -- a u )
  s\" usage: axx [-h] [--osabi ELF_OSABI] [-b OUTFILE] [-e EXPORT_TSV]\n           [-E EXPORT_ELF_TSV] [-i IMPORT_TSV] [-o OBJ_FILE] [-f {32,64}]\n           [-m MACHINE] [-v] [-V] [-d] [-g] [--no-m"
  s\" acro] [-P [FILE]]\n           [--elfdesc] [-p [FILE]]\n           patternfile [sourcefile]\n\naxx general assembler programmed and designed by Taisuke Maekawa\n\npositional arguments:\n  patternfil"
  s\" e           Pattern definition file (.axx)\n  sourcefile            Assembly source file (.s). Omit for interactive mode.\n\noptions:\n  -h, --help            show this help message and exit\n  -"
  s\" -osabi ELF_OSABI     ELF OSABI value (default: Linux; FreeBSD/Linux, case-\n                        insensitive)\n  -b OUTFILE            Output binary file\n  -e EXPORT_TSV         Export labe"
  s\" ls to TSV file (plain format)\n  -E EXPORT_ELF_TSV     Export labels to TSV file (ELF section flags format)\n  -i IMPORT_TSV         Import labels from TSV file\n  -o OBJ_FILE           Write E"
  s\" LF relocatable object file (.o); class selected\n                        by -f (default: ELF64)\n  -f {32,64}            ELF class for -o output: 64 for ELF64/ELFCLASS64, 3"
  s\" 2\n                        for ELF32/ELFCLASS32. Default: the pattern file's\n                        .elf::class=, or the conventional class of the -m\n                        machine (ELF64 i"
  s\" f that is unknown too). Independent of\n                        -m/--machine; a value that does not match the\n                        machine's conventional class (e.g. -m 62 -f 32, th"
  s\" e\n                        real x32 ABI's EM_X86_64-in-ELFCLASS32 layout) is\n                        honored, with a warning. -g/--gen-debug DWARF output\n                        supports bot"
  s\" h 32 and 64.\n  -m MACHINE            ELF e_machine value (default: the pattern file's\n                        .elf::machine=, else 62=EM_X86_64). axx carries built-\n                        i"
  s\" n relocation numbering for 3=i386, 4=M68K,\n                        20=PowerPC, 21=PowerPC64, 22=s390x, 40=ARM, 42=SuperH,\n                        43=SPARCV9, 62=x86-64, 183=AArch64, 243=RISC"
  s\" -V. Any\n                        other number is accepted too, but then the relocation\n                        types must come from the pattern file (.elftype / .elf\n                        d"
  s\" ata= / extern=, manual 3.7.7); references whose type\n                        is unknown get no relocation entry rather than a\n                        guessed one.\n  -v, --verbose         Ver"
  s\" bose: print assembly listing to stdout (default:\n                        silent)\n  -V, --text-output     Print the text built from string-template patterns to\n                        stdout "
  s\" (default: silent). Under .textmode it writes\n                        the same bytes as -b, .emit output included. With -v\n                        the same text is shown inside the listing in"
  s\" stead.\n  -d, --debug           Enable debug output (forward-ref fallback, relaxation\n                        log, etc.)\n  -g, --gen-debug       Generate DWARF debug informatio"
  s\" n\n                        (.debug_info/.debug_abbrev/.debug_line) in the ELF\n                        object so that gdb/lldb can do source-level debugging.\n                        Effective "
  s\" only together with -o.\n  --no-macro            Disable the macro preprocessor layer\n                        (!if/!while/!def/!return/!set and !{...}\n                        interpolation), s"
  s\" o the source is handed to the\n                        assembler exactly as written.\n  -P, --macro-expand [FILE]\n                        Macro-expand the source file and write the resultin"
  s\" g\n                        assembly to FILE (or stdout if FILE is omitted or \"-\")\n                        without assembling it. Useful for debugging macros.\n  --elfdesc             Print th"
  s\" e effective ELF machine description (the\n                        built-in table of the -m machine with the pattern\n                        file's .elf* declarations laid over it) as pattern"
  s\" -\n                        file declarations headed by .elf::builtin=0, and exit\n                        without assembling. Pasting the output into a pattern\n                        file rep"
  s\" roduces the same ELF output with no built-in\n                        table (manual 3.7.9).\n  -p, --macro-expand-pattern [FILE]\n                        The pattern-file counterpart of -P: mac"
  s\" ro-expand the\n                        pattern file and write the resulting pattern text to\n                        FILE (or stdout if FILE is omitted or \"-\") without\n                        "
  s\" assembling. Useful for debugging pattern-file macros.\n"
  sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat sconcat ;
