#!/usr/bin/env python3
"""axx — パターンファイル駆動の汎用アセンブラ（Python 実装、愛称 Paxx）。

命令セットはコードに持たず、`.axx` パターンファイルの
「命令の書式 :: エラー条件 :: 出力バイト列」の行がすべてを決める。

    axx.py <パターンファイル.axx> <ソース.s> -o <出力.o>

処理の流れ（入口は Assembler.run()）:
  1. パターンファイル読み込み  Assembler._load_pattern() → PatternFileReader.readpat()
                               （.INCLUDE 展開、"::" で分割、索引と持ち上げの準備）
  2. マクロ展開                MacroPreprocessor.expand()（!def / !if / !while ...）
  3. パス1                     Assembler._pass1(): 長さが収束するまで最大 16 回（リラクゼーション）
  4. パス2                     Assembler._pass2(): 確定した番地でバイト列とリロケーションを作る
  5. 出力                      Assembler._write_outputs(): ELF / 生バイナリ / ラベル TSV

1 行の処理は lineassemble0() → lineassemble() → lineassemble2()（組み込みディレクティブは
_ADIR_TABLE で、命令は _match_line() で候補のパターンを照合し _assemble_best() で
binary_list を評価する）。-o のリロケーションは _line_relocations()、ELF の書き出しは
write_elf_obj() の各段（_elf_sections() 〜 _elf_write()）。

計算の 3 層: マクロ層（制限なし）、パターン層（PatternMatcher、停止性を保証）、
ミニ言語（MiniInterp、`.call` のときだけ動く、上限付き）。
caxx.c（C 版）と同じ入力に同じバイト列を出す。食い違いはどちらかのバグ。
"""

from decimal import Decimal, Context, localcontext, ROUND_HALF_EVEN
from fractions import Fraction
try:
    import readline
except ImportError:
    pass
import argparse
import bisect
import contextlib
import functools
import itertools
import struct
from collections import defaultdict
import sys
import errno
import os
import math
import signal
import re
import tempfile
import traceback
import zlib
from types import SimpleNamespace


# パス1で「まだ値が無い」を 0 番地と区別する番兵。
_RELAXATION_SENTINEL = object()

# いま動いている AssemblerState。モジュール関数の diag() がここを見る。
_ACTIVE_STATE = None


def diag(text, set_error=True, force=False):
    """診断を 1 行出す。AssemblerState が無い時期は stderr へ直接書く。"""
    st = _ACTIVE_STATE
    if st is None:
        print(text, file=sys.stderr)
        return True
    return st.diag(text, set_error=set_error, force=force)


class ExprCaps:
    """式評価器で使える項の集合（パターン変数と VLIW 計数を許すか）。"""

    __slots__ = ('name', 'patvars', 'vliw')

    def __init__(self, name, patvars=False, vliw=False):
        self.name = name
        self.patvars = patvars
        self.vliw = vliw

    def __repr__(self):
        return f"<ExprCaps {self.name}>"


CAPS_PAT = ExprCaps('pattern', patvars=True, vliw=True)
CAPS_ASM = ExprCaps('assembly')
CAPS_MINI = ExprCaps('mini language', vliw=True)

# 内部表現の 1 文字: `[[` `]]`（省略可能グループ）、`!S{{表}}` の差し込みの前後
# （caxx.c の SUB_OPEN_CHAR / SUB_CLOSE_CHAR）、ソース行の VLIW 区切り `!!` と終端 `!!!!`。
OB = chr(0x90)
CB = chr(0x91)
SUB_OPEN = chr(0x1e)
SUB_CLOSE = chr(0x1f)
VLIW_SEP = chr(0x92)
VLIW_STOP = chr(0x93)
# `!!&`: 入れ子のバンドル（`nest=`）の中の命令の区切り（caxx.c の VLIW_NEST_CHAR）。
VLIW_NEST = chr(0x96)
# 書き方の誤った `!!&`（`!!&&`、`!!&(0)` など）。行を組む前にエラーにする（caxx.c の VLIW_BADSUB_CHAR）。
VLIW_BADSUB = chr(0x97)
# `slots=`・`nest=` のスロットのマスクの数の上限（caxx.c の VLIW_MAXMASK。マスクは 256 ビットまで）。
VLIW_MAXMASK = 256
# 束のビット数の上限。`.vliw` の NOP と `slots=` のマスクは、数をそのまま書けばこの幅まで書ける。
VLIW_MAXBITS = 8192
# 長さを問わずそのまま読む数（16 進 `0x…` か 10 進）。式の整数（256 ビット）を超える NOP とマスクのため
# （caxx.c の vliw_long_lit()）。後ろはカンマか欄の終わり。
_VLIW_LONG_RE = re.compile(r'[ \t]*(0[xX][0-9a-fA-F]+|[1-9][0-9]*|0)[ \t]*(?=,|$)')
# 入れ子のバンドルの段の上限（caxx.c の VLIW_MAXLEVEL）。
VLIW_MAXLEVEL = 255
# ソース行の `\ ` と `\<TAB>`（caxx.c の ESC_SPACE_CHAR / ESC_TAB_CHAR）。空白の読み飛ばしと
# 潰しを受けない 1 文字の文字で、パターンの `\ ` に当たる。出すときは空白とタブに戻す。
ESC_SPACE = chr(0x94)
ESC_TAB = chr(0x95)
_SRC_ESC = {' ': ESC_SPACE, '\t': ESC_TAB}
_SRC_UNESC = str.maketrans({ESC_SPACE: ' ', ESC_TAB: '\t'})
# `!!!(n)`・`!!#(n)`・`!!@(n)` の綴り（診断の名指し）。
_VLIW_LEVEL_TEXT = {'cnt': '$count', 'slot': '$slot', 'pos': '$order'}
# caxx.c の VLIW_EMPTY_SLOT_MSG と同じ文面。
_VLIW_EMPTY_SLOT_MSG = (" error - VLIW: empty slot in the packet "
                        "(nothing before or after a '!!').")
_VLIW_NO_VLIW_MSG = (" error - '!!' separates VLIW slots, but the pattern file "
                     "has no .vliw.")
_VLIW_BADSUB_MSG = (" error - a nested bundle separator is written '!!&' (level 1) or "
                    "'!!&(n)' (level n, 1 to 255).")
_VLIW_NO_SUB_MSG = (" error - '!!&' joins the instructions of a nested bundle, but the "
                    "pattern file has no .vliw nest=1.")
# caxx.c の VLIW_DIR_SLOT_MSG と同じ文面。
_VLIW_DIR_SLOT_MSG = (" error - directives (e.g. .section/.endsection/.INCLUDE) "
                      "are not allowed inside VLIW slots (the packet's PC has not "
                      "advanced yet at this point in the packet).")


def _sub_sep_text(level):
    """段 level の入れ子の区切りの書き方（1 段目は `!!&`、ほかは `!!&(n)`）。"""
    return '!!&' if level == 1 else f'!!&({level})'


# 未定義ラベルの値。整数なので算術を通って「未定義性」が伝わる。
UNDEF = (1 << 1024) - 1
# 未束縛のパターン変数の値。
VAR_UNDEF = 0
# `.check` の許可リストの `""`（省略可）の印。シンボル名は空にならないので衝突しない。
CHECK_OMIT = ''
# これ以上の大きさなら未定義由来とみなす。2**256 からここまでの帯は一度だけ警告する。
_UNDEF_DERIVED_THRESHOLD = 1 << 768
_UNDEF_SANE_CEILING = 1 << 256
_undef_ceiling_warned = False
_UNDEF_CEILING_MSG = " warning - a value larger than 2**256"
# `*(値, 位置)` のシフトの頭打ちと、`x'bits` の幅の上限。
_BYTE_EXTRACT_SHIFT_MAX = 1 << 20
_SEXT_MAX_BITS = 128


def _byte_char(c):
    """1 バイトで書かれた文字（ASCII か surrogateescape の 1 バイト）ならその値、違えば None。"""
    o = ord(c)
    if o < 0x80:
        return o
    if 0xDC80 <= o <= 0xDCFF:
        return o - 0xDC00
    return None


def op_msb(v):
    """`@v` — 最上位の立っているビットの位置（非数・無限は 0）。"""
    if isinstance(v, float) and not math.isfinite(v):
        return 0
    try:
        return int(abs(v)).bit_length()
    except (OverflowError, ValueError):
        return 0


def op_sext(x, bits):
    """`x'bits` の符号拡張。返り値は (値, 伝える文言か None, 成否)。"""
    try:
        x = int(x)
        bits = int(bits)
    except (ValueError, OverflowError):
        return 0, None, False
    if bits <= 0:
        return 0, None, True
    if bits > _SEXT_MAX_BITS:
        return 0, (f"sign-extension bit width {bits} exceeds maximum "
                   f"{_SEXT_MAX_BITS}, result set to 0"), True
    v = x & ((1 << bits) - 1)
    return (v - (1 << bits) if v >> (bits - 1) else v), None, True


def op_byte(x, index):
    """`*(x, index)` — index バイト目より上を残した値。返り値は (値, 文言か None)。"""
    try:
        index = int(index)
    except (OverflowError, ValueError):
        return 0, "non-finite byte-extract offset in *(expr, expr)"
    if index < 0:
        return 0, "negative byte-extract offset in *(expr, expr)"
    try:
        x = int(x)
    except (OverflowError, ValueError):
        return 0, "non-finite value in *(expr, expr) byte extract"
    return x >> min(index * 8, _BYTE_EXTRACT_SHIFT_MAX), None


def _ieee_pow(a, b):
    """`**` の浮動小数点版。C99 附属書 F の pow() と同じ答え（定義域外は -nan）。"""
    a = float(a)
    b = float(b)
    if b == 0.0 or a == 1.0:
        return 1.0
    if math.isnan(a) or math.isnan(b):
        return float('nan')
    b_is_int = math.isfinite(b) and b == math.floor(b)
    b_is_odd = b_is_int and math.fmod(b, 2.0) != 0.0
    if a == 0.0 and b < 0.0:
        return math.copysign(float('inf'), a) if b_is_odd else float('inf')
    if a < 0.0 and math.isfinite(a) and math.isfinite(b) and not b_is_int:
        return math.copysign(float('nan'), -1.0)
    try:
        return math.pow(a, b)
    except OverflowError:
        return float('-inf') if a < 0.0 and b_is_odd else float('inf')
    except ValueError:
        return math.copysign(float('nan'), -1.0)


def _undef(v):
    """値が番兵 UNDEF そのものか（caxx.c の u256_is_undef()）。演算はこれを毒として伝える。"""
    return type(v) is int and v == UNDEF


def _float_int(v):
    """整数を caxx.c と同じ 256 ビットの符号付きに読み直す。"""
    if type(v) is int:
        v &= (1 << 256) - 1
        return v - (1 << 256) if v >> 255 else v
    return v


def _float_of(v):
    """値を倍精度にする（整数は 256 ビットの符号付き、溢れたら inf）。"""
    try:
        return float(_float_int(v))
    except OverflowError:
        return float('inf')


def _g17(f):
    """C の printf("%.17g") と同じ書き方。"""
    if math.isnan(f):
        return '-nan' if math.copysign(1.0, f) < 0 else 'nan'
    if math.isinf(f):
        return 'inf' if f > 0 else '-inf'
    return '%.17g' % f


def _is_undef_derived(v):
    """値が未定義ラベル由来か（閾値で判定。紛らわしい帯は一度だけ警告）。

    一度きりの印（_undef_ceiling_warned）は警告を実際に出したとき（AssemblerState._diag_print()）に
    立てる。以前は診断を抑えている最中（パス 1 や照合の試行の途中）に立てて捨てていたので、一度も
    表に出なかった。caxx.c の u256_is_undef_derived()、Faxx の qband-warn と同じ。
    """
    if v == UNDEF:
        return True
    if isinstance(v, int):
        av = abs(v)
        if _UNDEF_SANE_CEILING <= av < _UNDEF_DERIVED_THRESHOLD and not _undef_ceiling_warned:
            diag(_UNDEF_CEILING_MSG + " was computed; the UNDEF-sentinel "
                 "heuristic treats it as a legitimate large value (not undefined-derived) "
                 "and may fail to detect it if it actually originated from an undefined "
                 "label.", set_error=False)
        return av >= _UNDEF_DERIVED_THRESHOLD
    return False


@functools.lru_cache(maxsize=None)
def _lead_caps(pat_text):
    """命令書式の先頭の大文字の連なり（空白は飛ばす）と、そこでニーモニックが閉じるか。"""
    n = len(pat_text)
    i = 0
    while i < n and (pat_text[i] in CAPITAL or pat_text[i] == ' '):
        i += 1
    return pat_text[:i].replace(' ', ''), (pat_text[i] if i < n else '') not in _PFX_OPEN


# 行頭の `[...]`・`(...)`（TI C6000 の述語 `[a1]`、IA-64 の述語 `(p6)` など）の後ろの大文字列を鍵にするときの印。
_BRK_KEY = '\x01'


@functools.lru_cache(maxsize=None)
def _bracket_caps(pat_text):
    """命令書式が `[...]`（`[[` ではない）か `(...)` で始まるとき、最初の `]`（`)`）の後ろの
    大文字の連なりと、そこで閉じるか。`{{ }}` の中は飛ばし、閉じる前に `[[` か `]]` があれば
    鍵にしない（TI C6000 の述語 `[a1]`、IA-64 の述語 `(p6)`）。"""
    n = len(pat_text)
    if n < 2 or pat_text[0] not in '[(' or pat_text[:2] == '[[':
        return '', True
    close = ']' if pat_text[0] == '[' else ')'
    i = 1
    while i < n:
        if pat_text.startswith('{{', i):
            j = pat_text.find('}}', i + 2)
            if j < 0:
                return '', True
            i = j + 2
            continue
        c = pat_text[i]
        if c == '\\':
            i += 2
            continue
        if c == '[' and pat_text.startswith('[[', i):
            return '', True
        if c == ']' and pat_text.startswith(']]', i):
            return '', True
        if c == close:
            return _lead_caps(pat_text[i + 1:])
        i += 1
    return '', True


# 位置によらず効き方が変わらないディレクティブ（_pat_hoist_scan() が先に処理する）。
_HOIST_TEXT_ONLY = ('.check', '.clear check', '.reloc', '.clear reloc', '.as',
                    '.symbolc', '.passthru', '.eol', '.textmode',
                    '.elf', '.elf machine', '.elf class', '.elf rela', '.elf data',
                    '.elf extern', '.elf dwarf', '.elf header', '.elfsection',
                    '.elftype mask', '.elf pcguess', '.elf relax', '.elftype anchor', '.elftype resolve',
                    '.elf builtin', '.elftype extra',
                    '.elf diff', '.elftype diff', '.elftype encode', '.elf rinfo', '.elf unit', '.elfsection link',
                    '.elfgroup', '.elfcfi', '.elfcfi init', '.elfcfi reg', '.elftype unaligned',
                    '.coff', '.cofftype', '.coffsection', '.coffsymbol')
# 式の置き場に綴りだけを書く宣言（名前の `$`・`@` は番地や長さの項ではない）。
_HOIST_ALWAYS = ('.coff', '.coffsection', '.coffsymbol')
def _pat_text_dynamic(t):
    """欄の中身がソース行ごとに変わりうるか（`!$#@'` か小文字を含む）。"""
    return any(ch in "!$#@'" or 'a' <= ch <= 'z' for ch in t)


def _pat_is_name_list(t):
    """欄が「大文字の名前をカンマで並べたもの」だけで出来ているか。"""
    return (all(ch in ', \t_' or 'A' <= ch <= 'Z' or '0' <= ch <= '9' for ch in t)
            and ',' in t)


def _pat_dir_line_invariant(i):
    """このディレクティブ行をソースを読む前に 1 回だけ処理してよいか（迷えば偽）。"""
    name = i[0]
    const = _CONST_SETSYM_RE.match
    if name == '.set':
        nm = i[1] if i[1] else i[2]
        val = i[2] if i[1] else ''
        if _pat_text_dynamic(nm):
            return False
        if not val:
            return True
        v = val.lstrip(' \t')[:1]
        if v in ('"', '['):
            return v == '"'
        return bool(const(val)) or _pat_is_name_list(val)
    if name in _HOIST_ALWAYS:
        return True
    if name in _HOIST_TEXT_ONLY:
        return not any(ch in "!$#@" for f in i[1:] if f for ch in f)
    if name == '.bits':
        return all(not f or StringUtils.upper(f) in ('BIG', 'LITTLE') or const(f)
                   for f in i[1:])
    if name in ('.padding', '.vliw', '.vliw slots'):
        return all(not f or const(f) for f in i[1:])
    if name in _VLIW_NEST_NAMES:
        return (all(not f or const(f) for f in i[1:5])
                and (len(i) < 6 or not i[5] or PatternMatcher._var_name_at(i[5].strip(), 0) == len(i[5].strip())))
    if name == '.vliw reloc':
        # 位置の式は綴りのまま覚え、束ごとに評価する。
        return _vliw_pre_ok(i)
    if name == '.error':
        return bool(const(i[1])) and i[2].lstrip(' \t')[:1] == '"'
    if name == '.elftype':
        if not i[1] or any(ch in "!$#@'" for ch in i[1]):
            return False
        return all(not f or const(f) for f in i[3:]) and bool(const(i[2]))
    if name == '.epic':
        # 索引（集合も）と並べ方が定数なら不変（テンプレートは綴りのまま覚え、バンドルごとに評価する）。
        f3 = i[3].strip() if len(i) > 3 and i[3] else ''
        f4 = i[4].strip() if len(i) > 4 and i[4] else ''
        return (all(const(x) for x in i[1].replace('!!!!', '').replace('{', '').replace('}', '').split(','))
                and (not f3 or StringUtils.upper(f3) == 'SORT' or all(const(x) for x in f3.split(',')))
                and (not f4 or bool(const(f4))))
    return False


# 入れ子のバンドルの宣言: `nest=1` が 1 段目、`nest=2` 〜 `nest=255` が 2 段目〜 255 段目
# （caxx.c の VLIW_MAXLEVEL）。
_VLIW_NEST_NAMES = tuple(f'.vliw nest={k}' for k in range(1, 256))


_HOIST_FIELD_OF = {'.bits': 'bits', '.padding': 'padding', '.symbolc': 'symbolc',
                   '.vliw': 'vliw', '.vliw slots': 'vliw', '.vliw reloc': 'vliw'}
_HOIST_FIELD_OF.update((n, 'vliw') for n in _VLIW_NEST_NAMES)


def _pat_hoist_scan(pat, isdir):
    """先頭から何行を事前処理に持ち上げられるか。返り値は (行数, 設定される欄の名前)。

    持ち上げた範囲が読む名前を後の `.set` / `.clear set` / `.free` が
    書き換えるなら、順序が壊れるので持ち上げない（`.clear map` があれば名前を調べずに持ち上げない）。
    """
    h = 0
    fields = set()
    while h < len(pat):
        i = pat[h]
        if i is not None and any(i):
            if not isdir[h] or not _pat_dir_line_invariant(i):
                break
            if i[0] in _HOIST_FIELD_OF:
                fields.add(_HOIST_FIELD_OF[i[0]])
        h += 1
    if h <= 0 or h >= len(pat):
        return 0, fields
    reads = set()
    for i in pat[:h]:
        if i is not None:
            for f in i[1:]:
                reads.update(re.findall(r'[A-Z0-9_]+', f))
    for row in range(h, len(pat)):
        i = pat[row]
        if i is None or not isdir[row]:
            continue
        nm = i[0]
        if nm == '.set':
            if not i[1]:
                return 0, fields
            if _CONST_SETSYM_RE.match(i[2]):
                continue
            w = i[1]
        elif nm == '.clear map':
            return 0, fields
        elif nm in ('.clear set', '.free'):
            w = i[2] if i[2] else i[1]
            if not w:
                return 0, fields
        else:
            continue
        if StringUtils.upper(w) in reads:
            return 0, fields
    return h, fields


# 16 進の数字は最長で取る（(?![0-9a-fA-F])）。そうしないと 0x の後ろの数字を 16 進の並びと 1 文字の
# [0-9] のどちらでも取れ、長いマスクの後ろに読めない文字があると分け方を指数的に試して止まらない。
# 受け付ける綴りは変わらない（caxx.c の vliw_num_text() も 0x の後ろの 16 進を貪欲に読む）。
_VLIW_NUM_RE = re.compile(r"^(?:0[xX][0-9a-fA-F]+(?![0-9a-fA-F])|[ \t\r\n\v\f0-9+\-*/%()<>|&^~,])*$")


def _vliw_reloc_fields(i):
    """`reloc=` の行の (位置, PC の基点, 関数) の綴り。欄が 1 つ（`.vliw reloc::word`）なら第 2 欄に入っている。"""
    f = [i[k] if k < len(i) and i[k] else '' for k in range(4)]
    if not f[1]:
        return f[2], '', ''
    return f[1], f[2], f[3]


def _vliw_pre_ok(i):
    """VLIW の宣言の行を、位置によらずファイル全体に効かせてよいか（欄が定数で書かれているか）。

    数の欄は数字・16 進（0x…）・演算子・カンマ・空白だけ。`.vliw` の NOP は数か引用符の命令、組み方は
    英字だけ。`nest=` の関数は名前だけ。`reloc=` の位置は何でも、PC の基点は英字だけ、関数は名前だけ。`.epic` の索引は `{` `}` `!!!!` も可、テンプレートの式は何でも、
    並べ方は `sort` か数。caxx.c の vliw_pre_ok() と同じ。
    """
    name = i[0]
    num = _VLIW_NUM_RE.match
    f = [i[k] if k < len(i) and i[k] else '' for k in range(6)]
    if name == '.vliw':
        f4 = f[4].strip(' \t')
        return (all(num(f[k]) for k in (1, 2, 3)) and (f4[:1] == '"' or bool(num(f[4])))
                and all('A' <= c <= 'Z' or 'a' <= c <= 'z' or c == ',' for c in f[5].strip(' \t')))
    if name == '.vliw slots':
        return all(num(f[k]) for k in (1, 2, 3, 4))
    if name in _VLIW_NEST_NAMES:
        fn = f[5].strip(' \t')
        return (all(num(f[k]) for k in (1, 2, 3, 4))
                and (not fn or ('a' <= fn[0] <= 'z'
                                and all('a' <= c <= 'z' or '0' <= c <= '9' or c == '_' for c in fn))))
    if name == '.vliw reloc':
        # 位置の式は綴りのまま覚えて束ごとに評価するので何でもよい。PC の基点は英字だけ、関数は名前だけ。
        _pos, base, fn = _vliw_reloc_fields(i)
        fn = fn.strip(' \t')
        return (all('A' <= c <= 'Z' or 'a' <= c <= 'z' for c in base.strip(' \t'))
                and (not fn or ('a' <= fn[0] <= 'z'
                                and all('a' <= c <= 'z' or '0' <= c <= '9' or c == '_' for c in fn))))
    f3 = f[3].strip(' \t')
    return (bool(num(f[1].replace('!!!!', '').replace('{', '').replace('}', '')))
            and (StringUtils.upper(f3) == 'SORT' or bool(num(f[3]))) and bool(num(f[4])))


def _pat_dir_skip(_i):
    """照合の走査で飛ばすディレクティブ行（_vliw_pre() が先に処理した VLIW の宣言）。"""
    return True


def _vliw_pre_rows(pat, isdir):
    """VLIW の宣言（`.vliw`・`.epic`）の行の並びと、定数でない宣言があるか。

    宣言は位置によらずファイル全体に効かせる（各行を組む前にファイルの順に処理し、照合の走査では飛ばす）。
    定数でない宣言（_vliw_pre_ok() が偽）があれば、`.set`・`.clear set`・`.free` と一緒にファイルの順に
    処理し、その位置のシンボルの値で評価する（Assembler._vliw_pre()）。
    """
    rows = []
    dyn = False
    for r, i in enumerate(pat):
        if i is None or not isdir[r] or not i[0]:
            continue
        nm = i[0]
        if (nm in ('.vliw', '.vliw slots', '.vliw reloc') or nm in _VLIW_NEST_NAMES
                or (nm == '.epic' and len(i) > 1 and i[1] != '')):
            if not _vliw_pre_ok(i):
                dyn = True
            rows.append(r)
    return rows, dyn


def _clear_map_fill(pat):
    """`.clear map [変数]` の行に、それより前の `.map` が与えた名前を書き込む（読み込みの直後に 1 度）。

    第 1 欄に消す名前の並び、引数なしなら第 3 欄に変数の並びを入れる。一度消した `.map` は数えない。
    caxx.c の pat_clear_map_fill() と同じ。
    """
    maps = {}
    for i in pat:
        if not i:
            continue
        if i[0] == '.map':
            maps.setdefault(i[1].strip().translate(_ALOWER), []).append(i[2])
        elif i[0] == '.clear map':
            var = i[2].strip().translate(_ALOWER)
            if var:
                i[1] = ','.join(maps.pop(var, ()))
            else:
                i[1] = ','.join(s for v in maps.values() for s in v)
                i[3] = ','.join(maps)
                maps = {}


# `.unordered` で使えないディレクティブ（位置の意味しか持たない）と、先に処理する設定もの。
_UNORDERED_BANNED = ('.clear set', '.clear check', '.clear map', '.clear enum', '.clear reloc', '.free')
_UNORDERED_FIRST = ('.unordered', '.symbolc', '.bits', '.padding', '.vliw', '.vliw slots',
                    '.vliw reloc', '.passthru', '.eol', '.textmode') + _VLIW_NEST_NAMES


def _as_names(i):
    """`.as <変数,...> = <変数>` の欄を (写し先の綴りの並び, 写し元の綴り) に分ける（空の項目は除く）。"""
    dst = i[1] if len(i) > 1 else ''
    src = i[2] if len(i) > 2 else ''
    return [t.strip() for t in dst.split(',') if t.strip()], src.strip()


def _format_num_text(f):
    """`.vliw slots` の行の番号の欄の、比べるための綴り（10 進 18 桁・16 進 15 桁までの数なら 10 進の値、ほかはそのまま）。
    caxx.c の unord_key() と同じ。"""
    t = f.strip(' \t')
    if re.fullmatch(r'0[xX][0-9a-fA-F]{1,15}', t):
        return str(int(t, 16))
    if re.fullmatch(r'[0-9]{1,18}', t):
        return str(int(t))
    return t


def _unordered_key(i):
    """`.unordered` での重複検査の鍵と、エラーで名指す言い方（鍵が無ければ None）。"""
    name = i[0]
    if name == '.set':
        up = StringUtils.upper((i[1] if i[1] else i[2]).strip())
        return '.set ' + up, f"symbol '{up}'"
    if name in ('.check', '.map', '.enum', '.reloc'):
        var = (i[1] if i[1].strip() else i[2]).strip().translate(_ALOWER)
        grp = 'check' if name in ('.check', '.map') else name[1:]
        return grp + ' ' + var, f"variable '{var}' ({'.check/.map' if grp == 'check' else name})"
    if name == '.error':
        code = i[1].strip()
        return '.error ' + code, f"error code {code}"
    if name == '.vliw slots' and len(i) > 3 and _format_num_text(i[3]) not in ('', '0'):
        # `.vliw format=` は番号ごとに別の定義（数で書いた番号は値で比べる）。
        t = _format_num_text(i[3])
        return f'.vliw format={t}', f"'.vliw format={t}'"
    if name in _UNORDERED_FIRST and name != '.unordered':
        return name, f"'{name}'"
    # `.epic` の行は表の項目なので、中身の違う行がいくつあってもよい。
    return None, None


def _unordered_refs(text):
    """`.set` の値欄の名前（ASCII の英数字と `_` の連なり、大文字化）。`"..."` の中は読まない。"""
    out = []
    n = len(text)
    k = 0
    word = lambda c: c.isascii() and (c.isalnum() or c == '_')
    while k < n:
        ch = text[k]
        if ch == '"':
            k += 1
            while k < n and text[k] != '"':
                k += 2 if text[k] == '\\' else 1
            k += 1
        elif word(ch):
            b = k
            while k < n and word(text[k]):
                k += 1
            out.append(StringUtils.upper(text[b:k]))
        else:
            k += 1
    return out


def _pat_unordered_plan(pat, isdir):
    """`.unordered` のとき、ディレクティブ行を処理する順を返す（宣言が無ければ None）。

    順は 設定もの（_UNORDERED_FIRST と `.epic`）→ `.set`（依存順）→ その他 → `.as`（依存順）。
    中身の違う重複定義と _UNORDERED_BANNED はエラー。`.as` の写し先に `.check` / `.map` /
    `.enum` / `.reloc` も書くのも重複定義とする。caxx.c の pat_unordered_plan() と同じ。
    """
    if not any(isdir[r] and pat[r] and pat[r][0] == '.unordered'
               for r in range(len(pat))):
        return None
    first, syms, rest, alias = [], [], [], []
    seen = {}
    for r, i in enumerate(pat):
        if not isdir[r] or not i:
            continue
        name = i[0]
        if name in _UNORDERED_BANNED:
            diag(f" error - {name}: cannot be used in an .unordered pattern file "
                 f"(pattern line {r + 1}); there every definition holds for the "
                 f"whole file.", set_error=True)
        if name == '.as':
            dsts, src = _as_names(i)
            src = src.translate(_ALOWER)
            for d in dsts:
                d = d.translate(_ALOWER)
                prev = seen.setdefault('as ' + d, (r, src))
                if prev[1] != src:
                    diag(f" error - .unordered: pattern lines {prev[0] + 1} and {r + 1} "
                         f"give variable '{d}' (.as) two different definitions.", set_error=True)
            alias.append(r)
            continue
        key, label = _unordered_key(i)
        if key is not None:
            text = '::'.join(f.strip() for f in i)
            prev = seen.setdefault(key, (r, text))
            if prev[1] != text:
                diag(f" error - .unordered: pattern lines {prev[0] + 1} and {r + 1} "
                     f"give {label} two different definitions.", set_error=True)
        if name in _UNORDERED_FIRST or name == '.epic':
            first.append(r)
        elif name == '.set':
            syms.append(r)
        else:
            rest.append(r)

    symname = lambda r: StringUtils.upper((pat[r][1] if pat[r][1] else pat[r][2]).strip())
    definer = {}
    for r in syms:
        definer.setdefault(symname(r), r)
    deps = {}
    for r in syms:
        val = pat[r][2] if pat[r][1] else ''
        deps[r] = {definer[t] for t in _unordered_refs(val)
                   if t in definer and definer[t] != r}
    done = set()
    order = []
    pending = list(syms)
    while pending:
        nxt = next((r for r in pending if deps[r] <= done), None)
        if nxt is None:
            names = ', '.join("'" + symname(r) + "'" for r in pending)
            diag(f" error - .unordered: the .set definitions of {names} refer to "
                 f"each other in a cycle.", set_error=True)
            order.extend(pending)
            break
        order.append(nxt)
        done.add(nxt)
        pending.remove(nxt)

    # `.as` は他の定義をすべて入れた後に、写し元が先に決まる順で写す。
    adst = {r: [d.translate(_ALOWER) for d in _as_names(pat[r])[0]] for r in alias}
    asrc = {r: _as_names(pat[r])[1].translate(_ALOWER) for r in alias}
    for r in alias:
        for d in adst[r]:
            for grp, dn in (('check', '.check/.map'), ('enum', '.enum'), ('reloc', '.reloc')):
                prev = seen.get(grp + ' ' + d)
                if prev is not None:
                    lo, hi = sorted((prev[0], r))
                    diag(f" error - .unordered: pattern lines {lo + 1} and {hi + 1} give "
                         f"variable '{d}' (.as and {dn}) two different definitions.",
                         set_error=True)
    adeps = {r: {q for q in alias if q != r and asrc[r] in adst[q]} for r in alias}
    adone = set()
    aorder = []
    pending = list(alias)
    while pending:
        nxt = next((r for r in pending if adeps[r] <= adone), None)
        if nxt is None:
            names = ', '.join("'" + d + "'" for r in pending for d in adst[r])
            diag(f" error - .unordered: the .as definitions of {names} refer to "
                 f"each other in a cycle.", set_error=True)
            aorder.extend(pending)
            break
        aorder.append(nxt)
        adone.add(nxt)
        pending.remove(nxt)
    return first + order + rest + aorder


def _build_pat_index(pat, isdir):
    """先頭の大文字列を鍵にしたパターン索引 (index, always, maxkey) を作る。

    鍵ごとに ([続く書式], [そこで閉じる書式])。鍵の無い行とディレクティブは always。
    `[...]`・`(...)` で始まる書式は、`]`・`)` の後ろの大文字列に印 _BRK_KEY を前に付けて鍵にする。
    """
    index = {}
    always = []
    maxkey = 0
    for row, i in enumerate(pat):
        pfx, closed = _lead_caps(i[0]) if i and i[0] else ('', True)
        if not pfx and i and i[0] and not isdir[row]:
            pfx, closed = _bracket_caps(i[0])
            if pfx:
                pfx = _BRK_KEY + pfx
        if not pfx or isdir[row]:
            always.append(row)
            continue
        index.setdefault(pfx, ([], []))[1 if closed else 0].append(row)
        maxkey = max(maxkey, len(pfx))
    return index, always, maxkey


def _pat_candidates(index, maxkey, lin):
    """ソース行に対して照合を試す価値のあるパターン行番号（昇順）。

    空白を飛ばして大文字化した先頭を 1 文字ずつ伸ばして索引を引く。閉じた書式は
    ソース側の次の文字が語を続けないときだけ候補にする（`ADD` が `ADDS` に当たらない）。
    """
    if not maxkey:
        return ()
    cand = []
    _pat_cand_scan(index, maxkey, lin, 0, '', cand)
    # 行頭が `[`（`(`）なら、`]`（`)`）のそれぞれの後ろからも `[...]`（`(...)`）で始まる書式の
    # 鍵を引く。
    s0 = len(lin) - len(lin.lstrip(' '))
    brk = lin[s0:s0 + 1] in ('[', '(')
    if brk:
        close = ']' if lin[s0] == '[' else ')'
        j = lin.find(close, s0 + 1)
        while j >= 0:
            _pat_cand_scan(index, maxkey, lin, j + 1, _BRK_KEY, cand)
            j = lin.find(close, j + 1)
    if len(cand) > 1:
        cand = sorted(set(cand)) if brk else sorted(cand)
    return cand


def _pat_cand_scan(index, maxkey, lin, start, key, cand):
    """lin の start から、空白を飛ばして大文字化した文字を key に足しながら索引を引く。"""
    for ci in range(start, len(lin)):
        ch = lin[ci]
        if ch == ' ':
            continue
        key += _AUP1.get(ch, ch)
        ent = index.get(key)
        if ent is not None:
            cand.extend(ent[0])
            if lin[ci + 1:ci + 2] not in _WORD_CHARS:
                cand.extend(ent[1])
        if len(key) >= maxkey:
            break


# 文字クラス。パターンの命令欄では大文字が文字定数、小文字がパターン変数。
CAPITAL = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
LOWER = "abcdefghijklmnopqrstuvwxyz"
SET_OPS = "&|^+-"
DIGIT = '0123456789'
XDIGIT = "0123456789ABCDEF"
ALPHABET = LOWER + CAPITAL
# 大文字化・小文字化は ASCII だけ（caxx.c の toupper()/tolower() と同じ。str.upper() は
# 'ı' や 'ſ' まで畳む）。
_AUPPER = str.maketrans(LOWER, CAPITAL)
_ALOWER = str.maketrans(CAPITAL, LOWER)
_AUP1 = dict(zip(LOWER, CAPITAL))
_AALNUM = frozenset(ALPHABET + DIGIT)
# _PFX_OPEN: 先頭大文字列の直後にあればニーモニックはまだ続く。
_PFX_OPEN = frozenset(LOWER + DIGIT + '!\\[_')
# 語を作る文字（ニーモニックの続き・ラベル・シンボル・サブ表の名前）。
_WORD_CHARS = frozenset(ALPHABET + DIGIT + '_')


def _ad(c):
    """ASCII の数字か（str.isdigit() は全角数字なども数字とみなす）。"""
    return '0' <= c <= '9'


def _aa(c):
    """ASCII の英字か。"""
    return ('a' <= c <= 'z') or ('A' <= c <= 'Z')


def _aan(c):
    """ASCII の英数字か（caxx.c の isalnum() と同じ範囲）。"""
    return _ad(c) or _aa(c)


def _alow(s):
    """ASCII だけを小文字にする（caxx.c の strcasecmp() と同じ範囲）。"""
    return s.translate(_ALOWER)


# マクロ層とミニ言語の文字列は UTF-8 のバイトの並び（長さ・添字・大文字化・比較・
# 1 文字の文字定数はバイトで決める。caxx.c は C 文字列をそのまま持つ）。
def _mb(s):
    """文字列を UTF-8 のバイト列にする。"""
    return s.encode('utf-8', 'surrogateescape')


def _mt(b):
    """バイト列を文字列に戻す（切れた UTF-8 は surrogateescape の文字になる）。"""
    return b.decode('utf-8', 'surrogateescape')


def _mnorm(s):
    """連結などで割れた UTF-8 をつなぎ直す。"""
    return _mt(_mb(s))


def _is_sub_name(s):
    """`.sub 名前` / `!S{{名前}}` に書ける名前か。"""
    return bool(s) and all(c in _WORD_CHARS for c in s)


def _dot_kw(s):
    """行頭のドット付きキーワードを大文字で（`.set x = 1` なら `.SET`、無ければ ''）。"""
    t = s.strip()
    if not t.startswith('.'):
        return ''
    j = 1
    while j < len(t) and (_aan(t[j]) or t[j] == '_'):
        j += 1
    return StringUtils.upper(t[:j])


def _sub_index_end(t, i):
    """t[i] の `[` に対応する `]` の次の位置（無ければ -1）。"""
    depth = 0
    while i < len(t):
        depth += (t[i] == '[') - (t[i] == ']')
        i += 1
        if depth == 0:
            return i
    return -1


def _split_top(t, sep=','):
    """t を、文字列と括弧の外の sep で割る（caxx.c の split_top_end() と同じ数え方）。"""
    out, b, i, depth = [], 0, 0, 0
    while i < len(t):
        c = t[i]
        if c == '"':
            i = _dq_end(t, i)
            continue
        if c in '([':
            depth += 1
        elif c in ')]':
            depth -= 1
        elif c == sep and depth <= 0:
            out.append(t[b:i])
            b = i + 1
        i += 1
    out.append(t[b:])
    return out


def _parse_func_header(l):
    """`.func` のヘッダを読み、(関数名, 引数の綴りのリスト, エラー文言か None) を返す。

    書式は `.func 名前(引数, 引数=既定値, ...)`（引数が無ければ `()` は省ける）。
    """
    t = l.strip()
    i = 1
    while i < len(t) and (_aan(t[i]) or t[i] == '_'):
        i += 1
    i = StringUtils.skipspc(t, i)
    if t[i:i + 2] == '::':
        return '', [], " error - '.func::' is the old notation; write '.func NAME(ARG, ...)'."
    j = i
    while j < len(t) and (_aan(t[j]) or t[j] == '_'):
        j += 1
    nm = t[i:j]
    k = StringUtils.skipspc(t, j)
    if k >= len(t):
        return nm, [], None
    if t[k] != '(':
        return nm, [], (f" error - '.func': expected '(' or end of line after the "
                        f"name, got {t[k:]!r}")
    e = t.rfind(')')
    if e < k:
        return nm, [], " error - '.func': missing closing ')' in the parameter list."
    if t[e + 1:].strip():
        return nm, [], (f" error - '.func': trailing text after ')': "
                        f"{t[e + 1:].strip()!r}")
    return nm, [p.strip() for p in _split_top(t[k + 1:e]) if p.strip()], None


# ミニ言語の入れ子の開き／閉じキーワード（`.endfunc` がどれを閉じるかを数える）。
_MINI_OPEN = frozenset(('.IF', '.FOR', '.WHILE'))
_MINI_CLOSE = frozenset(('.ENDIF', '.NEXT', '.ENDWHILE'))


class _MiniFunc:
    """ミニ言語の関数 1 個（`.func` 〜 `.endfunc`）。名前の解決は内側から外側へたどる。"""

    # params 引数の名前 / deftext・defaults 既定値の綴りと構文木（無ければ None）/
    # valued 引数の値を本体が読むか（`.islabel(p)`・`.exp(p)` など、綴りを調べるだけなら False）。
    __slots__ = ('name', 'params', 'deftext', 'defaults', 'valued', 'lines', 'body', 'parent', 'children',
                 'file', 'line', 'depth')

    def __init__(self, name, params, parent, file, line):
        self.name = name
        cut = [p.partition('=') for p in params]
        self.params = [c[0].strip() for c in cut]
        self.deftext = [c[2].strip() if c[1] else None for c in cut]
        self.defaults = [None] * len(cut)
        self.valued = [True] * len(cut)
        self.lines = []
        self.body = None
        self.parent = parent
        self.children = {}
        self.file = file
        self.line = line
        self.depth = 0


# error_patterns の `;n` の文言（0 は使わない、空文字は文言なし）。`.error n = "..."`
# で足せる。caxx.c の ERRORS と同じ並び。
ERRORS = [
    "",
    "Invalid syntax.",
    "Address out of range.",
    "Value out of range.",
    "",
    "Register out of range.",
    "Port number out of range."
]


# `-o` のリロケーションの、e_machine ごとの組み込み表。各欄:
#   name 診断に出す名前 / elfclass 1=ELF32 2=ELF64（-f の既定）/ is_rela .rela か .rel /
#   width_guess 欄の幅 → 推測の型 / pc_rel PC 相対の型 / extern_default 外部参照の既定の型 /
#   named 型名 → (型番号, 欄の幅) / dwarf_abs DWARF の絶対参照の型 /
#   pcrel_guess 値がラベルと違えば同じ幅の PC 相対型にする（m68k）/
#   field 命令欄の型 → (マスク, オフセット, シフト, 補正)（`mask=` と同じ形）
# どれもパターンファイルの .elf* 宣言で書け、表は「あらかじめ書いた宣言」にすぎない
# （`builtin=0` で使わない）。表に無い e_machine も -m に書ける。
# AArch64 の命令欄のマスク（ADR/ADRP は値が 2 つの欄に分かれる）。
_A64_ADR_MASK = (0x3 << 29) | (0x7ffff << 5)
_A64_LO12_MASK = 0xfff << 10
_A64_FIELD_MASKS = {rt: 0xffff << 5 for rt in (*range(263, 270), *range(287, 294))}
_A64_FIELD_MASKS.update({
    274: _A64_ADR_MASK, 275: _A64_ADR_MASK, 276: _A64_ADR_MASK,
    277: _A64_LO12_MASK, 278: _A64_LO12_MASK,
    273: 0x7ffff << 5, 279: 0x3fff << 5, 280: 0x7ffff << 5,
    282: 0x3ffffff, 283: 0x3ffffff,
    284: _A64_LO12_MASK, 285: _A64_LO12_MASK, 286: _A64_LO12_MASK, 299: _A64_LO12_MASK,
    309: 0x7ffff << 5, 311: _A64_ADR_MASK, 312: _A64_LO12_MASK, 313: _A64_LO12_MASK,
})


_ELF_MACHINE_RAW = {
    3: dict(
        name='i386', elfclass=1, is_rela=False,
        width_guess={4: 2, 2: 20, 1: 22},
        pc_rel={2, 4, 13, 21, 23},
        extern_default=2,
        named={
            'abs32': (1, 4), 'pc32': (2, 4), 'rel32': (2, 4),
            'got32': (3, 4), 'plt32': (4, 4),
            'gotoff': (9, 4), 'gotpc': (10, 4),
            'abs16': (20, 2), 'pc16': (21, 2),
            'abs8': (22, 1), 'pc8': (23, 1),
        },
        dwarf_abs=1,
    ),
    4: dict(
        name='m68k', elfclass=1, is_rela=True,
        width_guess={4: 4, 2: 2, 1: 3},
        pc_rel={4, 5, 6},
        extern_default=4,
        named={
            'abs32': (1, 4), 'abs16': (2, 2), 'abs8': (3, 1),
            'pc32': (4, 4), 'rel32': (4, 4),
            'pc16': (5, 2), 'pc8': (6, 1),
        },
        dwarf_abs=1,
        pcrel_guess=True,
    ),
    20: dict(
        name='PowerPC', elfclass=1, is_rela=True,
        width_guess={4: 26, 2: 4},
        pc_rel={10, 26},
        extern_default=26,
        named={
            'abs32': (1, 4), 'abs16': (3, 2), 'abs16lo': (4, 2),
            'abs16hi': (5, 2), 'abs16ha': (6, 2),
            'pc32': (26, 4), 'rel32': (26, 4),
            'pc24': (10, 4), 'rel24': (10, 4),
        },
        dwarf_abs=1,
    ),
    21: dict(
        name='PowerPC64', elfclass=2, is_rela=True,
        width_guess={8: 38, 4: 26, 2: 4},
        pc_rel={10, 26, 44},
        extern_default=26,
        named={
            'abs64': (38, 8), 'abs32': (1, 4),
            'abs16': (3, 2), 'abs16lo': (4, 2),
            'abs16hi': (5, 2), 'abs16ha': (6, 2),
            'pc64': (44, 8), 'rel64': (44, 8),
            'pc32': (26, 4), 'rel32': (26, 4),
            'pc24': (10, 4), 'rel24': (10, 4),
        },
        dwarf_abs=38,
    ),
    22: dict(
        name='s390x', elfclass=2, is_rela=True,
        width_guess={8: 22, 4: 5, 2: 3, 1: 1},
        pc_rel={5, 16, 23},
        extern_default=5,
        named={
            'abs64': (22, 8), 'abs32': (4, 4), 'abs16': (3, 2), 'abs8': (1, 1),
            'pc64': (23, 8), 'pc32': (5, 4), 'rel32': (5, 4), 'pc16': (16, 2),
        },
        dwarf_abs=22,
    ),
    40: dict(
        name='ARM', elfclass=1, is_rela=False,
        width_guess={4: 3, 2: 5, 1: 8},
        pc_rel={1, 3},
        extern_default=3,
        named={
            'abs32': (2, 4), 'pc24': (1, 4),
            'pc32': (3, 4), 'rel32': (3, 4),
            'abs16': (5, 2), 'abs12': (6, 4), 'abs8': (8, 1),
        },
        dwarf_abs=2,
    ),
    42: dict(
        name='SuperH', elfclass=1, is_rela=True,
        width_guess={4: 2},
        pc_rel={2},
        extern_default=2,
        named={'abs32': (1, 4), 'pc32': (2, 4), 'rel32': (2, 4)},
        dwarf_abs=1,
    ),
    43: dict(
        name='SPARCV9', elfclass=2, is_rela=True,
        width_guess={8: 32, 4: 6, 2: 2, 1: 1},
        pc_rel={4, 5, 6, 46},
        extern_default=6,
        named={
            'abs64': (32, 8), 'abs32': (3, 4), 'abs16': (2, 2), 'abs8': (1, 1),
            'pc64': (46, 8), 'rel64': (46, 8),
            'pc32': (6, 4), 'rel32': (6, 4),
            'pc16': (5, 2), 'pc8': (4, 1),
        },
        dwarf_abs=32,
    ),
    62: dict(
        name='x86-64', elfclass=2, is_rela=True,
        width_guess={8: 1, 4: 2, 2: 12, 1: 14},
        pc_rel={2, 4, 9, 13, 15, 24},
        extern_default=2,
        named={
            'abs64': (1, 8), 'abs32': (10, 4), 'abs32s': (11, 4),
            'abs16': (12, 2), 'abs8': (14, 1),
            'pc32': (2, 4), 'rel32': (2, 4), 'plt32': (4, 4),
            'pc16': (13, 2), 'pc8': (15, 1), 'pc64': (24, 8),
            'got32': (3, 4), 'gotpcrel': (9, 4), 'got64': (27, 8),
        },
        dwarf_abs=1,
    ),
    183: dict(
        name='AArch64', elfclass=2, is_rela=True,
        width_guess={8: 257, 4: 261, 2: 262},
        pc_rel={260, 261, 262},
        extern_default=261,
        named={
            'abs64': (257, 8), 'abs32': (258, 4), 'abs16': (259, 2),
            'pc64': (260, 8), 'rel64': (260, 8),
            'pc32': (261, 4), 'rel32': (261, 4),
            'pc16': (262, 2), 'rel16': (262, 2),
            'movw_uabs_g0': (263, 4), 'movw_uabs_g0_nc': (264, 4),
            'movw_uabs_g1': (265, 4), 'movw_uabs_g1_nc': (266, 4),
            'movw_uabs_g2': (267, 4), 'movw_uabs_g2_nc': (268, 4),
            'movw_uabs_g3': (269, 4),
            'movw_prel_g0': (287, 4), 'movw_prel_g0_nc': (288, 4),
            'movw_prel_g1': (289, 4), 'movw_prel_g1_nc': (290, 4),
            'movw_prel_g2': (291, 4), 'movw_prel_g2_nc': (292, 4),
            'movw_prel_g3': (293, 4),
            'ld_prel_lo19': (273, 4),
            'adr_prel_lo21': (274, 4),
            'adr_prel_pg_hi21': (275, 4), 'adrp': (275, 4),
            'adr_prel_pg_hi21_nc': (276, 4),
            'add_abs_lo12_nc': (277, 4),
            'ldst8_abs_lo12_nc': (278, 4),
            'tstbr14': (279, 4), 'condbr19': (280, 4),
            'jump26': (282, 4), 'call26': (283, 4),
            'ldst16_abs_lo12_nc': (284, 4),
            'ldst32_abs_lo12_nc': (285, 4),
            'ldst64_abs_lo12_nc': (286, 4),
            'ldst128_abs_lo12_nc': (299, 4),
            'got_ld_prel19': (309, 4),
            'got_page': (311, 4), 'adr_got_page': (311, 4),
            'got_lo12': (312, 4), 'ld64_got_lo12_nc': (312, 4),
            'ld64_gotpage_lo15': (313, 4),
        },
        dwarf_abs=257,
        field={rt: (m, 0, 0, 0) for rt, m in _A64_FIELD_MASKS.items()},
    ),
    243: dict(
        name='RISC-V', elfclass=2, is_rela=True,
        width_guess={8: 2, 4: 1, 2: 34, 1: 33},
        pc_rel=set(),
        extern_default=1,
        named={
            'abs64': (2, 8), 'abs32': (1, 4), 'abs16': (34, 2), 'abs8': (33, 1),
        },
        dwarf_abs=2,
    ),
}


def _build_elf_machine_tables(raw):
    """生の表に named（名前 → 型）・reloc_bytes（型 → 幅）・reverse（型 → 最初の名前）を足す。"""
    out = {}
    for machine, entry in raw.items():
        named = {name: rt for name, (rt, _w) in entry['named'].items()}
        reverse = {}
        for name, rt in named.items():
            reverse.setdefault(rt, name)
        out[machine] = dict(entry, named=named,
                            reloc_bytes={rt: w for (rt, w) in entry['named'].values()},
                            reverse=reverse,
                            pcrel_guess=bool(entry.get('pcrel_guess', False)),
                            field=dict(entry.get('field', {})))
    return out


ELF_MACHINES = _build_elf_machine_tables(_ELF_MACHINE_RAW)

# COFF にだけある型（`.cofftype` で名前を決めた、ELF に無い型）に axx の中で付ける番号の始まり。
_COFF_ONLY_BASE = 0x7f000001

# COFF のセクションの組み込みの行。`.coffsection` をあらかじめ書いておいたもので、宣言が勝つ
# （`.coff builtin=0` で使わない）。整列は、表の形で連結されるセクションに詰め物を入れないため。
# `set` は `.elfsection` で flags を決めたセクションには効かない。caxx.c の COFF_SECS と同じ。
_COFF_SECS = {
    '.drectve': {'flags': 0xa00, 'align': 1},       # LNK_INFO | LNK_REMOVE
    '.debug*': {'set': 0x02000000, 'align': 1},     # MEM_DISCARDABLE
    '.idata*': {'set': 0x80000000, 'align': 4},     # MEM_WRITE
    '.tls*': {'set': 0x80000000},
    '.pdata*': {'align': 4}, '.xdata*': {'align': 4}, '.crt$*': {'align': 8},
}
_COFF_SELECT = {'noduplicates': 1, 'any': 2, 'same_size': 3, 'exact': 4, 'largest': 6, 'newest': 7}
# 65279 個を超えるセクションを持つときのヘッダ（ANON_OBJECT_HEADER_BIGOBJ）の ClassID。
_COFF_BIGOBJ_ID = bytes.fromhex('c7a1bad1eebaa94baf20faf66aa4dcb8')

# 表に無いマシンの土台。型が無いので、宣言が無ければ型の決まらない参照はリロケーションを出さない。
_ELF_MACHINE_GENERIC = dict(
    name='', elfclass=2, is_rela=True, width_guess={}, pc_rel=frozenset(),
    extern_default=0, named={}, reloc_bytes={}, reverse={}, dwarf_abs=0,
    pcrel_guess=False, field={})


def _elf_decl_type(state, named, text):
    """型の綴りを型番号に（数値 → `.elftype` → 組み込みの順。無ければ None）。

    数は Python の整数リテラルの形（ASCII）で 0..2147483647。ほかの数は型番号にならない。
    """
    s = (text or '').replace(' ', '').replace('\t', '')
    if not s:
        return None
    if s.isascii():
        try:
            v = int(s, 0)
        except ValueError:
            v = -1
        if 0 <= v <= 2147483647:
            return v
    key = s.translate(_ALOWER)
    rt = state.elftypes.get(key)
    return named.get(key) if rt is None else rt


def elf_machine_table(state):
    """組み込みの表にパターンファイルの .elf* 宣言をかぶせた実効の ELF マシン記述。

    同じ名前なら宣言が勝つ。`builtin=0` なら土台は空の表。
    (machine, decl_gen) を鍵に覚える（宣言が増えると decl_gen が進む）。
    """
    e = state.elf
    key = (e.machine, e.decl_gen)
    if e.mach_cache_key == key:
        return e.mach_cache

    base = (_ELF_MACHINE_GENERIC if e.decl_builtin == 0
            else ELF_MACHINES.get(e.machine, _ELF_MACHINE_GENERIC))
    width_guess = dict(base['width_guess'])
    pc_rel = set(base['pc_rel'])

    named, reloc_bytes, reverse = {}, {}, {}
    merged = [(nm, rt, base['reloc_bytes'].get(rt, 0))
              for nm, rt in base['named'].items() if nm not in state.elftypes]
    merged += [(nm, rt, e.type_width.get(nm, 0)) for nm, rt in state.elftypes.items()]
    for nm, rt, w in merged:
        named.setdefault(nm, rt)
        reverse.setdefault(rt, nm)
        if w:
            reloc_bytes.setdefault(rt, w)
    pc_rel.update(rt for rt in map(state.elftypes.get, e.type_pcrel) if rt is not None)
    if e.coff:
        # `.cofftype` の名前のうち ELF に無いもの（imgrel32 など）は、COFF だけの型として足す。
        only = 0
        for nm, d in e.decl_cofftype.items():
            if _elf_decl_type(state, named, nm) is None:
                rt = _COFF_ONLY_BASE + only
                only += 1
                named[nm] = rt
                reverse.setdefault(rt, nm)
                reloc_bytes.setdefault(rt, d['width'] or 4)

    def ty(text):
        return _elf_decl_type(state, named, text)

    def pick(text, default):
        rt = ty(text)
        return default if rt is None else rt

    for nbytes, text in e.decl_width.items():
        rt = ty(text)
        if rt is not None:
            width_guess[nbytes] = rt
    name = (e.decl_name if e.decl_name and e.decl_machine in (None, e.machine)
            else base['name'] or ("machine %d" % e.machine))

    # 宣言した欄が先、組み込みの欄はその型の宣言が無いときだけ残る。
    field = {}
    for text, fo in e.decl_field.items():
        rt = ty(text)
        if rt is not None:
            field.setdefault(rt, fo)
    for rt, fo in base['field'].items():
        field.setdefault(rt, fo)

    # 添えるリロケーションは宣言の順。別名で同じ型に当たれば続けて足す。
    extra = {}
    for text, comps in e.decl_extra.items():
        rt = ty(text)
        if rt is not None:
            extra.setdefault(rt, []).extend(
                (crt, csym) for crt, csym in ((ty(c), s) for c, s in comps.items())
                if crt is not None)
    diff = {}
    for w, (ta, tb) in e.decl_diff.items():
        ra, rb = ty(ta), ty(tb)
        if ra is not None and rb is not None:
            diff[w] = (ra, rb)
    diff_t = {}
    for text, (ta, tb) in e.decl_diff_t.items():
        rt, ra, rb = ty(text), ty(ta), ty(tb)
        if rt is not None and ra is not None and rb is not None:
            diff_t.setdefault(rt, (ra, rb))
    encode = {}
    encode_rng = set()
    for text, fn in e.decl_encode.items():
        rt = ty(text)
        if rt is not None and rt not in encode:
            encode[rt] = fn
            if e.decl_encode_rng.get(text):
                encode_rng.add(rt)
    unaligned = {}
    for text, utext in e.decl_unaligned.items():
        rt, urt = ty(text), ty(utext)
        if rt is not None and urt is not None:
            unaligned.setdefault(rt, urt)

    tbl = dict(base, name=name,
               elfclass=base['elfclass'] if e.decl_class is None else e.decl_class,
               # COFF の加数は欄に置くので、組むときも REL と同じに扱う。
               is_rela=not e.coff and (base['is_rela'] if e.decl_rela is None else bool(e.decl_rela)),
               width_guess=width_guess, pc_rel=pc_rel,
               extern_default=pick(e.decl_extern, base['extern_default']),
               dwarf_abs=pick(e.decl_dwarf, base['dwarf_abs']),
               named=named, reloc_bytes=reloc_bytes, reverse=reverse,
               pcrel_guess=(base['pcrel_guess'] if e.decl_pcguess is None
                            else bool(e.decl_pcguess)),
               field=field, extra=extra, diff=diff, diff_t=diff_t, encode=encode,
               encode_rng=encode_rng,
               anchor={rt for rt in map(ty, e.decl_anchor) if rt is not None},
               resolve={rt for rt in map(ty, e.decl_resolve) if rt is not None},
               unaligned=unaligned, rinfo=e.decl_rinfo, unit=e.decl_unit or 'byte')
    tbl['coff'] = {}
    if e.coff:
        for nm, d in e.decl_cofftype.items():
            tbl['coff'][ty(nm)] = dict(d, width=d['width'] or reloc_bytes.get(ty(nm), 0))
    e.mach_cache_key = key
    e.mach_cache = tbl
    return tbl


def _reloc_same_width(mach, nbytes, want_pcrel):
    """幅と PC 相対かどうかが一致する最初の型（表の順）。無ければ None。"""
    if not mach:
        return None
    return next((rt for rt in mach['named'].values()
                 if mach['reloc_bytes'].get(rt, 0) == nbytes
                 and (rt in mach['pc_rel']) == bool(want_pcrel)), None)


def _sectioned(state):
    """セクション相対の位置で考える出力か（-o か -E）。caxx.c の st_sectioned() と同じ。"""
    return bool(state.elf.objfile or state.expfile_elf)


def _elf_relaxing(state):
    """リンカがコードを縮める機種か（`relax=`、無ければ `diff=` の有無）。caxx.c の elf_relaxing()。"""
    e = state.elf
    if e.decl_relax is not None:
        return bool(e.decl_relax)
    return bool(e.decl_diff or e.decl_diff_t)


def _elf_anchor_at(state, sec, off):
    """sec の off に置くアンカー .Lanchor<n> の名前（同じ位置は同じ名前）。caxx.c の elf_anchor_at()。"""
    for nm, s_, o_ in state.elf.anchors:
        if o_ == off and s_ == sec:
            return nm
    nm = '.Lanchor%d' % len(state.elf.anchors)
    while nm in state.labels or nm in state.export_labels:
        nm += '_'
    state.elf.anchors.append((nm, sec, off))
    return nm


def _reloc_data_kind(mach, nbytes, pcrel):
    """幅 nbytes の、絶対か PC 相対のデータ型（命令欄の型を除く）で表の順に最初のもの。"""
    return next((rt for rt in mach['named'].values()
                 if mach['reloc_bytes'].get(rt, 0) == nbytes
                 and (rt in mach['pc_rel']) == pcrel and rt not in mach['field']), None)


def _reloc_data_abs(mach, nbytes):
    """CFI の絶対の番地の型。無ければ PC 相対でない幅の推測。caxx.c の elf_reloc_data_abs()。"""
    rt = _reloc_data_kind(mach, nbytes, False)
    if rt is not None:
        return rt
    rt = mach['width_guess'].get(nbytes)
    return rt if rt and rt not in mach['pc_rel'] else None


def _reloc_data_pcrel(mach, nbytes):
    """CFI の PC 相対の番地の型。caxx.c の elf_reloc_data_pcrel()。"""
    return _reloc_data_kind(mach, nbytes, True)


def _elf_section_attrs(state, name):
    """セクション名から (sh_flags, sh_type, 整列, 要素サイズ)。`.elfsection` の宣言が推測に勝つ。"""
    uname = name.translate(_AUPPER)
    flags = (0x6 if uname.startswith('.TEXT')
             else 0x3 if uname.startswith(('.DATA', '.BSS')) else 0x2)
    sh_type = 8 if uname.startswith('.BSS') else 1
    align = None
    entsize = 0
    decl = state.elf.decl_sec.get(name.translate(_ALOWER))
    if decl is not None:
        flags = decl[0]
        if decl[1] is not None:
            sh_type = decl[1]
        if len(decl) > 2 and decl[2] is not None:
            align = decl[2]
        if len(decl) > 3 and decl[3] is not None:
            entsize = decl[3]
    return flags, sh_type, align, entsize


def _elf_default_align(sh_type):
    """整列の既定値（SHT_NOTE だけ 4）。"""
    return 4 if sh_type == 7 else 16


# ソースの `.cfi_*` → 引数の種類（r: レジスタ、n: 数、s: シンボル名、*: 1 つ以上のバイト）。
_CFI_OPS = {
    'startproc': '', 'endproc': '', 'sections': '',
    'def_cfa': 'rn', 'def_cfa_offset': 'n', 'def_cfa_register': 'r',
    'adjust_cfa_offset': 'n', 'offset': 'rn', 'val_offset': 'rn',
    'rel_offset': 'rn', 'restore': 'r', 'undefined': 'r', 'same_value': 'r',
    'register': 'rr', 'remember_state': '', 'restore_state': '',
    'return_column': 'r', 'signal_frame': '', 'window_save': '',
    'negate_ra_state': '', 'escape': '*', 'personality': 'ns', 'lsda': 'ns',
}


def _cfi_uleb(v):
    """符号なし LEB128。"""
    out = bytearray()
    v = int(v)
    while True:
        b = v & 0x7f
        v >>= 7
        if not v:
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)


def _cfi_sleb(v):
    """符号付き LEB128。"""
    out = bytearray()
    v = int(v)
    while True:
        b = v & 0x7f
        v >>= 7
        if (v == 0 and not (b & 0x40)) or (v == -1 and (b & 0x40)):
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)


def _cfi_op_bytes(op, vals, stt, da):
    """CFI の命令 1 つを DW_CFA_* のバイト列に（誤りは文字列）。caxx.c の cfi_op_bytes() と同じ。

    stt は [CFA のレジスタ, CFA のオフセット, remember_state の積み]。
    """
    U, S = _cfi_uleb, _cfi_sleb

    def bad(o):
        return f"offset {o} is not a multiple of the data alignment factor {da}"

    if op == 'def_cfa':
        r, o = vals
        stt[0], stt[1] = r, o
        if o >= 0:
            return b'\x0c' + U(r) + U(o)
        return bad(o) if o % da else b'\x12' + U(r) + S(o // da)
    if op in ('def_cfa_offset', 'adjust_cfa_offset'):
        o = vals[0] if op == 'def_cfa_offset' else stt[1] + vals[0]
        stt[1] = o
        if o >= 0:
            return b'\x0e' + U(o)
        return bad(o) if o % da else b'\x13' + S(o // da)
    if op == 'def_cfa_register':
        stt[0] = vals[0]
        return b'\x0d' + U(vals[0])
    if op in ('offset', 'rel_offset', 'val_offset'):
        r, o = vals
        if op == 'rel_offset':
            o = o - stt[1]
        if o % da:
            return bad(o)
        f = o // da
        if op == 'val_offset':
            return b'\x14' + U(r) + U(f) if f >= 0 else b'\x15' + U(r) + S(f)
        if f < 0:
            return b'\x11' + U(r) + S(f)
        return bytes([0x80 | r]) + U(f) if r < 64 else b'\x05' + U(r) + U(f)
    if op == 'restore':
        r = vals[0]
        return bytes([0xc0 | r]) if r < 64 else b'\x06' + U(r)
    if op == 'undefined':
        return b'\x07' + U(vals[0])
    if op == 'same_value':
        return b'\x08' + U(vals[0])
    if op == 'register':
        return b'\x09' + U(vals[0]) + U(vals[1])
    if op == 'remember_state':
        stt[2].append((stt[0], stt[1]))
        return b'\x0a'
    if op == 'restore_state':
        if not stt[2]:
            return "restore_state without remember_state"
        stt[0], stt[1] = stt[2].pop()
        return b'\x0b'
    if op in ('window_save', 'negate_ra_state'):
        return b'\x2d'
    if op == 'escape':
        return bytes(vals)
    return f"'{op}' cannot be used here"


_CFI_PTR_SIZES = {0x02: 2, 0x0a: 2, 0x03: 4, 0x0b: 4, 0x04: 8, 0x0c: 8}


def _cfi_ptr_size(enc, psize):
    """ポインタの符号化 enc の大きさ（バイト）。対応しないものは 0。"""
    fmt = enc & 0x0f
    return psize if fmt == 0 else _CFI_PTR_SIZES.get(fmt, 0)


# ソースの `.type` に書ける名前 → ELF の STT_* 値。
ELF_SYM_TYPES = {
    'notype': 0, 'object': 1, 'func': 2, 'function': 2,
    'section': 3, 'file': 4, 'common': 5, 'tls': 6, 'tls_object': 6,
    'gnu_ifunc': 10, 'ifunc': 10,
}

# シンボル 1 個ぶんの属性（`.type` `.size` `.weak` `.hidden` `.other` `.comm` ...）の添字。
_SYM_ATTR_DEFAULT = (0, 0, 0, 0, 0, 0, 0)
_SA_TYPE, _SA_SIZE_SET, _SA_SIZE, _SA_OTHER, _SA_WEAK, _SA_COMMON, _SA_ALIGN = range(7)


def _lbl_rtype(le):
    """ラベルの表の要素 [値, セクション, .equ か, 外部か(, 型)] の型（無ければ None）。"""
    return le[4] if len(le) > 4 else None


def _ref_rtype(st, nm, le):
    """参照 nm の型。文の `名前@型名` が先で、無ければラベルの型（どちらも無ければ None）。"""
    rt = st.elf.ref_rtypes.get(nm)
    if rt is not None:
        return rt
    return _lbl_rtype(le) if le else None


def _ref_untyped(st, nm):
    """参照 nm が型を書かない `.extern` の名前のものか（文の `名前@型名` があれば違う）。"""
    return nm in st.extern_untyped and nm not in st.elf.ref_rtypes


def _sym_attr(state, name):
    """シンボルの属性を読む（無ければ既定。表は増やさない）。"""
    return state.sym_attrs.get(name, _SYM_ATTR_DEFAULT)


def _sym_attr_slot(state, name):
    """シンボルの属性を書く枠（無ければ作って登録する）。"""
    a = state.sym_attrs.get(name)
    if a is None:
        a = state.sym_attrs[name] = list(_SYM_ATTR_DEFAULT)
    return a


def _sym_st_info(state, name, bind):
    """st_info を組む（`.weak` なら STB_WEAK）。"""
    a = _sym_attr(state, name)
    return (((2 if a[_SA_WEAK] else bind) & 0xF) << 4) | (a[_SA_TYPE] & 0xF)


def _sym_common_override(state, name, bpw, shndx, value, size):
    """`.comm` のシンボルなら (SHN_COMMON, 整列, ワード数×幅)、違えば渡されたまま。"""
    a = _sym_attr(state, name)
    if not a[_SA_COMMON]:
        return shndx, value, size
    return 0xfff2, a[_SA_ALIGN], a[_SA_SIZE] * bpw


def _sym_size_of(state, name, bpw):
    """`.size` の値（ワード数）をバイト数で。"""
    a = _sym_attr(state, name)
    return a[_SA_SIZE] * bpw if a[_SA_SIZE_SET] else 0


def _reloc_named(state, mach, name):
    """リロケーション型の名前を番号に（`.elftype` が組み込みに勝つ）。"""
    if not name:
        return None
    key = name.translate(_ALOWER)
    rt = state.elftypes.get(key)
    if rt is not None:
        return rt
    return mach['named'].get(key) if mach else None


def _reloc_reverse(state, mach, rtype):
    """リロケーション型の番号を名前に（組み込み → `.elftype` の順、無ければ ''）。"""
    if rtype is None:
        return ''
    nm = mach['reverse'].get(rtype, '') if mach else ''
    return nm or next((k for k, v in state.elftypes.items() if v == rtype), '')


def insn_reloc_field_decl(state, rtype):
    """命令欄の記述 (マスク, オフセット, シフト, 補正)。無ければ None。caxx.c の insn_reloc_field_decl()。"""
    return elf_machine_table(state)['field'].get(rtype)


def insn_reloc_field_mask(state, rtype):
    """その型が命令語で使うビットのマスク（命令欄でなければ None）。"""
    fd = insn_reloc_field_decl(state, rtype)
    return None if fd is None else fd[0]


def _elf_v2l_second(state, prev, k, v):
    """取り込み中の変数に 2 つ目以降のラベルが見えたときの記録。caxx.c の label_get_value() と同じ。

    `diff=`（か pcrel_guess）があれば見えた順のリストに、無ければ曖昧の None。
    """
    if not (state.elf.decl_diff or state.elf.decl_diff_t
            or elf_machine_table(state)['pcrel_guess']):
        return None
    if isinstance(prev, tuple) and len(prev) == 2:
        return [prev, (k, v)]
    if isinstance(prev, list):
        return prev + [(k, v)]
    return None


_DIFF_WORD = set(ALPHABET + DIGIT + '_.$')


def _elf_v2l_finish(state, a, text, pcval=None):
    """変数 a の取り込みが終わったところでラベルの結び付きを決める。caxx.c の elf_v2l_finish() と同じ。

    2 つ以上ならラベル差。1 つでも符号が負なら、`diff=` があれば引く型だけの
    ラベル差、無ければ曖昧。`pcguess=1` で「ラベル − `$$` + 定数」なら `$$` を
    引く項にする（pcval は `$$` の値を返す関数）。
    """
    if not state.elf.tracking:
        return
    v2l = state.elf.var_to_label
    pend = v2l.get(a)
    if isinstance(pend, list):
        v2l[a] = _elf_diff_resolve(text, pend)
    elif isinstance(pend, tuple) and len(pend) == 2:
        if (pcval is not None and a not in state.reloc_constraints
                and elf_machine_table(state)['pcrel_guess']):
            r2 = _elf_diff_resolve(text, [pend, ('$$', pcval())])
            if r2 is not None and sorted(r2[1]) == sorted(((1, pend[0]), (-1, '$$'))):
                v2l[a] = r2
                return
        r = _elf_diff_resolve(text, [pend])
        if r is not None and r[1][0][0] < 0:
            v2l[a] = r if (state.elf.decl_diff or state.elf.decl_diff_t) else None


def _elf_diff_resolve(text, pend):
    """式の綴りからラベルの 1 次結合を読む。caxx.c の elf_diff_resolve() と同じ。

    `+ - ( )`・数・ラベルだけで、各ラベルの係数が ±1 なら
    ('D', ((符号, 名前), ...), Σ符号×値)（項は綴りに現れた順）、それ以外は None。
    """
    names = {}
    for n, v in pend:
        key = n.translate(_AUPPER)
        if key in names:
            return None
        names[key] = (n, int(v))
    coef = {}
    stack = [1]
    sign = 1
    expect = True
    t = text
    i = 0
    L = len(t)
    while i < L:
        c = t[i]
        i += 1
        if c in ' \t\0':
            continue
        if c in '+-':
            sg = -1 if c == '-' else 1
            if expect:
                sign *= sg
            else:
                sign = sg
                expect = True
        elif c == '(':
            if not expect:
                return None
            stack.append(stack[-1] * sign)
            sign = 1
        elif c == ')':
            if len(stack) == 1 or expect:
                return None
            stack.pop()
        elif c in _DIFF_WORD or c == "'":
            if not expect:
                return None
            if c == "'":
                j = t.find("'", i)
                if j < 0:
                    return None
                i = j + 1
            else:
                j = i - 1
                while i < L and t[i] in _DIFF_WORD:
                    i += 1
                key = t[j:i].translate(_AUPPER)
                if key in names:
                    coef[key] = coef.get(key, 0) + stack[-1] * sign
            expect = False
            sign = 1
        else:
            return None
    if len(stack) != 1 or expect:
        return None
    if len(coef) != len(names) or any(abs(c) != 1 for c in coef.values()):
        return None
    return ('D', tuple((c, names[k][0]) for k, c in coef.items()),
            sum(c * names[k][1] for k, c in coef.items()))


def _field_deposit(mask, value):
    """value の下位ビットから順に mask の立っているビットへ詰める。caxx.c の field_deposit()。"""
    out = 0
    bit = 0
    while mask:
        low = mask & -mask
        if (value >> bit) & 1:
            out |= low
        bit += 1
        mask ^= low
    return out


def _la_freeze(v):
    """ミニ言語の値を、比べられる形（配列はタプル）にした写し。"""
    return tuple(_la_freeze(x) for x in v) if isinstance(v, list) else v


def _la_thaw(v):
    """_la_freeze() の逆（タプルを配列に）。"""
    return [_la_thaw(x) for x in v] if isinstance(v, tuple) else v


class _LookAhead:
    """`.global(名前, k)` の先読み: ミニ言語のグローバル 名前 の、k 行あとの行を組んだ直後の値。

    names はパターンファイルの `.global(名前, k)`（内部の綴りは `#>`）が読むグローバルの名前、cur はこのパスの行ごとの値（行を組んだ直後）、
    prev は前のパス（パス 1 の前の反復か、パス 2 なら最後の反復）の値、count はこのパスで数えた行の数、
    line は組んでいる行の番号。行はラベルを除いて空でないソースの行（命令・束・`.db` など）を数える。
    パス 1 は、ラベルの番地とこの値が前の反復と同じになるまで繰り返す。caxx.c の LookAhead と同じ。
    """
    __slots__ = ('names', 'prev', 'cur', 'count', 'line')

    def __init__(self):
        self.names = ()
        self.prev = {}
        self.cur = {}
        self.count = 0
        self.line = -1

    def begin_pass(self):
        """パスの頭: このパスの値を前のパスの値にして、数え直す。"""
        self.prev = self.cur
        self.cur = {n: [] for n in self.names}
        self.count = 0
        self.line = -1

    def record(self, globs):
        """行を組み終えたときのグローバルの値を積む。"""
        for n in self.names:
            self.cur.setdefault(n, []).append(_la_freeze(globs.get(n, 0)))
        self.count += 1

    def value(self, name, k):
        """組んでいる行の k 行あとの行を組んだ直後の 名前 の値（前のパスの値。無ければ None）。"""
        vals = self.prev.get(name, ())
        i = self.line + k
        return _la_thaw(vals[i]) if 0 <= i < len(vals) else None

    def key(self):
        """収束を確かめるための、このパスの値の写し。"""
        return tuple((n, tuple(self.cur.get(n, ()))) for n in self.names)


def _la_scan_names(texts):
    """パターンファイルの欄の綴りから、`#>名前`・`#>(k)名前` が読む名前を集める（書いた順、重複なし）。"""
    out = []
    for t in texts:
        i = t.find('#>')
        while i >= 0:
            j = i + 2
            if t[j:j + 1] == '(':
                depth = 0
                while j < len(t):
                    if t[j] == '(':
                        depth += 1
                    elif t[j] == ')':
                        depth -= 1
                        if depth == 0:
                            j += 1
                            break
                    j += 1
            h = j
            while j < len(t) and (t[j].isascii() and (t[j].isalnum() or t[j] == '_')):
                j += 1
            if j > h and t[h:j] not in out:
                out.append(t[h:j])
            i = t.find('#>', j)
    return tuple(out)


class VLIWState:
    """`.vliw` の宣言と組み立て中のバンドル。

    bits バンドルのビット数 / instbits 命令のビット数 / templatebits テンプレート欄
    （0 で非 EPIC、負なら左端）/ nop 埋める NOP / slotset `.epic` のスロットの組 /
    cnt `!!` で結んだ命令の数 / stop ストップビット（最後の命令の後ろの `!!!!`）/ slot いま組んで
    いる命令のバンドルの中の番号（0 起点、`!!#`）/ mode 'fixed'・'var'（埋めない）・'pack'（フェッチ
    パケットに詰める）/ noptext 埋める NOP をパターンで組むときの命令（空なら nop のバイト）/
    lowfirst スロット 0 を下位に置くか（命令のビット数を負に書いたとき）/ ltmask・lsmasks
    `slots=` のテンプレートとスロットのマスク（無ければ None）/ sub `nest=` の入れ子の
    バンドル (ビット数, 命令のビット数, テンプレートのマスク, スロットのマスク, 関数名) か None。
    slotset の項目は [索引の集合の並び, テンプレート, 途中の停止, 並べ方（None・'sort'・番号の並び）]。
    """

    def __init__(self):
        self.instbits = 41
        self.nop = []
        self.nopv = 0
        self.bits = 128
        self.slotset = []
        self.flag = False
        self.templatebits = 0x00
        self.stop = 0
        self.cnt = 1
        self.slot = 0
        self.mode = 'fixed'
        self.noptext = ''
        self.lowfirst = False
        self.ltmask = None
        self.lsmasks = None
        # `slots=` の束のビット数（0 なら `.vliw` のビット数）と、`.vliw format=`
        # 番号 → (テンプレートのマスク, スロットのマスクの並び, 束のビット数（0 なら既定）)。`.epic` の番号が選ぶ。
        self.lbits = 0
        self.formats = {}
        self.sub = None
        # 2 段目より深い入れ子のバンドルの宣言（`nest=2` 〜 `nest=255`）。段 → sub と同じ形。
        self.subn = {}
        # `reloc=` の束の中のリロケーションの決め方 (位置, PC の基点, 関数名) か None（既定の決め方）。
        # 位置は 'word'（欄のワード位置）か式の綴り、PC の基点は 'bundle' か 'offset'。
        self.reloc = None
        # `!!@`: いま組んでいる命令の、並べ替えた後の位置（並べ方が決まるまでは書いた順の番号）。
        # pos_used は `!!@` を読んだか、posmap は組み直しのときの書いた順 → 並べ替えた後の位置。
        self.pos = 0
        self.pos_used = False
        self.posmap = None
        # 束の中の命令の式の `変数[k]`: opv_cur は組んでいる束（入れ子ならその入れ子）の命令ごとの変数の写し
        # （束の外なら None）、opv_n はその命令の数、opv_full は組み直しのときの 1 回目の写し、opv_fwd は
        # まだ組んでいない命令を読んだか。
        self.opv_cur = None
        self.opv_full = None
        self.opv_fwd = False
        self.opv_n = 0
        # `!!!(n)`・`!!#(n)`・`!!@(n)`: 組んでいる入れ子の段 n → [命令の数, 書いた順の番号, 並べ替えた後の位置]、
        # pos_outer はいちばん外の束の `!!@`（入れ子に入る前の位置）、used_at は `!!@(n)` で外の段の位置を
        # 読んだ段の集まり（その段の並べ方で組み直すため）。
        self.nest = {}
        self.pos_outer = 0
        self.used_at = set()

    def level_value(self, what, n):
        """`!!!(n)`（what が 'cnt'）・`!!#(n)`（'slot'）・`!!@(n)`（'pos'）の値（caxx.c の vliw_level_value()）。

        段 0 はいちばん外の束（`!!!`・`!!#`・`!!@` と同じ）、段 n は `!!&(n)` の入れ子。組んでいない段は 0。
        """
        cur = max(self.nest) if self.nest else 0
        if what == 'cnt':
            return self.cnt if n == 0 else (self.nest[n][0] if n in self.nest else 0)
        if what == 'slot':
            return self.slot if n == 0 else (self.nest[n][1] if n in self.nest else 0)
        if n == cur:
            self.pos_used = True
            return self.pos
        if n == 0 or n in self.nest:
            self.used_at.add(n)
            return self.pos_outer if n == 0 else self.nest[n][2]
        return 0

    def save(self, slotset=True):
        """宣言の部分（stop・cnt・slot を除く）を写し取る。"""
        return (self.bits, self.instbits, self.templatebits, self.flag,
                list(self.nop), list(self.slotset) if slotset else None,
                self.mode, self.noptext, self.lowfirst, self.ltmask, self.lsmasks, self.sub,
                dict(self.subn), self.nopv, self.reloc, self.lbits, dict(self.formats))

    def load(self, snap):
        """save() で写した宣言の部分を戻す。"""
        self.bits, self.instbits, self.templatebits, self.flag = snap[:4]
        self.nop = list(snap[4])
        if snap[5] is not None:
            self.slotset = list(snap[5])
        self.mode, self.noptext, self.lowfirst, self.ltmask, self.lsmasks, self.sub = snap[6:12]
        self.subn = dict(snap[12])
        self.nopv = snap[13]
        self.reloc = snap[14]
        self.lbits = snap[15]
        self.formats = dict(snap[16])

    def sub_decl(self, level):
        """段 level の入れ子のバンドルの宣言（無ければ None）。"""
        return self.sub if level == 1 else self.subn.get(level)

    def nopw(self, n, u, little):
        """埋める NOP のコードの下位 n 個の u ビットのワードを、.bits のバイト順に並べたもの（caxx.c の vliw_nop_push()）。"""
        return _i2w(self.nopv & ((1 << (u * n)) - 1), n, u, little)

    def has_template(self):
        """テンプレートがあるか（`.epic` の表を引くか）。"""
        return self.templatebits != 0 or bool(self.ltmask) or bool(self.formats)

    def format(self, num):
        """`.epic` の番号 num の束の形式 (テンプレートのマスク, スロットのマスクの並び, 束のビット数)。
        0 は `slots=`（無ければ None）、宣言の無い番号も None。"""
        if num:
            return self.formats.get(num)
        return None if self.lsmasks is None else (self.ltmask, self.lsmasks, self.lbits)


def _vliw_long(text, k=0):
    """text の k から始まる、長さを問わない数（_VLIW_LONG_RE）を読む。(値, 次の位置) か、数でなければ None。"""
    m = _VLIW_LONG_RE.match(text, k)
    return (int(m.group(1), 0), m.end()) if m else None


def _vliw_deposit(mask, v):
    """値 v を mask の立っているビットへ下から順に詰める（`slots=`・`nest=`）。"""
    out = 0
    while mask:
        low = mask & -mask
        if v & 1:
            out |= low
        v >>= 1
        mask ^= low
    return out


def _vw(bits, u):
    """bits ビットを入れる u ビットのワードの数。"""
    return (bits + u - 1) // u


def _w2i(ws, n, u, little):
    """u ビットのワードの並び ws（n 個に 0 で足す）を、.bits のバイト順で 1 つの整数にする。"""
    m = (1 << u) - 1
    ws = [int(x) & m for x in ws] + [0] * max(0, n - len(ws))
    v = 0
    for k, x in enumerate(ws[:n]):
        v |= x << (u * k if little else u * (n - 1 - k))
    return v


def _i2w(v, n, u, little):
    """整数 v を、.bits のバイト順の u ビットのワード n 個にする。"""
    m = (1 << u) - 1
    return [(v >> (u * k if little else u * (n - 1 - k))) & m for k in range(n)]


def _vliw_gather(mask, v):
    """v の mask の立っているビットを下から順に集める（_vliw_deposit() の逆）。"""
    out = 0
    k = 0
    while mask:
        low = mask & -mask
        if v & low:
            out |= 1 << k
        k += 1
        mask ^= low
    return out


class _Nest:
    """入れ子のバンドルの中の型の欄の在りか（_SubRelocs が作り、リロケーションの記録が持つ）。

    levels は外の段から順に (スロットのマスク, スロットの幅, 語のバイト数, 親の段の命令の中の語の位置)
    （いちばん外の位置は、リロケーションの位置から語の頭までのバイト。束の番地＋スロットの番号のように
    位置が語の頭に無いとき、REL の書き戻しはそこから語を読む）。d0・iw はいちばん内の命令の中の欄の窓（バイト）、mask は窓の中の欄のマスク。
    欄の値は、語からその命令のバイトを取り出し、窓の上でふつうの命令と同じに読み書きする（_nest_apply()）。
    caxx.c の ElfNest と同じ。
    """
    __slots__ = ('levels', 'd0', 'iw', 'mask')

    def __init__(self, levels, d0, iw, mask):
        self.levels, self.d0, self.iw, self.mask = levels, d0, iw, mask

    def outer(self, sm, sw, nb, wo):
        """この語を、外の段の語の中のスロット（マスク sm、幅 sw）の命令の wo バイト目に置いたもの。"""
        l0 = self.levels[0]
        return _Nest(((sm, sw, nb, 0), (l0[0], l0[1], l0[2], wo)) + self.levels[1:],
                     self.d0, self.iw, self.mask)


def _nest_gather(sm, wv):
    """段の語の値 wv から命令の値を拾う。sm はスロットのマスク（立っているビットを下から）か、拾う位置の並び
    （関数が欄を動かした段。位置 −1 のビットは 0。caxx.c の nest_apply()）。"""
    if isinstance(sm, tuple):
        return sum(((wv >> p) & 1) << j for j, p in enumerate(sm) if p >= 0)
    return _vliw_gather(sm, wv)


def _nest_scatter(sm, wv, iv):
    """_nest_gather() の逆: 命令の値 iv を語の値 wv の同じ置き場へ戻す。"""
    if isinstance(sm, tuple):
        for j, p in enumerate(sm):
            if p >= 0:
                wv = (wv & ~(1 << p)) | (((iv >> j) & 1) << p)
        return wv
    return (wv & ~sm) | _vliw_deposit(sm, iv)


def _nest_apply(buf, pos, nest, u, little, fn):
    """buf[pos:]（u ビットのワードの並び）から始まる入れ子のバンドルの語の、nest の欄の窓の値 iv を fn(iv) に替える。

    語から段ごとにスロットの命令のワードを取り出し、いちばん内の命令の窓を読み、fn の値を書いて、
    段ごとにスロットへ詰め戻す。fn が None を返すか窓がはみ出せば何もせず偽。caxx.c の nest_apply()。
    """
    lv = nest.levels
    if pos < 0 or pos + lv[0][2] > len(buf):
        return False
    words, insts = [], []
    for k, (sm, sw, nb, wo) in enumerate(lv):
        wb = [int(b) for b in buf[pos:pos + nb]] if k == 0 else insts[-1][wo:wo + nb]
        if len(wb) != nb:
            return False
        words.append(wb)
        sv = _nest_gather(sm, _w2i(wb, nb, u, little))
        insts.append(_i2w(sv, _vw(sw, u), u, little))
    # 窓のうち命令の外のワード（欄のマスクが 0 のところ）は 0 として読み、書き戻さない。
    ins = insts[-1]
    d0, iw = nest.d0, nest.iw
    if d0 < 0 or d0 >= len(ins):
        return False
    nv = fn(_w2i(ins[d0:d0 + iw], iw, u, little))
    if nv is None:
        return False
    nwin = _i2w(int(nv) & ((1 << (u * iw)) - 1), iw, u, little)
    n_in = min(iw, len(ins) - d0)
    ins[d0:d0 + n_in] = nwin[:n_in]
    for k in range(len(lv) - 1, -1, -1):
        sm, sw, nb, wo = lv[k]
        wv = _w2i(words[k], nb, u, little)
        iv = _w2i(insts[k], _vw(sw, u), u, little) & ((1 << sw) - 1)
        wv = _nest_scatter(sm, wv, iv)
        nwb = _i2w(wv & ((1 << (u * nb)) - 1), nb, u, little)
        if k:
            insts[k - 1][wo:wo + nb] = nwb
        else:
            buf[pos:pos + nb] = nwb
    return True


class _VBundle:
    """-o で組んでいる束の中のリロケーションの位置の決め方（VLIWProcessor が _LineRelocs に渡す）。

    offs・sizes はスロット k の命令のワード（参照のワード位置の並びの中）の頭と数、masks・widths は
    バンドルの値の中のスロット k のビットとその幅、nb はバンドルのワード数。word が真なら位置は欄の
    本当のワード位置（スロットがバンドルのワードにそろうとき）、偽なら束の番地＋deltas[k]（バイト）。
    pcoff は PC 相対の基点が r_offset か（偽なら束の頭）、fn は型を選ぶ関数の名前。caxx.c の VBundle と同じ。
    """
    __slots__ = ('offs', 'sizes', 'masks', 'widths', 'nb', 'word', 'deltas', 'pcoff', 'fn')

    def __init__(self, offs, sizes, masks, widths, nb, word, deltas, pcoff, fn):
        self.offs, self.sizes, self.masks, self.widths, self.nb = offs, sizes, masks, widths, nb
        self.word, self.deltas, self.pcoff, self.fn = word, deltas, pcoff, fn

    def slot_of(self, w):
        """ワード位置 w のスロットの番号。"""
        k = bisect.bisect_right(self.offs, w) - 1
        return min(max(k, 0), len(self.offs) - 1)

    def wmap(self, k, u, little):
        """スロット k の命令のワード 0 が置かれるバンドルのワード位置（ワードにそろわなければ None）。"""
        m = self.masks[k]
        if m <= 0:
            return None
        s = (m & -m).bit_length() - 1
        if (m >> s) != (1 << self.widths[k]) - 1 or self.widths[k] != self.sizes[k] * u or s % u:
            return None
        return s // u if little else self.nb - s // u - self.sizes[k]


_EPIC_IDX_OUT = -(1 << 31)


def _epic_idx(v):
    """`.epic` と命令の索引の値を 32 ビットの符号付きにそろえる（収まらない値はすべて同じ印）。

    caxx.c の epic_idx_int()、Faxx の epic-idx と同じ（caxx は 32 ビットに切り詰めていたので、2**32 や
    2**64 が 0 と同じ索引として当たり、実装で食い違っていた）。
    """
    try:
        v = int(v)
    except (TypeError, ValueError, OverflowError):
        return _EPIC_IDX_OUT
    return v if -(1 << 31) <= v < (1 << 31) else _EPIC_IDX_OUT


def _epic_match(ent, idxlst, stops):
    """`.epic` の項目 ent が、索引の並び idxlst と途中の停止 stops に当たるか（集合なら含まれるか）。"""
    items = ent[0]
    return (len(items) == len(idxlst) and ent[2] == stops
            and all(_epic_idx(v) in {_epic_idx(x) for x in it} for v, it in zip(idxlst, items)))


def _epic_order(ent, idxlst):
    """当たった `.epic` の並べ方で、スロット k に置く命令（書いた順の番号）の並び。"""
    n = len(idxlst)
    order = ent[3]
    if order is None:
        return list(range(n))
    if order == 'sort':
        return sorted(range(n), key=lambda k: _epic_idx(idxlst[k]))
    slots = [0] * n
    for src, dst in enumerate(order):
        slots[dst] = src
    return slots


class ElfState:
    """`-o` の ELF 出力の状態。

    decl_* はパターンファイルの .elf* 宣言の綴りのまま（型番号への解決は
    elf_machine_table() まで遅らせる）。decl_gen はその表のキャッシュの世代。
    """

    def __init__(self):
        self.osabi: int = 0
        self.objfile: str = ""
        self.coff: bool = False           # `--objfmt coff`
        # `.coff`（性質の名前 → 値）、`.cofftype`（型の名前 → 番号・幅・加数に足す数・マスク・シフト・関数・
        # 加数の可否・対の型・表の番号か）、`.coffsection`・`.coffsymbol`（名前か `接頭辞*` → 性質）。
        # `_src` はソースファイルに書いた行で、パターンファイルの行に勝つ。
        self.decl_coff = {}
        self.decl_cofftype = {}
        self.decl_coffsec = {}
        self.decl_coffsec_src = {}
        self.decl_coffsym = {}
        self.decl_coffsym_src = {}
        self.source: str = ''             # ソースファイルの名前（`.coff file=*`）
        self.machine: int = 62
        self.elf_class: int | None = None

        self.decl_machine = None
        self.decl_name = ''
        self.decl_class = None
        self.decl_rela = None
        self.decl_width = {}
        self.decl_extern = ''
        self.decl_dwarf = ''
        self.decl_hdr = {}
        self.decl_field = {}
        self.decl_sec = {}
        self.decl_pcguess = None
        self.decl_relax = None
        self.decl_builtin = None
        # 添える型（型 → {添える型: シンボルを持つか}）、ラベル差の対（幅 → (足す型, 引く型)）、
        # REL の書き戻し関数、`anchor` / `resolve` の型（宣言順）、
        # `unaligned=`（型 → 整列していないときの型）、r_info を組む関数、単位、
        # sh_link / sh_info、セクショングループ。
        self.decl_extra = {}
        self.decl_diff = {}
        self.decl_diff_t = {}
        self.decl_encode = {}
        self.decl_encode_rng = {}
        self.decl_anchor = []
        self.decl_resolve = []
        self.decl_unaligned = {}
        self.decl_rinfo = ''
        self.decl_unit = None
        self.decl_link = {}
        self.decl_group = {}
        # CFI: (戻り番地の列, コード整列, データ整列, 詰めの整列)、CIE の初期命令、レジスタ名 → 番号。
        self.decl_cfi = None
        self.decl_cfiinit = {}
        self.decl_cfireg = {}
        # ソースの .cfi_*（パス2で集める）: FDE ごとの記録と開いている FDE。
        self.cfi_fdes = []
        self.cfi_cur = None
        self.type_width = {}
        self.type_pcrel = set()
        self.decl_gen = 0
        self.machine_from_cli = False
        self.mach_cache = None
        self.mach_cache_key = None

        # パス2で集まるリロケーション。tracking 中に評価器が見たラベル参照を
        # label_refs_seen に積み、出力ワード（current_word_idx）と変数
        # （var_to_label / capturing_var）から型と位置を決める。
        self.relocations = []
        self.anchors = []                 # (名前, セクション, バイト位置)
        self.tracking = False
        self.label_refs_seen = []
        self.current_word_idx: int = -1
        # VLIW のバンドルで、いま組んでいるスロットの頭のバンドルの中のワード位置
        # （current_word_idx に足す。バンドルでない行は 0）。
        self.widx_base: int = 0
        # いま -o のリロケーションを付けている束の、位置の決め方（_VBundle）。束の外と、決め方が
        # ふつうの行と同じ束（var・pack の既定）では None。
        self.vliw_bundle = None
        self.var_to_label: dict = {}
        self.capturing_var: str | None = None
        self.insn_reloc_hint: dict = {}
        # 入れ子のバンドル（`nest=`）の語の中の型の欄。(語のワード位置, ラベル, 型, 加数,
        # (語の中のマスク, 0, シフト, 補正), 語のバイト数)。行ごとに空にする。
        self.sub_fields: list = []

        # `-g` の DWARF（line_map は番地 ↔ ソース行）。
        self.gen_debug: bool = False
        self.line_map: list = []

        self.reloctype_override: dict = {}
        # ソースの `名前@型名`（参照ごとの型）。名前 → 型。文ごとに空にし、その文のその名前への
        # 参照に、ラベルの型（`.global`・`.extern` の `::型名`）より先に効く。
        self.ref_rtypes: dict = {}


class RelaxationState:
    """パス1の反復（リラクゼーション）の状態。全ラベルの番地が前回と一致するまで繰り返す。"""

    def __init__(self):
        # 0 が対話モード、1 が長さの収束、2 がコード生成。診断は 0 と 2 だけ。
        self.pas = 0
        # パス1で長さだけを知りたい区間（診断を抑える）。
        self.pass1_size_mode = False
        # 前回の反復のラベル → 番地（番兵なら未実施）と、前方参照の推定値。
        self.pass1_prev_label_pcs = _RELAXATION_SENTINEL
        self.relax_prev_values = {}
        # 最初の反復だけ真。未定義ラベルを楽観的に扱い短い符号化から試す。
        self.relax_optimistic = False
        # 組み合わせ数・省略可能部分の上限の警告を一度だけ出すための印。
        self.combo_budget_warned = set()
        self.optgroups_warned = set()


class AssemblerState:
    """アセンブル中の状態すべて（VLIW / ELF / リラクゼーションは下位オブジェクト）。

    生成時に自分を _ACTIVE_STATE へ入れ、モジュール関数の diag() の宛先になる。
    """

    def __init__(self):
        global _ACTIVE_STATE
        _ACTIVE_STATE = self

        self.expr_depth = 0                 # 式の入れ子の深さ（_EXPR_MAX_DEPTH まで）
        self._diag_pending = None           # 照合の試行中に溜める診断
        self._diag_line_seen = set()        # いまの行で出した場所付きの診断（_diag_print）
        self._listing_open = False          # -v の一覧で改行していない行があるか
        self._expr_read_float_var = False   # 整数モードの式が浮動小数点の変数を読んだか

        self.outfile = ""
        self.expfile = ""
        self.expfile_elf = ""
        self.impfile = ""

        self.pc = 0
        self.padding = 0
        # 今の番地で定義したばかりのラベル（`.vliw` の pack で埋めたとき、埋めた後ろへ移す）。
        self.vliw_pend = []
        self.vliw_pend_at = None
        # 入れ子のバンドル（`nest=`）の中の命令を組んでいるか（索引を持つ行だけを試す）。
        self._in_sub = False
        self.pc_instr_start = 0
        self.pc_instr_end = 0
        self._in_binary_list = False
        # 照合と `.db` などの式を読む間だけ立つ。-o / -E では binary_list の中と同じく
        # 同じセクションのラベルと `$$` / `$.` をセクション相対で読む。caxx.c の sec_frame。
        self._sec_frame = False

        # ラベルとシンボルに使える文字（`.labelc` / `.symbolc` で広がる）。シンボルの `-` は
        # `(IX-5)` を一度シンボルとして試してから後退するため。
        self.lwordchars = DIGIT + ALPHABET + "_."
        self.swordchars = DIGIT + ALPHABET + "_%$-~&|"

        self.current_section = ".text"
        self.current_file = ""

        # ラベル・シンボルの表、読み込んだパターン行と索引、持ち上げ（hoist_*）、
        # `.unordered` の処理順（pat_dirorder）。
        self.labels = {}
        self.extern_untyped = set()
        # `.global`（`.export`）と `.weak` で宣言した名前（1 と 2 の和）。どのパスでも積み、パスの頭で消さないので、
        # 使う行より後ろの宣言も次の反復から見える（`.isglobal`・`.isweak`）。
        self.decl_binds = {}
        self.sym_attrs = {}
        self.sections = {}
        self.symbols = {}
        self.patsymbols = {}
        self.export_labels = {}
        self.pat = []
        self.pat_isdir = []
        self.pat_index = {}
        self.pat_always = []
        self.pat_maxkey = 0
        self.pat_dirfn = []
        # 位置によらず効かせる VLIW の宣言の行と、そのハンドラ、処理し終えたか（Assembler._vliw_pre()）。
        self.pat_vliwpre: list = []
        self.pat_vliwpre_fn: list = []
        self.pat_vliwdyn = False
        self.vliw_pre_ok = False
        self.hoist_rows = 0
        self.hoist_fields = set()
        self.hoist_first_ai = 0
        self.unordered = False
        self.pat_dirorder = []
        self.hdrsnap = None
        self.diag_count = 0

        self.vliw = VLIWState()
        self.expcaps = CAPS_PAT             # いま読んでいる式で使える項

        self.error_undefined_label = False
        self.reported_label_errors = set()
        self.had_error = False
        self._in_match_attempt = False
        # VLIW のテンプレートの式を評価している間だけ、束の書いた順の命令ごとの変数の写し
        # （(vars, vars_undef, vars_float) の並び）。式の `変数[k]` が読む。ほかのときは None。
        self.tpl_opvars = None
        # `.textmode` の `!L` を読む間は未定義ラベルを 0 として続ける。caxx.c の textmode_lcap。
        self._textmode_lcap = False
        # パターンが式の変数の直後に `@` を書いている捕捉の中か（ソースの `@型名` を読まない）。
        self.ref_sfx_off = False
        # いまの行が `.db` などか（`.eol` の改行を足さない）。
        self._data_dir_line = False
        # -o の追跡で、`.db` などの 2 つ目以降の値が始まる出力ワードと、値が始まる出力ワード。
        self._elf_field_breaks = set()
        self._elf_data_fields = set()
        # 因子を 1 文字も読めなかった印（caxx.c の expr_missing）と、`!Q` の 0 除算の
        # 先送り（caxx.c の fdiv0_defer）。
        self.expr_missing = False
        self.fdiv0_defer = False
        self.fdiv0_seen = False

        # 出力ワードの形（`.bits` と `.align` の既定）。
        self.align = 16
        self.bts = 8
        self.endian = 'little'
        self.debug = False

        # いまの行と位置。fnstack / lnstack は `.include` の入れ子。
        self.cl = ""
        self.ln = 0
        self.fnstack = []
        self.lnstack = []

        # パターン変数の束縛（未束縛の印、浮動小数点の印、書かれたままの綴り）。
        self.vars = {}
        self.vars_undef = {}
        self.vars_float = {}
        self.vars_text = {}
        # `.sub` の値を受けた変数: (並びの綴り, 数 1 つか)。数 1 つなら、添字なしでも式で読める。
        self.vars_sub = {}

        self._mini_suspects = set()         # ミニ言語の綴り間違いの疑い（MiniInterp._tick）

        self.exp_typ: str = 'i'             # 'i' 整数 / 'f' IEEE-754 倍精度

        self.relax = RelaxationState()

        self.verbose: bool = False
        self.text_output: bool = False
        self.asmtext = None
        self.asmtext_disp = None
        self.label_text = ''
        self.comment_text = ''
        self.indent_text = ''
        self.strsymbols = {}
        self.arrsymbols = {}
        self.arrgen = 0
        self.elftypes = {}
        self.passthru = 0
        self.eol = 0
        self.textmode = 0

        self.stdin_tmp_path: str | None = None

        self.elf = ElfState()

        self.varnames: set = set()
        self.check_constraints: dict = {}
        self.var_tables: dict = {}          # `.unordered` の `.map` の表
        self.reloc_constraints: dict = {}
        self.reloc_masks: dict = {}         # `.reloc` の第 4 欄
        self.reloc_pairs: dict = {}         # `.reloc` の第 5 欄
        self._reloc_badname_seen: set = set()
        self.enum_defs: dict = {}
        self.enum_bindings: list | None = None
        self.sub_defs: dict = {}
        self.freed_subs: set = set()
        self.func_defs: dict = {}
        # ミニ言語のグローバル（`.let`）。mini_let_init は読んだときの値、mini_globals は
        # いまの値で、パスの頭で mini_let_init に戻す。
        self.mini_let_init: dict = {}
        self.mini_globals: dict = {}
        self.mini_line_snap = None
        # `.global(名前, k)` の先読み（_LookAhead）。
        self.lookahead = _LookAhead()
        self.errors: list = list(ERRORS)
        self.section_ranges: list = []
        self._equ_sections_touched = None
        self._macro_label_values = None
        self._macro_label_names = None
        self._macro_line_pcs = None
        self._macro_line_pcs_cur: dict = {}

    def diag(self, text, set_error=True, force=False):
        """診断を 1 行出す。照合の試行中は溜め、報告しないパスでは捨てる（force は必ず出す）。"""
        self.diag_count += 1
        if not force:
            text = self._diag_locate(text)
            if self._in_match_attempt:
                if self._diag_pending is not None:
                    self._diag_pending.append((text, set_error))
                return False
            if not self.should_report_errors():
                return False
        self._diag_print(text)
        if set_error:
            self.had_error = True
        return True

    _DIAG_HAS_LOC = re.compile(r'\[[^\[\]]*:[0-9]+\][ \t]*$')

    def _diag_print(self, text):
        """診断を stderr へ。1 つの行で同じ場所付きの文面は 2 度出さない。caxx.c の diag_print()。

        値の帯の警告（_is_undef_derived()）は、ここで出したときに一度きりの印を立てる。
        """
        global _undef_ceiling_warned
        if text.startswith(_UNDEF_CEILING_MSG):
            if _undef_ceiling_warned:
                return
            _undef_ceiling_warned = True
        if "\n" not in text and self._DIAG_HAS_LOC.search(text):
            if text in self._diag_line_seen:
                return
            self._diag_line_seen.add(text)
        print(text, file=sys.stderr)

    def _diag_locate(self, text):
        """ソースの行を組んでいる最中の 1 行の error / warning に `  [file:line]` を足す。

        caxx.c の diag_locate() と同じ規則である。
        """
        if not self.current_file:
            return text
        if not text.startswith((" error - ", " warning - ")):
            return text
        if "\n" in text or self._DIAG_HAS_LOC.search(text):
            return text
        return f"{text}  [{self.current_file}:{self.ln}]"

    def diag_capture_begin(self):
        """以降の診断を溜め始める（照合の試行に入るとき）。"""
        self._diag_pending = []

    def diag_capture_take(self):
        """溜めた診断を取り出して、溜めるのをやめる。"""
        out = self._diag_pending if self._diag_pending is not None else []
        self._diag_pending = None
        return out

    def diag_replay(self, items):
        """溜めた診断を出す（採択されたパターンのぶんだけ）。"""
        for text, set_error in items:
            if self.should_report_errors():
                self._diag_print(text)
                if set_error:
                    self.had_error = True

    def should_report_errors(self):
        """いま診断を出してよいパスか（パス2と対話モード）。"""
        return self.relax.pas in (0, 2)


class StringUtils:
    """行とトークンの文字列処理（状態なし）。

    `"..."` と文字定数 `'c'` の中は触らない、という規則を全員で共有する。`'` は
    符号拡張演算子でもあるので、文字定数の判定は skip_squote_literal に閉じてある。
    """

    _upper_cache = {}

    @staticmethod
    def upper(s):
        """ASCII だけを大文字にする（caxx.c の toupper() と同じ）。短い文字列は覚える。"""
        c = StringUtils._upper_cache
        v = c.get(s)
        if v is None:
            v = s.translate(_AUPPER)
            if len(s) <= 64:
                if len(c) >= 65536:
                    c.clear()
                c[s] = v
        return v

    @staticmethod
    def join_backslash_continuations(raw_lines):
        """行末の `\\` で続く行をつなぐ。つないだぶんは空行を残し、行番号を保つ。

        行末の `\\` の連なりが偶数なら続けない（`\\\\` は文字の `\\`）。ファイルの最後で
        途切れたら、つないだ中身を最後の物理行に置く（caxx.c の m_read_lines()）。
        """
        out = []
        pending = ''
        open_cont = False
        for raw in raw_lines:
            body, ending = raw, ''
            if body.endswith('\r\n'):
                body, ending = body[:-2], '\r\n'
            elif body.endswith(('\n', '\r')):
                body, ending = body[:-1], body[-1]
            open_cont = (len(body) - len(body.rstrip('\\'))) % 2 == 1
            if open_cont:
                pending += body[:-1]
                out.append('')
            else:
                out.append(pending + body + ending)
                pending = ''
        if open_cont:
            out[-1] = pending
        return out

    @staticmethod
    def q(s, t, idx):
        """s の idx の位置に t があるか（大文字小文字を区別しない）。"""
        return StringUtils.upper(s[idx:idx + len(t)]) == StringUtils.upper(t)

    @staticmethod
    def skipspc(s, idx):
        """空白とタブを飛ばした位置を返す。"""
        while idx < len(s) and s[idx] in ' \t':
            idx += 1
        return idx

    @staticmethod
    def skip_squote_literal(s, i):
        """i の `'` が文字定数（`'c'` `'\\n'` `'\\xHH'`）ならその直後、違えば i+1。"""
        n = len(s)
        j = i + 1
        if j + 1 < n and s[j] == '\\':
            if s[j + 1] in 'xX':
                k = j + 2
                while k < n and k < j + 4 and s[k] in _HEXCHARS:
                    k += 1
                if k < n and s[k] == '\'':
                    return k + 1
            elif j + 2 < n and s[j + 2] == '\'':
                return j + 3
        elif j + 1 < n and s[j + 1] == '\'' and _byte_char(s[j]) is not None:
            return j + 2
        return i + 1

    @staticmethod
    def parse_hex_char_literal(s, idx):
        """`'\\xHH'` を読む。返り値は (読めたか, 値, 次の位置)。"""
        if s[idx:idx + 2] != "'\\" or s[idx + 2:idx + 3] not in ('x', 'X'):
            return False, 0, idx
        j = idx + 3
        while j < len(s) and j < idx + 5 and s[j] in _HEXCHARS:
            j += 1
        if j > idx + 3 and j < len(s) and s[j] == "'":
            return True, int(s[idx + 3:j], 16), j + 1
        return False, 0, idx

    # スペース・タブ・LF・CR の連なりだけを潰す（caxx.c の axx_reduce_spaces()。\s は使わない）。
    _SPACE_RUNS = re.compile(r'[ \t\n\r]+')

    @staticmethod
    def reduce_spaces(text):
        """空白の連なりを 1 個に潰す（リテラルの中も）。中身を守るなら normalize_ws()。"""
        return StringUtils._SPACE_RUNS.sub(' ', text)

    @staticmethod
    def normalize_ws(l):
        """空白の連なりを 1 個に潰す。`"..."` と `'c'` の中と、`\\` の次の 1 文字は触らない。"""
        out = []
        in_ws = False
        i = 0
        n = len(l)
        while i < n:
            ch = l[i]
            if ch == '\\' and i + 1 < n:
                j = i + 2
            elif ch == '"':
                j = i + 1
                while j < n and l[j] != '"':
                    j += 2 if l[j] == '\\' and j + 1 < n else 1
                j = min(j + 1, n)
            elif ch == '\'':
                j = StringUtils.skip_squote_literal(l, i)
            elif ch in ' \t\n\r':
                if not in_ws:
                    out.append(' ')
                    in_ws = True
                i += 1
                continue
            else:
                j = i + 1
            out.append(l[i:j])
            in_ws = False
            i = j
        return ''.join(out)

    @staticmethod
    def quoted_span(l, i):
        """l[i] から文字列として読み飛ばす長さ（無ければ 0）。caxx.c の axx_quoted_span() と同じ。

        `"..."` は同じ行に閉じるときだけ文字列（中の `\\` は次を逃がす）。`\\"` と `'"'` は開かない。
        """
        c = l[i]
        if c == '\\' and l[i + 1:i + 2] == '"':
            return 2
        if c == "'" and l[i + 1:i + 3] == '"\'':
            return 3
        if c != '"':
            return 0
        n = len(l)
        j = i + 1
        while j < n:
            if l[j] == '\\' and j + 1 < n:
                j += 2
            elif l[j] == '"':
                return j + 1 - i
            else:
                j += 1
        return 0

    @staticmethod
    def remove_comment(l, in_comment=False):
        """パターンファイルの `/* ... */` を落とす。返り値は (行, まだコメントの中か)。"""
        out = []
        i = 0
        n = len(l)
        while i < n:
            if in_comment:
                if l[i:i + 2] == '*/':
                    in_comment = False
                    i += 2
                else:
                    i += 1
                continue
            q = StringUtils.quoted_span(l, i)
            if q:
                out.append(l[i:i + q])
                i += q
            elif l[i:i + 2] == '/*':
                in_comment = True
                i += 2
            else:
                out.append(l[i])
                i += 1
        return ''.join(out), in_comment

    @staticmethod
    def split_comment_asm(l):
        """アセンブリ行を (コード, `;` コメント) に割る（caxx.c の axx_split_comment_asm()）。

        `"..."` と文字定数 `'c'` の外では `\\` がエスケープで、`\\c` は任意の 1 文字 c
        そのものになる（`\\;` はコメントを始めず、`\\!` は VLIW の区切りにならず、
        `\\\\` は文字の `\\`）。`\\ ` と `\\<TAB>` は ESC_SPACE / ESC_TAB にする。`!!!!` と
        `!!` は内部表現 1 文字に置き換える。落とす空白は caxx.c と同じ文字だけ。
        """
        code, cut, in_dquote = StringUtils._scan_comment_asm(l)
        if cut < len(l):
            return code.rstrip(' \t'), l[cut:].rstrip(' \t\n\r')
        if in_dquote:
            diag(f" warning - unterminated string literal in line: {l!r}", set_error=False)
        return code.rstrip(' \t\n\r'), ''

    # 文の頭に来ると `::` を自分の書式に使う指令（`.extern 名前::型` など）。その文は行末までで、
    # 後ろの `::` では割らない（caxx.c の STMT_REST_DIRS と同じ）。
    _STMT_REST_DIRS = frozenset(('.EXTERN', '.GLOBAL', '.EXPORT', '.TYPE', '.SIZE',
                                 '.OTHER', '.COMM', '.EQU'))

    @staticmethod
    def _stmt_rest_dir(l, b, e):
        """l[b:e] の文が `::` を書式に使う指令で始まるか（頭の語が `:` で終わればラベルとして次の語を見る）。

        語はスペースとタブで切る（caxx.c の axx_stmt_rest_dir() と同じ）。
        """
        def word(i):
            while i < e and l[i] in ' \t':
                i += 1
            j = i
            while j < e and l[j] not in ' \t':
                j += 1
            return l[i:j], j
        w, j = word(b)
        if len(w) > 1 and w[-1] == ':':
            w, j = word(j)
        return StringUtils.upper(w) in StringUtils._STMT_REST_DIRS

    @staticmethod
    def split_statements(l):
        """行を `::` で並べた文に割る（caxx.c の axx_split_statements() と同じ）。

        割るのは `"..."`・文字定数（`'c'` `'\\c'` `'\\xHH'`）・`\\` のエスケープの外で、`;` コメントより
        前の `::` だけ。2 つ目からの文は頭の空白を落とす（`label:` で始められる）。コメントは
        最後の文に付く。`::` を書式に使う指令（_STMT_REST_DIRS）で始まる文は行末まで。中身の
        無い文は落とす。`::` が無ければ [l]。
        """
        if '::' not in l:
            return [l]
        out = []
        n = len(l)
        b = 0
        i = 0
        in_dquote = False
        rest = StringUtils._stmt_rest_dir(l, 0, n)
        while i < n and not rest:
            ch = l[i]
            if ch == '\\' and i + 1 < n:
                i += 2
                continue
            if in_dquote:
                if ch == '"':
                    in_dquote = False
            elif ch == '"':
                in_dquote = True
            elif ch == '\'':
                # 文字定数（`'\\xHH'` も）は一まとまりに飛ばす（_scan_comment_asm() と同じ判定）。
                i = StringUtils.skip_squote_literal(l, i)
                continue
            elif ch == ';':
                break
            elif ch == ':' and l[i + 1:i + 2] == ':':
                out.append(l[b:i])
                b = i + 2
                while b < n and l[b] in ' \t':
                    b += 1
                i = b
                rest = StringUtils._stmt_rest_dir(l, b, n)
                continue
            i += 1
        out.append(l[b:])
        return [s for s in out if s.strip(' \t')]

    @staticmethod
    def vliw_continued(l, next_lead=False):
        """行が VLIW のパケットの途中で次の行へ続くなら、`;` コメントを除いた行の頭を返す。

        コードが `!!` で終わる行は続く。next_lead（次のコードのある行が `!!` で始まる）が
        真なら、コードのある行も続く（`!!!!` で終わる行は続かない）。区切りの見分けは
        split_comment_asm() と同じ（文字列の中と `\\!` は区切りではない）。続かなければ
        None。caxx.c の axx_vliw_continued() と同じ。
        """
        code, cut, _ = StringUtils._scan_comment_asm(l)
        c = code.rstrip(' \t\n\r')
        if c.endswith((VLIW_SEP, VLIW_NEST)) or (next_lead and c and not c.endswith(VLIW_STOP)):
            return l[:cut]
        return None

    @staticmethod
    def vliw_lead(l):
        """行のコードが `!!` で始まれば 1、ほかのコードなら 0、コードが無ければ -1（caxx.c の axx_vliw_lead()）。

        `!!!!` で始まる行は `!!` で始まる行ではない。
        """
        t = l.lstrip(' \t\n\r')
        if t == '' or t[0] == ';':
            return -1
        return 1 if t.startswith('!!') and not t.startswith('!!!!') else 0

    @staticmethod
    def sub_level(l, i):
        """`!!&` の直後 i からの段の書き方を読む。(段, 次の位置)。誤った書き方なら段は 0。

        `(` 数字の並び `)` が続けば n 段目（10 進、先頭に 0 なし、1〜255）、ほかは 1 段目で
        `(` も命令の側（`!!& (5)` と空けると 1 段目の命令 `(5)`）。`&` が続く（古い `!!&&`）か
        段が範囲の外なら 0（caxx.c の axx_sub_level() と同じ）。
        """
        n = len(l)
        if i < n and l[i] == '&':
            while i < n and l[i] == '&':
                i += 1
            return 0, i
        j = i + 1
        while j < n and '0' <= l[j] <= '9':
            j += 1
        if not (i < n and l[i] == '(' and j > i + 1 and j < n and l[j] == ')'):
            return 1, i
        d = l[i + 1:j]
        if d[0] != '0' and len(d) <= 3 and int(d) <= VLIW_MAXLEVEL:
            return int(d), j + 1
        return 0, j + 1

    @staticmethod
    def _scan_comment_asm(l):
        """split_comment_asm() の走査。(置き換えたコード, `;` の位置か len(l), 文字列が開いたままか)。"""
        in_dquote = False
        out = []
        i = 0
        n = len(l)
        while i < n:
            ch = l[i]
            if in_dquote:
                if ch == '\\':
                    out.append(l[i:i + 2])
                    i += 2
                    continue
                if ch == '"':
                    in_dquote = False
            elif ch == '\\' and i + 1 < n:
                out.append(_SRC_ESC.get(l[i + 1], l[i + 1]))
                i += 2
                continue
            elif ch == '\'':
                j = StringUtils.skip_squote_literal(l, i)
                out.append(l[i:j])
                i = j
                continue
            elif ch == ';':
                return ''.join(out), i, False
            elif l.startswith('!!!!', i):
                out.append(VLIW_STOP)
                i += 4
                continue
            elif l.startswith('!!&', i):
                # `!!&` が 1 段目、`!!&(n)` が n 段目。段の数だけ印を並べる（caxx.c と同じ）。
                lv, j = StringUtils.sub_level(l, i + 3)
                out.append(VLIW_NEST * lv if lv else VLIW_BADSUB)
                i = j
                continue
            elif l.startswith('!!', i):
                out.append(VLIW_SEP)
                i += 2
                continue
            elif ch == '"':
                in_dquote = True
            out.append(ch)
            i += 1
        return ''.join(out), n, in_dquote

    @staticmethod
    def get_param_to_spc(s, idx):
        """空白か VLIW スロット境界まで読む。返り値は (読んだ文字, 次の位置)。"""
        idx = j = StringUtils.skipspc(s, idx)
        while j < len(s) and s[j] not in (' ', VLIW_SEP, VLIW_STOP, VLIW_NEST):
            j += 1
        return s[idx:j], j

    @staticmethod
    def get_param_to_eon(s, idx):
        """VLIW スロット境界（入れ子のバンドルの `!!&` も）まで読む（空白も含める）。"""
        idx = j = StringUtils.skipspc(s, idx)
        while j < len(s) and s[j] not in (VLIW_SEP, VLIW_STOP, VLIW_NEST):
            j += 1
        return s[idx:j], j

    _STR_ESC = {'"': '"', '\\': '\\', 'n': '\n', 't': '\t', 'r': '\r'}

    @staticmethod
    def get_string(l2):
        """`"..."` を 1 個読んで中身を返す。

        エスケープは `\\n \\t \\r \\\\ \\"`・`\\xHH`・`\\uXXXX`・`\\UXXXXXXXX`。桁の過不足と
        閉じていない文字列は警告して、書かれた文字をそのまま採る。
        """
        idx = StringUtils.skipspc(l2, 0)
        n = len(l2)
        if idx >= n or l2[idx] != '"':
            return ""
        idx += 1
        s = ""
        while idx < n:
            c = l2[idx]
            if c == '"':
                return s
            if c != '\\' or idx + 1 >= n:
                s += c
                idx += 1
                continue
            e = l2[idx + 1]
            idx += 2
            if e in StringUtils._STR_ESC:
                s += StringUtils._STR_ESC[e]
            elif e in 'xX':
                j = idx
                while idx < n and idx < j + 2 and l2[idx] in _HEXCHARS:
                    idx += 1
                hex_str = l2[j:idx]
                if idx < n and l2[idx] in _HEXCHARS:
                    diag(f" warning - '\\x' escape takes at most 2 hex digits; "
                         f"extra digit(s) treated as literal characters in: {l2!r}", set_error=False)
                if hex_str:
                    s += chr(int(hex_str, 16))
                else:
                    diag(f" warning - '\\x' escape requires at least one hex digit; "
                         f"treated as literal 'x' in: {l2!r}", set_error=False)
                    s += 'x'
            elif e in 'uU':
                nd = 4 if e == 'u' else 8
                j = idx
                while idx < n and idx < j + nd and l2[idx] in _HEXCHARS:
                    idx += 1
                hex_str = l2[j:idx]
                if len(hex_str) == nd:
                    try:
                        s += chr(int(hex_str, 16))
                        continue
                    except (ValueError, OverflowError):
                        diag(f" warning - invalid \\{e} escape in: {l2!r}", set_error=False)
                else:
                    diag(f" warning - '\\{e}' escape requires {nd} hex digits; "
                         f"treated as literal characters in: {l2!r}", set_error=False)
                s += e + hex_str
            else:
                s += e
        diag(f" warning - unterminated string literal: {l2!r}", set_error=False)
        return s


_HEXCHARS = '0123456789abcdefABCDEF'


class Parser:
    """行から 1 個ずつトークンを切り出す低位の読み取り器。

    どれも (読んだもの, 次の位置) を返し、読めなければ位置を動かさない（照合は後退
    しながら何度も試すので、失敗が副作用を残さない）。文字の集合は state の
    lwordchars / swordchars（`.labelc` / `.symbolc`）。
    """

    def __init__(self, state):
        self.state = state

    def get_intstr(self, s, idx):
        """続く 10 進数字を綴りのまま取る。"""
        j = idx
        while j < len(s) and s[j] in DIGIT:
            j += 1
        return s[idx:j], j

    def get_floatstr(self, s, idx):
        """浮動小数点の綴りを取る（`inf` `-inf` `nan` も）。数字の無い `e` は指数にしない。"""
        for w in ('-inf', 'inf', 'nan'):
            if s.startswith(w, idx):
                return w, idx + len(w)
        n = len(s)
        j = idx
        while j < n and s[j] in "0123456789.":
            j += 1
        if j < n and s[j] in "eE":
            k = j + 1
            if k < n and s[k] in "+-":
                k += 1
            d = k
            while k < n and s[k] in DIGIT:
                k += 1
            if k > d:
                j = k
        return s[idx:j], j

    def isfloatstr(self, s, idx):
        """その位置から浮動小数点の数が始まるか。caxx.c の axx_isfloatstr() と同じ判定。"""
        if idx >= len(s):
            return False
        if s[idx:idx + 4] == '-inf' or s[idx:idx + 3] in ('inf', 'nan'):
            return True
        return s[idx] in '0123456789.'

    def get_curlb(self, s, idx):
        """`{ ... }` の中身を取る。返り値は (あったか, 中身, 次の位置)。閉じなければ診断。"""
        idx = StringUtils.skipspc(s, idx)
        if idx >= len(s) or s[idx] != '{':
            return False, '', idx
        idx = StringUtils.skipspc(s, idx + 1)
        e = s.find('}', idx)
        t = s[idx:e if e >= 0 else len(s)].rstrip(' \t\r\n\x00')
        if e < 0:
            if self.state.should_report_errors():
                self.state.diag(f" error - missing closing '}}' in expression: '{{{t}'",
                                set_error=True, force=True)
            return False, '', len(s)
        return True, t, e + 1

    def get_symbol_word(self, s, idx):
        """シンボル名を 1 個取り、大文字化して返す（数字では始まらない）。"""
        sw = self.state.swordchars
        j = idx
        if j < len(s) and s[j] not in DIGIT and s[j] in sw:
            j += 1
            while j < len(s) and s[j] in sw:
                j += 1
        return StringUtils.upper(s[idx:j]), j

    def get_label_word(self, s, idx, eat_colon=True):
        """ラベル名を 1 個取る（大文字化しない）。eat_colon なら `label:` の `:` まで（`:=` は残す）。"""
        lw = self.state.lwordchars
        j = idx
        if j < len(s) and (s[j] == '.' or (s[j] not in DIGIT and s[j] in lw)):
            j += 1
            while j < len(s) and s[j] in lw:
                j += 1
            t = s[idx:j]
            if eat_colon and j < len(s) and s[j] == ':' and s[j + 1:j + 2] != '=':
                j += 1
            return t, j
        return "", j

    def get_params1(self, l, idx):
        """`::` までを 1 欄として取る（`"..."` の中の `::` では割らない）。"""
        idx = StringUtils.skipspc(l, idx)
        n = len(l)
        j = idx
        while j < n:
            q = StringUtils.quoted_span(l, j)
            if q:
                j += q
            elif l[j:j + 2] == '::':
                return l[idx:j].rstrip(' \t'), j + 2
            else:
                j += 1
        return l[idx:j].rstrip(' \t'), j


def enfloat(a):
    """32bit の整数ビットパターンを float として読み直す（壊れた入力は 0.0）。"""
    try:
        return struct.unpack('f', struct.pack('I', int(a) & 0xFFFFFFFF))[0]
    except (struct.error, OverflowError, ValueError):
        return 0.0


def endouble(a):
    """64bit の整数ビットパターンを double として読み直す（壊れた入力は 0.0）。"""
    try:
        return struct.unpack('d', struct.pack('Q', int(a) & 0xFFFFFFFFFFFFFFFF))[0]
    except (struct.error, OverflowError, ValueError):
        return 0.0


def _float_brace_result(state, f, name):
    """enflt{} / endbl{} の値を今のモードに合わせる。caxx.c の float_brace_result() と同じ。

    浮動小数点モードはそのまま。整数モードは 0 の方向へ切り捨て、有限でない値と
    |f| >= 2**255 はエラーで 0。
    """
    if state.exp_typ == 'f':
        return f
    if not math.isfinite(f) or abs(f) >= 2.0 ** 255:
        state.diag(f" error - {name}{{}}: the value {_g17(f)} cannot be an integer; using 0.",
                   set_error=True)
        return 0
    return math.trunc(f)


# ---- flt{} / dbl{} / qad{} の中身の式（caxx.c の xeval_*() と同じ規則）----
# Python の数の規則に倣った小さな再帰下降。値は int（256 ビット符号付き）か有限の float。
# 誤りは ValueError（診断は呼び出し側）。
#   - 数は Python のリテラルの綴り（0x 0o 0b、`_`、浮動小数点）。10 進の整数は 0 で始められない。
#   - 優先順位の低い順に `|` `^` `&` `<< >>` `+ -` `* / // %`、単項 `+ - ~`、`**`（右結合）。
#   - 整数の演算は整数のまま。256 ビットに収まらなければ倍精度でやり直す（`<<` はエラー）。
#     `/` と倍精度の混じった演算は倍精度。`<< >> & | ^ ~` は整数だけ。
#   - 0 除算・負のシフト・0 の負の数乗・負の数の非整数乗・有限でない値はエラー。
#   - `:名前` はラベルの値。関数は enfloat / enflt / endouble / endbl（引数 1 個）。
_XV_MIN = -(1 << 255)
_XV_MAX = (1 << 255) - 1
_XV_FUNCS = {"enfloat": 32, "enflt": 32, "endouble": 64, "endbl": 64}


class _XevalParser:
    def __init__(self, s, label_value, lwordchars):
        self.s = s
        self.i = 0
        self.n = len(s)
        self.label_value = label_value
        self.lwordchars = lwordchars

    @staticmethod
    def _fail(msg="bad expression"):
        raise ValueError("xeval: " + msg)

    def _int(self, v, fallback=None):
        """整数の結果。256 ビットに収まらなければ fallback()（倍精度でやり直した値）、無ければエラー。"""
        if _XV_MIN <= v <= _XV_MAX:
            return v
        if fallback is None:
            self._fail("integer out of 256-bit range")
        return self._flt(fallback())

    @classmethod
    def _flt(cls, v):
        if not math.isfinite(v):
            cls._fail("non-finite value")
        return v

    def _skip(self):
        while self.i < self.n and self.s[self.i] in ' \t':
            self.i += 1

    def _peek(self, tok):
        return self.s.startswith(tok, self.i)

    # -- 数 --
    def _digitpart(self, digits):
        """digit (_? digit)* を読み、`_` を除いた数字列を返す。無ければ None。"""
        s, i = self.s, self.i
        if i >= self.n or s[i] not in digits:
            return None
        out = [s[i]]
        i += 1
        while True:
            if i < self.n and s[i] in digits:
                out.append(s[i])
                i += 1
            elif i + 1 < self.n and s[i] == '_' and s[i + 1] in digits:
                out.append(s[i + 1])
                i += 2
            else:
                break
        self.i = i
        return ''.join(out)

    def _number(self):
        s = self.s
        if (s[self.i] == '0' and self.i + 1 < self.n
                and s[self.i + 1] in 'xXoObB'):
            base, digits = {'x': (16, '0123456789abcdefABCDEF'),
                            'o': (8, '01234567'),
                            'b': (2, '01')}[s[self.i + 1].translate(_ALOWER)]
            self.i += 2
            if self.i < self.n and s[self.i] == '_':
                self.i += 1
            d = self._digitpart(digits)
            if d is None:
                self._fail("bad number")
            v = int(d, base)
            is_float = False
        else:
            ip = self._digitpart('0123456789')
            text = ip or ''
            is_float = False
            if self.i < self.n and s[self.i] == '.':
                self.i += 1
                fp = self._digitpart('0123456789')
                if ip is None and fp is None:
                    self._fail("bad number")
                text += '.' + (fp or '')
                is_float = True
            if self.i < self.n and s[self.i] in 'eE':
                self.i += 1
                sign = ''
                if self.i < self.n and s[self.i] in '+-':
                    sign = s[self.i]
                    self.i += 1
                ep = self._digitpart('0123456789')
                if ep is None:
                    self._fail("bad number")
                text += 'e' + sign + ep
                is_float = True
            if is_float:
                v = float(text)
            else:
                if text[0] == '0' and text.strip('0'):
                    self._fail("leading zeros in a decimal integer")
                v = int(text)
        if self.i < self.n and (s[self.i].isascii() and s[self.i].isalnum() or s[self.i] == '_'):
            self._fail("bad number")
        return self._flt(v) if is_float else self._int(v, lambda: self._f(v))

    # -- 項 --
    def _primary(self):
        self._skip()
        if self.i >= self.n:
            self._fail("missing operand")
        c = self.s[self.i]
        if c == '(':
            self.i += 1
            v = self._expr()
            self._skip()
            if not self._peek(')'):
                self._fail("missing ')'")
            self.i += 1
            return v
        if c == ':':
            self.i += 1
            j = self.i
            while j < self.n and self.s[j] in self.lwordchars:
                j += 1
            if j == self.i:
                self._fail("missing label name")
            name = self.s[self.i:j]
            self.i = j
            return self.label_value(name)
        if ('a' <= c <= 'z') or ('A' <= c <= 'Z') or c == '_':
            j = self.i
            while j < self.n and (self.s[j].isascii() and self.s[j].isalnum()
                                  or self.s[j] == '_'):
                j += 1
            name = self.s[self.i:j]
            self.i = j
            self._skip()
            if name not in _XV_FUNCS or not self._peek('('):
                self._fail(f"unknown name '{name}'")
            self.i += 1
            a = self._expr()
            self._skip()
            if not self._peek(')'):
                self._fail("missing ')'")
            self.i += 1
            if isinstance(a, float):
                a = int(a)
            return self._flt(enfloat(a) if _XV_FUNCS[name] == 32 else endouble(a))
        if c.isdigit() and c.isascii() or c == '.':
            return self._number()
        self._fail("bad operand")

    # -- 演算 --
    @staticmethod
    def _f(v):
        try:
            return float(v)
        except OverflowError:
            return math.inf

    def _pow(self, a, b):
        if isinstance(a, int) and isinstance(b, int) and b >= 0:
            if abs(a) >= 2 and b > 256:
                return self._fpow(a, b)
            return self._int(a ** b, lambda: self._fpow(a, b))
        return self._fpow(a, b)

    def _fpow(self, a, b):
        x, y = self._f(a), self._f(b)
        if x == 0.0 and y < 0.0:
            self._fail("zero to a negative power")
        if x < 0.0 and y != math.floor(y):
            self._fail("negative number to a non-integer power")
        try:
            r = x ** y
        except OverflowError:
            self._fail("non-finite value")
        return self._flt(r)

    def _power(self):
        a = self._primary()
        self._skip()
        if self._peek('**'):
            self.i += 2
            return self._pow(a, self._unary())
        return a

    def _unary(self):
        self._skip()
        if self.i < self.n and self.s[self.i] in '+-~':
            c = self.s[self.i]
            self.i += 1
            v = self._unary()
            if c == '+':
                return v
            if c == '-':
                return self._int(-v, lambda: -self._f(v)) if isinstance(v, int) else -v
            if not isinstance(v, int):
                self._fail("'~' needs an integer")
            return ~v
        return self._power()

    def _binop(self, op, a, b):
        both_int = isinstance(a, int) and isinstance(b, int)
        if op in ('<<', '>>', '&', '|', '^'):
            if not both_int:
                self._fail(f"'{op}' needs integers")
            if op == '&':
                return a & b
            if op == '|':
                return a | b
            if op == '^':
                return a ^ b
            if b < 0:
                self._fail("negative shift count")
            if op == '>>':
                return a >> min(b, 256)
            if a == 0:
                return 0
            if b > 256:
                self._fail("integer out of 256-bit range")
            return self._int(a << b)
        if op == '/':
            if b == 0:
                self._fail("division by zero")
            if both_int:
                return self._flt(a / b)
            return self._flt(self._f(a) / self._f(b))
        if op in ('//', '%'):
            if b == 0:
                self._fail("division by zero")
            x, y = self._f(a), self._f(b)
            if both_int:
                return self._int(a // b if op == '//' else a % b, lambda: x // y)
            return self._flt(x // y if op == '//' else x % y)
        x, y = self._f(a), self._f(b)
        if both_int:
            return self._int(a + b if op == '+' else a - b if op == '-' else a * b,
                             lambda: x + y if op == '+' else x - y if op == '-' else x * y)
        return self._flt(x + y if op == '+' else x - y if op == '-' else x * y)

    def _level(self, sub, ops):
        v = sub()
        while True:
            self._skip()
            for op in ops:
                if self._peek(op) and not (op == '*' and self._peek('**')) \
                        and not (op == '/' and self._peek('//')):
                    self.i += len(op)
                    v = self._binop(op, v, sub())
                    break
            else:
                return v

    def _term(self):
        return self._level(self._unary, ('//', '/', '%', '*'))

    def _arith(self):
        return self._level(self._term, ('+', '-'))

    def _shift(self):
        return self._level(self._arith, ('<<', '>>'))

    def _band(self):
        return self._level(self._shift, ('&',))

    def _bxor(self):
        return self._level(self._band, ('^',))

    def _expr(self):
        return self._level(self._bxor, ('|',))

    def parse(self):
        v = self._expr()
        self._skip()
        if self.i != self.n:
            self._fail("unexpected text")
        return v


class IEEE754Converter:
    """10 進表記 → IEEE-754 binary128 のビットパターン（`!Q` と `.float`）。

    Python に型が無いので Decimal で組む。inf / nan / -0.0 まで caxx.c（strtoflt128）と同じ。
    """

    @staticmethod
    def decimal_to_ieee754_128bit_hex(a):
        """binary128 のビットパターンを 16 進 32 桁で返す（Decimal の精度は 60 桁）。"""
        with localcontext() as _ctx:
            _ctx.prec = 60
            return IEEE754Converter._decimal_to_ieee754_128bit_hex_impl(a)

    @staticmethod
    def _decimal_to_ieee754_128bit_hex_impl(a):
        """符号・指数・仮数を組む。正規化は 1000 回まで、溢れは無限、下溢れは非正規化数、偶数丸め。"""
        BIAS = 16383
        SIG = 112
        EMAX = (1 << 15) - 1
        d = Decimal({'inf': 'Infinity', '-inf': '-Infinity', 'nan': 'NaN'}.get(a, a))
        if d.is_nan():
            sign, exponent, fraction = 0, EMAX, 1 << (SIG - 1)
        elif d.is_infinite():
            sign, exponent, fraction = int(d.is_signed()), EMAX, 0
        elif d == 0:
            sign, exponent, fraction = int(d.is_signed()), 0, 0
        else:
            sign = 0 if d >= 0 else 1
            d = abs(d)
            two = Decimal(2)
            exp_unbiased = int(d.adjusted() * math.log2(10))
            normalized = d / two ** exp_unbiased
            iters = 0

            def step():
                nonlocal iters
                iters += 1
                if iters > 1000:
                    raise ValueError(
                        "decimal_to_ieee754_128bit_hex: failed to normalize "
                        f"{d!r} (exponent estimate did not converge)")
            while normalized >= 2:
                exp_unbiased += 1
                normalized /= 2
                step()
            while normalized < 1:
                exp_unbiased -= 1
                normalized *= 2
                step()
            biased_exp = exp_unbiased + BIAS
            if biased_exp >= EMAX:
                return f"0x{(sign << 127) | (EMAX << SIG):032X}"
            if biased_exp <= 0:
                exponent = 0
                fraction = int((d / two ** (1 - BIAS - SIG)).to_integral_value(rounding=ROUND_HALF_EVEN))
                if fraction >= (1 << SIG):
                    exponent, fraction = 1, 0
            else:
                exponent = biased_exp
                fraction = int(((normalized - 1) * two ** SIG).to_integral_value(rounding=ROUND_HALF_EVEN))
                if fraction >= (1 << SIG):
                    exponent, fraction = exponent + 1, 0
            fraction &= (1 << SIG) - 1
        return f"0x{(sign << 127) | (exponent << SIG) | fraction:032X}"

    @staticmethod
    def decimal_eval_expr(text):
        """`!Q` と `qad{...}` の式を binary128 で評価してビットパターンを返す（不可は ValueError）。

        caxx.c の f128_eval_text() と同じ。数は 4 倍精度へ正しく丸め、`+ - * /` ごとに丸める。
        括弧・単項の `+ -`・数だけを読み、閉じ括弧は省ける。0 除算・有限でない結果・
        読めない後続は評価できない。
        """
        r = _F128Eval(text).run()
        if r is None:
            raise ValueError("cannot evaluate as a 128-bit expression")
        return r


class _F128Eval:
    """decimal_eval_expr() の本体（caxx.c の f128_*_fn() を写す）。

    値は (Fraction, 負のゼロか)（4 倍精度に丸めた値）か、inf / nan の float。
    """

    _P = 113
    _EMIN = -16382
    _EMAX = 16383
    _NUM_RE = re.compile(r'[0-9]*\.?[0-9]*')

    def __init__(self, text):
        self.s = text + chr(0)

    @classmethod
    def _round(cls, q):
        """正の有理数 q を 4 倍精度へ偶数丸めする。溢れたら inf。"""
        e = q.numerator.bit_length() - q.denominator.bit_length()
        if Fraction(2) ** e > q:
            e -= 1
        quantum = Fraction(2) ** (max(e, cls._EMIN) - (cls._P - 1))
        m, rem = divmod(q, quantum)
        m = int(m)
        if rem * 2 > quantum or (rem * 2 == quantum and m & 1):
            m += 1
        r = m * quantum
        return float('inf') if r >= Fraction(2) ** (cls._EMAX + 1) else r

    @classmethod
    def _make(cls, q, neg_zero=False):
        """有理数を 4 倍精度の値に（0 に丸まった値も符号は元のまま。-1e-5000 は -0）。"""
        if q == 0:
            return (Fraction(0), neg_zero)
        if q > 0:
            r = cls._round(q)
            return r if isinstance(r, float) else (r, False)
        r = cls._round(-q)
        return -r if isinstance(r, float) else (-r, r == 0)

    @staticmethod
    def _rep(v):
        """特別な値との演算用に、有限の値を符号つきの 0 か ±1 の float にする。"""
        if isinstance(v, float):
            return v
        q, nz = v
        if q == 0:
            return -0.0 if nz else 0.0
        return 1.0 if q > 0 else -1.0

    def _op(self, op, a, b):
        """IEEE の規則で 1 回の演算をし、4 倍精度へ丸める。"""
        if isinstance(a, float) or isinstance(b, float):
            x, y = self._rep(a), self._rep(b)
            r = x + y if op == '+' else x - y if op == '-' else x * y if op == '*' else x / y
            if math.isinf(r) or math.isnan(r):
                return r
            return (Fraction(0), math.copysign(1.0, r) < 0)
        (p, pz), (q, qz) = a, b
        if op in '+-':
            if op == '-':
                q, qz = -q, not qz
            r = p + q
            if r == 0:
                # 最近接丸めでゼロの和が負になるのは両方が -0 のときだけ。
                return (Fraction(0), p == 0 and q == 0 and pz and qz)
            return self._make(r)
        sign = ((p < 0) or (p == 0 and pz)) != ((q < 0) or (q == 0 and qz))
        r = p * q if op == '*' else p / q
        return (Fraction(0), sign) if r == 0 else self._make(r)

    def _skip(self, i):
        while self.s[i] in ' \t':
            i += 1
        return i

    def _number(self, i):
        """数字と `.` の並び（と指数）の先頭の正しい数を値にする（caxx.c の f128_factor_fn()）。

        綴りの長さに上限は無い。範囲をはるかに外れる値は 10 の累乗を作らずに inf / 0 と決める。
        """
        s = self.s
        buf = []
        while s[i].isdigit() and s[i].isascii() or s[i] == '.':
            buf.append(s[i])
            i += 1
        if s[i] in 'eE':
            buf.append(s[i])
            i += 1
            if s[i] in '+-':
                buf.append(s[i])
                i += 1
            while s[i].isdigit() and s[i].isascii():
                buf.append(s[i])
                i += 1
        b = ''.join(buf)
        m = self._NUM_RE.match(b).group(0)
        if not any(c.isdigit() for c in m):
            return (Fraction(0), False), i
        ip, _, fp = m.partition('.')
        if not (ip + fp).strip('0'):
            return (Fraction(0), False), i
        rest = b[len(m):]
        exp = 0
        em = re.match(r'[eE]([+-]?)([0-9]+)', rest)
        if em:
            ed = em.group(2).lstrip('0') or '0'
            exp = int(ed) if len(ed) <= 9 else 10 ** 10
            if em.group(1) == '-':
                exp = -exp
        # 値は [10**(e10-1), 10**e10)。4 倍精度の範囲（約 1.19e4932 〜 3.2e-4966）の十分外なら決め打つ。
        ips = ip.lstrip('0')
        e10 = len(ips) if ips else -(len(fp) - len(fp.lstrip('0')))
        if e10 + exp > 4940:
            return float('inf'), i
        if e10 + exp < -4970:
            return (Fraction(0), False), i
        # 桁の多い綴りを int にするので、4300 桁の制限をこの間だけ外す。
        _lim = getattr(sys, 'get_int_max_str_digits', None)
        _old = _lim() if _lim else None
        if _lim:
            sys.set_int_max_str_digits(0)
        try:
            q = Fraction(int(ip + fp), 10 ** int(len(fp)))
        finally:
            if _lim:
                sys.set_int_max_str_digits(_old)
        if exp > 0:
            q *= 10 ** exp
        elif exp < 0:
            q /= 10 ** (-exp)
        return self._make(q), i

    def _factor(self, i):
        i = self._skip(i)
        s = self.s
        if s[i] == '(':
            r, i = self._expr(i + 1)
            if r is None:
                return None, i
            i = self._skip(i)
            if s[i] == ')':
                i += 1
            return r, i
        if s[i] == '-':
            r, i = self._factor(i + 1)
            if r is None:
                return None, i
            if isinstance(r, float):
                return -r, i
            return (-r[0], not r[1]) if r[0] == 0 else (-r[0], False), i
        if s[i] == '+':
            return self._factor(i + 1)
        if (s[i].isdigit() and s[i].isascii()) or s[i] == '.':
            return self._number(i)
        return None, i

    def _term(self, i):
        r, i = self._factor(i)
        if r is None:
            return None, i
        while True:
            p = self._skip(i)
            c = self.s[p]
            if c != '*' and c != '/':
                break
            r2, j = self._factor(p + 1)
            if r2 is None:
                break
            if c == '/':
                if not isinstance(r2, float) and r2[0] == 0:
                    return None, i
                if isinstance(r2, float) and r2 == 0:
                    return None, i
            r = self._op(c, r, r2)
            i = j
        return r, i

    def _expr(self, i):
        i = self._skip(i)
        r, i = self._term(i)
        if r is None:
            return None, i
        while True:
            p = self._skip(i)
            c = self.s[p]
            if c != '+' and c != '-':
                break
            r2, j = self._term(p + 1)
            if r2 is None:
                break
            r = self._op(c, r, r2)
            i = j
        return r, i

    def run(self):
        """式全体を評価し、16 進 32 桁を返す。評価できなければ None。"""
        try:
            r, i = self._expr(0)
        except RecursionError:
            return None
        if r is None:
            return None
        if self.s[self._skip(i)] != chr(0):
            return None
        if isinstance(r, float):
            return None
        q, nz = r
        return _f128_bits_hex(q, nz)


def _f128_bits_hex(q, neg_zero):
    """4 倍精度で表せる有理数をビットパターンの 16 進 32 桁に。"""
    if q == 0:
        return ('8' if neg_zero else '0') + '0' * 31
    sign = 1 if q < 0 else 0
    q = abs(q)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if Fraction(2) ** e > q:
        e -= 1
    if e < _F128Eval._EMIN:
        exp_field = 0
        frac = int(q / Fraction(2) ** (_F128Eval._EMIN - 112))
    else:
        exp_field = e + 16383
        frac = int(q / Fraction(2) ** (e - 112)) - (1 << 112)
    bits = (sign << 127) | (exp_field << 112) | frac
    return '%032x' % bits


_VARNAME_RE = re.compile(r'[a-z][a-z0-9_]*')


class VariableManager:
    """パターン変数の束縛を読み書きする。

    変数は小文字で始まり小文字・数字・`_` が続く綴り。そうでないものは読めば
    VAR_UNDEF、書けば捨てる。束縛はパターン行ごとに消える。
    """

    def __init__(self, state):
        self.state = state

    @staticmethod
    def _index(s):
        """変数名を正規の鍵（小文字）に。変数名でなければ None（ASCII だけを見る）。"""
        if not s or not s.isascii():
            return None
        u = s.lower()
        return u if _VARNAME_RE.fullmatch(u) else None

    def get(self, s):
        """変数の値（未束縛・名前でないなら VAR_UNDEF）。"""
        i = self._index(s)
        return VAR_UNDEF if i is None else self.state.vars.get(i, VAR_UNDEF)

    def is_undef(self, s):
        """その変数が未定義ラベル由来の値を持っているか。"""
        i = self._index(s)
        return False if i is None else self.state.vars_undef.get(i, False)

    def put(self, s, v):
        """変数に値を束縛する（未定義由来の印は付けない）。"""
        self.put_tagged(s, v, False)

    def put_tagged(self, s, v, is_undef):
        """変数に値と「未定義由来か」の印を束縛する。整数で表せる値は int で持つ（caxx.c とそろえる）。"""
        c = self._index(s)
        if c is None:
            return
        st = self.state
        st.varnames.add(c)
        st.vars_sub.pop(c, None)
        if isinstance(v, Decimal):
            st.vars[c] = int(v) if v.is_finite() and v == v.to_integral_value() else float(v)
        elif isinstance(v, float) and not v.is_integer():
            st.vars[c] = v
        else:
            try:
                st.vars[c] = int(v)
            except (OverflowError, ValueError):
                st.vars[c] = v
        st.vars_undef[c] = bool(is_undef)
        if st.exp_typ == 'f':
            st.vars_float[c] = True
        else:
            st.vars_float.pop(c, None)

    def is_float(self, s):
        """浮動小数点モードで書かれた変数か（caxx.c の PatVar.is_float）。"""
        i = self._index(s)
        return i is not None and self.state.vars_float.get(i, False)


class LabelManager:
    """ラベルの定義と参照（パスと照合の状況で答えを変える。-o では参照を ElfState に積む）。"""

    def __init__(self, state):
        self.state = state

    def _section_relative_offset(self, name, word_pc):
        """絶対のワード番地を、そのセクション先頭からの位置に直す（範囲外なら None）。

        開き直した範囲を順に累積する。範囲の終わりちょうども入れる（caxx.c の addr_to_word_offset()）。
        """
        cum = 0
        for rn, rs, rl in self.state.section_ranges:
            if rn != name:
                continue
            if rs <= word_pc <= rs + rl:
                return cum + (word_pc - rs)
            cum += rl
        entry = self.state.sections.get(name)
        if entry:
            entry_pc = entry[2]
            if word_pc >= entry_pc:
                return cum + (word_pc - entry_pc)
        return None

    def get_section(self, k):
        """ラベルが属するセクション名。未定義なら UNDEF を返して印を立てる。"""
        try:
            return self.state.labels[k][1]
        except (KeyError, IndexError):
            self.state.error_undefined_label = True
            return UNDEF

    def get_value(self, k):
        """ラベルの値を読む。caxx.c の label_get_value() と同じ。

        未定義のときは、パス1で前回の値があればそれ、最初の反復なら現在の PC、
        長さだけ見る区間なら 0、それ以外は UNDEF（報告してよいパスなら診断。
        `.textmode` の `!L` の中は出さない）。-o の追跡中は参照を ElfState に積む
        （`.equ` は型付きのときだけ）。未定義を含む `.equ` はセクション相対に直さない。
        """
        st = self.state
        rx = st.relax
        try:
            ent = st.labels[k]
            v = ent[0]
        except (KeyError, IndexError):
            if rx.pas == 1 and k in rx.relax_prev_values:
                return rx.relax_prev_values[k]
            if rx.pas == 1 and rx.relax_optimistic:
                st.error_undefined_label = True
                return st.pc
            if rx.pass1_size_mode:
                return 0
            st.error_undefined_label = True
            if st.should_report_errors() and not st._textmode_lcap:
                # 位置はソースを読んでいるときだけ付ける（パターンファイルの ELF 宣言の式などで
                # `[:0]` にしない。caxx.c の label_get_value()、Faxx の label-value と同じ）。
                loc = f"  [{st.current_file}:{st.ln}]" if st.current_file else ''
                st.diag(f" error - Label undefined: '{k}'{loc}", set_error=True)
            return UNDEF
        sec = ent[1]
        if st._equ_sections_touched is not None:
            st._equ_sections_touched.add(sec)
            adj = None if (_undef(v) or not _sectioned(st)) else self._section_relative_offset(sec, v)
            if adj is not None:
                v = adj
        elif ((st._in_binary_list or st._sec_frame) and sec == st.current_section
                and _sectioned(st)):
            adj = None if _undef(v) else self._section_relative_offset(sec, v)
            if adj is not None:
                v = adj
        is_equ = ent[2]
        equ_has_reloc = is_equ and _lbl_rtype(ent) is not None
        e = st.elf
        if e.tracking and not st.error_undefined_label and (not is_equ or equ_has_reloc):
            cv = e.capturing_var
            if cv is not None:
                if cv not in e.var_to_label:
                    e.var_to_label[cv] = (k, v)
                else:
                    e.var_to_label[cv] = _elf_v2l_second(st, e.var_to_label[cv], k, v)
            elif e.current_word_idx >= 0:
                e.label_refs_seen.append((k, v, e.current_word_idx))
        return v

    def _report_definition_error(self, key, msg):
        """ラベル定義のエラーを、同じ原因について 1 回だけ出す（パス1と2で同じ行を通る）。"""
        self.state.had_error = True
        if key in self.state.reported_label_errors:
            return
        self.state.reported_label_errors.add(key)
        self.state.diag(f" error - {msg}  [{self.state.current_file or ''}:{self.state.ln}]",
                        set_error=True, force=True)

    def put_value(self, k, v, s, is_equ=False, reloc_type=None):
        """ラベルを定義する（できたかを返す）。

        弾くのは二重定義（インポートの上書きは可）・パス1に無くパス2で現れた名前・
        パターンファイルのシンボルとの衝突。型が無ければ前の定義の型を引き継ぐ。
        """
        st = self.state
        old = st.labels.get(k)
        if st.relax.pas in (0, 1):
            if old is not None and not old[3]:
                self._report_definition_error(('dup', k), f"label '{k}' is already defined.")
                return False
        elif st.relax.pas == 2 and k not in st.labels:
            self._report_definition_error(('pass1', k), f"label '{k}' not defined in pass 1.")
            return False
        if StringUtils.upper(k) in st.patsymbols:
            self._report_definition_error(('patsym', k), f"'{k}' is a pattern file symbol.")
            return False
        entry = [v, s, is_equ, False]
        if reloc_type is None and old is not None:
            reloc_type = _lbl_rtype(old)
        if reloc_type is not None:
            entry.append(reloc_type)
        st.labels[k] = entry
        return True

    def printlabels(self):
        """ラベル表を標準エラーへ並べる（プロンプトモードの `?`）。"""
        result = {}
        for key, (num, section, *_rest) in self.state.labels.items():
            if num == UNDEF:
                num_str = "UNDEF"
            elif isinstance(num, float):
                num_str = repr(num)
            else:
                try:
                    num_str = hex(int(num))
                except (TypeError, ValueError, OverflowError):
                    num_str = repr(num)
            result[key] = (num_str, section)
        for k, v in sorted(result.items()):
            print(f"  {k:40s}  {v[0]}  ({v[1]})", file=sys.stderr)


class SymbolManager:
    """パターンファイルが定義したシンボルを引く（名前は大文字で正規化）。"""

    def __init__(self, state):
        self.state = state

    def get(self, w):
        """シンボルの値。無ければ空文字。"""
        return self.state.symbols.get(StringUtils.upper(w), "")


def _enum_name_at(s, idx, names, fold=False):
    """その位置の名前を最長一致で読む（語の途中では一致しない）。返り値は (番号, 次の位置) か (-1, idx)。

    fold なら names を大文字にして比べ、文字列でない項目は飛ばす（`!Y` の集合）。
    """
    best = -1
    best_end = idx
    for k, nm in enumerate(names):
        if fold:
            if not isinstance(nm, str):
                continue
            nm = StringUtils.upper(nm)
        n = len(nm)
        if n <= best_end - idx or StringUtils.upper(s[idx:idx + n]) != nm:
            continue
        e = idx + n
        if e < len(s) and s[e] in _WORD_CHARS:
            continue
        best = k
        best_end = e
    return best, best_end


def _symset_item_at(s, idx, items):
    """`!Y` の集合の項目名を最長一致で読む（`A,AX,AL` で `al` は `AL`）。"""
    return _enum_name_at(s, idx, items, True)


# 文字定数のエスケープ（4 文字の綴り → 値）。
_CHAR_ESC = {"'\\t'": 0x09, "'\\''": 0x27, "'\\\\'": 0x5c, "'\\n'": 0x0a, "'\\0'": 0x00,
             "'\\r'": 0x0d, "'\\a'": 0x07, "'\\b'": 0x08, "'\\f'": 0x0c, "'\\v'": 0x0b}
# `flt{}` / `dbl{}` の nan / inf / -inf と struct の書式。
_FLT_BRACE = {'dbl': ({'nan': 0x7ff8000000000000, 'inf': 0x7ff0000000000000,
                       '-inf': 0xfff0000000000000}, '>d', 64),
              'flt': ({'nan': 0x7fc00000, 'inf': 0x7f800000, '-inf': 0xff800000}, '>f', 32)}
_BRACE_KWS = ('qad', 'dbl', 'flt', 'enflt', 'endbl')


class ExpressionEvaluator:
    """式評価器。優先順位ごとに 1 メソッドの再帰下降で、どの層も同じ式を同じ値にする。

    どれも (値, 次の位置) を返す。使える項の違いは state.expcaps だけで表す。
    state.exp_typ が 'f' なら浮動小数点で計算する。優先順位（緩いものが外側）:
      term11 ?:   term10 ||   term9 &&   term8 （素通し）  term7 <= < >= > == !=
      term6 '（符号拡張）  term5 ^   term4 |   term3 &   term2 << >>   term1 + -
      term0 * / // %   term0_0 **   factor 単項 - ~ @・`*(x,y)`・`!!!` `!!!!` `!!#`   factor1 項
    """

    def __init__(self, state, var_manager, label_manager, symbol_manager, parser):
        self.state = state
        self.var_manager = var_manager
        self.label_manager = label_manager
        self.symbol_manager = symbol_manager
        self.parser = parser

    def factor(self, s, idx):
        """factor の入り口。入れ子を数え _EXPR_MAX_DEPTH で打ち切る（caxx.c の expr_factor と同じ）。"""
        st = self.state
        if st.expr_depth >= _EXPR_MAX_DEPTH:
            if st.should_report_errors():
                st.diag(" error - expression nesting too deep.", set_error=True)
            return 0, idx
        st.expr_depth += 1
        try:
            return self._factor_impl(s, idx)
        finally:
            st.expr_depth -= 1

    def _factor_impl(self, s, idx):
        """単項演算子・`*(x,y)`・VLIW の `!!!`（命令の数）・`!!!!`（ストップビット）・`!!#`
        （命令のバンドルの中の番号）・`!!@`（並べ替えた後の位置）。残りは factor1。

        factor1 が進めなければ expr_missing を立て、区切り文字でもなければ警告する。
        """
        st = self.state
        idx = StringUtils.skipspc(s, idx)
        c = s[idx] if idx < len(s) else ''
        x = 0
        if s.startswith('!!!!', idx) and st.expcaps.vliw:
            x = st.vliw.stop
            idx += 4
        elif s[idx:idx + 3] in ('!!!', '!!#', '!!@') and st.expcaps.vliw and s[idx + 3:idx + 4] == '(':
            # `!!!(n)`・`!!#(n)`・`!!@(n)`: 段 n の命令の数・番号・並べ替えた後の位置。
            what = {'!': 'cnt', '#': 'slot', '@': 'pos'}[s[idx + 2]]
            n, idx = self.expression_pat(s, idx + 4)
            if idx < len(s) and s[idx] == ')':
                idx += 1
            else:
                st.diag(f" error - '{_VLIW_LEVEL_TEXT[what]}(': missing ')'.", set_error=True)
            n = 0 if _undef(n) else int(n)
            if not 0 <= n <= 255:
                st.diag(f" error - VLIW: the level of '{_VLIW_LEVEL_TEXT[what]}({n})' must be 0 to 255.",
                        set_error=True)
                x = 0
            else:
                x = st.vliw.level_value(what, n)
        elif s.startswith('!!!', idx) and st.expcaps.vliw:
            x = st.vliw.cnt
            idx += 3
        elif s.startswith('!!#', idx) and st.expcaps.vliw:
            x = st.vliw.slot
            idx += 3
        elif s.startswith('!!@', idx) and st.expcaps.vliw:
            # 並べ替えた後の位置（並べ方が決まるまでは書いた順の番号。決まれば組み直す）。
            x = st.vliw.pos
            st.vliw.pos_used = True
            idx += 3
        elif c == '-':
            x, idx = self.factor(s, idx + 1)
            if _undef(x):
                pass
            elif st.exp_typ == 'f' and type(x) is int and x == 0:
                x = -0.0        # 浮動小数点の文脈の 0 は 0.0（caxx.c と同じビット）
            else:
                x = -x
        elif c == '~':
            x, idx = self.factor(s, idx + 1)
            try:
                x = x if _undef(x) else ~int(x)
            except (OverflowError, ValueError):
                st.diag(" error - cannot apply bitwise NOT (~) to non-finite float value.", set_error=True)
                x = 0
        elif c == '@':
            x, idx = self.factor(s, idx + 1)
            x = x if _undef(x) else op_msb(x)
        elif c == '*':
            if s[idx + 1:idx + 2] != '(':
                st.diag(" error - expected '(' after '*' in *(expr,expr) expression.", set_error=True)
                idx += 1
            else:
                x, idx = self.expression(s, idx + 2)
                if s[idx:idx + 1] != ',':
                    st.diag(" error - missing ',' in *(expr, expr) expression.", set_error=True)
                    x = 0
                else:
                    x2, idx = self.expression(s, idx + 1)
                    if s[idx:idx + 1] != ')':
                        st.diag(" error - missing ')' in *(expr, expr) expression.", set_error=True)
                        x = 0
                    else:
                        idx += 1
                        if _undef(x) or _undef(x2):
                            x = UNDEF
                        else:
                            x, err = op_byte(x, x2)
                            if err:
                                st.diag(f" error - {err}.", set_error=True)
        else:
            prev_idx = idx
            x, idx = self.factor1(s, idx)
            if idx == prev_idx:
                st.expr_missing = True
                if (idx < len(s) and s[idx] not in (chr(0), ',', ')', ']', CB, ' ', '\t')
                        and not st._in_match_attempt and st.should_report_errors()):
                    st.diag(f" warning - unrecognized token at position {idx} in expression: "
                            f"{s[idx:idx + 8]!r} (treated as 0)", set_error=False)
        return x, StringUtils.skipspc(s, idx)

    def xeval(self, x):
        """flt{} / dbl{} / qad{} の中身を _XevalParser で読む（int か float、不可は ValueError）。

        `:ラベル` は 256 ビットの符号付き（caxx.c の xeval_primary()）。未定義は印を立てて 0。
        """
        st = self.state

        def label(name):
            try:
                val = st.labels[name][0]
                if _is_undef_derived(val):
                    raise ValueError
                v = int(val) & ((1 << 256) - 1)
            except (KeyError, IndexError, TypeError, ValueError, OverflowError):
                st.error_undefined_label = True
                return 0
            return v - (1 << 256) if v >> 255 else v

        return _XevalParser(x, label, st.lwordchars).parse()

    def _sec_rel_pc(self, raw):
        """binary_list・照合・`.equ` の中ではセクション相対に直した位置。"""
        st = self.state
        if ((st._in_binary_list or st._sec_frame or st._equ_sections_touched is not None)
                and _sectioned(st)):
            adj = self.label_manager._section_relative_offset(st.current_section, raw)
            return raw if adj is None else adj
        return raw

    def loc_counter_value(self):
        """`$$` の値（binary_list の中では命令の先頭）。caxx.c の loc_counter_value() と同じ。"""
        st = self.state
        return self._sec_rel_pc(st.pc_instr_start if st._in_binary_list else st.pc)

    def _mini_global_value(self, name, s, idx):
        """パターンファイルの式の `.global(名前)`（`.global(名前)[添字]`）でミニ言語のグローバルを読む。

        内部の綴りは `#<名前`。返り値は (値, 次の位置)。数ならその値、配列なら `[添字]` の要素（範囲外は 0、
        ミニ言語の `a[i]` と同じ）。文字列と、添字の無い配列はエラーで 0。caxx.c の mini_global_factor() と同じ。
        """
        if name not in self.state.mini_globals:
            self.state.diag(f" error - '.global({name})': no .let global named '{name}'.", set_error=True)
            return 0, idx
        return self._mini_value_at(f'.global({name})', self.state.mini_globals[name], s, idx)

    def _mini_value_at(self, label, v, s, idx):
        """`.global(名前)` の値 v を読む（配列なら s[idx] からの `[添字]` の要素）。label は診断の綴り。"""
        st = self.state
        if isinstance(v, list):
            if not (idx < len(s) and s[idx] == '['):
                st.diag(f" error - '{label}' is an array global; write '{label}[index]'.", set_error=True)
                return 0, idx
            iv, idx = self.expression_pat(s, idx + 1)
            if idx < len(s) and s[idx] == ']':
                idx += 1
            else:
                st.diag(f" error - '{label}[': missing ']'.", set_error=True)
            k = int(iv)
            v = v[k] if 0 <= k < len(v) else 0
            if isinstance(v, list):
                st.diag(f" error - '{label}' is an array global; write '{label}[index]'.", set_error=True)
                return 0, idx
        if isinstance(v, int):
            # ミニ言語は 256 ビットの符号なしの表現で持つので、式へは符号付きで渡す（-2 が
            # 2**256-2 として読まれ、`#n<0` が偽になっていた）。caxx.c・Faxx と同じ。
            return _mini_signed(v), idx
        st.diag(f" error - '{label}' is a string and has no numeric value.", set_error=True)
        return 0, idx

    def _mini_ahead_value(self, s, idx):
        """パターンファイルの式の `.global(名前, k)` の値と次の位置（idx は内部の綴り `#>(k)名前` の `>` の次）。"""
        v, label, idx = self.mini_ahead_ref(s, idx)
        return (0, idx) if v is None else self._mini_value_at(label, v, s, idx)

    def mini_ahead_ref(self, s, idx):
        """`.global(名前, k)`: グローバル 名前 の、k 行あとの行を組んだ直後の値（_LookAhead.value()。前のパスの値）。

        返り値は (値か None, 診断の綴り, 次の位置)。caxx.c の mini_ahead_ref() と同じ。
        """
        st = self.state
        k = 1
        if idx < len(s) and s[idx] == '(':
            kv, idx = self.expression_pat(s, idx + 1)
            if idx < len(s) and s[idx] == ')':
                idx += 1
            else:
                st.diag(" error - '.global': missing ')'.", set_error=True)
            k = 0 if _undef(kv) else int(kv)
        h = idx
        _t, idx = self.parser.get_symbol_word(s, idx)
        name = s[h:idx]
        if name not in st.mini_globals:
            st.diag(f" error - '.global({name})': no .let global named '{name}'.", set_error=True)
            return None, '', idx
        if k < 1:
            st.diag(f" error - '.global({name}, {k})': the number of lines ahead must be 1 or more.", set_error=True)
            return None, '', idx
        v = st.lookahead.value(name, k)
        if v is None:
            # 値が無ければ（最初の反復、後ろに行が無い）、いまの値と同じ種類の空の値（数なら 0）。
            cur = st.mini_globals[name]
            v = [] if isinstance(cur, list) else b'' if isinstance(cur, bytes) else 0
        return v, f'.global({name}, {k})', idx

    def _brace_inner_int(self, t):
        """enflt{} / endbl{} の中身を整数モードで読む。返り値は (値, 未定義を含んだか)。"""
        st = self.state
        outer = st.error_undefined_label
        st.error_undefined_label = False
        prev_typ = st.exp_typ
        st.exp_typ = 'i'
        try:
            v, _ = self.expression(t + chr(0), 0)
        finally:
            st.exp_typ = prev_typ
        inner = st.error_undefined_label
        st.error_undefined_label = outer or inner
        return v, inner

    def _qad_value(self, t):
        """qad{} の中身を binary128 のビットにする（だめなら倍精度の評価を %.17g で）。"""
        st = self.state
        if t in ('nan', 'inf', '-inf'):
            return int(IEEE754Converter.decimal_to_ieee754_128bit_hex(t), 16)
        try:
            h = IEEE754Converter.decimal_eval_expr(t)
        except (ValueError, ZeroDivisionError):
            try:
                v = self.xeval(t)
            except (ValueError, TypeError, OverflowError, ZeroDivisionError):
                st.diag(f" error - qad{{}}: cannot evaluate expression '{t}'; using 0.", set_error=True)
                h = '0' * 32
            else:
                fv = _float_of(v)
                h = (IEEE754Converter.decimal_to_ieee754_128bit_hex(_g17(fv))
                     if math.isfinite(fv) else '7fff' + '0' * 28)
        if (int(h, 16) >> 112) & 0x7fff == 0x7fff:
            st.diag(f" error - qad{{}}: cannot evaluate expression '{t}'; using 0.", set_error=True)
            h = '0' * 32
        return int(h, 16)

    def factor1(self, s, idx):
        """項を 1 個読む（数・文字定数・ラベル・`#シンボル`・変数・`$$` `$.`・括弧・`:=`・
        配列の添字・`.enum` など）。どれでもなければ位置を動かさず 0。
        """
        st = self.state
        x = 0
        idx = StringUtils.skipspc(s, idx)
        n = len(s)
        if idx >= n:
            return x, idx

        enum_hit = None
        if st.enum_bindings is not None:
            enames, evals = st.enum_bindings
            ek, eend = _enum_name_at(s, idx, enames)
            if ek >= 0:
                enum_hit = (evals[ek], eend)
        kw = next((k for k in _BRACE_KWS if s.startswith(k, idx)
                   and (j := StringUtils.skipspc(s, idx + len(k))) < n and s[j] == '{'), None)

        if s[idx] == '(':
            x, idx = self.expression(s, idx + 1)
            if idx < n and s[idx] == ')':
                idx += 1
            else:
                st.diag(" error - missing closing ')' in expression.", set_error=True)
        elif s[idx:idx + 4] in _CHAR_ESC:
            x = _CHAR_ESC[s[idx:idx + 4]]
            idx += 4
        elif (hexlit := StringUtils.parse_hex_char_literal(s, idx))[0]:
            x, idx = hexlit[1], hexlit[2]
        elif (idx + 3 <= n and s[idx] == '\'' and s[idx + 1] != '\\' and s[idx + 2] == '\''
              and _byte_char(s[idx + 1]) is not None):
            x = _byte_char(s[idx + 1])
            idx += 3
        elif s.startswith('$$', idx):
            idx += 2
            x = self.loc_counter_value()
        elif s.startswith('$.', idx):
            idx += 2
            x = self._sec_rel_pc(st.pc_instr_end)
        elif s[idx] == '#' and s[idx + 1:idx + 2] == '>' and st.expcaps.patvars:
            x, idx = self._mini_ahead_value(s, idx + 2)
        elif s[idx] == '#' and s[idx + 1:idx + 2] == '<' and st.expcaps.patvars:
            _hs = idx + 2
            _t, idx = self.parser.get_symbol_word(s, _hs)
            x, idx = self._mini_global_value(s[_hs:idx], s, idx)
        elif s[idx] == '#':
            _hs = idx + 1
            t, idx = self.parser.get_symbol_word(s, idx + 1)
            arr = st.arrsymbols.get(t)
            _gn = s[_hs:idx]
            if arr is not None and idx < n and s[idx] == '[':
                iv, idx = self.expression_pat(s, idx + 1)
                if idx < len(s) and s[idx] == ']':
                    idx += 1
                else:
                    st.diag(f" error - '#{t}[': missing ']'.", set_error=True)
                k = int(iv)
                if k < 0 or k >= len(arr):
                    st.diag(f" error - index {k} is out of range for array "
                            f"symbol '{t}' (0..{len(arr) - 1}).", set_error=True)
                elif isinstance(arr[k], str):
                    st.diag(f" error - '#{t}[{k}]' is a string item and "
                            f"has no numeric value.", set_error=True)
                else:
                    x = arr[k]
            else:
                x = self.symbol_manager.get(t)
                if x == "":
                    if st.expcaps.patvars and _gn in st.mini_globals:
                        st.diag(f" error - '#{_gn}': '{_gn}' is a .let global; write '.global({_gn})'.",
                                set_error=True)
                    else:
                        st.diag(f" error - undefined symbol: '#{t}'", set_error=True)
                    x = 0
        elif StringUtils.q(s, '0b', idx):
            idx += 2
            while idx < len(s) and s[idx] in "01":
                x = 2 * x + int(s[idx], 2)
                idx += 1
        elif StringUtils.q(s, '0x', idx):
            idx += 2
            while idx < len(s) and StringUtils.upper(s[idx]) in XDIGIT:
                x = 16 * x + int(s[idx].translate(_ALOWER), 16)
                idx += 1
        elif kw is not None:
            f, t, idx = self.parser.get_curlb(s, idx + len(kw))
            if not f:
                pass
            elif kw == 'qad':
                x = self._qad_value(t)
            elif kw in _FLT_BRACE:
                special, fmt, bits = _FLT_BRACE[kw]
                if t in special:
                    x = special[t]
                else:
                    try:
                        v = float(self.xeval(t))
                        if not math.isfinite(v):
                            raise OverflowError('non-finite')
                        x = int.from_bytes(struct.pack(fmt, v), "big")
                    except (OverflowError, ValueError, TypeError, struct.error, ZeroDivisionError):
                        st.diag(f" error - {kw}{{}}: cannot convert expression to float{bits}; "
                                f"using 0.", set_error=True)
                        x = 0
            else:
                v, inner = self._brace_inner_int(t)
                if inner:
                    st.diag(f" error - {kw}{{}}: expression contains undefined label.", set_error=True)
                    v = 0
                x = (enfloat(v) if kw == 'enflt' else endouble(v))
                x = _float_brace_result(st, x, kw)
        elif s.startswith('not(', idx):
            x, idx = self.expression(s, idx + 4)
            idx = StringUtils.skipspc(s, idx)
            if idx < len(s) and s[idx] == ')':
                idx += 1
            else:
                st.diag(" error - missing closing ')' in not(...) expression.", set_error=True)
            x = 0 if x else 1
        elif st.exp_typ == 'i' and s[idx] in DIGIT:
            fs, idx = self.parser.get_intstr(s, idx)
            x = int(fs)
        elif st.exp_typ == 'f' and self.parser.isfloatstr(s, idx):
            fs, idx = self.parser.get_floatstr(s, idx)
            try:
                x = float(fs) if fs else 0.0
            except ValueError:
                x = 0.0
        elif enum_hit is not None:
            x, idx = enum_hit
        elif st.expcaps.patvars and (vnl := self._patvar_len_at(s, idx)) > 0:
            ch = s[idx:idx + vnl]
            if s[idx + vnl:idx + vnl + 2] == ':=':
                prior = st.error_undefined_label
                st.error_undefined_label = False
                x, idx = self.expression(s, idx + vnl + 2)
                undef = st.error_undefined_label
                st.error_undefined_label = prior or undef
                self.var_manager.put_tagged(ch, x, undef)
            elif ((st.tpl_opvars is not None or st.vliw.opv_cur is not None)
                  and s[idx + vnl:idx + vnl + 1] == '['):
                x, idx = self._tpl_opvar(ch, s, idx + vnl + 1)
            elif ch in st.vars_sub:
                idx += vnl
                if s[idx:idx + 1] == '[':
                    t, idx = self.sub_item(ch, s, idx)
                    x = self.sub_num(ch, t)
                elif st.vars_sub[ch][1]:
                    x = self._patvar_read(ch)
                else:
                    st.diag(f" error - '{ch}' is the list of a '.sub' entry; write '{ch}[index]'.", set_error=True)
            else:
                x = self._patvar_read(ch)
                idx += vnl
        elif s[idx] in st.lwordchars:
            w, idx_new = self.parser.get_label_word(s, idx, eat_colon=False)
            if idx != idx_new:
                idx = idx_new
                x = self.label_manager.get_value(w)
                idx = self._ref_type_suffix(w, s, idx)

        return x, StringUtils.skipspc(s, idx)

    def sub_item(self, ch, s, idx):
        """`変数[添字]`（idx は `[`）: `.sub` の並びの 1 つの綴りと次の位置（範囲の外は '0'）。caxx.c の sub_item() と同じ。"""
        st = self.state
        k, idx = self.expression_pat(s, idx + 1)
        if s[idx:idx + 1] == ']':
            idx += 1
        else:
            st.diag(f" error - '{ch}[': missing ']'.", set_error=True)
        items = [x.strip() for x in _split_top(self.sub_expand(ch)) if x.strip()]
        return items[int(k)] if 0 <= k < len(items) else '0', idx

    def sub_num(self, ch, t):
        """`.sub` の並びの 1 つの綴り t の数。文字列と `.call` は数にならない。"""
        if _SUB_NONNUM.match(t):
            self.state.diag(f" error - '{ch}[index]': {t!r} has no numeric value.", set_error=True)
            return 0
        return self.expression_pat(t, 0)[0]

    def sub_expand(self, s, depth=0):
        """出力の並び s の、`.sub` の並びを受けた変数だけの要素（`r`・`r[0]`）を、その並びの綴りに開く。

        その場に並びを書いたのと同じに出る（文字列・`.call`・-o の参照も）。前の `;` は並びの全部の要素に掛かる。
        caxx.c の sub_expand() と同じ。
        """
        st = self.state
        if not st.vars_sub or depth > PatternMatcher._SUB_MAX_DEPTH:
            return s
        out = []
        for el in _split_top(s.rstrip(chr(0))):
            t = el.strip()
            pre = t[:len(t) - len(t.lstrip(';'))]
            t = t[len(pre):].strip()
            n = PatternMatcher._var_name_at(t, 0)
            if n and t[:n] in st.vars_sub and (n < len(t) or not st.vars_sub[t][1]):
                if n == len(t):
                    r = self.sub_expand(st.vars_sub[t][0], depth + 1)
                elif t[n] == '[' and _sub_index_end(t, n) == len(t) and st.tpl_opvars is None and st.vliw.opv_cur is None:
                    r = self.sub_item(t[:n], t + chr(0), n)[0]
                else:
                    out.append(el)
                    continue
                el = ','.join(pre + x.strip() for x in _split_top(r)) if pre else r
            out.append(el)
        return ','.join(out)

    def _ref_type_suffix(self, w, s, idx):
        """ラベル w の直後の `@型名`（参照ごとのリロケーション型）を読み、次の位置を返す。

        `@` の前後に空白が無く、型名が `-m` の機種の名前表か `.elftype` の名前のときだけ読む。
        パターンが式の変数の直後に `@` を書いていれば（`!a@!b`・`!v@L`）読まない（その `@` は
        パターンの文字。PatternMatcher._at_follows()）。-o の追跡中なら、この文の w への参照の型として覚える。
        caxx.c の ref_type_suffix() と同じ。
        """
        if self.state.ref_sfx_off or s[idx:idx + 1] != '@':
            return idx
        j = idx + 1
        while j < len(s) and s[j] in _WORD_CHARS:
            j += 1
        st = self.state
        rt = _reloc_named(st, elf_machine_table(st), s[idx + 1:j]) if j > idx + 1 else None
        if rt is None:
            return idx
        e = st.elf
        if e.tracking:
            old = e.ref_rtypes.get(w)
            if old is not None and old != rt:
                st.diag(f" error - '{w}' has two relocation types in one statement "
                        f"('@{_reloc_reverse(st, elf_machine_table(st), old)}' and "
                        f"'@{s[idx + 1:j]}').", set_error=True)
            else:
                e.ref_rtypes[w] = rt
        return j

    def _patvar_read(self, ch):
        """パターン変数 ch を読む（浮動小数点の印・未定義ラベルの報告・-o の参照の記録も）。"""
        st = self.state
        x = self.var_manager.get(ch)
        if st.exp_typ != 'f' and self.var_manager.is_float(ch):
            st._expr_read_float_var = True
        if (not st._in_match_attempt and not st.relax.pass1_size_mode
                and st.should_report_errors()
                and (self.var_manager.is_undef(ch) or _is_undef_derived(x))):
            st.error_undefined_label = True
            st.diag(f" error - Label undefined: variable '{ch}' contains undefined value"
                    f"  [{st.current_file}:{st.ln}]", set_error=False)
        self.elf_note_var_ref(ch, x)
        return x

    def _tpl_opvar(self, ch, s, idx):
        """テンプレートの式の `変数[k]`（idx は `[` の次）。束の書いた順 k 番目の命令を組んだ直後の
        変数 ch を、ふつうの変数と同じ規則で読む（caxx.c の expr_tpl_opvar() と同じ）。

        返り値は (値, `]` の次の位置)。k が束の命令の数の外ならエラーで 0。
        """
        st = self.state
        opv = st.tpl_opvars
        k, idx = self.expression_pat(s, idx)
        if idx < len(s) and s[idx] == ']':
            idx += 1
        else:
            st.diag(f" error - '{ch}[': missing ']'.", set_error=True)
        k = int(k)
        if opv is None:
            # 束の中の命令の式: 組んだ命令はその写し、まだ組んでいない命令は 0 にして組み直しの印を立てる
            # （組み直しでは 1 回目の写しを読む）。
            vl = st.vliw
            if not 0 <= k < vl.opv_n:
                st.diag(f" error - VLIW: '{ch}[{k}]' is out of range "
                        f"(the bundle has {vl.opv_n} instruction(s)).", set_error=True)
                return 0, StringUtils.skipspc(s, idx)
            opv = vl.opv_full if vl.opv_full is not None else vl.opv_cur
            if k >= len(opv):
                vl.opv_fwd = True
                return 0, StringUtils.skipspc(s, idx)
        elif not 0 <= k < len(opv):
            st.diag(f" error - VLIW: '{ch}[{k}]' in the template is out of range "
                    f"(the bundle has {len(opv)} instruction(s)).", set_error=True)
            return 0, StringUtils.skipspc(s, idx)
        saved = (st.vars, st.vars_undef, st.vars_float)
        st.vars, st.vars_undef, st.vars_float = opv[k]
        try:
            x = self._patvar_read(ch)
        finally:
            st.vars, st.vars_undef, st.vars_float = saved
        return x, StringUtils.skipspc(s, idx)

    def term0_0(self, s, idx):
        """`**`。caxx.c の expr_term0_0() と同じ。

        浮動小数点モードは _ieee_pow。整数モードは負の指数・1024 を超える指数・
        2**256 を超える結果をエラーで 0 にし、残りの `**` も読み進める。
        """
        x, idx = self.factor(s, idx)
        max_bits = _UNDEF_SANE_CEILING.bit_length() - 1
        while s.startswith('**', idx):
            t, idx = self.factor(s, idx + 2)
            if _undef(x) or _undef(t):
                x = UNDEF
                continue
            if self.state.exp_typ == 'f':
                x = _ieee_pow(x, t)
                continue
            try:
                t_int = int(t)
            except (ValueError, OverflowError):
                t_int = 0
            if t_int < 0:
                self.state.diag(" error - Negative exponent in ** expression; result set to 0.", set_error=True)
                x = 0
                continue
            if t_int > 1024:
                self.state.diag(f" error - Exponent {t_int} exceeds maximum 1024 in ** expression; result set to 0.", set_error=True)
                x = 0
                continue
            if t_int == 0:
                x = 1
                continue
            if t_int == 1:
                continue
            # |x| >= 2 なら結果は少なくとも (ビット数-1)×指数+1 ビット。超えるなら計算しない。
            try:
                base_bits = abs(x).bit_length() if isinstance(x, int) else 1024
            except (TypeError, ValueError, OverflowError):
                base_bits = 1024
            too_big = base_bits >= 2 and (base_bits - 1) * t_int + 1 > max_bits
            if not too_big:
                try:
                    r = x ** t_int
                except OverflowError:
                    self.state.diag(" error - ** result is too large to represent as a float; result set to 0.", set_error=True)
                    x = 0
                    continue
                too_big = isinstance(r, int) and abs(r).bit_length() > max_bits
            if too_big:
                self.state.diag(f" error - ** result would exceed {max_bits} bits "
                                f"(chained exponentiation); result set to 0.", set_error=True)
                x = 0
                continue
            x = int(r) if isinstance(r, float) and r.is_integer() else r
        return x, idx

    def _div0(self):
        """0 で割ったときの値 0（`!Q` の倍精度評価中は報告を先送りする）。"""
        st = self.state
        if st.fdiv0_defer and st.exp_typ == 'f':
            st.fdiv0_seen = True
        else:
            st.diag(" error - Division by 0 error.", set_error=True)
        return 0

    def term0(self, s, idx):
        """`*` `/` `//` `%`。整数の `/` は 0 方向へ切り捨て、`%` は Python と同じ除数の符号。"""
        x, idx = self.term0_0(s, idx)
        while idx < len(s):
            c = s[idx]
            if c == '*' and s[idx + 1:idx + 2] != '*':
                op = '*'
            elif s.startswith('//', idx):
                op = '//'
            elif c in '/%':
                op = c
            else:
                break
            t, idx = self.term0_0(s, idx + len(op))
            if _undef(x) or _undef(t):
                x = UNDEF
            elif op == '*':
                x = x * t
            elif t == 0:
                x = self._div0()
            elif op == '//':
                x //= t
            elif op == '%':
                x = x % t
            elif self.state.exp_typ == 'i' and isinstance(x, int) and isinstance(t, int):
                q = abs(x) // abs(t)
                x = -q if (x < 0) != (t < 0) else q
            else:
                x = x / t
        return x, idx

    def term1(self, s, idx):
        """`+` `-`。"""
        x, idx = self.term0(s, idx)
        while idx < len(s) and s[idx] in '+-':
            op = s[idx]
            t, idx = self.term0(s, idx + 1)
            x = UNDEF if _undef(x) or _undef(t) else (x + t if op == '+' else x - t)
        return x, idx

    def term2(self, s, idx):
        """`<<` `>>`。負と 65536 を超えるシフト量はエラーで 0 にし、残りも読む（caxx.c の expr_term2()）。"""
        x, idx = self.term1(s, idx)
        while s[idx:idx + 2] in ('<<', '>>'):
            op = s[idx:idx + 2]
            t, idx = self.term1(s, idx + 2)
            if _undef(x) or _undef(t):
                x = UNDEF
                continue
            try:
                x = int(x)
                t = int(t)
            except (ValueError, OverflowError):
                x = 0
                break
            if t < 0:
                self.state.diag(f" error - negative shift count ({t}) in {op} expression.", set_error=True)
                x = 0
            elif t > 65536:
                self.state.diag(f" error - shift count {t} exceeds maximum 65536 in {op} expression.", set_error=True)
                x = 0
            else:
                x = x << t if op == '<<' else x >> t
        return x, idx

    def _safe_int(self, v, op_name):
        """ビット演算の前に整数へ落とす。非有限値は報告して 0。"""
        try:
            return int(v)
        except (OverflowError, ValueError):
            if self.state.should_report_errors():
                self.state.diag(f" error - non-finite value {v!r} in bitwise '{op_name}' operation; treated as 0.", set_error=False)
                self.state.had_error = True
            return 0

    def _bit_level(self, s, idx, sub, op, fn, not_doubled):
        """ビット演算 1 段（not_doubled なら `&&` `||` は食べない）。"""
        x, idx = sub(s, idx)
        while idx < len(s) and s[idx] == op and not (not_doubled and s[idx + 1:idx + 2] == op):
            t, idx = sub(s, idx + 1)
            x = UNDEF if _undef(x) or _undef(t) else \
                fn(self._safe_int(x, op), self._safe_int(t, op))
        return x, idx

    def term3(self, s, idx):
        """`&`。"""
        return self._bit_level(s, idx, self.term2, '&', int.__and__, True)

    def term4(self, s, idx):
        """`|`。"""
        return self._bit_level(s, idx, self.term3, '|', int.__or__, True)

    def term5(self, s, idx):
        """`^`。"""
        return self._bit_level(s, idx, self.term4, '^', int.__xor__, False)

    def term6(self, s, idx):
        """`'` — 符号拡張（直後が数字か `(` のときだけ演算子。文字定数の `'` と区別する）。"""
        x, idx = self.term5(s, idx)
        while idx < len(s) and s[idx] == '\'':
            j = StringUtils.skipspc(s, idx + 1)
            if j >= len(s) or (s[j] not in DIGIT and s[j] != '('):
                break
            t, idx = self.term5(s, idx + 1)
            if _undef(x) or _undef(t):
                x = UNDEF
                continue
            x, warn, go = op_sext(x, t)
            if warn:
                self.state.diag(f" warning - {warn}.", set_error=False)
            if not go:
                break
        return x, idx

    _CMP_OPS = (('<=', lambda a, b: a <= b), ('<', lambda a, b: a < b),
                ('>=', lambda a, b: a >= b), ('>', lambda a, b: a > b),
                ('==', lambda a, b: a == b), ('!=', lambda a, b: a != b))

    def term7(self, s, idx):
        """比較 `<=` `<` `>=` `>` `==` `!=`（結果は 1 か 0）。"""
        x, idx = self.term6(s, idx)
        while idx < len(s):
            for op, fn in self._CMP_OPS:
                if s.startswith(op, idx):
                    break
            else:
                break
            t, idx = self.term6(s, idx + len(op))
            x = UNDEF if _undef(x) or _undef(t) else (1 if fn(x, t) else 0)
        return x, idx

    def term8(self, s, idx):
        """空けてある段（caxx.c と段の番号をそろえるため）。"""
        return self.term7(s, idx)

    def term9(self, s, idx):
        """`&&`（1 か 0）。左が偽なら右は評価せずに読み飛ばす（caxx.c の expr_term9()）。"""
        x, idx = self.term8(s, idx)
        while s.startswith('&&', idx):
            if not _undef(x) and not x:
                idx = self._skip_subexpr(s, idx + 2, True)
                x = 0
                continue
            t, idx = self.term8(s, idx + 2)
            x = UNDEF if _undef(x) or _undef(t) else (1 if x and t else 0)
        return x, idx

    def term10(self, s, idx):
        """`||`（1 か 0）。左が真なら右は評価せずに読み飛ばす（caxx.c の expr_term10()）。"""
        x, idx = self.term9(s, idx)
        while s.startswith('||', idx):
            if not _undef(x) and x:
                idx = self._skip_subexpr(s, idx + 2)
                x = 1
                continue
            t, idx = self.term9(s, idx + 2)
            x = UNDEF if _undef(x) or _undef(t) else (1 if x or t else 0)
        return x, idx

    @staticmethod
    def _skip_subexpr(s, idx, stop_at_or=False):
        """括弧の対応を数えて部分式 1 個を読み飛ばした位置。caxx.c の skip_subexpr() と同じ。

        深さ 0 の `?` `,` `;` `:`（`:=` は除く）と対応しない閉じ括弧で止まる。stop_at_or なら
        深さ 0 の `||` でも止まる（`&&` の右の項）。文字定数は一まとまりに飛ばす。
        """
        paren = brack = ob = 0
        n = len(s)
        while idx < n and s[idx] != chr(0):
            c = s[idx]
            if c == "'":
                idx = StringUtils.skip_squote_literal(s, idx)
                continue
            top = paren == 0 and brack == 0 and ob == 0
            if top and stop_at_or and s.startswith('||', idx):
                break
            if c == '(':
                paren += 1
            elif c == ')':
                if paren <= 0:
                    break
                paren -= 1
            elif c == '[':
                brack += 1
            elif c == ']':
                if brack <= 0:
                    break
                brack -= 1
            elif c == OB:
                ob += 1
            elif c == CB:
                if ob <= 0:
                    break
                ob -= 1
            elif top and (c in '?,;' or (c == ':' and s[idx + 1:idx + 2] != '=')):
                break
            idx += 1
        return idx

    @staticmethod
    def _at_colon(s, i):
        """s[i] が三項の `:` か（`:=` は代入）。"""
        return s[i:i + 1] == ':' and s[i + 1:i + 2] != '='

    @classmethod
    def _skip_ternary_expr(cls, s, idx, depth=0):
        """三項演算子の選ばれなかった側を読み飛ばす（深さは _EXPR_MAX_DEPTH まで）。"""
        if depth > _EXPR_MAX_DEPTH:
            return idx
        idx = cls._skip_subexpr(s, idx)
        if s[idx:idx + 1] == '?' and s[idx + 1:idx + 2] != '=':
            idx = StringUtils.skipspc(s, idx + 1)
            idx = StringUtils.skipspc(s, cls._skip_ternary_expr(s, idx, depth + 1))
            if cls._at_colon(s, idx):
                idx = StringUtils.skipspc(s, idx + 1)
                idx = cls._skip_ternary_expr(s, idx, depth + 1)
        return idx

    def term11(self, s, idx):
        """`?:`。選ばれなかった側は評価せずに読み飛ばす（`:=` の副作用を走らせない）。"""
        x, idx = self.term10(s, idx)
        if s[idx:idx + 1] != '?':
            return x, idx
        st = self.state
        if st.expr_depth >= _EXPR_MAX_DEPTH:
            # 深すぎる。両側とも読み飛ばして 0 にする（caxx.c と同じ）。
            if st.should_report_errors():
                st.diag(" error - expression nesting too deep.", set_error=True)
            idx = StringUtils.skipspc(s, self._skip_ternary_expr(s, StringUtils.skipspc(s, idx + 1)))
            if self._at_colon(s, idx):
                idx = self._skip_ternary_expr(s, StringUtils.skipspc(s, idx + 1))
            return 0, idx
        st.expr_depth += 1
        try:
            idx = StringUtils.skipspc(s, idx + 1)
            if x == 0:
                skip_end = self._skip_ternary_expr(s, idx)
                if self._at_colon(s, skip_end):
                    x, idx = self.term11(s, StringUtils.skipspc(s, skip_end + 1))
                else:
                    idx = skip_end
                    x = 0
            else:
                x, idx = self.term11(s, idx)
                idx = StringUtils.skipspc(s, idx)
                if self._at_colon(s, idx):
                    idx = self._skip_ternary_expr(s, StringUtils.skipspc(s, idx + 1))
        finally:
            st.expr_depth -= 1
        return x, idx

    def expression(self, s, idx):
        """式を 1 個評価する。"""
        try:
            return self.term11(s, StringUtils.skipspc(s, idx))
        except RecursionError:
            self.state.diag(" error - expression nesting too deep.", set_error=True)
            return 0, idx

    def _terminate(self, s):
        """末尾に NUL を足して式の終わりを確定させる。"""
        return s if s and s[-1] == chr(0) else s + chr(0)

    def _patvar_len_at(self, s, idx):
        """その位置のパターン変数名の長さ（直後がラベル文字なら変数ではない）。"""
        n = PatternMatcher._var_name_at(s, idx)
        if n == 0 or (idx + n < len(s) and s[idx + n] in self.state.lwordchars):
            return 0
        return n

    def expression_pat(self, s, idx):
        """パターン行の式として評価する（すべての項が使える）。"""
        return self._expression_in(s, idx, CAPS_PAT)

    def expression_caps(self, s, idx, caps):
        """使える項を明示して評価する。"""
        return self._expression_in(s, idx, caps)

    def expression_asm(self, s, idx):
        """アセンブリ行の式として評価する（パターン変数と VLIW 計数は使えない）。"""
        return self._expression_in(s, idx, CAPS_ASM)

    def _expression_in(self, s, idx, caps):
        """使える項を差し替えて評価し、必ず元に戻す。"""
        prev_caps = self.state.expcaps
        self.state.expcaps = caps
        try:
            return self.expression(self._terminate(s), idx)
        finally:
            self.state.expcaps = prev_caps

    def elf_note_var_ref(self, ch, x):
        """-o の追跡中、いまの出力ワードが変数 ch の値を使ったことを記録する（caxx.c の elf_note_var_ref()）。

        binary_list とソースの `.db` などの両方から呼ぶ。ラベル差は最初の足す項の名前で積み、
        項・`.reloc` の型・定数部を ('d', ワード位置) のヒントに添える。
        """
        st = self.state
        e = st.elf
        w = e.current_word_idx
        if not (e.tracking and w >= 0):
            return
        entry = e.var_to_label.get(ch)
        if isinstance(entry, tuple) and len(entry) == 3 and entry[0] == 'D':
            terms, tot = entry[1], entry[2]
            key = next((n for sg, n in terms if sg > 0), terms[0][1])
            e.label_refs_seen.append((key, tot, w))
            cst = 0 if _is_undef_derived(x) else int(x) - int(tot)
            e.insn_reloc_hint.setdefault(
                ('d', w), (terms, st.reloc_constraints.get(ch), cst, st.reloc_masks.get(ch, 0)))
            return
        if isinstance(entry, tuple):
            lname, lval = entry
            e.label_refs_seen.append((lname, lval, w))
            if not _is_undef_derived(x):
                # オペランドの値 − ラベルの値（`pcguess=` が見る）。
                e.insn_reloc_hint.setdefault(('v', w), int(x) - int(lval))
                rt = st.reloc_constraints.get(ch)
                if rt is not None:
                    e.insn_reloc_hint.setdefault(
                        w, (rt, int(x) - int(lval), st.reloc_masks.get(ch, 0),
                            st.reloc_pairs.get(ch, ())))

    def expression_esc(self, s, idx, stopchar):
        """入れ子の外側にある stopchar までを 1 つの式として評価する（`(` `[` `[[` を数える）。"""
        depth = 0
        for k in range(idx, len(s)):
            ch = s[k]
            if not depth and ch == stopchar:
                s = s[:k] + chr(0)
                break
            if ch in '([' or ch == OB:
                depth += 1
            elif (ch in ')]' or ch == CB) and depth:
                depth -= 1
        return self.expression(self._terminate(s), idx)

    def expression_esc_float(self, s, idx, stopchar):
        """expression_esc の浮動小数点版（評価後に必ずモードを戻す）。"""
        prev_typ = self.state.exp_typ
        prev_caps = self.state.expcaps
        self.state.exp_typ = 'f'
        try:
            return self.expression_esc(s, idx, stopchar)
        finally:
            self.state.exp_typ = prev_typ
            self.state.expcaps = prev_caps


class BinaryWriter:
    """出力ワードを「位置 → ワード」の辞書に溜め（`.org` で飛べるため）、`-b` の生バイナリを書く。"""

    def __init__(self, state):
        self.state = state
        self._buffer = {}
        # `.textmode` の -V で標準出力へ出すバイト列（行の終わりに書いて空にする）。
        self.text_bytes = bytearray()

    def _store(self, position, word_val):
        """1 ワードを溜める（ワード幅で切り、負の位置は捨てる）。

        `.textmode` の -V（-v でないパス2）では、-b と同じバイト数とバイト順で
        text_bytes にも積む（caxx.c の outbin_store() と同じ）。
        """
        st = self.state
        if st.bts > 0 and position >= 0:
            val = word_val & ((1 << st.bts) - 1)
            self._buffer[position] = val
            if st.textmode and st.text_output and st.relax.pas == 2 and not st.verbose:
                self.text_bytes += val.to_bytes((st.bts + 7) // 8,
                                                'little' if st.endian == 'little' else 'big')

    def flush(self):
        """溜めたワードを `-b` のファイルへ書く。

        隙間は `.padding` で埋め、各ワードは `.bits` のバイト数とバイト順で並べる。1GB を
        超えたら書かない。-o と併用でリンカのために 0 のまま残した欄があれば警告する。
        """
        st = self.state
        if not st.outfile:
            return
        if st.bts <= 0:
            st.diag(f" error - flush: bts={st.bts} is invalid (<=0); "
                    f"no output written to '{st.outfile}'.", set_error=True)
            return
        if not self._buffer:
            return
        word_bits = st.bts
        bpw = (word_bits + 7) // 8
        nwords = max(self._buffer) + 1
        total_size = nwords * bpw
        if total_size > 1 << 30:
            st.diag(f" error - output size {total_size} bytes exceeds maximum "
                    f"{1 << 30}. Check for incorrect .ORG or address "
                    f"values.", set_error=True, force=True)
            return
        order = 'little' if st.endian == 'little' else 'big'
        pad_val = int(st.padding) & ((1 << word_bits) - 1)
        data = bytearray(pad_val.to_bytes(bpw, order) * nwords if pad_val else total_size)
        for pos, val in self._buffer.items():
            data[pos * bpw:(pos + 1) * bpw] = val.to_bytes(bpw, order)
        try:
            with open(st.outfile, 'wb') as f:
                f.write(data)
        except OSError as e:
            st.diag(f" error - cannot write '{st.outfile}': {e}", set_error=True)
            return
        print(f"raw: wrote {st.outfile} ({len(data)} bytes)", file=sys.stderr)

        if st.elf.objfile:
            rela = elf_machine_table(st)['is_rela']
            zeroed = [r for r in st.elf.relocations
                      if rela or insn_reloc_field_mask(st, r[3]) is not None]
            if zeroed:
                where = ', '.join(f"{r[0]}+0x{r[1]:x}" for r in zeroed[:4])
                if len(zeroed) > 4:
                    where += ', ...'
                st.diag(f" warning - {len(zeroed)} field(s) were left 0 for the"
                        f" linker ({where}); this raw binary is only correct after linking"
                        f" {st.elf.objfile}. Drop -o to have axx fill them in.",
                        set_error=False, force=True)

    def fwrite(self, position, x, prt):
        """1 ワードを溜める。prt が真ならリスティング用に 16 進でも出す。"""
        b = self.state.bts
        if b <= 0:
            return 0
        val = x & ((1 << b) - 1)
        if prt:
            print(f" 0x{val:0{(b + 3) // 4}x}", end='')
        self._store(position, val)
        return 1

    def outbin(self, a, x, listing=True):
        """1 ワードを溜める。listing なら `-v` のパス2か対話モードでリスティングにも出す。"""
        st = self.state
        if st.should_report_errors():
            prt = 1 if listing and ((st.relax.pas == 2 and st.verbose) or st.relax.pas == 0) else 0
            try:
                self.fwrite(a, int(x), prt)
            except (OverflowError, ValueError):
                st.diag(f" error - non-finite value {x!r} cannot be written as binary word.", set_error=True)

    def align_(self, addr):
        """番地を現在の `.align` の倍数まで繰り上げる。"""
        al = self.state.align
        if al <= 0 or addr % al == 0:
            return addr
        return addr + al - addr % al


def _word_occurs(var, src):
    """var が src に語として（前後が英数字でも `_` でもなく）現れるか。"""
    for m in re.finditer(re.escape(var), src):
        b, e = m.start(), m.end()
        if b > 0 and (_aan(src[b - 1]) or src[b - 1] == '_'):
            continue
        if e < len(src) and (_aan(src[e]) or src[e] == '_'):
            continue
        return True
    return False


def _captext_words(txt, lw):
    """捕捉した綴りから、ラベルになりうる語を順に出す。

    数・文字定数・文字列・`$$` `$.`・`#記号` は飛ばす（式は評価しない）。
    """
    n = len(txt)
    i = 0
    while i < n:
        c = txt[i]
        if c in '"\'':
            j = i + 1
            while j < n and txt[j] != c:
                j += 2 if txt[j] == '\\' and j + 1 < n else 1
            i = j + 1
        elif c == '$':
            i += 2 if txt[i + 1:i + 2] in ('$', '.') else 1
        elif c == '#' or c in DIGIT:
            i += 1
            while i < n and (txt[i] in _WORD_CHARS or txt[i] == '.'):
                i += 1
        elif c in lw:
            j = i
            while j < n and txt[j] in lw:
                j += 1
            yield txt[i:j][:511]
            i = j
        else:
            i += 1


def _captext_has_linked_label(st, txt):
    """綴りが、値をリンカが決めるラベル（外部か別セクション）を含むか。

    caxx.c の captext_has_linked_label() と同じ規則である。
    """
    for w in _captext_words(txt, st.lwordchars):
        le = st.labels.get(w)
        if le is None or (le[2] and _lbl_rtype(le) is None):
            continue
        if le[3] or (le[1] and le[1] != st.current_section):
            return True
    return False


def _captext_has_bind(st, txt, weak):
    """綴りが、`.weak`（weak が真）か、`.weak` でない `.global` と宣言したラベルを含むか。caxx.c の captext_has_bind()。"""
    for w in _captext_words(txt, st.lwordchars):
        b = st.decl_binds.get(w, 0)
        if b & 2 if weak else b == 1:
            return True
    return False


def _captext_has_label(st, txt):
    """綴りがラベル（再配置を持たない `.equ` は除く）か未定義の名前を含むか。caxx.c の captext_has_label()。"""
    for w in _captext_words(txt, st.lwordchars):
        le = st.labels.get(w)
        if le is not None:
            if not le[2] or _lbl_rtype(le) is not None:
                return True
        elif StringUtils.upper(w) not in st.symbols:
            return True
    return False


def _check_syms(elems):
    """`.check` の候補の並び（空文字は CHECK_OMIT として 1 度だけ）。"""
    syms = []
    for nm in elems:
        if nm != '':
            syms.append(nm)
        elif CHECK_OMIT not in syms:
            syms.append(CHECK_OMIT)
    return syms


class DirectiveProcessor:
    """パターンファイル側のディレクティブを処理する（どれを呼ぶかは _PAT_DIRECTIVE_HANDLERS）。

    各ハンドラは行の欄 i（6 欄）を受け取り、処理したら True、行をディレクティブとして
    受け付けなかったら False を返す（その行は命令のパターンとして照合にかけられる）。
    ディレクティブは書かれた位置から効く（後のものが前を上書きする）ので順序に依存する。
    """

    def __init__(self, state, expr_eval):
        self.state = state
        self.expr_eval = expr_eval

    def clear_symbol(self, i):
        """`.clear set` — 名前を 1 つ、引数なしなら全部のシンボルを消す。"""
        st = self.state
        if len(i) >= 3 and i[2] != '':
            key = StringUtils.upper(i[2])
            for d in (st.symbols, st.strsymbols, st.arrsymbols):
                d.pop(key, None)
        else:
            st.symbols, st.strsymbols, st.arrsymbols = {}, {}, {}
        st.arrgen += 1
        return True

    # 定数の値欄の評価結果などを覚える（2 度目からは評価も診断も走らない）。
    _const_setsym_cache = {}
    _check_cache = {}
    _elfdecl_cache = {}

    def set_symbol(self, i):
        """`.set` — シンボルを定義する。種類は値欄の見た目で決まる。

        `"..."` 文字列、`[...]` 配列、名前のカンマ並び 集合、集合式 計算された集合、
        裸の名前 コピー（か名前を持つ文字列）、それ以外は数値式。
        """
        st = self.state
        cache = DirectiveProcessor._const_setsym_cache
        if i[1]:
            value_field = i[2]
            key = StringUtils.upper(i[1])
            if _PLAIN_NUM_RE.match(value_field):
                v = cache.get(value_field, _SETSYM_MISS)
                if v is _SETSYM_MISS:
                    v, _idx = self.expr_eval.expression_pat(value_field, 0)
                    if len(cache) >= 65536:
                        cache.clear()
                    cache[value_field] = v
                st.symbols[key] = v
                return True
        elif i[2]:
            key = StringUtils.upper(i[2])
            value_field = ''
        else:
            st.diag(" error - .set directive requires at least a symbol name", set_error=True)
            return False

        if self._setsym_special(key, value_field):
            return True
        v = 0
        if value_field:
            v = cache.get(value_field, _SETSYM_MISS)
            if v is _SETSYM_MISS:
                v, _idx = self.expr_eval.expression_pat(value_field, 0)
                if _CONST_SETSYM_RE.match(value_field):
                    if len(cache) >= 65536:
                        cache.clear()
                    cache[value_field] = v
        st.symbols[key] = v
        return True

    def _setsym_special(self, key, value_field, bump=True):
        """`.set` の値欄が 文字列 `"..."` / 配列 `[...]` / 裸の名前の写し / 集合 なら
        その表に入れて真。数値式なら偽（呼び出し側が評価する）。bump は配列の世代を進めるか。
        """
        st = self.state
        vf = value_field.lstrip(' \t')
        if vf.startswith('"'):
            st.strsymbols[key] = ObjectGenerator._txt_template_inner(vf)
            return True
        if vf.startswith('['):
            st.arrsymbols[key] = arr_items_from_text(self.expr_eval, vf)
            if bump:
                st.arrgen += 1
            return True
        return symbol_copy_from_name(st, key, vf) or symbol_set_from_text(st, key, value_field)

    def bits(self, i):
        """`.bits` — 出力ワードのビット数（1..64）とバイト順を決める。"""
        st = self.state
        wf = ''
        for f in i[1:3]:
            if f == '':
                continue
            fl = f.translate(_ALOWER)
            if fl in ('big', 'little'):
                st.endian = fl
            elif wf == '':
                wf = f
            else:
                st.diag(f" error - .bits: multiple word-width fields given "
                        f"({wf!r} and {f!r}).", set_error=True)
        if wf:
            st.error_undefined_label = False
            st.expr_missing = False
            v, idx = self.expr_eval.expression_pat(wf, 0)
            if (_pat_missing(st, '.bits', wf)
                    or _pat_trailing(st, '.bits', 'the word width', wf, idx)):
                st.error_undefined_label = False
                return True
            ok = not st.error_undefined_label and not _is_undef_derived(v)
            if ok:
                try:
                    nb = int(v)
                except (OverflowError, ValueError, TypeError):
                    ok = False
                else:
                    ok = (nb == v) and 1 <= nb <= 64
            if ok:
                st.bts = nb
            else:
                st.diag(f" error - .bits: word width must be an integer in "
                        f"1..64, got {wf!r}.", set_error=True)
            st.error_undefined_label = False
        return True

    def paddingp(self, i):
        """`.padding` — 隙間を埋める値。"""
        f = i[2] if len(i) >= 3 and i[2] != '' else i[1] if len(i) >= 2 and i[1] != '' else ''
        v = self.expr_eval.expression_pat(f, 0)[0] if f else 0
        try:
            self.state.padding = int(v)
        except (OverflowError, ValueError):
            self.state.diag(" error - .padding: non-finite or invalid value; padding unchanged.", set_error=True)
        return True

    def symbolc(self, i):
        """`.symbolc` — シンボルに使える文字を増やす。"""
        if len(i) > 2 and i[2] != '':
            self.state.swordchars = ALPHABET + DIGIT + i[2]
        return True

    def _vexpr(self, what, after, text, k=0, allowed=''):
        """VLIW の宣言の欄の式を text の k から読む。返り値は (値, 次の位置, 誤りか)。式の後ろに文字が残るか
        （allowed のどれかで始まるなら構わない）、因子が欠けていれば誤り（黙って捨てない。caxx.c の vliw_expr()）。
        空の欄は検査しない。
        """
        st = self.state
        st.expr_missing = False
        v, idx = self.expr_eval.expression_pat(text, k)
        if not text[k:].strip(' \t'):
            return v, idx, False
        bad = _pat_missing(st, what, text[k:idx]) or _pat_trailing(st, what, after, text, idx, allowed)
        return v, idx, bad

    def vliwp(self, i):
        """`.vliw` — バンドル幅・命令幅・テンプレート幅・NOP・組み方。caxx.c の dir_vliwp() と同じ順と範囲で検査する。

        NOP の欄が `"..."` なら、埋める NOP をその命令としてパターンで組む（NOP のバイトは 0）。
        第 5 欄は fixed（既定）・var・pack。
        """
        st = self.state
        if not i[1].strip(' \t') or not i[2].strip(' \t'):
            return self._err(".vliw: bits= and insn= are required.")
        noptext = ''
        f4 = i[4].strip(' \t')
        if f4[:1] == '"':
            if len(f4) < 2 or f4[-1] != '"':
                return self._err(".vliw: the NOP instruction must be a quoted string.")
            noptext = StringUtils.normalize_ws(f4[1:-1]).strip(' \t')
            if noptext == '' or noptext[0] == '.':
                return self._err(".vliw: the NOP instruction must be an instruction (not empty and not a directive).")
            if len(noptext.encode('utf-8', 'surrogateescape')) >= 256:
                return self._err(".vliw: the NOP instruction is too long (at most 255 characters).")
        # 第 5 欄は「組み方,スロット 0 の側,テンプレートの側」（_vliw_expand_row()）。
        mode0, first0, side0 = (f.strip(' \t') for f in i[5].rsplit(',', 2))
        mode, first, side = mode0.lower(), first0.lower(), side0.lower()
        if mode not in ('fixed', 'var', 'pack'):
            return self._err(f".vliw: the mode must be fixed, var or pack, got '{mode0}'.")
        if first not in ('high', 'low'):
            return self._err(f".vliw: first= must be high or low, got '{first0}'.")
        if side not in ('right', 'left'):
            return self._err(f".vliw: side= must be right or left, got '{side0}'.")
        lowfirst, left = first == 'low', side == 'left'
        vs = []
        for k, after in ((1, 'the bundle bits'), (2, 'the instruction bits'), (3, 'the template bits')):
            v, _ix, bad = self._vexpr('.vliw', after, i[k])
            if bad:
                return True
            vs.append(v)
        v1, v2, v3 = vs
        # NOP は数をそのまま書けば長さを問わず読む（式なら 256 ビット）。
        lit = None if noptext else _vliw_long(i[4])
        if noptext:
            v4 = 0
        elif lit is not None:
            v4 = lit[0]
        else:
            v4, _ix, bad = self._vexpr('.vliw', 'the nop value', i[4])
            if bad:
                return True
        try:
            b, n, t = int(v1), int(v2), int(v3)
        except (OverflowError, ValueError):
            return self._err(".vliw: non-finite parameter value.")
        try:
            v4 = int(v4) if lit is not None else int(v4) & ((1 << 256) - 1)
        except (OverflowError, ValueError):
            return self._err(".vliw: non-finite nop value.")
        if v4.bit_length() > VLIW_MAXBITS:
            return self._err(f".vliw: the nop value has more than {VLIW_MAXBITS} bits.")
        if not (0 <= b <= 8192):
            return self._err(".vliw: bits= is out of range (must be 0..8192).")
        if not (0 <= n <= 8192):
            # 値そのものを示す（以前は下位 64 ビットを符号付きで読んだので 0xffffffffffffffff が
            # 「-1 は範囲外」と出た）。caxx.c の dir_vliwp()、Faxx の .vliw の宣言と同じ。
            return self._err(f".vliw: insn={n} is out of range (must be 0..8192).")
        if not (0 <= t <= 8192):
            return self._err(".vliw: template= is out of range (must be 0..8192).")
        if mode != 'fixed':
            # テンプレートはバンドルの前（負）か後ろ（正）に置くバイトの語なので、8 の倍数。
            if t % 8:
                return self._err(".vliw: the var and pack modes need template= that is a multiple of 8.")
            if lowfirst:
                return self._err(".vliw: first=low works only in the fixed mode.")
            if b <= 0 or b % 8 or n <= 0 or n % 8:
                return self._err(".vliw: the var and pack modes need bits= and insn= that are positive multiples "
                                 "of 8.")
        vl = st.vliw
        # 組む側では、テンプレートを左端（命令の前）に置くことを負のビット数で表す。
        vl.bits, vl.instbits, vl.templatebits, vl.flag = b, n, -t if left else t, True
        vl.nop = [(v4 >> (8 * k)) & 0xff for k in range((n + 7) // 8)]
        vl.nopv = v4
        vl.mode, vl.noptext, vl.lowfirst = mode, noptext, lowfirst
        return True

    def _vliw_masks(self, what, tf, sf, width):
        """`slots=`・`nest=` のテンプレートのマスクとスロットのマスクの並びを読む。

        どのスロットのマスクも 1〜width ビットを立て（立てたビットの数がそのスロットの命令の幅）、
        マスクどうし（テンプレートとも）は重ならないこと。
        読めなければ None（caxx.c の dir_vliw_masks() と同じ検査）。
        """
        st = self.state
        try:
            # 数をそのまま書いたマスクは長さを問わず読む（式なら 256 ビット）。
            lit = _vliw_long(tf)
            tm = 0
            if lit is not None:
                tm = lit[0]
            elif tf.strip(' \t'):
                v, _ix, bad = self._vexpr(what, 'the template mask', tf)
                if bad:
                    return None
                tm = int(v)
            sms = []
            k = 0
            while sf.strip(' \t'):
                lit = _vliw_long(sf, k)
                if lit is not None:
                    v, k = lit
                else:
                    v, k, bad = self._vexpr(what, 'a slot mask', sf, k, ',')
                    if bad:
                        return None
                sms.append(int(v))
                k = StringUtils.skipspc(sf, k)
                if k < len(sf) and sf[k] == ',':
                    k += 1
                    continue
                break
        except (OverflowError, ValueError):
            st.diag(f" error - {what}: non-finite mask.", set_error=True)
            return None
        if not sms or tm < 0 or any(m <= 0 for m in sms):
            st.diag(f" error - {what}: give the template mask and at least one slot mask "
                    f"(positive).", set_error=True)
            return None
        if len(sms) > VLIW_MAXMASK:
            st.diag(f" error - {what}: at most {VLIW_MAXMASK} slot masks.", set_error=True)
            return None
        if max([tm] + sms).bit_length() > VLIW_MAXBITS:
            st.diag(f" error - {what}: a mask has bits beyond {VLIW_MAXBITS}.", set_error=True)
            return None
        seen = tm
        for m in sms:
            if width is not None and bin(m).count('1') > width:
                st.diag(f" error - {what}: a slot mask must have 1 to {width} bits set "
                        f"(the instruction bits).", set_error=True)
                return None
            if seen & m:
                st.diag(f" error - {what}: the masks overlap.", set_error=True)
                return None
            seen |= m
        return tm, sms

    def vliw_slots(self, i):
        """`.vliw slots::<テンプレートのマスク>::<スロットのマスク>,...[::<番号>[::<束のビット数>]]` — fixed の
        バンドルの欄の置き場所。

        テンプレートの値をテンプレートのマスクの、スロット k の命令をスロット k のマスクの立っている
        ビットへ下から詰める。番号（1〜255）をつければ、その番号を書いた `.epic` の行に当たった束だけが
        使う形式（入れ子の束ではその段の `nest=` のマスクの代わり）。番号 0 か省けば既定の形式。
        束のビット数（1〜8192）を書けば、その形式の束はそのビット数（省けば `.vliw` のビット数）。
        caxx.c の dir_vliw_slots() と同じ。
        """
        st = self.state
        num = bits = 0
        what = '.vliw format' if i[3].strip(' \t') else '.vliw slots'
        try:
            if len(i) > 3 and i[3].strip(' \t'):
                v, _ix, bad = self._vexpr(what, 'the number', i[3])
                if bad:
                    return True
                num = int(v)
            if len(i) > 4 and i[4].strip(' \t'):
                v, _ix, bad = self._vexpr(what, 'the bundle bits', i[4])
                if bad:
                    return True
                bits = int(v)
                if not 1 <= bits <= VLIW_MAXBITS:
                    return self._err(f"{what}: the bundle bits must be 1 to {VLIW_MAXBITS}.")
        except (OverflowError, ValueError):
            return self._err(f"{what}: non-finite parameter value.")
        if not 0 <= num <= 255:
            return self._err(f"{what}: the number must be 0 to 255.")
        r = self._vliw_masks(what, i[1] if len(i) > 1 else '',
                             i[2] if len(i) > 2 else '', None)
        if r is None:
            return True
        if bits and max([r[0]] + r[1]).bit_length() > bits:
            return self._err(f"{what}: a mask has bits beyond the bundle bits.")
        if num:
            st.vliw.formats[num] = (r[0], tuple(r[1]), bits)
        else:
            st.vliw.ltmask, st.vliw.lsmasks, st.vliw.lbits = r[0], r[1], bits
        return True

    def vliw_reloc(self, i):
        """`.vliw reloc::<位置>[::<PC の基点>[::<関数>]]` — 束の中のリロケーションの決め方。

        位置は `word`（欄の本当のワード位置。スロットがバンドルのワードにそろうときだけ）か式（束の番地からの
        バイト。式の `!!@` は欄のあるスロットの番号）。PC の基点は `bundle`（束の頭）か `offset`（r_offset）で、
        省けば `word` なら offset、式なら bundle。関数は (型, スロットの番号) → 型。位置を省けば既定の
        決め方に戻す。式は綴りのまま覚えて束ごとに評価する。caxx.c の dir_vliw_reloc() と同じ。
        """
        st = self.state
        pos, base, fn = _vliw_reloc_fields(i)
        base0 = base.strip(' \t')
        pos, base, fn = pos.strip(' \t'), base0.lower(), fn.strip(' \t')
        if not pos:
            st.vliw.reloc = None
            return True
        word = pos.lower() == 'word'
        if base not in ('', 'bundle', 'offset'):
            return self._err(f".vliw reloc: the PC base must be bundle or offset, got '{base0}'.")
        if fn and not ('a' <= fn[0] <= 'z' and all('a' <= c <= 'z' or '0' <= c <= '9' or c == '_' for c in fn)):
            return self._err(f".vliw reloc: the function must be a name, got '{fn}'.")
        st.vliw.reloc = ('word' if word else pos, base or ('offset' if word else 'bundle'), fn)
        return True

    def vliw_nest(self, i):
        """`.vliw nest=1::<ビット数>::<命令のビット数>::<テンプレートのマスク>::<スロットのマスク>,...[::<関数>]`
        — var・pack のパケットの 1 スロットを `!!&` で結んだ命令の入れ子のバンドルとして組む。

        `nest=2` 〜 `nest=255` は 2 段目〜 255 段目（`!!&&` 〜）の入れ子の宣言（書き方は同じ）。
        関数を書けば、組んだ値を (値, !!#, !!!) で渡し、返った語の並びを出す。caxx.c の dir_vliw_nest() と同じ。
        """
        st = self.state
        name = i[0]
        level = int(name.partition('=')[2])
        if len(i) < 5 or not i[4].strip(' \t'):
            return self._err(f"{name} needs bits=, insn= and slots=.")
        try:
            bv, _ix, bad = self._vexpr(name, 'the bits', i[1])
            if bad:
                return True
            nv, _ix, bad = self._vexpr(name, 'the instruction bits', i[2])
            if bad:
                return True
            b, n = int(bv), int(nv)
        except (OverflowError, ValueError):
            return self._err(f"{name}: non-finite parameter value.")
        if not (1 <= b <= 256) or not (1 <= n <= b):
            return self._err(f"{name}: the bits must be 1-256 and the instruction bits 1 to the bits.")
        r = self._vliw_masks(name, i[3], i[4], n)
        if r is None:
            return True
        if (r[0] | functools.reduce(lambda x, y: x | y, r[1])) >> b:
            return self._err(f"{name}: a mask has bits beyond the bundle bits.")
        fn = i[5].strip(' \t') if len(i) > 5 else ''
        if fn and PatternMatcher._var_name_at(fn, 0) != len(fn):
            return self._err(f"{name}: '{fn}' is not a function name.")
        if level == 1:
            st.vliw.sub = (b, n, r[0], tuple(r[1]), fn)
        else:
            st.vliw.subn[level] = (b, n, r[0], tuple(r[1]), fn)
        return True

    def epic(self, i):
        """`.epic` — インデックスコードの組み合わせごとにテンプレートを宣言する。"""
        if i[1] == '':
            return False
        if len(i) < 3:
            self.state.diag(f" error - .epic directive requires 2 parameters (indices, pattern), got {len(i) - 1}", set_error=True)
            return False
        s = i[1]
        idxs = []
        # 索引の後ろの `!!!!` は、その命令の後ろの停止（束の途中の停止。ビット k がスロット k の後ろ）。
        # `{a,b,...}` は索引の集合（命令の索引がその中にあれば当たる）。
        stops = 0
        idx = 0
        self.state.expr_missing = False
        while True:
            j = StringUtils.skipspc(s, idx)
            if j < len(s) and s[j] == '{':
                vals = []
                idx = j + 1
                while True:
                    v, idx = self.expr_eval.expression_pat(s, idx)
                    vals.append(int(v))
                    idx = StringUtils.skipspc(s, idx)
                    if idx < len(s) and s[idx] == ',':
                        idx += 1
                        continue
                    if idx < len(s) and s[idx] == '}':
                        idx += 1
                        break
                    self.state.diag(" error - .epic: missing '}' in an index set.", set_error=True)
                    return False
                idxs.append(vals)
            else:
                v, idx = self.expr_eval.expression_pat(s, idx)
                idxs.append([int(v)])
            j = StringUtils.skipspc(s, idx)
            if s.startswith('!!!!', j):
                stops |= 1 << (len(idxs) - 1)
                idx = StringUtils.skipspc(s, j + 4)
            else:
                idx = j         # `{0} , {1}` の `}` の後ろの空白
            if idx < len(s) and s[idx] == ',':
                idx += 1
            else:
                break
        if _pat_missing(self.state, '.epic', s) or _pat_trailing(self.state, '.epic', 'an index', s, idx):
            return False
        if stops >> (len(idxs) - 1):
            self.state.diag(" error - .epic: '$stop' after the last index code (the stop at the end "
                            "of the bundle is the value of $stop in the template).", set_error=True)
            return False
        # 第 3 欄: 並べ方。`sort`（索引の小さい順、等しければ書いた順）か、書いた順の命令を置く
        # スロットの番号の並び（0 から命令の数 − 1 までを 1 つずつ）。
        order = None
        f3 = i[3].strip(' \t') if len(i) > 3 else ''
        if f3:
            if StringUtils.upper(f3) == 'SORT':
                order = 'sort'
            else:
                order = []
                k = 0
                self.state.expr_missing = False
                while True:
                    v, k = self.expr_eval.expression_pat(f3, k)
                    order.append(int(v))
                    k = StringUtils.skipspc(f3, k)
                    if k < len(f3) and f3[k] == ',':
                        k += 1
                        continue
                    break
                if (_pat_missing(self.state, '.epic', f3)
                        or _pat_trailing(self.state, '.epic', 'the order', f3, k)):
                    return False
                if sorted(order) != list(range(len(idxs))):
                    self.state.diag(" error - .epic: the order must place each instruction in a "
                                    "different slot (0 to the number of instructions - 1).",
                                    set_error=True)
                    return False
        # 第 4 欄: 束の形式の番号（`.vliw format=`。0 か省けば既定の形式）。
        num = 0
        f4 = i[4].strip(' \t') if len(i) > 4 else ''
        if f4:
            try:
                v, _ix, bad = self._vexpr('.epic', 'the format number', f4)
                if bad:
                    return False
                num = int(v)
            except (OverflowError, ValueError):
                num = -1
            if not 0 <= num <= 255:
                self.state.diag(" error - .epic: the format number must be 0 to 255.", set_error=True)
                return False
        ent = [idxs, i[2], stops, order, num]
        if ent not in self.state.vliw.slotset:
            self.state.vliw.slotset.append(ent)
        return True

    def _cond_tests_relocated_var(self, cond_src):
        """そのエラー条件が、リンカが埋める命令欄の変数を見ているか（-o では報告しない）。

        変数の綴りがラベルを含むとき（`.islabel` と同じ判定）だけ。数だけの綴りなら
        リロケーションは出ず、欄はパターンが埋めるので、ふだんどおり判定する。
        caxx.c の cond_tests_relocated_var() と同じ。
        """
        st = self.state
        if not st.elf.objfile or not st.reloc_constraints:
            return False
        return any(insn_reloc_field_mask(st, rtype) is not None and _word_occurs(var, cond_src)
                   and _captext_has_label(st, st.vars_text.get(var, ''))
                   for var, rtype in st.reloc_constraints.items())

    def _captext_has_linked_label(self, txt):
        """綴りが、値をリンカが決めるラベル（外部か別セクション）を含むか。"""
        return _captext_has_linked_label(self.state, txt)

    def _cond_tests_linked_label(self, cond_src):
        """そのエラー条件が、リンカが決めるラベルを拾った変数を見ているか（-o だけ）。

        範囲の検査はリンカに任せる（GNU as と同じ）。caxx.c の cond_tests_linked_label() と同じ。
        """
        if not self.state.elf.objfile:
            return False
        return any(txt and self._captext_has_linked_label(txt) and _word_occurs(var, cond_src)
                   for var, txt in self.state.vars_text.items())

    def error(self, s):
        """error_patterns 欄を評価する。返り値は (発生したか, エラーコード)。caxx.c の dir_error() と同じ。

        `条件;コード` の組をカンマで並べたものを順に見る。組はまず整数モードで読み、
        浮動小数点の変数を読んだ・読み切れない・`/` か `**` を含むときだけ浮動小数点
        モードで読み直す。未定義に触れた条件と、リンカが埋める変数・ラベルを見る条件は
        判定しない。
        """
        if s.replace(' ', '') == "":
            return False, 0
        st = self.state
        ev = self.expr_eval
        s += chr(0)
        idx = 0
        error_code = 0
        triggered = False
        while True:
            ch = s[idx] if idx < len(s) else chr(0)
            if ch == chr(0):
                break
            if ch == ',':
                idx += 1
                continue
            idx_before = idx
            prev_typ = st.exp_typ
            undef_prior = st.error_undefined_label
            try:
                st.exp_typ = 'i'
                st._expr_read_float_var = False
                st.error_undefined_label = False
                st.expr_missing = False
                u, idxn = ev.expression_pat(s, idx_before)
                cond_undef = st.error_undefined_label or _undef(u)
                int_ok = False
                if idxn < len(s) and s[idxn] == ';':
                    t, idx = ev.expression_pat(s, idxn + 1)
                    int_ok = ((idx >= len(s) or s[idx] in (',', chr(0)))
                              and not st._expr_read_float_var
                              and '/' not in s[idx_before:idx] and '**' not in s[idx_before:idx])
                if not int_ok:
                    st.exp_typ = 'f'
                    st.error_undefined_label = False
                    st.expr_missing = False
                    u, idxn = ev.expression_pat(s, idx_before)
                    cond_undef = st.error_undefined_label or _undef(u)
                    idx = idxn + 1 if idxn < len(s) and s[idxn] == ';' else idxn
                    t, idx = ev.expression_pat(s, idx)
            finally:
                st.exp_typ = prev_typ
                st.error_undefined_label = undef_prior or st.error_undefined_label

            if idx <= idx_before:
                break
            # 因子の欠けた組（`a>;3`）と、`;` / `,` の前に余計な文字が残る組は読まずにエラー。
            if _pat_missing(st, 'error_patterns', s[idx_before:idx]):
                break
            if (_pat_trailing(st, 'error_patterns', 'the condition', s, idxn, ';')
                    or _pat_trailing(st, 'error_patterns', 'the error code', s, idx, ',')):
                break
            if (st.should_report_errors() and u and not cond_undef
                    and not self._cond_tests_relocated_var(s[idx_before:idx])
                    and not self._cond_tests_linked_label(s[idx_before:idx])):
                # caxx.c と同じく倍精度を経て 64 ビットの範囲で読む（範囲外・非有限・未定義は 0）。
                tf = 0.0 if _undef(t) else _float_of(t)
                t_int = int(tf) if (math.isfinite(tf) and -2.0 ** 63 < tf < 2.0 ** 63) else 0
                print(f"Line {st.ln} Error code {t_int} ", end="", file=sys.stderr)
                if 0 <= t_int < len(st.errors):
                    print(f"{st.errors[t_int]}", end='', file=sys.stderr)
                print(": ", file=sys.stderr)
                error_code = t_int
                triggered = True
                st.had_error = True
        return triggered, error_code

    def _dir_var(self, field):
        """ディレクティブの変数名欄を正規化し、使われた名前として登録する（変数名でなければ None）。"""
        v = VariableManager._index((field or '').strip())
        if v is not None:
            self.state.varnames.add(v)
        return v

    def elem_list_expand(self, text):
        """要素リストを展開する（配列シンボルの名前は中身に開き、`""` は CHECK_OMIT の空文字）。"""
        out = []
        for tok in (text or '').split(','):
            tok = StringUtils.upper(tok.strip())
            if tok in ('', '""', "''"):
                out.append('')
                continue
            arr = self.state.arrsymbols.get(tok)
            if arr is None:
                out.append(tok)
            else:
                out.extend(StringUtils.upper(v) if isinstance(v, str)
                           else ObjectGenerator._txt_radix(v, 10) for v in arr)
        return out

    def check_processing(self, i):
        """`.check` — その変数が捕らえてよいシンボルを制限する。"""
        st = self.state
        if i[1].strip():
            var_field, syms_field = i[1], i[2]
        elif i[2].strip():
            var_field, syms_field = i[2], ''
        else:
            return self._err(".check: variable name is not specified.")
        var = self._dir_var(var_field)
        if var is None:
            return self._err(f".check: variable should be a lower case name ('{var_field}').")
        cache = DirectiveProcessor._check_cache
        ck = (var, syms_field)
        ce = cache.get(ck)
        if ce is not None and ce[0] == st.arrgen:
            st.check_constraints[var] = ce[1]
            return True
        syms = _check_syms(self.elem_list_expand(syms_field))
        if len(cache) >= 65536:
            cache.clear()
        cache[ck] = (st.arrgen, syms)
        st.check_constraints[var] = syms
        return True

    def elftype_processing(self, i):
        """`.elftype` — リロケーション型の名前と番号（と幅・PC 相対か）を決める。"""
        st = self.state
        name_field = i[1] if i[1] else i[2]
        value_field = i[2] if i[1] else ''
        nm = name_field.replace(' ', '').replace('\t', '').translate(_ALOWER)
        if not nm:
            return self._err(".elftype: type name is not specified.")
        if not value_field:
            return self._err(f".elftype: type number is not specified ('{nm}').")
        v = self._decl_int(value_field, 1, 2147483647)
        if v is None:
            return self._err(f".elftype: type number must be an integer in 1..2147483647, got '{value_field}'.")
        e = st.elf
        w = pc = None
        if len(i) > 3 and i[3] and i[3].strip():
            w = self._elf_decl_num('.elftype', i[3], 1, 8)
            if w is None:
                return True
        if len(i) > 4 and i[4] and i[4].strip():
            pc = self._elf_decl_num('.elftype', i[4], 0, 1)
            if pc is None:
                return True
        if (st.elftypes.get(nm) != v or e.type_width.get(nm) != w
                or (nm in e.type_pcrel) != bool(pc)):
            st.elftypes[nm] = v
            if w is None:
                e.type_width.pop(nm, None)
            else:
                e.type_width[nm] = w
            if pc:
                e.type_pcrel.add(nm)
            else:
                e.type_pcrel.discard(nm)
            e.decl_gen += 1
        return True

    @staticmethod
    def _elf_decl_fields(i):
        """ELF 宣言の欄を (値, 名前) に整える（欄の詰め方の違いを吸収する）。"""
        f1 = i[1] if len(i) > 1 and i[1] and i[1].strip() else ''
        f2 = i[2] if len(i) > 2 and i[2] else ''
        return (f1, f2) if f1 else (f2, '')

    def _err(self, msg):
        """宣言の誤りを知らせる。ハンドラの返り値の True を返す。"""
        self.state.diag(" error - " + msg, set_error=True)
        return True

    def _decl_int(self, text, lo, hi):
        """宣言の式 text を lo..hi の整数として読む（読めなければ None）。結果は綴りごとに覚える。

        式の後ろに文字が残る（`164 junk`、`0x3e,1`）か因子が欠けている（`1+`）欄も None にする
        （黙って捨てない）。caxx.c の elf_decl_read() と同じ規則である。
        """
        st = self.state
        cache = DirectiveProcessor._elfdecl_cache
        key = (text, lo, hi)
        v = cache.get(key, _SETSYM_MISS)
        if v is _SETSYM_MISS:
            st.error_undefined_label = False
            st.expr_missing = False
            v, idx = self.expr_eval.expression_pat(text, 0)
            junk = st.expr_missing or text[idx:].strip(' \t') != ''
            st.expr_missing = False
            try:
                v = int(v)
            except (OverflowError, ValueError):
                v = None
            if junk or st.error_undefined_label or v is None or v < lo or v > hi:
                v = None
            st.error_undefined_label = False
            if len(cache) >= 65536:
                cache.clear()
            cache[key] = v
        return v

    def _elf_decl_num(self, dname, field, lo, hi):
        """ELF 宣言の数値欄を lo..hi の整数として読む（空と範囲外は診断を出して None）。"""
        text = field.strip() if field else ''
        if not text:
            self._err(f"{dname}: a number is required.")
            return None
        v = self._decl_int(text, lo, hi)
        if v is None:
            self._err(f"{dname}: value must be an integer in {lo}..{hi}, got '{text}'.")
        return v

    def _elf_decl_set(self, attr, value):
        """ELF 宣言を書き込み、変わったときだけ世代番号（表のキャッシュ）を進める。"""
        e = self.state.elf
        if getattr(e, attr) != value:
            setattr(e, attr, value)
            e.decl_gen += 1

    # 値が決まった綴りだけの宣言: 名前 → (ElfState の属性, 綴り → 値, 英字の大小を問わないか, 診断の綴り)。
    # `pcguess=` は幅から推定した絶対型を、値がラベルと違えば PC 相対型にするか。`relax=` はリンカが
    # コードを縮める機種か（無ければ `diff=` の有無）。`builtin=` は組み込みのマシン表を土台にするか。
    _ELF_CHOICES = {
        '.elf class': ('decl_class', {'32': 1, '64': 2}, False, '32 or 64'),
        '.elf rela': ('decl_rela', {'1': 1, 'rela': 1, '0': 0, 'rel': 0}, True, '1/rela or 0/rel'),
        '.elf unit': ('decl_unit', {'byte': 'byte', 'word': 'word'}, True, 'byte or word'),
        '.elf pcguess': ('decl_pcguess', {'0': 0, '1': 1}, False, '0 or 1'),
        '.elf relax': ('decl_relax', {'0': 0, '1': 1}, False, '0 or 1'),
        '.elf builtin': ('decl_builtin', {'0': 0, '1': 1}, False, '0 or 1'),
    }
    # 名前を 1 つ書く宣言: 名前 → (ElfState の属性, 空のときの診断)。
    _ELF_NAMES = {
        '.elf extern': ('decl_extern', 'relocation type is not specified.'),
        '.elf dwarf': ('decl_dwarf', 'relocation type is not specified.'),
        '.elf rinfo': ('decl_rinfo', 'a function name is required.'),
    }
    # 印を付ける型を宣言の順に集める宣言: 名前 → ElfState の属性（リスト）。
    _ELF_TYPELISTS = {'.elftype anchor': 'decl_anchor', '.elftype resolve': 'decl_resolve'}

    def elf_choice(self, i):
        """_ELF_CHOICES の宣言（`class=`・`rela=`・`unit=`・`pcguess=`・`relax=`・`builtin=`）。"""
        attr, values, fold, want = self._ELF_CHOICES[i[0]]
        text = self._elf_decl_fields(i)[0].strip()
        if fold:
            text = text.translate(_ALOWER)
        if text not in values:
            return self._err(f"{i[0]}: value must be {want}, got '{text}'.")
        self._elf_decl_set(attr, values[text])
        return True

    def elf_name(self, i):
        """_ELF_NAMES の宣言（`extern=`・`dwarf=`・`rinfo=`）。"""
        attr, missing = self._ELF_NAMES[i[0]]
        text = self._elf_decl_fields(i)[0].strip()
        if not text:
            return self._err(f"{i[0]}: {missing}")
        self._elf_decl_set(attr, text)
        return True

    def elf_typelist(self, i):
        """_ELF_TYPELISTS の宣言（`anchor`: 行のアンカーを指す型、`resolve`: axx が解く PC 相対の型）。"""
        types = getattr(self.state.elf, self._ELF_TYPELISTS[i[0]])
        t = self._elf_decl_fields(i)[0].lstrip(' \t').rstrip(' \t\r\n')
        if not t:
            return self._err(f"{i[0]}: relocation type is not specified.")
        if t not in types:
            types.append(t)
            self.state.elf.decl_gen += 1
        return True

    def elf_processing(self, i):
        """読み込みで開けなかった性質の行（_elf_expand_row()）。caxx.c の dir_elf()。"""
        if i[3]:
            self.state.diag(f" error - {i[1]}: unknown directive.", set_error=True)
        else:
            self.state.diag(f" error - {i[1]}: unknown or misplaced attribute '{i[2]}'.", set_error=True)
        return True

    def elf_machine_processing(self, i):
        """`machine=` — e_machine の既定値（`-m` より弱い）。"""
        num, nm = self._elf_decl_fields(i)
        v = self._elf_decl_num('.elf machine', num, 0, 65535)
        if v is None:
            return True
        self._elf_decl_set('decl_machine', v)
        self._elf_decl_set('decl_name', nm.strip())
        e = self.state.elf
        if not e.machine_from_cli and e.machine != v:
            e.machine = v
            e.decl_gen += 1
        return True

    def elf_data_processing(self, i):
        """`data=`・`data<n>=` — 欄の幅（2 のべき乗でなくてよい）から型を推測する対応。"""
        wf, tf = self._elf_decl_fields(i)
        w = self._elf_decl_num('.elf data', wf, 1, 8)
        if w is None:
            return True
        t = tf.strip()
        if not t:
            return self._err(".elf data: relocation type is not specified.")
        self._elf_decl_put(self.state.elf.decl_width, w, t)
        return True

    _ELF_HDR_FIELDS = {
        'type':       (0, 0xFFFF),
        'flags':      (0, 0xFFFFFFFF),
        'version':    (0, 0xFFFFFFFF),
        'entry':      (0, 0x7FFFFFFFFFFFFFFF),
        'osabi':      (0, 0xFF),
        'abiversion': (0, 0xFF),
    }

    def _elf_decl_put(self, d, key, val):
        """宣言の表 d に書き、変わったときだけ世代番号を進める。"""
        if d.get(key) != val:
            d[key] = val
            self.state.elf.decl_gen += 1

    @staticmethod
    def _fld(i, k):
        """欄 k を前後の空白を落として（無ければ ''）。"""
        return (i[k] if len(i) > k else '').strip()

    def _nums(self, dname, i, specs):
        """数値欄を順に読む。specs は (欄, 下限, 上限) か、省略できる欄なら (欄, 下限, 上限, 既定)。

        値の並びを返す。1 つでも誤りなら、そこで止めて None（診断済み）。
        """
        out = []
        for k, lo, hi, *default in specs:
            text = i[k] if len(i) > k and i[k] else ''
            v = default[0] if default and not text.strip() else self._elf_decl_num(dname, text, lo, hi)
            if v is None and not (default and not text.strip()):
                return None
            out.append(v)
        return out

    def elf_header_processing(self, i):
        """`flags=` など — ELF ヘッダの欄（e_flags など）を直接書く。"""
        ff, vf = self._elf_decl_fields(i)
        fld = ff.replace(' ', '').replace('\t', '').translate(_ALOWER)
        rng = DirectiveProcessor._ELF_HDR_FIELDS.get(fld)
        if rng is None:
            return self._err(f".elf: unknown field '{fld}' (type, flags, version, entry, osabi, abiversion).")
        v = self._elf_decl_num('.elf ' + fld, vf, rng[0], rng[1])
        if v is not None:
            self._elf_decl_put(self.state.elf.decl_hdr, fld, v)
        return True

    def elftype_mask_processing(self, i):
        """`.elftype mask::<型>::<マスク>[::<オフセット>[::<シフト>[::<補正>]]]` — 命令語の中の欄。

        シフトは REL で加数を書き戻す前に右へずらすビット数、補正は加数に足す定数。
        caxx.c の dir_elftype_mask() と同じ規則である。
        """
        tf, mf = self._elf_decl_fields(i)
        t = tf.strip()
        if not t:
            return self._err(".elftype mask: relocation type is not specified.")
        vals = [self._elf_decl_num('.elftype mask', mf, 1, 0xFFFFFFFFFFFFFFFF)]
        for name, *spec in (('offset', 3, 0, 255, 0), ('shift', 4, 0, 63, 0),
                            ('bias', 5, -0x7FFFFFFF, 0x7FFFFFFF, 0)):
            if vals[-1] is None:
                return True
            vals.append((self._nums('.elftype ' + name, i, (spec,)) or (None,))[0])
        if vals[-1] is not None:
            self._elf_decl_put(self.state.elf.decl_field, t, tuple(vals))
        return True

    def elftype_extra_processing(self, i):
        """`.elftype extra::<型>::<添える型>[::<シンボル>]` — 同じ位置へもう 1 つ添える。caxx.c の dir_elftype_extra()。

        シンボルが 0（既定）ならシンボル 0・加数 0（R_RISCV_RELAX など）、1 なら元と同じシンボル。
        """
        t, c = self._fld(i, 1), self._fld(i, 2)
        if not t or not c:
            return self._err(".elftype extra: two relocation types are required.")
        v = self._nums('.elftype extra', i, ((3, 0, 1, 0),))
        if v is not None:
            extra = self.state.elf.decl_extra
            self._elf_decl_put(extra, t, {**extra.get(t, {}), c: v[0]})
        return True

    def elf_diff_processing(self, i):
        """`.elf diff::<幅か型>::<足す型>::<引く型>` — ラベル差を足す型と引く型の組で出す。caxx.c の dir_elf_diff()。

        第 1 欄が幅ならその幅のデータの欄、型名なら `.reloc` でその型を付けた欄。
        """
        f1, a, b = self._fld(i, 1), self._fld(i, 2), self._fld(i, 3)
        e = self.state.elf
        typed = bool(f1) and not _PLAIN_NUM_RE.match(f1)
        if not typed:
            f1 = self._elf_decl_num('.elf diff', f1, 1, 8)
            if f1 is None:
                return True
        if not a or not b:
            return self._err(f"{'.elftype' if typed else '.elf'} diff: an add type and a subtract type are "
                             "required.")
        self._elf_decl_put(e.decl_diff_t if typed else e.decl_diff, f1, (a, b))
        return True

    def elftype_unaligned_processing(self, i):
        """`.elftype unaligned::<型>::<代わりの型>` — 幅の倍数でない位置のデータの欄の型。caxx.c の dir_elftype_unaligned()。"""
        t, u = self._fld(i, 1), self._fld(i, 2)
        if not t or not u:
            self.state.diag(" error - .elftype unaligned: a relocation type and its unaligned type "
                            "are required.", set_error=True)
        else:
            self._elf_decl_put(self.state.elf.decl_unaligned, t, u)
        return True

    def elftype_encode_processing(self, i):
        """`.elftype encode::<型>::<関数>[::<0|1>]` — REL で加数を欄へ書き戻す関数（欄の値, 加数）→ 欄。

        第 3 欄が 1 なら、`resolve` で解決するときの「欄に収まるか」の検査を axx は
        せず、関数に任せる（関数は `.raise` で誤りにする）。caxx.c の dir_elftype_encode()。
        """
        t, f, r = self._fld(i, 1), self._fld(i, 2), self._fld(i, 3)
        if not t or not f:
            self.state.diag(" error - .elftype encode: a relocation type and a function name are required.",
                            set_error=True)
        elif r not in ('', '0', '1'):
            self.state.diag(" error - .elftype encode: the value after the comma must be 0 or 1.", set_error=True)
        else:
            self._elf_decl_put(self.state.elf.decl_encode, t, f)
            self._elf_decl_put(self.state.elf.decl_encode_rng, t, r == '1')
        return True

    # `.coff` の数の性質: 名前 → (下限, 上限)
    _COFF_NUMS = {'machine': (0, 0xFFFF), 'flags': (0, 0xFFFF), 'time': (0, 0xFFFFFFFF), 'align': (1, 8192),
                  'builtin': (0, 1), 'bigobj': (0, 1), 'weak': (1, 4), 'aligncomm': (0, 1), 'filealign': (1, 8192)}

    def coff_processing(self, i):
        """`.coff machine=<番号> ...` — COFF のヘッダの欄と、ファイル全体の決まり。caxx.c の dir_coff()。"""
        for tok, k, v in _elf_attrs(i[1:]):
            if k in self._COFF_NUMS and v is not None:
                v = self._coff_num('.coff', k, v, self._COFF_NUMS[k])
                if v is None:
                    continue
            elif k == 'opthdr' and v:
                if not re.fullmatch('(?:[0-9A-Fa-f]{2})+', v):
                    self._err(f".coff: opthdr must be pairs of hexadecimal digits, got '{v}'.")
                    continue
                v = v.translate(_ALOWER)
            elif not (v and (k in ('prefix', 'secrel', 'file', 'weakname')
                             or k == 'endian' and v.translate(_ALOWER) in ('little', 'big'))):
                self._err(f".coff: unknown or misplaced attribute '{tok}'.")
                continue
            elif k not in ('prefix', 'file', 'weakname'):
                v = v.translate(_ALOWER)
            self._elf_decl_put(self.state.elf.decl_coff, k, v)
        return True

    def _coff_num(self, name, k, v, rng):
        """`.coff` / `.coffsection` の数の性質を読む（整列は 2 の冪）。誤りは診断して None。"""
        n = self._elf_decl_num(f'{name} {k}', v, *rng)
        if n is not None and k in ('align', 'filealign') and n & (n - 1):
            self._err(f"{name}: alignment must be a power of two up to 8192, got '{n}'.")
            return None
        return n

    # `.coffsection` の数の性質: 名前 → (下限, 上限)
    _COFFSEC_NUMS = {'flags': (0, 0xFFFFFFFF), 'set': (0, 0xFFFFFFFF), 'clear': (0, 0xFFFFFFFF), 'align': (0, 8192),
                     'vaddr': (0, 0xFFFFFFFF), 'vsize': (0, 0xFFFFFFFF), 'checksum': (0, 0xFFFFFFFF),
                     'symclass': (0, 255)}

    def coffsection_processing(self, i):
        """`.coffsection <名前か 接頭辞*> [flags=] [set=] [clear=] [align=] [vaddr=] [vsize=] [checksum=] [symclass=]
        [comdat= [select=]] [assoc=] [name=]`。

        セクションの Characteristics・整列・ヘッダの番地と大きさの欄・シンボルの欄・COMDAT・書き出す名前。caxx.c の coffsection_put() と同じ規則である。
        """
        self._coffsection_put(self.state.elf.decl_coffsec, self._fld(i, 1), i[2] if len(i) > 2 else '')
        return True

    def _coffsection_put(self, tbl, name, text):
        nm = name.translate(_ALOWER)
        if not nm:
            return self._err(".coffsection: section name is not specified.")
        attrs = _elf_attrs([text])
        given = {k for _t, k, v in attrs if v}
        d = {}
        for tok, k, v in attrs:
            if k in self._COFFSEC_NUMS and v is not None:
                v = self._coff_num('.coffsection', k, v, self._COFFSEC_NUMS[k])
                if v is None:
                    return True
            elif k == 'select' and v and 'comdat' in given:
                v = _COFF_SELECT.get(v.translate(_ALOWER))
                if v is None:
                    return self._err(f".coffsection: unknown or misplaced attribute '{tok}'.")
            elif not (v and (k in ('comdat', 'name') or k == 'assoc' and 'comdat' not in given)):
                return self._err(f".coffsection: unknown or misplaced attribute '{tok}'.")
            d[k] = v
        self._elf_decl_put(tbl, nm, d)
        return True

    _COFFSYM_NUMS = {'class': (0, 255), 'type': (0, 65535), 'section': (-2, 0), 'weak': (1, 4),
                     'omit': (0, 1)}
    # 補助レコードの綴り: 16 進 2 桁のバイトか、4 バイトの `{シンボル}`（番号）・`{ラベル-ラベル}`（差）
    _COFF_AUX_RE = re.compile(r'[0-9A-Fa-f]{2}|\{[^{}]+\}')

    def coffsymbol_processing(self, i):
        """`.coffsymbol <名前か 接頭辞*> [name=] [class=] [type=] [aux=] [weak=] [omit=] [default=]`、
        `.coffsymbol <名前> = <値> [name=] [class=] [type=] [section=] [aux=]`。

        シンボルの書き出す名前・記憶クラス・型・補助レコードと、ソースに無いシンボル。caxx.c の
        coffsymbol_put() と同じ規則である。
        """
        self._coffsymbol_put(self.state.elf.decl_coffsym, self._fld(i, 1), i[2] if len(i) > 2 else '')
        return True

    def _coffsymbol_put(self, tbl, nm, text):
        if not nm:
            return self._err(".coffsymbol: symbol name is not specified.")
        d = {}
        text = text.strip(' \t')
        if text[:1] == '=':
            if nm.endswith('*'):
                return self._err(f".coffsymbol: a value cannot be given to '{nm}'.")
            m = re.match(r'=[ \t]*([^ \t]*)', text)
            d['value'] = self._elf_decl_num('.coffsymbol', m[1], -0x80000000, 0xFFFFFFFF)
            if d['value'] is None:
                return True
            text = text[m.end():]
        elif not text:
            return self._err(f".coffsymbol: no attribute is given to '{nm}'.")
        for tok, k, v in _elf_attrs([text]):
            if k in self._COFFSYM_NUMS and v is not None and not (
                    k == 'section' and 'value' not in d or k in ('weak', 'omit') and 'value' in d):
                v = self._elf_decl_num('.coffsymbol ' + k, v, *self._COFFSYM_NUMS[k])
                if v is None:
                    return True
            elif k == 'aux' and v:
                if self._COFF_AUX_RE.sub('', v):
                    return self._err(f".coffsymbol: aux must be pairs of hexadecimal digits, got '{v}'.")
                v = self._COFF_AUX_RE.sub(lambda m: m[0] if m[0][0] == '{' else m[0].translate(_ALOWER), v)
            elif not (v and (k == 'name' or k == 'default' and 'value' not in d)):
                return self._err(f".coffsymbol: unknown or misplaced attribute '{tok}'.")
            d[k] = v
        self._elf_decl_put(tbl, nm, d)
        return True

    def cofftype_processing(self, i):
        """`.cofftype <型> = <番号> [width=] [add=] [mask= shift=] [offset=] [encode=] [noadd] [pair=] [index]` — ELF の型に当たる COFF の型。

        COFF の再配置に加数の欄は無いので、加数（に add を足した値）を欄へ書く方法もここで決める。
        ELF に無い名前なら、COFF だけの型になる。`pair=<番号>[,<関数>]` は、すぐ後ろに続ける対の再配置
        （シンボルの欄に加数か関数の値を置く）。`index` の型は再配置を出さず、相手のシンボルの、シンボル表の
        番号を欄へ書く。`offset=` は、再配置の位置の欄を、値を書く欄の位置からずらす数。caxx.c の dir_cofftype() と同じ規則である。
        """
        nm = self._fld(i, 1).translate(_ALOWER)
        if not nm:
            return self._err(".cofftype: type name is not specified.")
        if not self._fld(i, 2):
            return self._err(f".cofftype: type number is not specified ('{nm}').")
        n = self._elf_decl_num('.cofftype', i[2], 0, 65535)
        if n is None:
            return True
        d = {'type': n, 'width': 0, 'add': 0, 'mask': 0, 'shift': 0, 'encode': '', 'noadd': False,
             'pair': None, 'pairfn': '', 'index': False, 'offset': 0}
        ranges = {'width': (1, 8), 'add': (-0x7FFFFFFF, 0x7FFFFFFF), 'offset': (-0x7FFFFFFF, 0x7FFFFFFF),
                  'mask': (1, 0xFFFFFFFFFFFFFFFF), 'shift': (0, 63)}
        attrs = _elf_attrs(i[3:4])
        given = {k for _t, k, v in attrs if v is not None}
        index = any(k == 'index' and v is None for _t, k, v in attrs)
        for tok, k, v in attrs:
            if k == 'index' and v is None or k == 'noadd' and v is None and not index:
                d[k] = True
            elif k == 'encode' and v:
                d[k] = v
            elif k == 'pair' and v and not index:
                num, _c, d['pairfn'] = v.partition(',')
                d[k] = self._elf_decl_num('.cofftype pair', num, 0, 65535)
                if d[k] is None:
                    return True
            elif k in ranges and v is not None and (k != 'shift' or 'mask' in given) and not (k == 'offset' and index):
                x = self._elf_decl_num('.cofftype ' + k, v, *ranges[k])
                if x is None:
                    return True
                d[k] = x
            else:
                return self._err(f".cofftype: unknown or misplaced attribute '{tok}'.")
        self._elf_decl_put(self.state.elf.decl_cofftype, nm, d)
        return True

    def elfsection_link_processing(self, i):
        """`.elfsection link::<セクション>::<sh_link>[::<sh_info>]`（値は名前か数）。caxx.c の dir_elfsection_link()。"""
        nm = self._fld(i, 1)
        if not nm:
            self.state.diag(" error - .elfsection link: section name is not specified.", set_error=True)
        else:
            self._elf_decl_put(self.state.elf.decl_link, nm.translate(_ALOWER),
                               (self._fld(i, 2), self._fld(i, 3)))
        return True

    def elfcfi_processing(self, i):
        """`.elfcfi <戻り番地の列>::<コード整列>::<データ整列>[::<詰めの整列>]` — CIE の欄。caxx.c の dir_elfcfi()。"""
        v = self._nums('.elfcfi', i, ((1, 0, 0xFFFF), (2, 1, 0xFFFF), (3, -0xFFFF, 0xFFFF)))
        if v is None:
            return True
        if v[2] == 0:
            return self._err(".elfcfi: the data alignment factor must not be 0.")
        pad = self._nums('.elfcfi', i, ((4, 1, 64, 0),))
        if pad is None:
            return True
        if pad[0] & (pad[0] - 1):
            return self._err(f".elfcfi: the padding alignment must be a power of two, got '{pad[0]}'.")
        self._elf_decl_set('decl_cfi', tuple(v + pad))
        return True

    def elfcfi_init_processing(self, i):
        """`.elfcfi init` — CIE の初期命令を 1 つ足す（`def_cfa 7, 8` など）。caxx.c の dir_elfcfi_init()。"""
        t = ' '.join(self._elf_decl_fields(i)[0].split())
        if not t:
            self.state.diag(" error - .elfcfi init: an instruction is required.", set_error=True)
        else:
            self._elf_decl_put(self.state.elf.decl_cfiinit, t, True)
        return True

    def elfcfi_reg_processing(self, i):
        """`.elfcfi reg` — CFI の指令に書くレジスタ名と DWARF の番号。caxx.c の dir_elfcfi_reg()。"""
        nm = self._fld(i, 1).translate(_ALOWER)
        if not nm:
            return self._err(".elfcfi reg: a register name is required.")
        v = self._elf_decl_num('.elfcfi reg', i[2] if len(i) > 2 else '', 0, 0xFFFF)
        if v is not None:
            self._elf_decl_put(self.state.elf.decl_cfireg, nm, v)
        return True

    def elfgroup_processing(self, i):
        """`.elfgroup <グループ名> sig=<署名> flags=<フラグ> members=<メンバー>[,...]` — SHT_GROUP。caxx.c の dir_elfgroup()。"""
        gn, sig = self._fld(i, 1), self._fld(i, 2)
        if not gn or not sig:
            return self._err(".elfgroup: a group name and a signature symbol are required.")
        fl = self._elf_decl_num('.elfgroup', i[3] if len(i) > 3 else '', 0, 0xFFFFFFFF)
        if fl is None:
            return True
        mem = tuple(m.strip() for m in (i[4] if len(i) > 4 else '').split(',') if m.strip())
        if not mem:
            return self._err(".elfgroup: no member section is given.")
        self._elf_decl_put(self.state.elf.decl_group, (gn.translate(_ALOWER), sig), (gn, sig, fl, mem))
        return True

    def elfsection_processing(self, i):
        """`.elfsection` — 名前から推測できないセクションの sh_flags / sh_type / 整列 / 要素サイズ。"""
        nf, ff = self._elf_decl_fields(i)
        nm = nf.strip()
        if not nm:
            return self._err(".elfsection: section name is not specified.")
        fl = self._elf_decl_num('.elfsection', ff, 0, 0xFFFFFFFF)
        if fl is None:
            return True
        v = self._nums('.elfsection', i, ((3, 0, 0xFFFFFFFF, None), (4, 0, 0x40000000, None)))
        if v is None:
            return True
        if v[1] is not None and v[1] & (v[1] - 1):
            return self._err(f".elfsection: alignment must be 0 or a power of two, got '{v[1]}'.")
        es = self._nums('.elfsection', i, ((5, 0, 0xFFFFFFFF, None),))
        if es is not None:
            self._elf_decl_put(self.state.elf.decl_sec, nm.translate(_ALOWER), (fl, *v, *es))
        return True

    def reloc_processing(self, i):
        """`.reloc 変数 = 型 [mask=マスク] [also=型@オフセット,...]` — その変数が捕らえたラベル参照の型。

        第 4 欄は `mask=` の型の欄を言い直すマスク（PowerPC64 の DS / DQ 形式）。
        第 5 欄は追加の再配置（8 つまで。オフセットは参照の先頭からのバイト数、同じ
        シンボルと加数。`anchor` の型は行のアンカーを指す）。caxx.c の dir_reloc() と同じ。
        """
        st = self.state
        if not i[1].strip():
            return self._err(".reloc: variable name is not specified.")
        var_field, type_field = i[1], (i[2] if len(i) > 2 else '')
        var = self._dir_var(var_field)
        if var is None:
            return self._err(f".reloc: variable should be a lower case name ('{var_field}').")
        tname = type_field.strip()
        if not tname:
            return self._err(".reloc: relocation type is not specified.")
        if not st.elf.objfile:
            return True
        mach = elf_machine_table(st)
        rtype = _reloc_named(st, mach, tname)
        if rtype is None:
            key = (tname.translate(_ALOWER), st.elf.machine)
            if key not in st._reloc_badname_seen:
                st._reloc_badname_seen.add(key)
                st.diag(f" error - .reloc: unknown relocation type '{tname}' for {mach['name']}.",
                        set_error=True)
            return True
        fmask = 0
        if len(i) > 3 and i[3].strip():
            if insn_reloc_field_decl(st, rtype) is None:
                return self._err(f".reloc: a field mask needs a type declared with mask= ('{type_field}').")
            fmask = self._elf_decl_num('.reloc', i[3], 1, 0xFFFFFFFFFFFFFFFF)
            if fmask is None:
                return True
        xs = []
        pf = i[4] if len(i) > 4 else ''
        if pf.strip():
            for it in pf.split(','):
                if not it:
                    continue
                if '@' not in it:
                    return self._err(".reloc: an extra relocation is written <type>@<offset> "
                                     f"('{it.lstrip(' \t').rstrip(' \t\r\n')}').")
                tn, po = it.rsplit('@', 1)
                pn = tn.lstrip(' \t').rstrip(' \t\r\n').translate(_ALOWER)
                prt = _reloc_named(st, mach, pn)
                if prt is None or prt <= 0:
                    return self._err(f".reloc: unknown relocation type '{pn}' for {mach['name']}.")
                if insn_reloc_field_decl(st, prt) is None:
                    return self._err(f".reloc: an extra relocation needs a type declared with mask= ('{pn}').")
                poff = self._elf_decl_num('.reloc', po, 0, 255)
                if poff is None:
                    return True
                if len(xs) >= 8:
                    return self._err(".reloc: at most 8 extra relocations.")
                xs.append((prt, poff))
        st.reloc_constraints[var] = rtype
        for d, v in ((st.reloc_masks, fmask), (st.reloc_pairs, tuple(xs))):
            if v:
                d[var] = v
            else:
                d.pop(var, None)
        return True

    def _clear_var_dir(self, i, dname, tables, alt_field):
        """`.clear reloc` / `.clear check` — 変数 1 つ（引数なしで全部）の宣言を外す。"""
        var_field = i[2].strip() if len(i) >= 3 and i[2] else ''
        if alt_field and not var_field and len(i) >= 2 and i[1]:
            var_field = i[1].strip()
        if not var_field:
            for d in tables:
                d.clear()
            return True
        var = self._dir_var(var_field)
        if var is None:
            self.state.diag(f" error - {dname}: variable should be a lower case name ('{var_field}').", set_error=True)
        else:
            for d in tables:
                d.pop(var, None)
        return True

    def clrreloc_processing(self, i):
        """`.clear reloc` — `.reloc` の宣言を外す（引数なしで全部）。"""
        st = self.state
        return self._clear_var_dir(i, '.clear reloc',
                                   (st.reloc_constraints, st.reloc_masks, st.reloc_pairs), True)

    def clrcheck_processing(self, i):
        """`.clear check` — `.check` の制限を外す（引数なしで全部）。"""
        return self._clear_var_dir(i, '.clear check', (self.state.check_constraints,), False)

    def clrmap_names(self, i):
        """`.clear map` の行が消す名前（大文字）。_clear_map_fill() が入れた並びを開く。"""
        return [n for n in self.elem_list_expand(i[1]) if n]

    def clrmap_processing(self, i):
        """`.clear map` — `.map` が与えた名前の値と、変数の制限を外す（引数なしですべての `.map`）。"""
        st = self.state
        for var_field in ([i[2]] if i[2] else i[3].split(',') if i[3] else []):
            self._clear_var_dir(['.clear map', '', var_field], '.clear map', (st.check_constraints,), False)
        for key in self.clrmap_names(i):
            for d in (st.symbols, st.strsymbols, st.arrsymbols):
                d.pop(key, None)
        st.arrgen += 1
        return True

    def map_apply(self, i, into=None, set_check=True):
        """`.map` の本体。名前の並びに値を与え、同時に `.check` も設定する。

        値欄が 1 つの式なら、その中の変数はリスト中の位置（0 起点）。カンマ区切りなら
        名前と 1 対 1（長さが違えばエラー）。`""` の位置は番号だけ進め、`.check` では省略可。
        """
        var_str = i[1].strip() if len(i) >= 2 else ''
        syms_str = i[2] if len(i) >= 3 else ''
        expr_str = i[3] if (len(i) >= 4 and i[3].strip()) else var_str
        var = self._dir_var(var_str)
        if var is None:
            return
        target = self.state.symbols if into is None else into
        elems = self.elem_list_expand(syms_str)
        vals = split_top_commas(expr_str)
        if len(vals) > 1 and len(vals) != len(elems):
            self.state.diag(f" error - .map: the value list has {len(vals)} items "
                            f"but the name list has {len(elems)}.", set_error=True)
            return
        for n, nm in enumerate(elems):
            if nm:
                src = vals[n] if len(vals) > 1 else expr_str
                target[nm] = self.expr_eval.expression_pat(
                    PatternFileReader._map_subst_index(src, var, n), 0)[0]
        if set_check:
            self.state.check_constraints[var] = _check_syms(elems)

    def map_processing(self, i):
        """`.map` — シンボル表とそのチェックを 1 行で書く。

        `.unordered` では名前と値をその変数だけの表に入れる（Z80 の C レジスタと C キャリー）。
        """
        if self.state.unordered:
            var = self._dir_var(i[1].strip() if len(i) >= 2 else '')
            if var is not None:
                tbl = {}
                self.map_apply(i, into=tbl)
                self.state.var_tables[var] = tbl
            return True
        self.map_apply(i)
        return True

    def unordered_processing(self, i):
        """`.unordered` — 宣言だけ（中身は _pat_unordered_plan() が扱う）。"""
        return True

    def free_processing(self, i):
        """`.free` — 名前をすべての表（シンボル・`.sub`・`.check` の候補、変数なら
        その `.check` / `.enum` / `.reloc`）から外す。位置依存。
        """
        st = self.state
        names = (i[2] if len(i) >= 3 and i[2] else (i[1] if len(i) >= 2 else ''))
        if not names.strip():
            return self._err(".free: needs '.free <name,name,...>'.")
        for nm in names.split(','):
            nm = nm.strip()
            if not nm:
                continue
            key = StringUtils.upper(nm)
            for d in (st.symbols, st.strsymbols, st.arrsymbols):
                d.pop(key, None)
            st.arrgen += 1
            st.freed_subs.add(key)
            for var, syms in st.check_constraints.items():
                st.check_constraints[var] = [x for x in syms if x != key]
            v = nm.translate(_ALOWER)
            if v and PatternMatcher._var_name_at(v, 0) == len(v):
                for d in (st.check_constraints, st.reloc_constraints, st.reloc_masks,
                          st.reloc_pairs, st.enum_defs):
                    d.pop(v, None)
        return True

    def echo_processing(self, i):
        """`.echo` — 本文行から標準エラーへ印字する（ワードは出さない）。"""
        st = self.state
        if not st.should_report_errors() or st.relax.pass1_size_mode:
            return True
        items, err = _echo_items_cached(i[1])
        if err is not None:
            return True
        parts = []
        for k, v in items:
            if k == 's':
                parts.append(v)
                continue
            # 裸の名前は 文字列シンボル → 配列シンボル（集合も）→ 式 の順。
            nm = bare_name_of(v)
            if nm is not None:
                key = StringUtils.upper(nm)
                if key in st.strsymbols:
                    parts.append(st.strsymbols[key])
                    continue
                if key in st.arrsymbols:
                    parts.append('[' + ', '.join(
                        '"' + e.replace('\0', '\\0') + '"' if isinstance(e, str)
                        else str(_mini_signed(e)) for e in st.arrsymbols[key]) + ']')
                    continue
            val = self.expr_eval.expression_pat(v, 0)[0]
            parts.append('UNDEF' if _undef(val) else _mini_signed(val))
        _echo_write(parts)
        return True

    def _onoff(self, i, dname):
        """`on` / `off` の引数（省略は on）。1 / 0、誤りは None（診断済み）。"""
        arg = next((StringUtils.upper(f.strip()) for f in i[1:] if f and f.strip()), '')
        if arg in ('', 'ON'):
            return 1
        if arg == 'OFF':
            return 0
        self.state.diag(f" error - {dname}: expected 'on' or 'off' ('{arg}').", set_error=True)
        return None

    def passthru_processing(self, i):
        """`.passthru` — どのパターンにも当たらない行をエラーにせず素通しする。"""
        v = self._onoff(i, '.passthru')
        if v is not None:
            self.state.passthru = v
        return True

    def eol_processing(self, i):
        """`.eol` — 1 ソース行につき 1 行の改行を自動で入れる。"""
        v = self._onoff(i, '.eol')
        if v is not None:
            self.state.eol = v
        return True

    def textmode_processing(self, i):
        """`.textmode` — テキスト置換モード（ラベル・式・コメント・字下げを綴りのまま残す）。"""
        v = self._onoff(i, '.textmode')
        if v is not None:
            self.state.textmode = self.state.passthru = self.state.eol = v
        return True

    def enum_processing(self, i):
        """`.enum` — 要素のリストを取る位置を宣言する（68000 の MOVEM など）。"""
        st = self.state
        var_field = i[1].strip() if len(i) >= 2 else ''
        names_field = i[2] if len(i) >= 3 else ''
        expr_field = i[3] if len(i) >= 4 else ''
        var = self._dir_var(var_field)
        if var is None:
            return self._err(f".enum: variable should be a lower case name ('{var_field}').")
        names = []
        for nm in self.elem_list_expand(names_field):
            if nm and nm not in names:
                names.append(nm)
        if not names:
            st.diag(" error - .enum: no enumeration element is given.", set_error=True)
        elif not expr_field.strip():
            st.diag(" error - .enum: the value expression is missing.", set_error=True)
        else:
            st.enum_defs[var] = (tuple(names), expr_field)
        return True

    def as_processing(self, i):
        """`.as <変数,...> = <変数>` — 写し元の変数の `.check` / `.enum` / `.reloc`（と
        `.unordered` の `.map` の表）を、その位置で写し先の変数へ写す。写し元に無いものは
        写し先からも外す。後で写し元を変えても写し先は変わらない。caxx.c の dir_as() と同じ。
        """
        st = self.state
        dsts, src = _as_names(i)
        if not dsts or not src:
            return self._err(".as: needs '.as <variable,...> = <variable>'.")
        vs = []
        for f in dsts + [src]:
            v = self._dir_var(f)
            if v is None:
                return self._err(f".as: variable should be a lower case name ('{f}').")
            vs.append(v)
        sv = vs.pop()
        for dv in vs:
            if dv == sv:
                continue
            for d in (st.check_constraints, st.reloc_constraints, st.reloc_masks,
                      st.reloc_pairs, st.enum_defs, st.var_tables):
                if sv in d:
                    d[dv] = d[sv]
                else:
                    d.pop(dv, None)
        return True

    def clrenum_processing(self, i):
        """`.clear enum` — `.enum` の宣言を外す（引数なしで全部）。"""
        return self._clear_var_dir(i, '.clear enum', (self.state.enum_defs,), False)

    def errmsg_processing(self, i):
        """`.error n = "文言"` — エラーコードの文言を足す・上書きする。"""
        st = self.state
        n_field = i[1].strip() if len(i) >= 2 else ''
        msg_field = i[2] if len(i) >= 3 else ''
        if not n_field:
            return self._err(".error directive requires an error code (number).")
        st.error_undefined_label = False
        n, _idx = self.expr_eval.expression_pat(n_field, 0)
        bad = st.error_undefined_label or _is_undef_derived(n)
        st.error_undefined_label = False
        n_int = None
        if not bad:
            try:
                n_int = int(n)
            except (OverflowError, ValueError, TypeError):
                pass
        if n_int is None or n_int != n or not 0 <= n_int <= 1000000:
            return self._err(f".error: error code must be a non-negative integer (0-1000000), got {n_field!r}.")
        if not msg_field.strip().startswith('"'):
            return self._err(f".error: message must be a double-quoted string, got {msg_field!r}.")
        if n_int >= len(st.errors):
            st.errors.extend([''] * (n_int + 1 - len(st.errors)))
        st.errors[n_int] = StringUtils.get_string(msg_field.strip())
        return True


# パターンファイルのディレクティブ → DirectiveProcessor のハンドラ名。
_PAT_DIRECTIVE_HANDLERS = {
    '.set': 'set_symbol', '.clear set': 'clear_symbol', '.padding': 'paddingp',
    '.bits': 'bits', '.symbolc': 'symbolc', '.vliw': 'vliwp',
    '.vliw slots': 'vliw_slots', '.vliw reloc': 'vliw_reloc',
    '.check': 'check_processing', '.clear check': 'clrcheck_processing',
    '.reloc': 'reloc_processing', '.clear reloc': 'clrreloc_processing',
    '.map': 'map_processing', '.clear map': 'clrmap_processing', '.free': 'free_processing',
    '.passthru': 'passthru_processing', '.eol': 'eol_processing',
    '.textmode': 'textmode_processing', '.enum': 'enum_processing',
    '.clear enum': 'clrenum_processing', '.error': 'errmsg_processing',
    '.echo': 'echo_processing', '.unordered': 'unordered_processing',
    '.as': 'as_processing', '.epic': 'epic',
}
# ELF 記述の宣言（ソースを読む前に register_elfdecls() が先に通す）。
_ELF_DECL_HANDLERS = {n: n[1:].replace(' ', '_') + '_processing' for n in (
    '.elf', '.elftype', '.elf machine', '.elf data', '.elf header', '.elfsection', '.elftype mask',
    '.elftype extra', '.elf diff', '.elftype encode', '.elfsection link', '.elfgroup', '.elfcfi',
    '.elfcfi init', '.elfcfi reg', '.elftype unaligned', '.coff', '.cofftype', '.coffsection',
    '.coffsymbol')}
_ELF_DECL_HANDLERS['.elftype diff'] = 'elf_diff_processing'
_ELF_DECL_HANDLERS.update(dict.fromkeys(DirectiveProcessor._ELF_CHOICES, 'elf_choice'))
_ELF_DECL_HANDLERS.update(dict.fromkeys(DirectiveProcessor._ELF_NAMES, 'elf_name'))
_ELF_DECL_HANDLERS.update(dict.fromkeys(DirectiveProcessor._ELF_TYPELISTS, 'elf_typelist'))
_PAT_DIRECTIVE_HANDLERS.update(_ELF_DECL_HANDLERS)
_PAT_DIRECTIVE_HANDLERS.update((n, 'vliw_nest') for n in _VLIW_NEST_NAMES)
_PAT_DIRECTIVES = frozenset(_PAT_DIRECTIVE_HANDLERS)

_CONST_SETSYM_RE = re.compile(r"^[\s0-9+\-*/%()<>|&^~]+$|^\s*0[xX][0-9a-fA-F]+\s*$")
_PLAIN_NUM_RE = re.compile(r"^\s*(?:0[xX][0-9a-fA-F]+|[0-9]+)\s*$")
_SETSYM_MISS = object()


def _pat_is_directive(i):
    """そのパターン行がディレクティブか。"""
    return bool(i) and i[0] in _PAT_DIRECTIVES


# 性質を並べて書ける ELF 宣言（読み込みのときに 1 項目 1 行の宣言へ開く）。
_ELF_COMPACT = {'.elf': 0, '.elftype': 1, '.elfsection': 2, '.elfcfi': 3}
_ELF_PLAIN_KEYS = ('class', 'rela', 'builtin', 'pcguess', 'relax', 'unit', 'rinfo',
                   'extern', 'dwarf')
_ELF_HDR_KEYS = ('type', 'flags', 'version', 'entry', 'osabi', 'abiversion')


# 古い宣言の名前。パターンファイルに書くと、知らない宣言として誤りになる（表に無い名前の行はふつうのパターンになる）。
_OLD_DECLS = frozenset((
    # いまは `.elf`・`.elftype`・`.elfsection`・`.elfcfi` の性質で書く
    '.elfmachine', '.elfclass', '.elfrela', '.elfwidth', '.elfextern', '.elfdwarf', '.elfheader',
    '.elfpcguess', '.elfrelax', '.elfbuiltin', '.elfrinfo', '.elfunit', '.elffield', '.elfanchor',
    '.elfresolve', '.elfextra', '.elfdiff', '.elfencode', '.elfunaligned', '.elflink',
    '.elfcfiinit', '.elfcfireg',
    # いまは `.vliw` の `slots=`・`format=`・`reloc=`・`nest=` で書く
    '.vliwlayout', '.vliwreloc', '.vliwsub') + tuple(f'.vliwsub{k}' for k in range(2, 256)))


def _elf_attrs(fields):
    """空白で区切った `名前` / `名前=値` の並びを [(綴り, 名前, 値か None)] にする。

    `"` の中の空白では切らず、値全体を囲む `"` は外す。名前は小文字にそろえる。
    """
    out = []
    for f in fields:
        i, n = 0, len(f)
        while i < n:
            if f[i] in ' \t':
                i += 1
                continue
            st, quoted = i, False
            while i < n and (quoted or f[i] not in ' \t'):
                if f[i] == '"':
                    quoted = not quoted
                i += 1
            tok = f[st:i]
            key, eq, val = tok.partition('=')
            if len(val) >= 2 and val[0] == '"' and val[-1] == '"':
                val = val[1:-1]
            out.append((tok, key.translate(_ALOWER), val if eq else None))
    return out


def _elf_attr_field(row):
    """性質の並びが始まる欄（第 3 欄以降で英字から始まる最初の欄。無ければ 6）。"""
    for k in range(2, 6):
        c = row[k].lstrip(' \t')[:1]
        if 'a' <= c <= 'z' or 'A' <= c <= 'Z':
            return k
    return 6


_VLIW_NEST_KEYS = ('nest', 'bits', 'insn', 'template', 'slots', 'func')
_VLIW_FORMAT_KEYS = ('format', 'bits', 'template', 'slots')
_VLIW_MAIN_KEYS = ('bits', 'insn', 'template', 'side', 'nop', 'mode', 'first', 'slots',
                   'reloc', 'pc', 'reltype')


def _vliw_expand_row(row):
    """`.vliw <名前>=<値> ...` を、束の大きさ（`.vliw`）・欄（`slots=`）・入れ子（`nest=1`〜）・
    リロケーション（`reloc=`）の内部の行に開く。

    `nest=` があれば入れ子の形、`format=` があれば番号つきの形式。知らない性質は `.elf` の行に残し、
    elf_processing() が誤りにする。caxx.c の vliw_expand_row()、faxx の xv-vliw と同じ規則である。
    """
    out = []

    def put(*f):
        out.append((list(f) + [''] * 6)[:6])

    attrs = _elf_attrs(row[1:])
    g = {k: v for _t, k, v in attrs if v is not None}
    for tok, k, v in attrs:
        if k == 'nop' and v is not None:
            g[k] = tok.partition('=')[2]        # 引用符は「命令で埋める」の印なので残す
    lv = g.get('nest', '1')
    if not (re.fullmatch('[1-9][0-9]{0,2}', lv) and int(lv) <= 255):
        lv = ''
    keys = _VLIW_NEST_KEYS if 'nest' in g else _VLIW_FORMAT_KEYS if 'format' in g else _VLIW_MAIN_KEYS
    for tok, k, v in attrs:
        if (v is None or k not in keys or (k == 'nest' and not lv)
                or (k in ('pc', 'reltype') and not g.get('reloc'))):
            put('.elf', '.vliw', tok)
    if 'nest' in g:
        if lv:
            put('.vliw nest=' + lv, g.get('bits', ''), g.get('insn', ''),
                g.get('template', '0'), g.get('slots', ''), g.get('func', ''))
        return out
    if 'format' in g:
        put('.vliw slots', g.get('template', '0'), g.get('slots', ''), g['format'], g.get('bits', ''))
        return out
    if not attrs or any(k in g for k in ('bits', 'insn', 'nop', 'mode', 'first', 'side')) or ('template' in g and 'slots' not in g):
        put('.vliw', g.get('bits', ''), g.get('insn', ''), '0' if 'slots' in g else g.get('template', '0'),
            g.get('nop', '0'), ','.join((g.get('mode', 'fixed'), g.get('first', 'high'), g.get('side', 'right'))))
    if 'slots' in g:
        put('.vliw slots', g.get('template', '0'), g['slots'])
    if 'reloc' in g:
        put('.vliw reloc', g['reloc'], g.get('pc', ''), g.get('reltype', ''))
    return out


def _epic_name_at(s, k):
    """s の k から始まる索引の名前（大文字で始まる英数字と `_`。前が語や `#` などなら名前ではない）。無ければ ''。"""
    if not 'A' <= s[k] <= 'Z' or (k and (s[k - 1].isascii() and s[k - 1].isalnum() or s[k - 1] in "_#$@!.'")):
        return ''
    e = k
    while e < len(s) and s[e].isascii() and (s[e].isalnum() or s[e] == '_'):
        e += 1
    return s[k:e]


def _epic_subst(s, names, depth=0):
    """索引の並びの中の、`.epic <名前>=...` で決めた名前を集合に置き換える（`{ }` の中では並びのまま）。"""
    out = []
    k = 0
    while k < len(s):
        nm = _epic_name_at(s, k)
        if nm:
            v = names.get(nm)
            out.append(nm if v is None else v if depth else '{' + v + '}')
            k += len(nm)
            continue
        depth += (s[k] == '{') - (s[k] == '}')
        out.append(s[k])
        k += 1
    return ''.join(out)


def _epic_expand_row(row, names):
    """`.epic <名前>=<索引>,... ...` は索引の名前を names に覚え、表の行は名前を開いて `order=`・`format=` を
    第 3・4 欄に置く。caxx.c の epic_expand_row()、faxx の xv-epic と同じ規則である。"""
    out = []

    def bad(tok):
        out.append(['.elf', '.epic', tok, '', '', ''])

    if row[1] == '':
        for tok, _k, v in _elf_attrs(row[2:]):
            nm = _epic_name_at(tok, 0)
            if nm and v and tok[len(nm):len(nm) + 1] == '=':
                names[nm] = _epic_subst(v, names, 1)
            else:
                bad(tok)
        return out
    attrs = _elf_attrs(row[3:])
    g = {k: v for _t, k, v in attrs if v is not None}
    for tok, k, v in attrs:
        if v is None or k not in ('order', 'format'):
            bad(tok)
    out.append(['.epic', _epic_subst(row[1], names), row[2], g.get('order', ''), g.get('format', ''), ''])
    return out


def _elf_expand_row(row):
    """`.elf` と、性質を並べた `.elftype` / `.elfsection` / `.elfcfi` を 1 項目 1 行の宣言の並びに開く。

    知らない性質は `.elf` の行に残し、elf_processing() が誤りにする。caxx.c の elf_expand_row()、
    faxx の elf-expand と同じ規則である。
    """
    out = []

    def put(*f):
        out.append((list(f) + [''] * 6)[:6])

    if row[0] in _OLD_DECLS:
        put('.elf', row[0], '', '1')
        return out
    kind = _ELF_COMPACT[row[0]]
    if kind == 0:
        attrs = _elf_attrs(row[1:])
        given = {k: v for _t, k, v in attrs if v is not None}
        data = {}
        for tok, k, v in attrs:
            if v is None:
                put('.elf', '.elf', tok)
            elif k == 'machine':
                put('.elf machine', v, given.get('name', ''))
            elif k == 'name' and 'machine' in given:
                pass
            elif k in _ELF_PLAIN_KEYS:
                put('.elf ' + k, v)
            elif k in _ELF_HDR_KEYS:
                put('.elf header', k, v)
            elif k == 'data' and v.count(',') <= 3:
                for n, t in enumerate(v.split(',')):
                    if t:
                        put('.elf data', str(1 << n), t)
                        data[1 << n] = t
            elif len(k) == 5 and k[:4] == 'data' and '1' <= k[4] <= '8':
                put('.elf data', k[4], v)
                data[int(k[4])] = v
            elif len(k) == 5 and k[:4] == 'diff' and '1' <= k[4] <= '8':
                a, _c, b = v.partition(',')
                put('.elf diff', k[4], a, b)
            else:
                put('.elf', '.elf', tok)
        # `class=` と同じ行にその幅のデータの型があれば、外部参照と DWARF の既定の型にもなる。
        t = data.get({'32': 4, '64': 8}.get(given.get('class')), '')
        if t and t != '0':
            for k in ('extern', 'dwarf'):
                if k not in given:
                    put('.elf ' + k, t)
        return out

    ty = row[1]
    if kind == 3:
        sub = ty.strip(' \t').translate(_ALOWER)
        if sub == 'init':
            put('.elfcfi init', row[2])
        elif sub == 'reg':
            for tok, k, v in _elf_attrs(row[2:]):
                if v is None:
                    put('.elf', '.elfcfi', tok)
                else:
                    put('.elfcfi reg', k, v)
        else:
            return [row]
        return out

    n = _elf_attr_field(row)
    # `.elftype` の幅の後ろと `.elfsection` の名前の後ろは性質だけ。ほかの欄は誤り。
    if ty:
        bad = [t for t in (f.strip(' \t') for f in row[4 if kind == 1 else 2:n]) if t]
        if bad:
            put('.elf', row[0], bad[0])
            return out
    if n == 6 or not ty:
        return [row]
    attrs = _elf_attrs(row[n:])
    given = {k: v for _t, k, v in attrs if v is not None}
    base = row[:n] + [''] * (6 - n)
    if kind == 2:
        for k, key in ((2, 'flags'), (3, 'type'), (4, 'align'), (5, 'entsize')):
            if key in given:
                base[k] = given[key]
        if any(base[2:]):
            out.append(base)
        if 'link' in given or 'info' in given:
            put('.elfsection link', ty, given.get('link', ''), given.get('info', ''))
        for tok, k, v in attrs:
            if v is None or k not in ('flags', 'type', 'align', 'entsize', 'link', 'info'):
                put('.elf', '.elfsection', tok)
        return out

    if n > 2:
        if any(k == 'pc' and v is None for _t, k, v in attrs):
            base[4] = '1'
        out.append(base)
    if 'mask' in given:
        put('.elftype mask', ty, given['mask'], given.get('offset', ''), given.get('shift', ''),
            given.get('bias', ''))
    for tok, k, v in attrs:
        if v is None:
            if k in ('resolve', 'anchor'):
                put('.elftype ' + k, ty)
            elif k != 'pc' or n == 2:
                put('.elf', '.elftype', tok)
        elif k in ('encode', 'diff', 'extra'):
            a, _c, b = v.partition(',')
            put('.elftype ' + k, ty, a, b)
        elif k == 'unaligned':
            put('.elftype unaligned', ty, v)
        elif k != 'mask' and not (k in ('offset', 'shift', 'bias') and 'mask' in given):
            put('.elf', '.elftype', tok)
    return out


# テキスト置換モードでバイトを出さずに綴りだけ通す組み込みディレクティブ。
_TEXTMODE_TEXT_ONLY_DIRS = frozenset((
    '.ORG', '.ALIGN', '.ZERO', '.ASCII', '.ASCIZ',
    '.RESB', '.RESW', '.RESD', '.RESQ',
    '.DB', '.DW', '.DD', '.DQ', '.DO', '.DY', '.DZ'))


def _expects_expr(t, idx):
    """その位置でパターンが式捕捉 `!` を待っているか。"""
    while idx < len(t) and t[idx] in ' \t' + SUB_OPEN + SUB_CLOSE:
        idx += 1 if t[idx] in ' \t' else 2
    return idx < len(t) and t[idx] == '!'


_SUB_NONNUM = re.compile(r'"|;|@@\[|\.call(?![0-9A-Za-z_])', re.A | re.I)


def _names_word(text, w):
    """text の文字列の外に、語 w があるか。"""
    i = 0
    while i < len(text):
        if text[i] == '"':
            i = _dq_end(text, i)
        elif text[i] in _WORD_CHARS:
            j = i
            while j < len(text) and text[j] in _WORD_CHARS:
                j += 1
            if text[i:j] == w:
                return True
            i = j
        else:
            i += 1
    return False


class PatternMatcher:
    """アセンブリ行とパターンの命令欄を照合する。

      match0          `!S{{表}}` のサブ表参照を展開して試す
      match0_brackets `[[ ]]` の省略可能部分を組み合わせを変えて試す
      match           1 文字ずつ突き合わせる本体

    当たったものすべてに特異度スコア (n_expr, -n_lit, n_sym) を付け、最小のものを採る
    （行の順序は結果に影響しない）。失敗した試行の束縛と -o の参照は巻き戻す。
    """

    def __init__(self, state, expr_eval, var_manager, symbol_manager, parser):
        self.state = state
        self.expr_eval = expr_eval
        self.var_manager = var_manager
        self.symbol_manager = symbol_manager
        self.parser = parser
        self.last_score = None
        self.last_match_score = None
        self._sub_spans = {}

    def remove_brackets(self, s, l):
        """番号（開き括弧の出現順、1 起点）で指した `[[ ]]` 群を中身ごと取り除く。"""
        serial = 0
        stack = []
        pairs = {}
        for i, ch in enumerate(s):
            if ch == OB:
                serial += 1
                stack.append((serial, i))
            elif ch == CB and stack:
                ser, open_pos = stack.pop()
                pairs[ser] = (open_pos, i)
        drop = set()
        for index in l:
            if index in pairs:
                drop.update(range(pairs[index][0], pairs[index][1] + 1))
        return ''.join(c for k, c in enumerate(s) if k not in drop)

    @staticmethod
    def _var_name_at(t, i):
        """その位置のパターン変数名の長さ（変数名でなければ 0）。"""
        if i >= len(t) or not ('a' <= t[i] <= 'z'):
            return 0
        n = 1
        while i + n < len(t) and ('a' <= t[i + n] <= 'z'
                                  or _ad(t[i + n]) or t[i + n] == '_'):
            n += 1
        return n

    def _var_declare(self, name):
        """変数名を「この行で使われた名前」として登録する。"""
        if name:
            self.state.varnames.add(name)
        return name

    def _enum_capture(self, s, idx, edef):
        """`!E` の位置で要素のリストを読む。返り値は (値, 次の位置) か None。

        `,` と `/` が区切り、`first-last` は列挙順の範囲（逆順は範囲にせず `-` を
        パターンに委ねる）。区切りは次の要素が続くときだけ食べる。
        """
        names = edef[0]
        present = set()
        k1, e1 = _enum_name_at(s, StringUtils.skipspc(s, idx), names)
        if k1 < 0:
            return None
        while True:
            pos = e1
            pr = StringUtils.skipspc(s, e1)
            if pr < len(s) and s[pr] == '-':
                k2, e2 = _enum_name_at(s, StringUtils.skipspc(s, pr + 1), names)
                if k2 >= k1:
                    present.update(range(k1, k2 + 1))
                    pos = e2
                else:
                    present.add(k1)
            else:
                present.add(k1)
            ps = StringUtils.skipspc(s, pos)
            if ps < len(s) and s[ps] in ',/':
                k3, e3 = _enum_name_at(s, StringUtils.skipspc(s, ps + 1), names)
                if k3 >= 0:
                    k1, e1 = k3, e3
                    continue
            break
        v = self._enum_eval(edef, present)
        return None if v is None else (v, pos)

    def _enum_eval(self, edef, present):
        """`.enum` の式を、現れた要素だけ値を持つ（ほかは 0）状態で評価する。

        `.set` の無い要素があれば None（パターンを不一致にする）。
        """
        names, expr = edef
        values = []
        for k, nm in enumerate(names):
            if k not in present:
                values.append(0)
                continue
            v = self.symbol_manager.get(nm)
            if v == "":
                return None
            values.append(v)
        prev = self.state.enum_bindings
        self.state.enum_bindings = (names, values)
        try:
            return self.expr_eval.expression_pat(expr, 0)[0]
        finally:
            self.state.enum_bindings = prev

    def _cap_text(self, a, s, b, e, stopchar=chr(0)):
        """捕捉した s[b:e] の綴りを変数 a に覚える（止め文字と前後の空白は落とす）。caxx.c の cap_text_set()。"""
        raw = s[b:e]
        if stopchar != chr(0) and raw.endswith(stopchar):
            raw = raw[:-1]
        self.state.vars_text[a] = raw.strip(' \t' + chr(0))

    @staticmethod
    def _var_stopchar(t, idx_t):
        """変数名の後ろの `\\c` 止め文字を読む。返り値は (止め文字, 次の位置, 閉じ印の段)。

        `!S{{表}}` の閉じ印が変数名と `\\c` の間にあれば、式を読み終えた位置で閉じる。
        caxx.c の pat_var_stopchar() と同じ規則である。
        """
        j = StringUtils.skipspc(t, idx_t)
        closes = []
        while j + 1 < len(t) and t[j] == SUB_CLOSE:
            closes.append(t[j + 1])
            j = StringUtils.skipspc(t, j + 2)
        if j < len(t) and t[j] == '\\':
            j += 1
            # `\` で終わるパターン（欄の末尾の空白を落とした `!n \ ` など）は止め文字なしとして
            # 終端で止まる。以前は終端の 1 つ先へ進み、パターンの終わりを越えて読んで落ちた。
            if j >= len(t) or t[j] == chr(0):
                return chr(0), j, closes
            return t[j], j + 1, closes
        return chr(0), StringUtils.skipspc(t, idx_t), []

    def _sub_mark(self, m, k, idx_s):
        """`!S{{表}}` の開き印・閉じ印に当たったソース上の位置を覚える。"""
        if m == SUB_OPEN:
            self._sub_spans[k] = [idx_s, idx_s]
        else:
            self._sub_spans.setdefault(k, [idx_s, idx_s])[1] = idx_s

    @staticmethod
    def _skip_stop(s, idx_s, stopchar):
        """止め文字 stopchar がソースのその位置にあれば食べる。"""
        if stopchar != chr(0) and idx_s < len(s) and s[idx_s] == stopchar:
            return idx_s + 1
        return idx_s

    def _cap_float(self, s, t, idx_s, idx_t, a, kind):
        """`!Fx` / `!Dx` — 浮動小数点の式を読み、IEEE-754 のビット列を a に束縛する。

        返り値は (当たったか, 次の idx_s, 次の idx_t)。
        """
        st = self.state
        stopchar, idx_t, closes = self._var_stopchar(t, idx_t)
        cap_start = idx_s
        st.expr_missing = False
        try:
            v, idx_s = self.expr_eval.expression_esc_float(s, idx_s, stopchar)
        finally:
            st.elf.capturing_var = None
        for k in closes:
            self._sub_mark(SUB_CLOSE, k, idx_s)
        self._cap_text(a, s, cap_start, idx_s, stopchar)
        fmt, bits = ('>f', 32) if kind == 'F' else ('>d', 64)
        try:
            # 未定義は 0（報告済み）。整数は 256 ビットの符号付きとして（caxx.c と同じ）。
            v = 0.0 if _undef(v) else float(_float_int(v))
            v = int.from_bytes(struct.pack(fmt, v), "big")
        except (OverflowError, ValueError, struct.error):
            st.diag(f" error - !{kind}: cannot convert value to float{bits}; using 0.", set_error=True)
            v = 0
        self.var_manager.put(a, v)
        if st.expr_missing:
            return False, idx_s, idx_t
        return True, self._skip_stop(s, idx_s, stopchar), idx_t

    def _cap_quad(self, s, t, idx_s, idx_t, a):
        """`!Qx` — 4 倍精度の式。綴りを binary128 として評価し、だめなら倍精度の値を %.17g で。"""
        st = self.state
        stopchar, idx_t, closes = self._var_stopchar(t, idx_t)
        q_start = idx_s
        st.expr_missing = False
        d0_prev = (st.fdiv0_defer, st.fdiv0_seen)
        st.fdiv0_defer, st.fdiv0_seen = True, False
        try:
            v, q_end = self.expr_eval.expression_esc_float(s, idx_s, stopchar)
        finally:
            st.elf.capturing_var = None
            d0 = st.fdiv0_seen
            st.fdiv0_defer, st.fdiv0_seen = d0_prev
        for k in closes:
            self._sub_mark(SUB_CLOSE, k, q_end)
        self._cap_text(a, s, q_start, q_end, stopchar)
        raw = s[q_start:q_end]
        if stopchar != chr(0) and raw.endswith(stopchar):
            raw = raw[:-1]
        # 前後の空白は落とさず、終端の NUL だけ落とす（caxx.c と同じ）。
        raw = raw.split(chr(0), 1)[0]
        if len(raw) > 4 and raw.startswith('qad{') and raw.endswith('}'):
            raw = raw[4:-1]
        # 4 倍精度の式として評価し、だめなら倍精度の値を %.17g で（caxx.c と同じ順）。
        if _undef(v):
            h = '0' * 32
        else:
            try:
                if not raw:
                    raise ValueError
                h = IEEE754Converter.decimal_eval_expr(raw)
                d0 = False
            except (ValueError, ZeroDivisionError):
                h = IEEE754Converter.decimal_to_ieee754_128bit_hex(
                    raw if raw in ('inf', '-inf', 'nan') else _g17(_float_of(v)))
        if d0:
            st.diag(" error - Division by 0 error.", set_error=True)
        self.var_manager.put(a, int(h, 16))
        if st.expr_missing:
            return False, q_end, idx_t
        return True, self._skip_stop(s, q_end, stopchar), idx_t

    def _cap_label(self, s, t, idx_s, idx_t, a):
        """`!Lx` — 式の値と綴りの両方を捕らえる（`.textmode` では未定義ラベルを 0 として続ける）。"""
        st = self.state
        ev = self.expr_eval
        stopchar, idx_t, closes = self._var_stopchar(t, idx_t)
        text_start = idx_s
        st.elf.capturing_var = a
        cap_prior = st.error_undefined_label
        st.error_undefined_label = False
        st.expr_missing = False
        lcap_prior = st._textmode_lcap
        if st.textmode:
            st._textmode_lcap = True
        sfx_prior = st.ref_sfx_off
        st.ref_sfx_off = self._at_follows(t, idx_t)
        try:
            v, idx_s = ev.expression_esc(s, idx_s, stopchar)
        finally:
            st.elf.capturing_var = None
            st._textmode_lcap = lcap_prior
            st.ref_sfx_off = sfx_prior
        cap_undef = st.error_undefined_label
        for k in closes:
            self._sub_mark(SUB_CLOSE, k, idx_s)
        raw = s[text_start:idx_s]
        if stopchar != chr(0) and raw.endswith(stopchar):
            raw = raw[:-1]
        self._cap_text(a, s, text_start, idx_s, stopchar)
        _elf_v2l_finish(st, a, raw, ev.loc_counter_value)
        if st.textmode:
            st.error_undefined_label = cap_prior
            if cap_undef or _is_undef_derived(v):
                v = 0
            self.var_manager.put_tagged(a, v, False)
        else:
            st.error_undefined_label = cap_prior or cap_undef
            self.var_manager.put_tagged(a, v, cap_undef)
        if st.expr_missing:
            return False, idx_s, idx_t
        return True, self._skip_stop(s, idx_s, stopchar), idx_t

    @staticmethod
    def _at_follows(t, idx_t):
        """パターンの idx_t（式の変数の後ろ）の次の文字が `@` か（空白と `!S{{表}}` の印は飛ばす）。

        そのときは捕捉する式の中でソースの `@型名` を読まない（`!a@!b`・`!v@L` の `@` はパターンの文字）。
        caxx.c の pat_at_follows() と同じ。
        """
        j = StringUtils.skipspc(t, idx_t)
        while j + 1 < len(t) and t[j] in (SUB_OPEN, SUB_CLOSE):
            j = StringUtils.skipspc(t, j + 2)
        return t[j:j + 1] == '@'

    def _cap_expr(self, s, t, idx_s, idx_t, a, factor_only):
        """`!x`（止め文字までの式）と `!!x`（因子 1 個）。"""
        st = self.state
        ev = self.expr_eval
        if factor_only:
            stopchar, closes = chr(0), ()
        else:
            stopchar, idx_t, closes = self._var_stopchar(t, idx_t)
        st.elf.capturing_var = a
        cap_prior = st.error_undefined_label
        st.error_undefined_label = False
        cap_start = idx_s
        st.expr_missing = False
        sfx_prior = st.ref_sfx_off
        st.ref_sfx_off = self._at_follows(t, idx_t)
        try:
            if factor_only:
                v, idx_s = ev.factor(s, idx_s)
            else:
                v, idx_s = ev.expression_esc(s, idx_s, stopchar)
        finally:
            st.elf.capturing_var = None
            st.ref_sfx_off = sfx_prior
        for k in closes:
            self._sub_mark(SUB_CLOSE, k, idx_s)
        _elf_v2l_finish(st, a, s[cap_start:idx_s], ev.loc_counter_value)
        self._cap_text(a, s, cap_start, idx_s, stopchar)
        cap_undef = st.error_undefined_label
        st.error_undefined_label = cap_prior or cap_undef
        self.var_manager.put_tagged(a, v, cap_undef)
        if st.expr_missing:
            return False, idx_s, idx_t
        return True, self._skip_stop(s, idx_s, stopchar), idx_t

    def _cap_enum(self, s, idx_s, a):
        """`!Ex` — `.enum` の要素のリスト。返り値は (当たったか, 次の idx_s)。"""
        edef = self.state.enum_defs.get(a)
        if edef is None:
            return False, idx_s
        hit = self._enum_capture(s, idx_s, edef)
        if hit is None:
            return False, idx_s
        cap_start = idx_s
        v, idx_s = hit
        self.var_manager.put(a, v)
        self._cap_text(a, s, cap_start, idx_s)
        return True, idx_s

    def _cap_symset(self, s, idx_s, a, setkey):
        """`!Y集合[x]` — 集合の項目名を最長一致で読み、その番号を束縛する。"""
        arr = self.state.arrsymbols.get(setkey)
        if not arr:
            return False, idx_s
        yk, yend = _symset_item_at(s, idx_s, arr)
        if yk < 0:
            return False, idx_s
        self._cap_text(a, s, idx_s, yend)
        self.var_manager.put(a, yk)
        return True, yend

    def _cap_symbol(self, s, idx_s, a):
        """小文字の名前 — シンボルを 1 語読む（`.check` の候補・`.unordered` の `.map` の表に従う）。

        返り値は (当たったか, 次の idx_s)。`""` を許す `.check` では無くても当たる。
        """
        st = self.state
        prev_idx_s = idx_s
        allowed = st.check_constraints.get(a)
        allow_omit = allowed is not None and CHECK_OMIT in allowed
        # `.unordered` の `.map` の変数ごとの表があれば値はそこから（caxx.c の cap_sym_get()）。
        tbl = st.var_tables.get(a)
        sget = self.symbol_manager.get if tbl is None \
            else (lambda w_, t_=tbl: t_.get(StringUtils.upper(w_), ""))
        w, idx_s = self.parser.get_symbol_word(s, idx_s)
        v = sget(w)
        if v == "":
            # 語の途中の記号で切って短い名前を試す（`(IX-5)` の `IX`）。
            for cut in range(len(w) - 1, 0, -1):
                if w[cut] in _WORD_CHARS:
                    continue
                v2 = sget(w[:cut])
                if v2 != "":
                    w, v, idx_s = w[:cut], v2, prev_idx_s + cut
                    break
        ok = v != "" and idx_s != prev_idx_s and (allowed is None or w in allowed)
        if not ok and allowed:
            best = ''
            for nm in allowed:
                if nm and len(nm) > len(best) and \
                        StringUtils.upper(s[prev_idx_s:prev_idx_s + len(nm)]) == nm:
                    best = nm
            if best:
                v2 = sget(best)
                if v2 != "":
                    w, v, idx_s, ok = best, v2, prev_idx_s + len(best), True
        if not ok:
            if not allow_omit:
                return False, idx_s
            self.var_manager.put(a, VAR_UNDEF)
            st.vars_text[a] = ''
            return True, prev_idx_s
        self.var_manager.put(a, v)
        self._cap_text(a, s, prev_idx_s, idx_s)
        return True, idx_s

    def match(self, s, t):
        """ソース行 s とパターン t を 1 文字ずつ突き合わせる。

        大文字・数字・記号は文字定数、小文字の名前はシンボル、`!x` は式、`!!x` は因子、
        `!F/!D/!Q` は浮動小数点、`!L` は式とその綴り、`!E` は列挙リスト、
        `!Y集合[変数]` は集合の項目番号。当たれば last_score に特異度を残す。
        式の捕捉で因子が欠けていればそのパターンは当たらない。
        """
        n_expr = n_sym = n_lit = 0
        # `[[xxx]]yyy` は `xxx yyy` として読む（rep と p が repp につながらない。caxx.c の pat_match()）。
        t = t.replace(OB, '').replace(CB, ' ')
        idx_s = StringUtils.skipspc(s, 0)
        idx_t = StringUtils.skipspc(t, 0)
        s += chr(0)
        t += chr(0)
        prev_alnum = False
        self._sub_spans = {}

        while True:
            s_sp = idx_s < len(s) and s[idx_s] in ' \t'
            t_sp = idx_t < len(t) and t[idx_t] in ' \t'
            idx_s = StringUtils.skipspc(s, idx_s)
            idx_t = StringUtils.skipspc(t, idx_t)
            while t[idx_t] == SUB_OPEN or t[idx_t] == SUB_CLOSE:
                self._sub_mark(t[idx_t], t[idx_t + 1], idx_s)
                idx_t += 2
                if t[idx_t] in ' \t':
                    t_sp = True
                idx_t = StringUtils.skipspc(t, idx_t)

            word_break = s_sp and not t_sp
            b = s[idx_s]
            a = t[idx_t]

            if a == chr(0) and b == chr(0):
                self.last_score = (n_expr, -n_lit, n_sym)
                return True

            if a == '\\':
                # ソースの `\ ` は ESC_SPACE なので、パターンの `\ ` に当たる。
                idx_t += 1
                if not (idx_t < len(t) - 1 and t[idx_t] == (' ' if b == ESC_SPACE else b)):
                    return False
                lit_alnum = t[idx_t] in _AALNUM
                if lit_alnum and prev_alnum and word_break:
                    return False
                idx_t += 1
                idx_s += 1
                n_lit += 1
                prev_alnum = lit_alnum
                continue
            if a in CAPITAL:
                if a != _AUP1.get(b, b) or (prev_alnum and word_break):
                    return False
                idx_s += 1
                idx_t += 1
                n_lit += 1
                prev_alnum = True
                continue
            if a == '!':
                prev_alnum = False
                n_expr += 1
                kind = t[idx_t + 1]
                idx_t += 2
                if kind == chr(0):
                    return False
                if kind not in 'FDQLEY!':
                    # `!x` — 式（変数名は ! の直後から）
                    idx_t -= 1
                    kind = ''
                if kind == 'Y':
                    # `!Y集合[変数]`
                    sl = self._var_name_at(t, idx_t)
                    if sl == 0:
                        return False
                    setkey = StringUtils.upper(t[idx_t:idx_t + sl])
                    idx_t += sl
                    if t[idx_t] != '[':
                        return False
                    idx_t += 1
                nl = self._var_name_at(t, idx_t)
                if nl == 0:
                    return False
                a = self._var_declare(t[idx_t:idx_t + nl])
                idx_t += nl

                if kind in ('F', 'D'):
                    ok, idx_s, idx_t = self._cap_float(s, t, idx_s, idx_t, a, kind)
                elif kind == 'Q':
                    ok, idx_s, idx_t = self._cap_quad(s, t, idx_s, idx_t, a)
                elif kind == 'L':
                    ok, idx_s, idx_t = self._cap_label(s, t, idx_s, idx_t, a)
                elif kind == 'E':
                    ok, idx_s = self._cap_enum(s, idx_s, a)
                elif kind == 'Y':
                    if t[idx_t] != ']':
                        return False
                    idx_t += 1
                    ok, idx_s = self._cap_symset(s, idx_s, a, setkey)
                    n_expr -= 1
                    n_sym += 1
                else:
                    ok, idx_s, idx_t = self._cap_expr(s, t, idx_s, idx_t, a, kind == '!')
                if not ok:
                    return False
                continue
            if a in LOWER:
                prev_alnum = False
                nl = self._var_name_at(t, idx_t)
                a = self._var_declare(t[idx_t:idx_t + nl])
                idx_t += nl
                ok, idx_s = self._cap_symbol(s, idx_s, a)
                if not ok:
                    return False
                n_sym += 1
                continue
            if a == '+' and b == '-' and _expects_expr(t, idx_t + 1):
                idx_t += 1
                n_lit += 1
                prev_alnum = False
                continue
            if a != b:
                return False
            lit_alnum = a in _AALNUM
            if lit_alnum and prev_alnum and word_break:
                return False
            idx_t += 1
            idx_s += 1
            n_lit += 1
            prev_alnum = lit_alnum

    _MAX_COMBINATIONS = 1 << 16
    _SUB_MAX_DEPTH = 8

    @staticmethod
    def _find_sub_ref(t, start=0):
        """パターン中の最初の `!S{{表}}変数`。返り値は (開始, 終了, 表の名前, 変数名) か None。

        `\\` で逃がしたもの、表の名前として読めないもの、変数名が続かないものは飛ばす。
        """
        i = start
        while True:
            i = t.find('!S{{', i)
            if i < 0:
                return None
            j = t.find('}}', i + 4)
            if j < 0:
                return None
            if not (i > 0 and t[i - 1] == '\\'):
                name = t[i + 4:j]
                vl = PatternMatcher._var_name_at(t, j + 2)
                if _is_sub_name(name) and vl > 0:
                    return i, j + 2 + vl, name, t[j + 2:j + 2 + vl]
            i = j + 2

    def _sub_variants(self, t, depth=0):
        """サブ表参照を選択肢に展開し、(パターン, 束縛) を順に生む。

        エントリがさらに表を参照していれば再帰する（8 段まで）。内側の変数が先に束縛される。
        差し込んだ範囲は印ではさみ、印の後ろの 1 文字が段（束縛の並びの位置）になる。
        """
        ref = self._find_sub_ref(t)
        if ref is None:
            yield t, ()
            return
        start, end, name, var = ref
        self._var_declare(var)
        ref_text = '!S[' + name + ']'
        if depth >= self._SUB_MAX_DEPTH:
            self.state.diag(f" error - {ref_text}: sub table expansion exceeds "
                            f"maximum depth {self._SUB_MAX_DEPTH}.", set_error=True)
            return
        entries = self.state.sub_defs.get(name)
        if entries is None or StringUtils.upper(name) in self.state.freed_subs:
            self.state.diag(f" error - {ref_text}: no sub table named {name!r} "
                            f"(define it with '.sub {name} ... .endsub').",
                            set_error=True)
            return
        k = chr(ord('0') + depth)
        for ent_pat, ent_val in entries:
            nt = t[:start] + SUB_OPEN + k + ent_pat + SUB_CLOSE + k + t[end:]
            for vt, binds in self._sub_variants(nt, depth + 1):
                yield vt, ((var, ent_val),) + binds

    def _sub_bind(self, var, text):
        """サブ表エントリの値を変数に束縛する。

        値の綴りも覚える（sub_expand() が使う）。並び（2 つ以上か、文字列・`.call`・`@@[]`・`;`）は、式の中では
        `変数[添字]` で読む。caxx.c の pat_sub_bind() と同じ。
        """
        st = self.state
        items = [x.strip() for x in _split_top(text) if x.strip()]
        inner = st.vars_sub.get(items[0]) if len(items) == 1 else None
        num = all(not _SUB_NONNUM.match(x) and st.vars_sub.get(x, ('', True))[1] for x in items)
        v, bad = self._sub_value(text) if num else (0, False)
        self.var_manager.put(var, v)
        if bad:
            return
        if inner is not None:
            st.vars_sub[var] = inner
        elif items:
            one = num and len(items) == 1
            if not one and _names_word(text, var):
                st.diag(f" error - .sub: the value list {text.strip()!r} reads {var!r}, the variable that receives it; "
                        f"use another name.", set_error=True)
                return
            st.vars_sub[var] = (text.strip(), one)

    def _sub_value(self, expr_text):
        """サブ表エントリの値リストを調べて、数 1 つならその値（並びは 0。`変数[添字]` で読む）。

        要素の後ろに残った文字（`0x02,\\0x02` の `\\0x02`）や欠けた因子（`1+`）は binary_list と同じく
        誤りにする（黙って捨てない）。返り値は (値, 誤りがあったか)。caxx.c の pat_sub_value() と同じ。
        """
        st = self.state
        s = expr_text + chr(0)
        idx = 0
        bad = False
        vals = []
        while idx < len(s) and s[idx] != chr(0):
            if s[idx] == ',':
                idx += 1
                continue
            el = idx
            st.expr_missing = False
            v, idx = self.expr_eval.expression_pat(s, idx)
            bad |= _pat_missing(st, '.sub', s[el:idx])
            vals.append(v)
            if idx < len(s) and s[idx] == ',':
                idx += 1
                continue
            bad |= _pat_trailing(st, '.sub', 'an element', s, idx)
            break
        return (vals[0] if len(vals) == 1 else 0), bad

    def _try_save(self):
        """照合の試行の前の、変数の束縛と -o のラベル参照を写し取る。"""
        st = self.state
        e = st.elf
        return (dict(st.vars), dict(st.vars_undef), dict(st.vars_float), dict(st.vars_text), dict(st.vars_sub),
                len(e.label_refs_seen), dict(e.var_to_label), dict(e.insn_reloc_hint),
                dict(e.ref_rtypes))

    def _try_restore(self, saved):
        """失敗した試行のぶんを巻き戻す（当たらなかった選択肢が出力に化けないように）。"""
        st = self.state
        e = st.elf
        st.vars, st.vars_undef, st.vars_float, st.vars_text, st.vars_sub, n, e.var_to_label, \
            e.insn_reloc_hint, e.ref_rtypes = saved
        del e.label_refs_seen[n:]

    def match0(self, s, t):
        """サブ表の選択肢を順に試す。当たったら変数へ値と綴りを束縛して True。"""
        for vt, binds in self._sub_variants(t):
            saved = self._try_save()
            if self.match0_brackets(s, vt):
                spans = self._sub_spans
                for var, ent_val in reversed(binds):
                    self._sub_bind(var, ent_val)
                for k, (var, _ent_val) in enumerate(binds):
                    sp = spans.get(chr(ord('0') + k))
                    if sp is None:
                        self.state.vars_text[var] = ''
                    else:
                        self._cap_text(var, s, sp[0], sp[1])
                return True
            self._try_restore(saved)
        return False

    def match0_brackets(self, s, t):
        """`[[ ]]` の省略可能部分を、取り除く群を 0 個から増やして試す。

        群は 20 までが省略可能（超えたぶんは常に含める）。組み合わせが 65536 を超えた
        パターンは不一致とし、パターンごとに一度だけ警告する。どちらの警告も照合の溜め置きを
        通さずに出す（caxx.c と同じ）。
        """
        if '[[' not in t and ']]' not in t:
            if self.match(s, t):
                self.last_match_score = self.last_score
                return True
            return False
        st = self.state
        t = t.replace('[[', OB).replace(']]', CB)
        cnt = t.count(OB)
        sl = list(range(1, cnt + 1))
        if cnt > 20:
            if st.should_report_errors() and t not in st.relax.optgroups_warned:
                st.relax.optgroups_warned.add(t)
                st.diag(st._diag_locate(
                    f" warning - pattern has {cnt} optional groups (max 20); "
                    f"first 20 are treated as optional, "
                    f"remainder are always included."), set_error=False, force=True)
            sl = sl[:20]
            cnt = 20
        tried = 0
        for i in range(len(sl) + 1):
            for j in itertools.combinations(sl, i):
                tried += 1
                if tried > self._MAX_COMBINATIONS:
                    if st.should_report_errors() and t not in st.relax.combo_budget_warned:
                        st.relax.combo_budget_warned.add(t)
                        st.diag(st._diag_locate(
                            f" warning - a pattern with {cnt} optional group(s) exceeded the "
                            f"{self._MAX_COMBINATIONS}-combination match budget and was treated "
                            f"as non-matching; consider splitting it into multiple explicit "
                            f"pattern entries."), set_error=False, force=True)
                    return False
                lt = self.remove_brackets(t, list(j))
                saved = self._try_save()
                if self.match(s, lt):
                    self.last_match_score = self.last_score
                    return True
                self._try_restore(saved)
        return False


class PatSyntaxError(Exception):
    """パターンファイルの文法の誤り。"""


class PatGrammar:
    """パターンファイルの文法（GRAMMAR.md）。1 行を読んで、内部の行（欄の並び）にする。

    行は 2 種類だけ:
      パターン行      命令 :: [エラー条件 ::] 出力 [:: 索引]
      ディレクティブ  .名前 [対象] [= 値] [性質=値 ...] [=> 式]
    文字列の外に `::` のある行がパターン行で、`::` はほかの意味に使わない。
    内部の行の形は、照合器・式の評価器・DirectiveProcessor が読むもので、文法には現れない。
    """

    # `.clear 種類 [対象]` の種類 → 内部の名前
    CLEAR = {k: '.clear ' + k for k in ('set', 'check', 'map', 'enum', 'reloc')}
    # `[on|off]` のスイッチ（省けば on）
    SWITCHES = ('.passthru', '.eol', '.textmode')
    # 式の中の、バンドルについての項 → 内部の綴り
    TERMS = {'$count': '!!!', '$slot': '!!#', '$order': '!!@', '$stop': '!!!!'}
    # 旧記法 → 新しい書き方（誤りの文言に出す）
    OLD = {
        '.setsym': '.set NAME = VALUE', '.clearsym': '.clear set NAME', '.check': '.check VAR = NAME,...',
        '.clrcheck': '.clear check VAR', '.map': '.map VAR = NAME,... => EXPR',
        '.enum': '.enum VAR = NAME,... => EXPR', '.clrenum': '.clear enum VAR', '.sub': '.sub NAME',
        '.free': '.free NAME,...', '.as': '.as VAR,... = VAR', '.reloc': '.reloc VAR = TYPE',
        '.clrreloc': '.clear reloc VAR', '.bits': '.bits WIDTH [big|little]', '.padding': '.padding VALUE',
        '.symbolc': '.symbolc "CHARS"', '.error': '.error CODE = "TEXT"', '.vliw': '.vliw NAME=VALUE ...',
        '.epic': '.epic INDEX,... => TEMPLATE', '.elf': '.elf NAME=VALUE ...',
        '.elftype': '.elftype NAME = NUMBER [width=N] ...', '.elfsection': '.elfsection NAME NAME=VALUE ...',
        '.elfgroup': '.elfgroup NAME sig=SYMBOL flags=N members=NAME,...',
        '.elfcfi': '.elfcfi ra=N code=N data=N', '.coff': '.coff machine=N',
        '.cofftype': '.cofftype NAME = NUMBER [width=N] ...',
        '.coffsection': '.coffsection NAME NAME=VALUE ...', '.coffsymbol': '.coffsymbol NAME NAME=VALUE ...',
        '.func': '.func NAME(ARG, ...)',
        '.passthru': '.passthru [on|off]', '.eol': '.eol [on|off]', '.textmode': '.textmode [on|off]'}

    _TERM_RE = re.compile(r'\$(?:count|slot|order|stop)(?![A-Za-z0-9_])')
    _VAR = r'[a-z][a-z0-9_]*'
    _SUB_RE = re.compile(r'!S\[([A-Za-z0-9_]+)\](?=[a-z])')
    _SET_RE = re.compile(r'!Y\[([^\]\s]+)\](' + _VAR + ')')
    # `.epic` の索引の後ろの性質の始まり
    _EPIC_ATTR_RE = re.compile(r'(?a:\s+[A-Za-z]\w*=|(?<=[\w)}\]])\s+[A-Za-z]\w*(?=\s|$))')

    # ---- 字句 ----

    @staticmethod
    def find(l, mark, start=0):
        """文字列の外で最初に mark が現れる位置（無ければ -1）。"""
        i = start
        while i < len(l):
            q = StringUtils.quoted_span(l, i)
            if q:
                i += q
            elif l.startswith(mark, i):
                return i
            else:
                i += 1
        return -1

    @classmethod
    def cut(cls, l, mark):
        """(mark の前, 後ろ)。mark が無ければ後ろは None。"""
        k = cls.find(l, mark)
        return (l.strip(), None) if k < 0 else (l[:k].strip(), l[k + len(mark):].strip())

    @classmethod
    def assign(cls, name, rest, need=True):
        """`対象 = 値` を (対象, 値) にする。"""
        k = cls.find(rest, '=')
        if k < 0 or rest[k:k + 2] == '=>':
            if need:
                raise PatSyntaxError(f"{name}: '=' is missing.")
            return rest.strip(), None
        return rest[:k].strip(), rest[k + 1:].strip()

    @staticmethod
    def attrs(text):
        """空白で区切った `性質` / `性質=値` を [(綴り, 名前, 値か None)] にする。"""
        return _elf_attrs([text])

    @classmethod
    def head_attrs(cls, text):
        """`値 性質=値 ...` を (値, 性質の並びの綴り) に分ける。値に空白は書けない。"""
        h, _s, a = text.strip().partition(' ')
        return h, a.strip()

    # ---- パターン行 ----

    _GLOBAL_RE = re.compile(r'\.global[ \t]*\(')
    _OLDCAP_RE = re.compile(r'\.(islabel|islinked|isglobal|isweak|exp)[ \t]*\(', re.I)
    _CALL_RE = re.compile(r'\.call[ \t]+(\w+)[ \t]*\(', re.A | re.I)
    _OLDARG_RE = re.compile(r'(\$(?:count|slot|order|stop))[ \t]*(?:\([^()]*\))?$')

    @classmethod
    def _end(cls, t, i):
        """t[i] の `(` に対応する `)` の位置（無ければ -1。文字列は飛ばす）。"""
        depth = 0
        while i < len(t):
            q = StringUtils.quoted_span(t, i)
            if q:
                i += q
                continue
            if t[i] == '(':
                depth += 1
            elif t[i] == ')':
                depth -= 1
                if depth == 0:
                    return i
            i += 1
        return -1

    @classmethod
    def global_(cls, t, i):
        """t[i] の `(` から始まる `.global(名前)`・`.global(名前, 式)` を (内部の綴り, 次の位置) にする。"""
        e = cls._end(t, i)
        a = _split_top(t[i + 1:e]) if e >= 0 else []
        nm = a[0].strip() if a else ''
        if len(a) not in (1, 2) or not re.fullmatch('[A-Za-z_][A-Za-z0-9_]*', nm) or (len(a) == 2 and not a[1].strip()):
            raise PatSyntaxError(".global: write '.global(NAME)' or '.global(NAME, LINES)'.")
        return ('#<' + nm if len(a) == 1 else f'#>({cls.expr(a[1].strip())}){nm}'), e + 1

    @classmethod
    def callargs(cls, t):
        """出力の欄の `.call 名前(引数, ...)` に、束の項だけの引数（旧記法）が無いか調べる。"""
        i = 0
        while i < len(t):
            q = StringUtils.quoted_span(t, i)
            m = cls._CALL_RE.match(t, i) if t[i] == '.' else None
            if not m:
                i += q or 1
                continue
            e = cls._end(t, m.end() - 1)
            for a in _split_top(t[m.end():e if e >= 0 else len(t)]):
                a = re.sub(r'^[ \t]*\w+[ \t]*=(?!=)', '', a, flags=re.A).strip()
                if a[:1] == '$' and cls._OLDARG_RE.match(a):
                    raise PatSyntaxError(f"'.call {m[1]}': passing '{a}' as an argument is the old notation; "
                                         f"read '{a}' inside the function.")
            i = m.end()

    @classmethod
    def expr(cls, t, tpl=False, echo=False):
        """式の欄。`$count`・`.global(n)` などを内部の綴りにする（文字列の中は `{{ }}` の中だけ、tpl は真。

        echo が真（`.echo` の引数）なら文字列はそのまま。"""
        if '$' not in t and '!!' not in t and '#' not in t and '.' not in t:
            return t
        out, i, n = [], 0, len(t)
        while i < n:
            q = StringUtils.quoted_span(t, i)
            if q:
                s = t[i:i + q]
                if q > 3 and s[0] == '"' and not echo:
                    s = re.sub(r'\{\{.*?\}\}', lambda m: cls.expr(m[0], True), s)
                out.append(s)
                i += q
                continue
            m = cls._TERM_RE.match(t, i) if t[i] == '$' else None
            if m:
                out.append(cls.TERMS[m[0]])
                i = m.end()
            elif t.startswith('$$', i):
                out.append('$$')
                i += 2
            elif t[i] == '.' and (m := cls._GLOBAL_RE.match(t, i)):
                x, i = cls.global_(t, m.end() - 1)
                out.append(x)
            elif t[i] == '.' and not tpl and (m := cls._OLDCAP_RE.match(t, i)):
                w = m[1].translate(_ALOWER)
                raise PatSyntaxError(f"'.{w}(x)' in an argument is the old notation; pass 'x' and write "
                                     f"'.{w}(NAME)' inside the function.")
            elif t[i] == '#' and t[i + 1:i + 2] in ('>', '<'):
                raise PatSyntaxError("'#>name' is the old notation; write '.global(NAME, LINES)'.")
            elif t.startswith('!!', i):
                raise PatSyntaxError("'!!' is the old notation; write $count, $slot, $order or $stop.")
            else:
                out.append(t[i])
                i += 1
        return ''.join(out)

    @classmethod
    def instruction(cls, t):
        """命令の欄。捕捉 `![種類][[表]]変数` を内部の綴りにする。"""
        if '!' not in t:
            return t
        out, i, n = [], 0, len(t)
        while i < n:
            c = t[i]
            if c == '\\' and i + 1 < n:
                out.append(t[i:i + 2])
                i += 2
                continue
            if c == '!':
                if t.startswith('!!', i):
                    raise PatSyntaxError("'!!x' is the old notation; write '!Px'.")
                if t.startswith('!S{{', i):
                    raise PatSyntaxError("'!S{{table}}x' is the old notation; write '!S[table]x'.")
                m = cls._SUB_RE.match(t, i)
                if m:
                    out.append('!S{{' + m[1] + '}}')
                    i = m.end()
                    continue
                m = cls._SET_RE.match(t, i)
                if m:
                    out.append(f'!Y{m[1]}[{m[2]}]')
                    i = m.end()
                    continue
                if t[i + 1:i + 2] == 'Y':
                    raise PatSyntaxError("a set capture is written '!Y[set]x'.")
                if t[i + 1:i + 2] == 'P' and 'a' <= t[i + 2:i + 3] <= 'z':
                    out.append('!!')
                    i += 2
                    continue
            out.append(c)
            i += 1
        return ''.join(out)

    @classmethod
    def pattern(cls, fields):
        """パターン行の欄の並びを内部の綴りにする。"""
        m = re.match(r'(\.[A-Za-z]+)$', fields[0].strip())
        if m and m[1].translate(_ALOWER) in cls.OLD:
            nm = m[1].translate(_ALOWER)
            raise PatSyntaxError(f"'{nm}::' is the old notation; write '{cls.OLD[nm]}'.")
        f0 = fields[0].strip().translate(_ALOWER)
        if f0[:1] == '.' and (f0 in _PAT_DIRECTIVE_HANDLERS or f0 in ('.sub', '.endsub')):
            raise PatSyntaxError(f"'{f0}' is a directive and cannot be an instruction.")
        for f in fields[1:]:
            if '$' in f:
                cls.callargs(f)
        return [cls.instruction(fields[0])] + [cls.expr(f) for f in fields[1:]]

    # ---- ディレクティブ ----

    @classmethod
    def directive(cls, l):
        """ディレクティブの行を [内部の名前, 欄...] にする。ディレクティブでなければ None。"""
        t = l.strip()
        m = re.match(r'\.[A-Za-z]+(?![A-Za-z0-9_])', t)
        if not m:
            return None
        nm = m[0].translate(_ALOWER)
        fn = getattr(cls, 'd_' + nm[1:], None)
        rest = t[m.end():].strip()
        if nm in cls.SWITCHES:
            if rest.translate(_ALOWER) not in ('', 'on', 'off'):
                raise PatSyntaxError(f"{nm}: write on or off (on when omitted).")
            return [nm, rest] if rest else [nm]
        if fn is None:
            if nm in cls.OLD or nm in _OLD_DECLS:
                new = cls.OLD.get(nm)
                raise PatSyntaxError(f"'{nm}' is the old notation" + (f"; write '{new}'." if new else "."))
            raise PatSyntaxError(f"unknown directive '{nm}'.")
        return fn(rest)

    @classmethod
    def d_set(cls, r):
        n, v = cls.assign('.set', r)
        return ['.set', n, cls.expr(v)]

    @classmethod
    def d_clear(cls, r):
        kind, _s, what = r.partition(' ')
        d = cls.CLEAR.get(kind.translate(_ALOWER))
        if d is None:
            raise PatSyntaxError(".clear: write set, check, map, enum or reloc, and a name (none for all).")
        return [d, '', what.strip()] if what.strip() else [d]

    @classmethod
    def d_check(cls, r):
        n, v = cls.assign('.check', r)
        return ['.check', n, v]

    @classmethod
    def _table(cls, name, r):
        n, v = cls.assign(name, r)
        names, e = cls.cut(v, '=>')
        return [name, n, names] + ([] if e is None else [cls.expr(e)])

    @classmethod
    def d_map(cls, r):
        return cls._table('.map', r)

    @classmethod
    def d_enum(cls, r):
        return cls._table('.enum', r)

    @classmethod
    def d_sub(cls, r):
        return ['.sub', r]

    @classmethod
    def d_unordered(cls, r):
        if r:
            raise PatSyntaxError(".unordered: takes no operand.")
        return ['.unordered']

    @classmethod
    def d_endsub(cls, r):
        if r:
            raise PatSyntaxError(".endsub: takes no operand.")
        return ['.endsub']

    @classmethod
    def d_free(cls, r):
        return ['.free', '', r]

    @classmethod
    def d_as(cls, r):
        n, v = cls.assign('.as', r)
        return ['.as', n, v]

    @classmethod
    def d_reloc(cls, r):
        n, v = cls.assign('.reloc', r)
        ty, a = cls.head_attrs(v)
        g = cls._known('.reloc', a, ('mask', 'also'))
        return ['.reloc', n, ty, g.get('mask', ''), g.get('also', '')]

    @classmethod
    def _known(cls, name, text, keys):
        g = {}
        for tok, k, v in cls.attrs(text):
            if v is None or k not in keys:
                raise PatSyntaxError(f"{name}: unknown attribute '{tok}'.")
            g[k] = v
        return g

    @classmethod
    def d_bits(cls, r):
        w = r.split()
        if len(w) > 1 and w[-1].translate(_ALOWER) in ('big', 'little'):
            return ['.bits', w[-1], ' '.join(w[:-1])]
        return ['.bits', '', r]

    @classmethod
    def d_padding(cls, r):
        return ['.padding', '', cls.expr(r)]

    @classmethod
    def d_symbolc(cls, r):
        if len(r) < 2 or r[0] != '"' or r[-1] != '"':
            raise PatSyntaxError(".symbolc: the characters must be a double-quoted string.")
        return ['.symbolc', '', StringUtils.get_string(r)]

    @classmethod
    def d_error(cls, r):
        n, v = cls.assign('.error', r)
        return ['.error', n, v]

    @classmethod
    def d_vliw(cls, r):
        # 式を書けるのは `reloc=` だけ
        a = [tok[:6] + tok[6:].replace(v, cls.expr(v), 1) if k == 'reloc' and v else tok
             for tok, k, v in cls.attrs(r)]
        return ['.vliw', '', ' '.join(a)]

    @classmethod
    def d_epic(cls, r):
        idx, e = cls.cut(r, '=>')
        if e is None:
            return ['.epic', '', idx]
        m = cls._EPIC_ATTR_RE.search(idx)
        idx, a = (idx[:m.start()], idx[m.start():].strip()) if m else (idx, '')
        return ['.epic', cls.expr(idx), cls.expr(e), a]

    @classmethod
    def d_elf(cls, r):
        return ['.elf', r]

    @classmethod
    def d_elftype(cls, r):
        # `=` が名前のすぐ後ろ（空白つき）なら番号のある宣言。
        m = re.match(r'(\S+)\s+=\s*(.*)$', r)
        if not m:
            n, a = cls.head_attrs(r)
            return ['.elftype', n, a]
        num, a = cls.head_attrs(m[2])
        width, rest = '', []
        for tok, k, v in cls.attrs(a):
            if k == 'width' and v is not None:
                width = v
            else:
                rest.append(tok)
        return ['.elftype', m[1], num, width, ' '.join(rest)]

    @classmethod
    def d_coff(cls, r):
        return ['.coff', r]

    @classmethod
    def d_cofftype(cls, r):
        n, v = cls.assign('.cofftype', r)
        num, a = cls.head_attrs(v)
        return ['.cofftype', n, num, a]

    @classmethod
    def d_coffsection(cls, r):
        return ['.coffsection', *cls.head_attrs(r)]

    @classmethod
    def d_coffsymbol(cls, r):
        return ['.coffsymbol', *cls.head_attrs(r)]

    @classmethod
    def d_elfsection(cls, r):
        n, a = cls.head_attrs(r)
        return ['.elfsection', n, a]

    @classmethod
    def d_elfgroup(cls, r):
        n, a = cls.head_attrs(r)
        g = cls._known('.elfgroup', a, ('sig', 'flags', 'members'))
        return ['.elfgroup', n, g.get('sig', ''), g.get('flags', ''), g.get('members', '')]

    @classmethod
    def d_elfcfi(cls, r):
        w, a = cls.head_attrs(r)
        if w in ('init', 'reg'):
            return ['.elfcfi', w, a]
        g = cls._known('.elfcfi', r, ('ra', 'code', 'data', 'pad'))
        return ['.elfcfi', g.get('ra', ''), g.get('code', ''), g.get('data', ''), g.get('pad', '')]


class _PatComments:
    """パターンファイルのコメント `/* ... */` を落とす（行をまたげる。入れ子は無い）。"""

    def __init__(self):
        self.open = False

    def strip(self, l):
        """1 行からコメントと、行頭の `//` の行を落とす。"""
        if not self.open and l.lstrip(' \t').startswith('//'):
            return ''
        l, self.open = StringUtils.remove_comment(l, self.open)
        return l

    @staticmethod
    def blank_line_comments(lines):
        """行頭（空白は飛ばす）の `//` で始まる行を空行にする（マクロ層に見せない）。"""
        return ['\n' if s.lstrip(' \t').startswith('//') else s for s in lines]


class PatternFileReader:
    """パターンファイルを読み、行を欄に割った表にする。

    `.INCLUDE` を再帰で展開し、各行をマクロ層に通してから `::` で最大 6 欄に割る。
    `.sub` と `.func` のブロックはここで本文を集めて別に持つ。
    """

    def __init__(self, parser, macro_proc=None):
        self.parser = parser
        self.macro_proc = macro_proc if macro_proc is not None \
            else MacroPreprocessor(None, pat_mode=True)
        self.subs = {}
        self.funcs = {}
        self.lets = []
        self.epic_names = {}

    def readpat(self, fn, base_dir=None, _depth=0, _chain=None):
        """パターンファイル 1 つを読み、パターン行の表を返す。

        `.INCLUDE` は 50 段まで、循環は報告して飛ばす、相対パスはそのファイルの場所から。
        行ごとに コメント除去 → `.func` の本文集め → `.echo` → `.INCLUDE` → `::` で欄に割る →
        `.sub` の本文集め → 表へ、の順。
        """
        if fn == '':
            return []
        if _depth > 50:
            diag(f" error - pattern .INCLUDE nesting exceeds 50: '{fn}'", set_error=True)
            return []
        if base_dir and not os.path.isabs(fn):
            fn = os.path.join(base_dir, fn)
        real = os.path.realpath(fn)
        _chain = _chain or frozenset()
        if real in _chain:
            diag(f" error - circular pattern .INCLUDE detected: '{fn}' "
                 f"(already in include chain). Skipped.", set_error=True)
            return []
        _chain = _chain | {real}
        this_dir = os.path.dirname(os.path.abspath(fn))
        w = []
        if _depth == 0:
            self.macro_proc.reset_pass()
            self.subs = {}
            self.funcs = {}
            self.lets = []
            self.epic_names = {}
        try:
            with open(fn, "rt", encoding="utf-8", errors="surrogateescape") as f:
                raw_lines = f.readlines()
        except OSError as e:
            diag(f" error - cannot open pattern file '{fn}': {e}", set_error=True)
            return []
        except UnicodeDecodeError as e:
            diag(f" error - pattern file '{fn}' is not valid UTF-8: {e}", set_error=True)
            return []
        raw_lines = _PatComments.blank_line_comments(StringUtils.join_backslash_continuations(raw_lines))

        expanded = list(self.macro_proc.expand(raw_lines, fn))
        comments = _PatComments()
        cur_sub = None
        func_stack = []
        for l, _mfile, _mln in expanded:
            l = comments.strip(l)
            l = StringUtils.reduce_spaces(l.replace('\t', ' ').replace('\r', '').replace('\n', ''))

            _dk = _dot_kw(l)
            if func_stack or _dk == '.FUNC':
                self._func_line(l, _dk, fn, _mln, func_stack)
                continue

            if _dk == '.LET':
                if cur_sub is not None:
                    diag(f" error - '.let' cannot be written inside "
                         f"'.sub {cur_sub}'.", set_error=True)
                    continue
                self.lets.append((l.strip()[4:], fn, _mln))
                continue

            if _dk == '.ECHO':
                if cur_sub is not None:
                    diag(f" error - '.echo' cannot be written inside "
                         f"'.sub {cur_sub}'.", set_error=True)
                    continue
                try:
                    _args = PatGrammar.expr(l.strip()[5:], echo=True)
                except PatSyntaxError as e:
                    diag(f" error - {_mfile}:{_mln}: {e}", set_error=True)
                    continue
                _it, _err = _echo_items_cached(_args)
                if _err is not None:
                    diag(f" error - '.echo': {_err}", set_error=True)
                w.append(['.echo', _args, '', '', '', ''])
                continue

            ww = self.include_pat(l, this_dir, _depth=_depth + 1, _chain=_chain)
            if ww is not None:
                w = w + ww
                continue
            try:
                l = self._parse_line(l)
                if cur_sub is not None and l[0][:1] == '.' and l[0] in _PAT_DIRECTIVE_HANDLERS:
                    raise PatSyntaxError(f"'{l[0]}' cannot be written inside '.sub {cur_sub}'.")
            except PatSyntaxError as e:
                diag(f" error - {_mfile}:{_mln}: {e}", set_error=True)
                continue

            _kw = StringUtils.upper(l[0].strip())
            consumed, cur_sub = self._sub_line(l, _kw, cur_sub)
            if consumed:
                continue

            if _kw == '.MAP':
                var_str = l[1].strip() if len(l) > 2 else ''
                if len(l) < 3 or var_str == '':
                    diag(" error - .map: needs '.map <variable> = "
                         "<name,name,...> [=> <expression in the variable>]'.",
                         set_error=True)
                elif VariableManager._index(var_str) is None:
                    diag(f" error - .map: variable should be a lower case "
                         f"name ({var_str!r}).", set_error=True)

            # 引数なしで意味を持つもの（切り替えと「全部消す」）は警告しない（caxx.c の readpat() と同じ一覧）。
            if (len(l) == 1 and l[0].strip() != ''
                    and _kw not in ('.PASSTHRU', '.EOL', '.TEXTMODE', '.UNORDERED',
                                    '.CLEAR SET', '.CLEAR CHECK', '.CLEAR MAP', '.CLEAR RELOC', '.CLEAR ENUM')):
                diag(f" warning - pattern line has no '::' field separator "
                     f"and can never match (likely a stray line left over "
                     f"from a multi-line comment, or a binary_list/"
                     f"error_patterns continued onto the next physical "
                     f"line without a '\\' at the end of the line before): "
                     f"{l[0]!r}", set_error=False)
            elif len(l) > 6:
                diag(f" warning - pattern line has more than 6 fields "
                     f"(extra fields ignored): {l[6:]!r}", set_error=False)
            # 2 欄なら 2 つ目は binary_list（第 3 欄）。
            row = [l[0], '', l[1], '', '', ''] if len(l) == 2 else (l + [''] * 6)[:6]
            if row[0] == '.vliw':
                w.extend(_vliw_expand_row(row))
            elif row[0] == '.epic':
                w.extend(_epic_expand_row(row, self.epic_names))
            elif row[0] in _ELF_COMPACT or row[0] in _OLD_DECLS:
                w.extend(_elf_expand_row(row))
            else:
                w.append(row)

        if comments.open:
            diag(f" warning - pattern file '{fn}' ends while a /* ... */ comment "
                 f"is still open (missing closing '*/').", set_error=False)
        if cur_sub is not None:
            diag(f" error - pattern file '{fn}' ends while sub table {cur_sub!r} "
                 f"is still open (missing '.endsub').", set_error=True)
        while func_stack:
            _f = func_stack.pop()
            diag(f" error - pattern file '{fn}' ends while function {_f.name!r} "
                 f"is still open (missing '.endfunc').", set_error=True)

        if _depth == 0:
            self.check_sub_refs(w)
            self.compile_funcs()

        return w

    def _parse_line(self, l):
        """コメントを落とした 1 行を欄の並びにする。文字列の外に `::` があればパターン行。"""
        if PatGrammar.find(l, '::') >= 0:
            return PatGrammar.pattern(self._split_fields(l))
        return PatGrammar.directive(l) or [l.strip()]

    def _split_fields(self, l):
        """行を `::` で欄に割る（`"..."` の中では割らない）。"""
        r = []
        idx = 0
        while True:
            fld, idx = self.parser.get_params1(l, idx)
            r.append(fld)
            if len(l) <= idx:
                return r

    def _func_line(self, l, dk, fn, mln, func_stack):
        """`.func` 〜 `.endfunc` の行を集める（func_stack は開いている関数の積み。入れ子も可）。"""
        if dk == '.FUNC':
            _nm, _ps, _hdr_err = _parse_func_header(l)
            parent = func_stack[-1] if func_stack else None
            if _hdr_err is not None:
                diag(_hdr_err, set_error=True)
                _nm = None
            elif not _is_sub_name(_nm):
                diag(f" error - '.func' needs a name made of letters, digits "
                     f"and '_': {_nm!r}", set_error=True)
                _nm = None
            else:
                _dflt = False
                for _p in _ps:
                    _pn, _eq, _d = _p.partition('=')
                    _pn = _pn.strip()
                    if not _is_sub_name(_pn):
                        diag(f" error - '.func {_nm}': bad parameter name {_pn!r}",
                             set_error=True)
                        _nm = None
                        break
                    if _dflt and not _eq:
                        diag(f" error - '.func {_nm}': parameter {_pn!r} needs a default value, because the one "
                             f"before it has one.", set_error=True)
                        _nm = None
                        break
                    _dflt = bool(_eq)
            if _nm is not None:
                _fn_obj = _MiniFunc(_nm, _ps, parent, fn, mln)
                target = parent.children if parent else self.funcs
                if _nm in target:
                    diag(f" warning - function {_nm!r} is defined more than "
                         f"once; the later definition wins.", set_error=False)
                target[_nm] = _fn_obj
                func_stack.append(_fn_obj)
            else:
                func_stack.append(_MiniFunc('?', [], parent, fn, mln))
            return
        cur = func_stack[-1]
        if dk == '.ENDFUNC':
            if cur.depth != 0:
                diag(f" error - '.func {cur.name}': '.endfunc' while a block "
                     f"('.if'/'.while'/'.for') is still open.", set_error=True)
            func_stack.pop()
            return
        if dk in _MINI_OPEN:
            cur.depth += 1
        elif dk in _MINI_CLOSE:
            cur.depth -= 1
            if cur.depth < 0:
                diag(f" error - '.func {cur.name}': {dk.translate(_ALOWER)} without a "
                     f"matching block opener.", set_error=True)
                cur.depth = 0
        if l.strip():
            cur.lines.append((l, fn, mln))

    def _sub_line(self, l, kw, cur_sub):
        """`.sub` / `.return` / `.endsub` と、サブ表の中の行。返り値は (この行を消費したか, 開いている表の名前)。"""
        if kw == '.SUB':
            _nm = (l[1] if len(l) > 1 else '').strip()
            if cur_sub is not None:
                diag(f" error - '.sub' inside '.sub {cur_sub}': sub tables "
                     f"cannot be nested.", set_error=True)
            elif not _is_sub_name(_nm):
                diag(f" error - '.sub' needs a table name made of letters, "
                     f"digits and '_': {_nm!r}", set_error=True)
            else:
                if _nm in self.subs:
                    diag(f" warning - sub table {_nm!r} is defined more than "
                         f"once; the later definition wins.", set_error=False)
                cur_sub = _nm
                self.subs[_nm] = []
            return True, cur_sub
        if kw == '.ENDSUB':
            if cur_sub is None:
                diag(f" error - '{kw.translate(_ALOWER)}' without a matching '.sub'.",
                     set_error=True)
            return True, None
        if cur_sub is not None:
            if len(l) < 2:
                if l[0].strip() != '':
                    diag(f" error - sub table {cur_sub!r}: entry has no '::' "
                         f"field separator: {l[0]!r}", set_error=True)
            else:
                self.subs[cur_sub].append((l[0], l[-1]))
            return True, cur_sub
        return False, cur_sub

    @staticmethod
    def _map_subst_index(expr, var, i):
        """`.map` の式の中の変数（語として現れた所だけ）を `(i)` に置き換える。"""
        num = '(%d)' % i
        vl = len(var)
        out = []
        k = 0
        while k < len(expr):
            if expr[k:k + vl].translate(_ALOWER) == var:
                prev = expr[k - 1] if k > 0 else ''
                nxt = expr[k + vl] if k + vl < len(expr) else ''
                if not (_aan(prev) or prev == '_') and not (_aan(nxt) or nxt == '_'):
                    out.append(num)
                    k += vl
                    continue
            out.append(expr[k])
            k += 1
        return ''.join(out)

    def compile_funcs(self):
        """集めた `.func` の本文を構文木にする。"""
        def walk(table):
            for f in table.values():
                try:
                    pos = (f.file, f.line)
                    f.defaults = [None if d is None else _MiniExprParser(_mini_lex(d, pos), pos).parse()
                                  for d in f.deftext]
                    f.body = MiniParser(f).parse_body()
                    f.valued = [_mini_param_valued(f, p) for p in f.params]
                except MiniLangError as e:
                    diag(f" error - {e}", set_error=True)
                    f.body = []
                except RecursionError:
                    diag(f" error - {f.file}:{f.line}: '.func {f.name}' nests "
                         f"too deeply to parse.", set_error=True)
                    f.body = []
                walk(f.children)
        with _mini_stack():
            walk(self.funcs)

    def check_sub_refs(self, pat):
        """`!S{{表}}` の参照（未知の表名と循環）を、ファイル全体を読んでから一度だけ検査する。"""
        def refs(t):
            out, i = [], 0
            while True:
                r = PatternMatcher._find_sub_ref(t, i)
                if r is None:
                    return out
                out.append(r[2])
                i = r[1]

        def check_unknown(where, t):
            for nm in refs(t):
                if nm not in self.subs:
                    diag(f" error - !S[{nm}] in {where}: no sub table named "
                         f"{nm!r} (define it with '.sub {nm} ... .endsub').",
                         set_error=True)

        for p in pat:
            if p[0]:
                check_unknown('pattern', p[0])
        for nm, entries in self.subs.items():
            for ent_pat, _ in entries:
                check_unknown(f"sub table {nm!r}", ent_pat)

        mark = {}

        def walk(nm, stack):
            if mark.get(nm) == 'done':
                return
            if mark.get(nm) == 'open':
                diag(f" error - sub table {nm!r} is circular "
                     f"({' -> '.join(stack + [nm])}); expansion would not terminate.",
                     set_error=True)
                return
            mark[nm] = 'open'
            for ent_pat, _ in self.subs.get(nm, ()):
                for r in refs(ent_pat):
                    if r in self.subs:
                        walk(r, stack + [nm])
            mark[nm] = 'done'

        for nm in self.subs:
            walk(nm, [])

    def include_pat(self, l, base_dir=None, _depth=0, _chain=None):
        """`.INCLUDE` の行なら読み込んだ表を返す（違えば None）。引用符の無い名前は警告して採る。"""
        idx = StringUtils.skipspc(l, 0)
        if l[idx:idx + 8].translate(_AUPPER) != ".INCLUDE":
            return None
        s = StringUtils.get_string(l[idx + 8:])
        if s == "":
            raw = l[idx + 8:].strip()
            fallback = StringUtils.get_param_to_spc(raw, 0)[0] if raw else ''
            if not fallback:
                diag(f" error - .INCLUDE directive has no filename: {l!r}", set_error=True)
                return []
            diag(f" warning - .INCLUDE filename not quoted: {fallback!r}. "
                 "Please use double quotes.", set_error=False)
            s = fallback
        return self.readpat(s, base_dir, _depth=_depth, _chain=_chain)


class MiniLangError(Exception):
    """ミニ言語の実行時エラー（行と桁を文言に持つ）。"""


class _MiniBreak(Exception):
    """`.break` を外側のループへ伝える。"""

    __slots__ = ()


class _MiniContinue(Exception):
    """`.continue` を外側のループへ伝える。"""

    __slots__ = ()


class _MiniReturn(Exception):
    """`.return` を呼び出し元へ伝える（値を持つことがある）。"""

    __slots__ = ('value',)

    def __init__(self, value=None):
        super().__init__()
        self.value = value


_MINI_RECLIMIT = 20000


@contextlib.contextmanager
def _mini_stack():
    """ミニ言語を読む・動かす間だけ、再帰の上限を _MINI_RECLIMIT まで上げる。"""
    saved = sys.getrecursionlimit()
    if saved < _MINI_RECLIMIT:
        sys.setrecursionlimit(_MINI_RECLIMIT)
    try:
        yield
    finally:
        sys.setrecursionlimit(saved)


def _mini_flat(v):
    """値を出力の語の並びにする（配列は要素ごと、文字列は 1 バイト 1 ワード。入れ子も順に）。"""
    if isinstance(v, list):
        return [w for e in v for w in _mini_flat(e)]
    return list(v) if isinstance(v, bytes) else [v]


def _mini_leaves(v):
    """値の、配列でない要素の並び（入れ子も順に。文字列は 1 つのまま）。"""
    return [w for e in v for w in _mini_leaves(e)] if isinstance(v, list) else [v]


def _mini_copy(v):
    """値の写し（配列は入れ子ごと複製、文字列は共有。拾った綴りは残す）。caxx.c の mini_val_copy() と同じ。"""
    if isinstance(v, list):
        r = [_mini_copy(e) if isinstance(e, list) else e for e in v]
        return _captured(r, v.text) if type(v) is _CapturedList else r
    return v if isinstance(v, bytes) or type(v) is _Captured else _mini_wrap(v)


def _mini_plain(v):
    """拾った綴りを落とした値。"""
    if isinstance(v, list):
        return [_mini_plain(e) for e in v]
    return int(v) if type(v) is _Captured else bytes(v) if type(v) is _CapturedBytes else v


def _mini_words(words, ret):
    """関数が出したワードの後ろに返り値を足す（配列は要素ごと、文字列（の要素）は 1 バイト 1 ワード）。"""
    if ret is None:
        return words
    return words + _mini_flat(ret)


# 入れ子の上限: ミニ言語の式と文（caxx.c の MINI_EXPR_MAX_DEPTH / MINI_BLOCK_MAX_DEPTH）、
# 本体の式（EXPR_MAX_DEPTH。括弧 1 段で十数フレーム使うので再帰の上限も上げる）。
_MINI_EXPR_MAX_DEPTH = 1000
_MINI_BLOCK_MAX_DEPTH = 1000
_EXPR_MAX_DEPTH = 500
_EXPR_RECLIMIT = 20000
# ミニ言語の整数は 256bit で回り込む（caxx.c と同じ結果にするため演算ごとにマスクする）。
_MINI_BITS = 256
_MINI_MASK = (1 << _MINI_BITS) - 1


def _mini_wrap(v):
    """値を 256bit に丸める（符号なしの表現）。"""
    return int(v) & _MINI_MASK


def _mini_signed(v):
    """値を 256bit の符号付きとして読み直す。"""
    v = int(v) & _MINI_MASK
    return v - (1 << _MINI_BITS) if v >> (_MINI_BITS - 1) else v


# ミニ言語の字句（2 文字の演算子を先に試す）。
_MINI_OPS2 = ('**', '<<', '>>', '<=', '>=', '==', '!=', '&&', '||')
_MINI_OPS1 = frozenset('+-*/%&|^~<>!()[]:,=?')
_MINI_ESC = {'\\': '\\', '"': '"', 'n': '\n', 't': '\t'}


# 束の項の綴り（内部の綴り → パターンファイルの綴り）と、字句。
_MINI_TERM = {'!!!': '$count', '!!#': '$slot', '!!@': '$order', '!!!!': '$stop'}
_MINI_TERM_RE = re.compile(r'\$(count|slot|order|stop)(?![A-Za-z0-9_])')
_MINI_LEVEL_RE = re.compile(r'[ \t]*\([ \t]*([0-9]{1,3})[ \t]*\)')


def _mini_core_text(t):
    """診断に出す、本体の項の綴り（束の項は `$slot` などに戻す）。"""
    n = 4 if t.startswith('!!!!') else 3
    return _MINI_TERM[t[:n]] + t[n:] if t.startswith('!!') else t


class _Captured(int):
    """パターン変数が拾った値。綴り text を持ち歩く（代入・引数・返り値で運ばれ、計算すると普通の数になる）。"""

    text = ''


class _CapturedList(list):
    """綴りを持つ配列（`.sub` の並びを拾った変数。要素を書き換えると綴りは無くなる）。"""

    text = None


class _CapturedBytes(bytes):
    """綴りを持つ文字列。"""

    text = None


def _captured(v, text):
    """値 v に綴り text を付ける。"""
    c = _CapturedList(v) if isinstance(v, list) else _CapturedBytes(v) if isinstance(v, bytes) else _Captured(_mini_wrap(v))
    c.text = text
    return c


_MINI_CAP_FN = {'.ISLABEL': 'islabel', '.ISLINKED': 'islinked', '.ISGLOBAL': 'isglobal', '.ISWEAK': 'isweak',
                '.EXP': 'exp'}


def _mini_param_valued(f, p):
    """引数 p の値を関数 f が読むか（綴りを調べるだけなら False。その引数の値は計算しない）。

    内側の関数は `.nonlocal p` があれば読むとみなす。caxx.c の mini_param_valued() と同じ。
    """
    def reads(text, pos):
        toks = _mini_lex(text, pos)
        return any(t == ('name', p) and not (i >= 2 and toks[i - 1] == ('op', '(') and toks[i - 2][0] == 'dot'
                                             and toks[i - 2][1] in _MINI_CAP_FN and toks[i + 1:i + 2] == [('op', ')')])
                   for i, t in enumerate(toks))

    def inner(g):
        return any(_dot_kw(t) == '.NONLOCAL' and reads(t, (fn, ln)) for t, fn, ln in g.lines) or any(
            inner(c) for c in g.children.values())

    return (any(reads(d, (f.file, f.line)) for d in f.deftext if d is not None)
            or any(reads(t, (fn, ln)) for t, fn, ln in f.lines)
            or any(inner(c) for c in f.children.values()))


def _mini_dec(v):
    """整数を符号付き 10 進の文字列（バイト列）にする。"""
    return str(_mini_signed(v)).encode('ascii')


def _mini_lex(text, pos):
    """ミニ言語の 1 行を (種類, 値) のトークンに割る。pos は診断に出す位置。"""
    toks = []
    t = text
    i = 0
    n = len(t)
    where = f"{pos[0]}:{pos[1]}"

    def word_end(j, extra='_'):
        while j < n and (_aan(t[j]) or t[j] in extra):
            j += 1
        return j

    while i < n:
        c = t[i]
        if c in ' \t':
            i += 1
        elif c in DIGIT:
            pfx = t[i + 1:i + 2] if c == '0' else ''
            if pfx in ('x', 'X', 'b', 'B'):
                hexa = pfx in ('x', 'X')
                digits = '0123456789abcdefABCDEF_' if hexa else '01_'
                j = i + 2
                while j < n and t[j] in digits:
                    j += 1
                if j == i + 2:
                    raise MiniLangError(f"{where}: malformed {'hex' if hexa else 'binary'} number")
                toks.append(('num', int(t[i + 2:j].replace('_', ''), 16 if hexa else 2)))
            else:
                j = i
                while j < n and (t[j] in DIGIT or t[j] == '_'):
                    j += 1
                toks.append(('num', int(t[i:j].replace('_', ''))))
            i = j
        elif _aa(c) or c == '_':
            j = word_end(i)
            toks.append(('name', t[i:j]))
            i = j
        elif c == '.':
            j = word_end(i + 1)
            if j == i + 1:
                raise MiniLangError(f"{where}: stray '.'")
            toks.append(('dot', StringUtils.upper(t[i:j])))
            i = j
        elif c == '$':
            m = _MINI_TERM_RE.match(t, i)
            if m:
                # 束の項。`$slot(1)` は段 1 の値。
                v, i = PatGrammar.TERMS[m[0]], m.end()
                j = StringUtils.skipspc(t, i)
                if v != '!!!!' and t[j:j + 1] == '(':
                    m2 = _MINI_LEVEL_RE.match(t, i)
                    if not m2 or int(m2[1]) > 255:
                        raise MiniLangError(f"{where}: the level of '{m[0]}(...)' must be a number from 0 to 255")
                    v, i = f'{v}({int(m2[1])})', m2.end()
                toks.append(('core', v))
                continue
            if t[i:i + 2] not in ('$$', '$.'):
                raise MiniLangError(f"{where}: '$' must be written '$$' (location counter), '$.' "
                                    f"(start of the next instruction), $count, $slot, $order or $stop")
            toks.append(('core', t[i:i + 2]))
            i += 2
        elif c == '#':
            j = word_end(i + 1, '_.$')
            if j == i + 1:
                raise MiniLangError(f"{where}: '#' needs a symbol name")
            toks.append(('core', t[i:j]))
            i = j
        elif c == '"':
            j = i + 1
            buf = []
            while True:
                if j >= n:
                    raise MiniLangError(f"{where}: unterminated string")
                ch = t[j]
                if ch == '"':
                    j += 1
                    break
                if ch == '\\':
                    if j + 1 >= n:
                        raise MiniLangError(f"{where}: unterminated string")
                    e = t[j + 1]
                    if e not in _MINI_ESC:
                        raise MiniLangError(f"{where}: unknown escape "
                                            f"'\\{e}' in a string")
                    buf.append(_MINI_ESC[e])
                    j += 2
                else:
                    buf.append(ch)
                    j += 1
            toks.append(('str', _mb(''.join(buf))))
            i = j
        elif t[i:i + 2] in _MINI_OPS2:
            toks.append(('op', t[i:i + 2]))
            i += 2
        elif c in _MINI_OPS1:
            toks.append(('op', c))
            i += 1
        else:
            raise MiniLangError(f"{where}: unexpected character {c!r}")
    return toks


def _mini_tok_repr(k, v):
    """診断に出すトークンの書き方（数は 10 進、文字列はソースの綴り）。caxx.c の mxp_tokdesc()。"""
    if k == 'end':
        return repr('end of line')
    if k == 'num':
        return str(v)
    if k == 'str':
        return repr(v.decode('utf-8', 'surrogateescape'))
    return repr(_mini_core_text(v) if k == 'core' else v)


class _MiniExprParser:
    """ミニ言語の式を構文木にする。優先順位ごとに 1 メソッドの再帰下降。

    演算子は C に倣う（本体の式評価器とは `%` の符号などが違う）。
    構文木を作るだけで、評価は MiniInterp が行う。
    """

    def __init__(self, toks, pos):
        self.toks = toks
        self.i = 0
        self.pos = pos
        self.depth = 0

    def fail(self, msg):
        """現在位置を添えて構文エラーにする。"""
        raise MiniLangError(f"{self.pos[0]}:{self.pos[1]}: {msg}")

    def enter(self):
        """式の入れ子を 1 段深くする。_MINI_EXPR_MAX_DEPTH を超えたら構文エラー。

        caxx.c の mxp_enter と同じ数え方（`||` の段・単項 `-` `+` `~`・`!`）。
        """
        self.depth += 1
        if self.depth > _MINI_EXPR_MAX_DEPTH:
            self.fail(f"expression nests too deeply (more than {_MINI_EXPR_MAX_DEPTH} levels)")

    def peek(self):
        """次のトークンを消費せずに見る。"""
        return self.toks[self.i] if self.i < len(self.toks) else ('end', None)

    def at_op(self, *ops):
        """次がこれらの演算子のどれかか。"""
        k, v = self.peek()
        return k == 'op' and v in ops

    def eat_op(self, op):
        """次がその演算子なら消費して真。"""
        if self.at_op(op):
            self.i += 1
            return True
        return False

    def expect_op(self, op):
        """その演算子を必ず 1 つ消費する（無ければ構文エラー）。"""
        if not self.eat_op(op):
            k, v = self.peek()
            self.fail(f"expected {op!r}, found {_mini_tok_repr(k, v)}")

    def at_end(self):
        """トークンを読み切ったか。"""
        return self.i >= len(self.toks)

    def arglist(self, close):
        """カンマで区切った式の並びを close まで読む（close も消費する）。"""
        items = []
        if not self.at_op(close):
            items.append(self.or_())
            while self.eat_op(','):
                items.append(self.or_())
        self.expect_op(close)
        return items

    def callargs(self):
        """`.call 名前(` の後ろの引数の並びを `)` まで読む。`名前=式` は ('named', 名前, 式)。"""
        items = []
        if not self.at_op(')'):
            while True:
                k, v = self.peek()
                if k == 'name' and self.toks[self.i + 1:self.i + 2] == [('op', '=')]:
                    self.i += 2
                    items.append(('named', v, self.or_()))
                elif items and items[-1][0] == 'named':
                    self.fail("a positional argument cannot follow a named one")
                else:
                    items.append(self.or_())
                if not self.eat_op(','):
                    break
        self.expect_op(')')
        return items

    def parse(self):
        """式を 1 個解析する（後ろに何か残ればエラー）。"""
        e = self.or_()
        if not self.at_end():
            k, v = self.peek()
            self.fail(f"unexpected {_mini_tok_repr(k, v)} in expression")
        return e

    def _binlevel(self, sub, ops):
        """左結合の二項演算の 1 段。"""
        e = sub()
        while self.at_op(*ops):
            op = self.peek()[1]
            self.i += 1
            e = ('bin', op, e, sub())
        return e

    def or_(self):
        """式の一番外: `||` の並びと、条件式 `条件 ? 式 : 式`（右結合）。"""
        self.enter()
        e = self._binlevel(self.and_, ('||',))
        if self.eat_op('?'):
            a = self.or_()
            self.expect_op(':')
            e = ('cond', e, a, self.or_())
        self.depth -= 1
        return e

    def and_(self):
        return self._binlevel(self.not_, ('&&',))

    def not_(self):
        """単項 `!`。"""
        if self.at_op('!'):
            self.i += 1
            self.enter()
            e = ('un', '!', self.not_())
            self.depth -= 1
            return e
        return self.cmp_()

    def cmp_(self):
        return self._binlevel(self.bitor_, ('==', '!=', '<=', '>=', '<', '>'))

    def bitor_(self):
        return self._binlevel(self.bitxor_, ('|',))

    def bitxor_(self):
        return self._binlevel(self.bitand_, ('^',))

    def bitand_(self):
        return self._binlevel(self.shift_, ('&',))

    def shift_(self):
        return self._binlevel(self.add_, ('<<', '>>'))

    def add_(self):
        return self._binlevel(self.mul_, ('+', '-'))

    def mul_(self):
        return self._binlevel(self.unary_, ('*', '/', '%'))

    def unary_(self):
        """単項 `-` `+` `~`。"""
        if self.at_op('-', '+', '~'):
            op = self.peek()[1]
            self.i += 1
            self.enter()
            e = ('un', op, self.unary_())
            self.depth -= 1
            return e
        return self.power_()

    def power_(self):
        """`**`（右結合で、右は単項から）。"""
        e = self.postfix_()
        if self.at_op('**'):
            self.i += 1
            return ('bin', '**', e, self.unary_())
        return e

    def postfix_(self):
        """後置の添字 `名前[式]` と範囲 `名前[lo:hi]`。"""
        e = self.primary_()
        while self.at_op('['):
            self.i += 1
            lo = None if self.at_op(':') else self.or_()
            if self.eat_op(':'):
                hi = None if self.at_op(']') else self.or_()
                self.expect_op(']')
                e = ('slice', e, lo, hi)
            else:
                self.expect_op(']')
                if lo is None:
                    self.fail("empty subscript")
                e = ('index', e, lo)
        return e

    _BUILTINS = {'.LEN': 'len', '.STR': 'tostr', '.CHR': 'chr', '.INT': 'toint'}

    def primary_(self):
        """項（数・名前・文字列・`$$` `#シンボル`・`(式)`・配列リテラル・`.call`・組み込み）。"""
        k, v = self.peek()
        if k in ('str', 'core', 'num', 'name'):
            self.i += 1
            return ('num', _mini_wrap(v)) if k == 'num' else ('var' if k == 'name' else k, v)
        if k == 'dot':
            if v in self._BUILTINS:
                self.i += 1
                self.expect_op('(')
                e = self.or_()
                self.expect_op(')')
                return (self._BUILTINS[v], e)
            if v in ('.LE', '.BE'):
                self.i += 1
                self.expect_op('(')
                e = self.or_()
                self.expect_op(',')
                n = self.or_()
                self.expect_op(')')
                return ('bytes', v == '.BE', e, n)
            if v in _MINI_CAP_FN:
                self.i += 1
                self.expect_op('(')
                e = self.or_()
                self.expect_op(')')
                return ('captext', _MINI_CAP_FN[v], e)
            if v == '.CALL':
                self.i += 1
                k2, v2 = self.peek()
                if k2 != 'name':
                    self.fail("'.call' needs a function name")
                self.i += 1
                self.expect_op('(')
                return ('callexpr', v2, self.callargs())
            self.fail(f"{v.translate(_ALOWER)!r} cannot be used in an expression")
        if k == 'op' and v == '(':
            self.i += 1
            e = self.or_()
            self.expect_op(')')
            return e
        if k == 'op' and v == '[':
            self.i += 1
            return ('arr', self.arglist(']'))
        self.fail(f"expected a value, found {_mini_tok_repr(k, v)}")


class MiniParser:
    """`.func` の本文を文の構文木にする（ブロックの対応は行の並びで取る。字下げは見ない）。"""

    _ENDERS = frozenset(('.ELIF', '.ELSE', '.ENDIF', '.NEXT', '.ENDWHILE'))

    def __init__(self, func):
        self.func = func
        self.lines = func.lines
        self.loopdepth = 0
        self.nest = 0

    def _nest(self, pos):
        """文の入れ子を 1 段深くする（_MINI_BLOCK_MAX_DEPTH まで。caxx.c の msp_nest と同じ数え方）。"""
        self.nest += 1
        if self.nest > _MINI_BLOCK_MAX_DEPTH:
            raise MiniLangError(f"{pos[0]}:{pos[1]}: '.if'/'.while'/'.for' blocks nest "
                                f"too deeply (more than {_MINI_BLOCK_MAX_DEPTH} levels)")

    def parse_body(self):
        """関数本体を丸ごと解析する。"""
        body, i = self._block(0, ())
        if i < len(self.lines):
            text, f, ln = self.lines[i]
            raise MiniLangError(f"{f}:{ln}: '{text.strip()}' has no matching opener")
        return body

    def _block(self, i, enders):
        """enders のどれかが現れるまでを 1 ブロックとして解析する。"""
        out = []
        while i < len(self.lines):
            text, f, ln = self.lines[i]
            pos = (f, ln)
            kw = _dot_kw(text)
            if kw in enders:
                return out, i
            if kw in self._ENDERS:
                raise MiniLangError(f"{f}:{ln}: '{kw.translate(_ALOWER)}' without a matching opener")
            if kw == '.IF':
                node, i = self._if_chain(i)
                out.append(node)
                i += 1
                continue
            if kw == '.WHILE':
                self._nest(pos)
                toks = _mini_lex(text, pos)
                cond = _MiniExprParser(toks[1:], pos).parse()
                self.loopdepth += 1
                body, i = self._block(i + 1, ('.ENDWHILE',))
                self.loopdepth -= 1
                if i >= len(self.lines):
                    raise MiniLangError(f"{f}:{ln}: '.while' is never closed with '.endwhile'")
                self.nest -= 1
                out.append(('while', cond, body, pos))
                i += 1
                continue
            if kw == '.FOR':
                self._nest(pos)
                var, kind, args = self._for_header(text, pos)
                self.loopdepth += 1
                body, i = self._block(i + 1, ('.NEXT',))
                self.loopdepth -= 1
                if i >= len(self.lines):
                    raise MiniLangError(f"{f}:{ln}: '.for' is never closed with '.next'")
                self.nest -= 1
                out.append((kind, var, args, body, pos))
                i += 1
                continue
            out.append(self._simple(text, pos))
            i += 1
        return out, i

    def _if_chain(self, i):
        """`.if` / `.elif` / `.else` / `.endif` の連なりを解析する。"""
        text, f, ln = self.lines[i]
        pos = (f, ln)
        kw = _dot_kw(text)
        self._nest(pos)
        toks = _mini_lex(text, pos)
        if not toks or toks[-1] != ('dot', '.THEN'):
            raise MiniLangError(f"{f}:{ln}: '{kw.translate(_ALOWER)}' must end with '.then'")
        cond = _MiniExprParser(toks[1:-1], pos).parse()
        then_b, i = self._block(i + 1, ('.ELIF', '.ELSE', '.ENDIF'))
        if i >= len(self.lines):
            raise MiniLangError(f"{f}:{ln}: '.if' is never closed with '.endif'")
        else_b = []
        nkw = _dot_kw(self.lines[i][0])
        if nkw == '.ELIF':
            node, i = self._if_chain(i)
            else_b = [node]
        elif nkw == '.ELSE':
            epos = (self.lines[i][1], self.lines[i][2])
            rest = _mini_lex(self.lines[i][0], epos)[1:]
            if rest:
                raise MiniLangError(f"{epos[0]}:{epos[1]}: unexpected text after '.else'")
            else_b, i = self._block(i + 1, ('.ENDIF',))
            if i >= len(self.lines):
                raise MiniLangError(f"{f}:{ln}: '.if' is never closed with '.endif'")
        self.nest -= 1
        return ('if', cond, then_b, else_b, pos), i

    def _for_header(self, text, pos):
        """`.for 変数 in range(...)` は ('for', 変数, 引数)、`.for 変数 in 式` は ('forin', 変数, 式)。

        caxx.c の msp_block() の `.FOR` と同じ規則である。
        """
        toks = _mini_lex(text, pos)
        f, ln = pos
        if len(toks) < 4 or toks[1][0] != 'name':
            raise MiniLangError(f"{f}:{ln}: '.for' needs 'variable in range(...)' "
                                f"or 'variable in array'")
        var = toks[1][1]
        if toks[2] != ('name', 'in'):
            raise MiniLangError(f"{f}:{ln}: '.for {var}' must be followed by "
                                f"'in range(...)' or 'in array'")
        if toks[3] != ('name', 'range') or len(toks) < 5 or toks[4] != ('op', '('):
            return var, 'forin', _MiniExprParser(toks[3:], pos).parse()
        p = _MiniExprParser(toks[4:], pos)
        p.expect_op('(')
        args = p.arglist(')')
        if not p.at_end():
            raise MiniLangError(f"{f}:{ln}: unexpected text after 'range(...)'")
        if not 1 <= len(args) <= 3:
            raise MiniLangError(f"{f}:{ln}: range() takes 1 to 3 arguments, got {len(args)}")
        return var, 'for', args

    # `+=` などの複合代入に使える演算子
    _COMPOUND = frozenset(('+', '-', '*', '/', '%', '**', '<<', '>>', '&', '|', '^'))

    def _simple(self, text, pos):
        """単純文 1 個を解析する。代入、`.emit`、`.echo`、`.raise`、`.return` など。"""
        f, ln = pos
        toks = _mini_lex(text, pos)
        if not toks:
            raise MiniLangError(f"{f}:{ln}: empty statement")
        k, v = toks[0]
        if k == 'dot':
            if v == '.RETURN':
                if len(toks) > 1:
                    return ('return', _MiniExprParser(toks[1:], pos).parse(), pos)
                return ('return', None, pos)
            if v == '.RAISE':
                if len(toks) <= 1:
                    raise MiniLangError(f"{f}:{ln}: '.raise' needs an error code")
                return ('raise', _MiniExprParser(toks[1:], pos).parse(), pos)
            if v == '.EMIT':
                p = _MiniExprParser(toks[1:], pos)
                p.expect_op('(')
                args = p.arglist(')')
                if not p.at_end():
                    raise MiniLangError(f"{f}:{ln}: unexpected text after '.emit(...)'")
                if not args:
                    raise MiniLangError(f"{f}:{ln}: '.emit' needs at least one value")
                return ('emit', args, pos)
            if v == '.ECHO':
                p = _MiniExprParser(toks[1:], pos)
                p.expect_op('(')
                items = p.arglist(')')
                if not p.at_end():
                    raise MiniLangError(f"{f}:{ln}: unexpected text after '.echo(...)'")
                return ('echo', items, pos)
            if v in ('.BREAK', '.CONTINUE'):
                low = v.translate(_ALOWER)
                if len(toks) != 1:
                    raise MiniLangError(f"{f}:{ln}: unexpected text after '{low}'")
                if self.loopdepth <= 0:
                    raise MiniLangError(f"{f}:{ln}: '{low}' must be inside a "
                                        f"'.while' or '.for' loop")
                return (low[1:], pos)
            if v == '.CALL':
                name, args = self._call_tail(toks, pos)
                return ('call', name, args, pos)
            if v in ('.NONLOCAL', '.GLOBAL'):
                low = v.translate(_ALOWER)
                names = []
                j = 1
                while j < len(toks):
                    if toks[j][0] != 'name':
                        raise MiniLangError(f"{f}:{ln}: '{low}' needs variable names")
                    names.append(toks[j][1])
                    if j + 1 < len(toks) and toks[j + 1] != ('op', ','):
                        raise MiniLangError(f"{f}:{ln}: '{low}' names must be "
                                            f"separated by ','")
                    j += 2
                if not names:
                    raise MiniLangError(f"{f}:{ln}: '{low}' needs variable names")
                return (low[1:], names, pos)
            raise MiniLangError(f"{f}:{ln}: unknown statement {v.translate(_ALOWER)!r}")
        if k != 'name':
            raise MiniLangError(f"{f}:{ln}: statement must be a directive or an assignment")
        name = v
        p = _MiniExprParser(toks[1:], pos)
        idx = None
        ixb = p.i
        path = []
        while p.at_op('['):
            # `名前[i][j]... = 値` は、前の添字で配列をたどり、最後の添字の所へ書く。
            if idx is not None:
                if idx[0] == 'slicetarget':
                    raise MiniLangError(f"{f}:{ln}: an index cannot follow a slice in an assignment")
                path.append(idx)
            p.i += 1
            lo = None if p.at_op(':') else p.or_()
            if p.eat_op(':'):
                # `名前[lo:hi] = 値` は範囲の置き換え。
                hi = None if p.at_op(']') else p.or_()
                idx = ('slicetarget', lo, hi)
            else:
                idx = lo
            p.expect_op(']')
        k2, op = p.peek()
        if k2 == 'op' and op in self._COMPOUND and p.toks[p.i + 1:p.i + 2] == [('op', '=')]:
            # `名前 += 式` は `名前 = 名前 + (式)`。
            if idx is not None and idx[0] == 'slicetarget':
                raise MiniLangError(f"{f}:{ln}: '{op}=' cannot be used on a slice")
            if ('dot', '.CALL') in p.toks[ixb:p.i]:
                raise MiniLangError(f"{f}:{ln}: '.call' cannot be used in the index of '{op}='")
            val = _MiniExprParser(p.toks[p.i + 2:], pos).parse()
            cur = ('var', name)
            for x in path + ([] if idx is None else [idx]):
                cur = ('index', cur, x)
            if path:
                idx = ('path', path, idx)
            return ('assign', name, idx, ('bin', op, cur, val), pos)
        p.expect_op('=')
        if path:
            idx = ('path', path, idx)
        rest = p.toks[p.i:]
        if rest and rest[0] == ('dot', '.CALL'):
            fname, args = self._call_tail(rest, pos)
            return ('callassign', name, idx, fname, args, pos)
        val = _MiniExprParser(rest, pos).parse()
        return ('assign', name, idx, val, pos)

    def _call_tail(self, toks, pos):
        """`.call 名前(引数, ...)` の引数部を解析する。"""
        f, ln = pos
        if len(toks) < 2 or toks[1][0] != 'name':
            raise MiniLangError(f"{f}:{ln}: '.call' needs a function name")
        name = toks[1][1]
        p = _MiniExprParser(toks[2:], pos)
        p.expect_op('(')
        args = p.callargs()
        if not p.at_end():
            raise MiniLangError(f"{f}:{ln}: unexpected text after '.call'")
        return name, args


def _mini_gcopy(d):
    """ミニ言語のグローバルの表の写し（配列は複製、数と文字列は共有）。caxx.c の mini_globals_copy()。"""
    return {k: (_mini_copy(v) if isinstance(v, list) else v) for k, v in d.items()}


def _mini_err(pos, msg):
    """位置を添えたミニ言語のエラー（raise して使う）。"""
    return MiniLangError(f"{pos[0]}:{pos[1]}: {msg}")


_MINI_CMP = {'<': lambda a, b: a < b, '>': lambda a, b: a > b,
             '<=': lambda a, b: a <= b, '>=': lambda a, b: a >= b,
             '==': lambda a, b: a == b, '!=': lambda a, b: a != b}


class MiniInterp:
    """ミニ言語の評価器。`.call` から呼ばれて出力ワードを作る。

    チューリング完全なので、文の数・呼び出しの入れ子・出力ワード数・配列長の上限で
    止める（超えたらその行をエラーにする）。未定義ラベル由来の引数は 0 として渡る。
    パターン変数は使えない（必要なら `.call` の引数で渡す）。
    """

    MAX_STEPS = 4_000_000
    MAX_DEPTH = 128
    MAX_EMIT = 1 << 20
    MAX_ARRAY = 1 << 20
    MAX_NEST = 64

    def __init__(self, state, expr_eval=None):
        self.state = state
        self.expr_eval = expr_eval
        self.out = []
        self.steps = 0
        self.frames = []
        self.fallback_names = set()

    @staticmethod
    def _is_arr(v):
        return isinstance(v, list)

    @staticmethod
    def _is_str(v):
        return isinstance(v, bytes)

    _copy = staticmethod(_mini_copy)

    @classmethod
    def _echo_value(cls, v, elem=False):
        """`.echo`・`.str` に出す形（配列は `[1, "ab", [3]]`、NUL は `\\0`）。caxx.c の mini_echo_text() と同じ。"""
        if cls._is_arr(v):
            return b'[' + b', '.join(cls._echo_value(e, True) for e in v) + b']'
        if cls._is_str(v):
            t = v.replace(b'\0', b'\\0')
            return b'"' + t + b'"' if elem else t
        return _mini_dec(v)

    @staticmethod
    def _echo_out(parts):
        """`.echo` の 1 行をバイト列のまま標準エラーへ（体裁はマクロ層の `!echo` と同じ）。"""
        line = b' '.join(x if isinstance(x, bytes) else _as_str(x).encode('utf-8')
                         for x in parts) + b'\n'
        sys.stderr.flush()
        buf = getattr(sys.stderr, 'buffer', None)
        if buf is None:
            sys.stderr.write(line.decode('utf-8', 'surrogateescape'))
        else:
            buf.write(line)
            buf.flush()

    def _need_int(self, v, pos, what):
        """整数を要求する（配列か文字列ならエラー）。"""
        if self._is_arr(v):
            raise _mini_err(pos, f"{what} must be a number, not an array")
        if self._is_str(v):
            raise _mini_err(pos, f"{what} must be a number, not a string")
        return _mini_wrap(v)

    def _truth(self, e, pos):
        """式を評価して条件として読む（0・空の文字列・空の配列が偽）。"""
        v = self.eval(e, pos)
        return bool(v) if self._is_arr(v) or self._is_str(v) else _mini_wrap(v) != 0

    def _check_nest(self, v, pos, depth=1):
        """配列 v の入れ子の深さ（MAX_NEST まで）と要素の総数（MAX_ARRAY まで）を検査し、総数を返す。"""
        if depth > self.MAX_NEST:
            raise _mini_err(pos, f"arrays nest too deeply (more than {self.MAX_NEST} levels)")
        n = len(v)
        for x in v:
            if n > self.MAX_ARRAY:
                break
            if self._is_arr(x):
                n += self._check_nest(x, pos, depth + 1)
        if n > self.MAX_ARRAY:
            raise _mini_err(pos, f"array longer than the maximum length {self.MAX_ARRAY}")
        return n

    def _need_strlen(self, n, pos):
        """作った文字列の長さを検査する（配列と同じ上限）。"""
        if n > self.MAX_ARRAY:
            raise _mini_err(pos, f"string longer than the maximum length {self.MAX_ARRAY}")

    def _text_of(self, v, pos):
        """`+` で文字列とつなぐ側を文字列に（整数は符号付き 10 進）。"""
        return v if self._is_str(v) else _mini_dec(self._need_int(v, pos, 'an operand'))

    _INT_DIGITS = {10: b'0123456789', 16: b'0123456789abcdefABCDEF', 2: b'01'}

    def _to_int(self, v, pos):
        """`.int(値)`: 文字列を整数に、配列は要素ごと（空白・符号・`0x` / `0b`・`_` を受ける）。caxx.c の mini_str_to_int() と同じ。"""
        if self._is_arr(v):
            return [self._to_int(x, pos) for x in v]
        if not self._is_str(v):
            return _mini_wrap(v)
        t = v.strip(b' \t')
        neg = t[:1] == b'-'
        if t[:1] in (b'+', b'-'):
            t = t[1:]
        base = {b'0x': 16, b'0X': 16, b'0b': 2, b'0B': 2}.get(t[:2], 10)
        if base != 10:
            t = t[2:]
        digits = self._INT_DIGITS[base]
        if not t or any(c not in digits and c != 0x5f for c in t) or all(c == 0x5f for c in t):
            raise _mini_err(pos, "'.int' cannot read the string as a number")
        x = int(t.replace(b'_', b'').decode('ascii'), base)
        return _mini_wrap(-x if neg else x)

    def _frame_for(self, name):
        """その名前を持つスコープ（`.nonlocal` なら外側へたどる。`.global` ならグローバル。
        無ければ None）。"""
        top = self.frames[-1]
        if name in top['global']:
            return {'vars': self.state.mini_globals}
        if name not in top['nonlocal']:
            return top
        return next((fr for fr in reversed(self.frames[:-1]) if name in fr['vars']), None)

    def _core_eval(self, text, pos):
        """本体の式評価器に委ねる（ラベル・`$$`・`#記号`）。未定義由来の値は 0。"""
        if self.expr_eval is None:
            raise _mini_err(pos, f"{_mini_core_text(text)!r} is not available here")
        v, _ = self.expr_eval.expression_caps(text, 0, CAPS_MINI)
        return 0 if _is_undef_derived(v) else _mini_wrap(v)

    def _core_name(self, name):
        """その名前が本体側（ラベル・シンボル・前回の反復の値）にあるか。"""
        st = self.state
        return st is not None and (name in st.labels or StringUtils.upper(name) in st.symbols
                                   or name in st.relax.relax_prev_values)

    def _get(self, name, pos):
        """変数を読む。無ければ本体側の名前として解決する。caxx.c の mini_get() と同じ。

        本体側にも無い名前を前方参照のラベルとして許すのは、パス1の最初の反復
        （と対話モード）だけ。それ以外は「設定前に使われた」エラー。
        """
        fr = self._frame_for(name)
        if fr is None:
            raise _mini_err(pos, f"'.nonlocal {name}' found no enclosing definition of {name!r}")
        if name in fr['vars']:
            return fr['vars'][name]
        st = self.state
        permissive = (st is not None and st.relax.pas != 2
                      and not (st.relax.pas == 1 and not st.relax.relax_optimistic)
                      and name not in st._mini_suspects)
        if self.expr_eval is not None and st is not None and (self._core_name(name) or permissive):
            if permissive and not self._core_name(name):
                self.fallback_names.add(name)
            return self._core_eval(name, pos)
        raise _mini_err(pos, f"{name!r} is used before it is set")

    def _set(self, name, value, pos):
        """変数へ代入する。"""
        fr = self._frame_for(name)
        if fr is None:
            raise _mini_err(pos, f"'.nonlocal {name}' found no enclosing definition of {name!r}")
        if fr['vars'] is self.state.mini_globals:
            # グローバルは行をまたぐので、綴りは持ち越さない。
            value = _mini_plain(value)
        fr['vars'][name] = value

    def _seq(self, e, pos, what):
        """添字や範囲を取れる値（配列か文字列）を評価する。"""
        base = self.eval(e, pos)
        if not self._is_arr(base) and not self._is_str(base):
            raise _mini_err(pos, f"only an array or a string can be {what}")
        return base

    def _sint(self, e, pos, what):
        """式を評価して符号付きの整数にする。"""
        return _mini_signed(self._need_int(self.eval(e, pos), pos, what))

    def eval(self, e, pos):
        """式の構文木を評価する。"""
        k = e[0]
        if k in ('num', 'str'):
            return e[1]
        if k == 'core':
            return self._core_eval(e[1], pos)
        if k == 'var':
            return self._get(e[1], pos)
        if k == 'arr':
            v = [self.eval(x, pos) for x in e[1]]
            if any(self._is_arr(x) for x in v):
                self._check_nest(v, pos)
            return v
        if k == 'callexpr':
            return self._invoke(e[1], e[2], pos, True)
        if k == 'cond':
            return self.eval(e[2] if self._truth(e[1], pos) else e[3], pos)
        if k == 'bytes':
            v = self.eval(e[2], pos)
            n = self._sint(e[3], pos, 'a byte count')
            if not 0 <= n <= 32:
                raise _mini_err(pos, f"'{'.be' if e[1] else '.le'}' needs a byte count from 0 to 32")
            r = []
            for x in _mini_leaves(v):
                b = self._need_int(x, pos, 'an operand').to_bytes(32, 'big')[32 - n:]
                r.extend(b if e[1] else b[::-1])
            if len(r) > self.MAX_ARRAY:
                raise _mini_err(pos, f"array longer than the maximum length {self.MAX_ARRAY}")
            return r
        if k == 'captext':
            return self._captext(e[1], self.eval(e[2], pos), pos)
        if k == 'len':
            v = self.eval(e[1], pos)
            if not self._is_arr(v) and not self._is_str(v):
                raise _mini_err(pos, "'.len' needs an array or a string")
            return _mini_wrap(len(v))
        if k == 'tostr':
            v = self.eval(e[1], pos)
            if self._is_arr(v):
                v = self._echo_value(v)
                self._need_strlen(len(v), pos)
            return v if self._is_str(v) else _mini_dec(v)
        if k == 'chr':
            return self._chr(self.eval(e[1], pos), pos)
        if k == 'toint':
            return self._to_int(self.eval(e[1], pos), pos)
        if k == 'index':
            base = self._seq(e[1], pos, 'indexed')
            idx = self._sint(e[2], pos, 'an index')
            return base[idx] if 0 <= idx < len(base) else 0
        if k == 'slice':
            base = self._seq(e[1], pos, 'sliced')
            n = len(base)
            lo = 0 if e[2] is None else self._sint(e[2], pos, 'a slice bound')
            hi = n if e[3] is None else self._sint(e[3], pos, 'a slice bound')
            lo = max(0, min(lo, n))
            return base[lo:max(lo, min(hi, n))]
        if k == 'un':
            if e[1] == '!':
                return 0 if self._truth(e[2], pos) else 1
            return self._unop(e[1], self.eval(e[2], pos), pos)
        if k == 'bin':
            return self._binop(e, pos)
        raise _mini_err(pos, "bad expression")

    def _chr(self, v, pos):
        """`.chr(値)`: 0〜255 の 1 バイトの文字列。文字列はそのまま、配列は要素の順につなぐ。"""
        if self._is_arr(v):
            r = b''.join([self._chr(x, pos) for x in v])
            self._need_strlen(len(r), pos)
            return r
        if self._is_str(v):
            return bytes(v)
        c = _mini_signed(v)
        if c < 0 or c > 255:
            raise _mini_err(pos, "'.chr' needs a value from 0 to 255")
        return bytes((c,))

    def _unop(self, op, v, pos):
        """単項 `-` `+` `~`（配列は要素ごと）。"""
        if self._is_arr(v):
            return [self._unop(op, x, pos) for x in v]
        v = self._need_int(v, pos, 'an operand')
        return _mini_wrap(-_mini_signed(v)) if op == '-' else _mini_wrap(~v) if op == '~' else v

    def _captext(self, what, v, pos):
        """`.islabel(値)`・`.islinked(値)`・`.isglobal(値)`・`.isweak(値)`・`.exp(値)`: 値が持つ、パターン変数が拾った綴りを調べる。

        配列は、`.exp` なら綴りの配列、ほかはどれかの要素が当たれば 1。
        """
        if self._is_arr(v) and getattr(v, 'text', None) is None:
            r = [self._captext(what, x, pos) for x in v]
            return r if what == 'exp' else int(any(r))
        if getattr(v, 'text', None) is None:
            raise _mini_err(pos, f"'.{what}' needs a value captured by a pattern variable; pass the variable itself to "
                                 f"'.call', not an expression")
        if what == 'exp':
            return _mb(v.text)
        st = self.state
        if what == 'islabel':
            return int(_captext_has_label(st, v.text))
        if not st.elf.objfile:
            return 0
        return int(_captext_has_linked_label(st, v.text) if what == 'islinked'
                   else _captext_has_bind(st, v.text, what == 'isweak'))

    def _kind(self, v):
        return 'an array' if self._is_arr(v) else 'a string' if self._is_str(v) else 'a number'

    def _equal(self, a, b):
        """値が同じか（種類の違うものは同じにならない。配列は要素ごと）。"""
        if self._is_arr(a) and self._is_arr(b):
            return len(a) == len(b) and all(self._equal(x, y) for x, y in zip(a, b))
        if self._is_arr(a) or self._is_arr(b) or self._is_str(a) != self._is_str(b):
            return False
        return a == b if self._is_str(a) else _mini_wrap(a) == _mini_wrap(b)

    def _order(self, a, b, pos):
        """大小を -1・0・1 で返す（数は符号つき、文字列はバイト順、配列は要素の辞書式）。"""
        if self._is_arr(a) and self._is_arr(b):
            for x, y in zip(a, b):
                c = self._order(x, y, pos)
                if c:
                    return c
            a, b = len(a), len(b)
        elif self._is_arr(a) or self._is_arr(b) or self._is_str(a) != self._is_str(b):
            raise _mini_err(pos, f"cannot order {self._kind(a)} against {self._kind(b)}")
        elif not self._is_str(a):
            a, b = _mini_signed(a), _mini_signed(b)
        return (a > b) - (a < b)

    def _binop(self, e, pos):
        """二項演算。`&&` と `||` は短絡し、ほかは両辺を評価して _binval() に渡す。"""
        op = e[1]
        if op in ('&&', '||'):
            left = self._truth(e[2], pos)
            if left == (op == '||'):
                return int(left)
            return int(self._truth(e[3], pos))
        a = self.eval(e[2], pos)
        return self._binval(op, a, self.eval(e[3], pos), pos)

    def _binval(self, op, a, b, pos):
        """値どうしの二項演算（`/` と `%` は C と同じゼロ方向の切り捨て）。caxx.c の mini_binval() と同じ。

        `==` などの比較はどの種類の値にも使える。配列は、`+` が連結（相手が配列でなければ要素 1 つとして）、
        `*` がくり返し、ほかの演算は要素ごと（相手が数なら全部の要素に）。
        """
        if op in ('==', '!='):
            return int(self._equal(a, b) == (op == '=='))
        if op in ('<', '<=', '>', '>='):
            return int(_MINI_CMP[op](self._order(a, b, pos), 0))
        if self._is_arr(a) or self._is_arr(b):
            return self._arr_binop(op, a, b, pos)
        if self._is_str(a) or self._is_str(b):
            return self._str_binop(op, a, b, pos)
        a = self._need_int(a, pos, 'an operand')
        b = self._need_int(b, pos, 'an operand')
        sa, sb = _mini_signed(a), _mini_signed(b)
        if op == '+':
            return _mini_wrap(sa + sb)
        if op == '-':
            return _mini_wrap(sa - sb)
        if op == '*':
            return _mini_wrap(sa * sb)
        if op in ('/', '%'):
            if sb == 0:
                raise _mini_err(pos, "division by zero")
            if op == '/':
                q = abs(sa) // abs(sb)
                return _mini_wrap(-q if (sa < 0) != (sb < 0) else q)
            r = abs(sa) % abs(sb)
            return _mini_wrap(-r if sa < 0 else r)
        if op == '**':
            if sb < 0:
                raise _mini_err(pos, "negative exponent")
            return _mini_wrap(pow(sa, sb, 1 << _MINI_BITS))
        if op == '<<':
            return 0 if sb < 0 or sb >= _MINI_BITS else _mini_wrap(a << sb)
        if op == '>>':
            if sb < 0:
                return 0
            if sb >= _MINI_BITS:
                return _mini_wrap(-1) if sa < 0 else 0
            return _mini_wrap(sa >> sb)
        if op == '&':
            return a & b
        if op == '|':
            return a | b
        if op == '^':
            return a ^ b
        raise _mini_err(pos, "bad expression")

    def _arr_binop(self, op, a, b, pos):
        """少なくとも片方が配列の二項演算（_binval() を参照）。"""
        aa, ba = self._is_arr(a), self._is_arr(b)
        if op == '+':
            r = (a if aa else [a]) + (b if ba else [b])
        elif op == '*':
            v, n = (a, b) if aa else (b, a)
            if (aa and ba) or self._is_str(n):
                raise _mini_err(pos, "an array can only be repeated by a number")
            n = max(0, _mini_signed(n))
            if len(v) * n > self.MAX_ARRAY:
                raise _mini_err(pos, f"array longer than the maximum length {self.MAX_ARRAY}")
            r = v * (n if v else 0)
        else:
            if aa and ba and len(a) != len(b):
                raise _mini_err(pos, f"the arrays of '{op}' have different lengths ({len(a)} and {len(b)})")
            return [self._binval(op, x, y, pos) for x, y in zip(a if aa else [a] * len(b), b if ba else [b] * len(a))]
        if len(r) > self.MAX_ARRAY or any(self._is_arr(x) for x in r):
            self._check_nest(r, pos)
        return r

    def _str_binop(self, op, a, b, pos):
        """片方でも文字列のときの二項演算（配列は無い）。caxx.c の mini_str_binop() と同じ。

        `+` は連結（整数は 10 進にして）、`*` は繰り返し。
        """
        if op == '+':
            r = self._text_of(a, pos) + self._text_of(b, pos)
            self._need_strlen(len(r), pos)
            return r
        if op == '*':
            if self._is_str(a) and self._is_str(b):
                raise _mini_err(pos, "a string can only be repeated by a number")
            t, n = (a, b) if self._is_str(a) else (b, a)
            n = _mini_signed(self._need_int(n, pos, 'a repeat count'))
            if n <= 0:
                return b''
            self._need_strlen(len(t) * n, pos)
            return t * n
        raise _mini_err(pos, f"an operand of '{op}' must be a number, not a string")

    def _bound(self, e, default, pos):
        """切り出しの境界を 1 つ読む（省略なら default）。"""
        return default if e is None else self._sint(e, pos, 'a slice bound')

    def _store_slice(self, name, cur, lo_e, hi_e, v, pos):
        """`名前[lo:hi] = 値` — lo から hi の手前を置き換えた値を返す（境界は切り詰め、`lo == hi` は挿入）。

        cur は書き換える値（None なら変数の値）。
        文字列には文字列を、配列には配列を書く。caxx.c の mini_store_slice() と同じ規則である。
        """
        lo = self._bound(lo_e, None, pos)
        hi = self._bound(hi_e, None, pos)
        cur = self._get(name, pos) if cur is None else cur
        if not self._is_arr(cur) and not self._is_str(cur):
            raise _mini_err(pos, f"{name!r} is not an array or a string")
        n = len(cur)
        lo = 0 if lo is None else max(0, min(lo, n))
        hi = n if hi is None else max(lo, min(hi, n))
        if self._is_str(cur):
            if not self._is_str(v):
                raise _mini_err(pos, "a string slice can only be given a string")
            r = cur[:lo] + v + cur[hi:]
            self._need_strlen(len(r), pos)
        else:
            if not self._is_arr(v):
                raise _mini_err(pos, "an array slice can only be given an array")
            r = cur[:lo] + _mini_copy(v) + cur[hi:]
            if len(r) > self.MAX_ARRAY:
                raise _mini_err(pos, f"array longer than the maximum length {self.MAX_ARRAY}")
        return r

    def _store(self, name, idx, v, pos):
        """変数か配列要素へ代入する（配列は上限まで伸ばす）。caxx.c の mini_store() と同じ。

        `名前[i][j]... = 値` は前の添字で配列をたどる。配列の中の配列は変数ごとに別の写しなので、その場で書く。
        """
        if idx is None:
            self._set(name, _mini_copy(v), pos)
            return
        if idx[0] != 'path':
            self._set(name, self._store_at(name, None, idx, v, pos), pos)
            return
        cur = self._get(name, pos)
        for e in idx[1]:
            i = self._sint(e, pos, 'an index')
            up = cur
            cur = up[i] if self._is_arr(up) and 0 <= i < len(up) else 0
            if not self._is_arr(cur) and not self._is_str(cur):
                raise _mini_err(pos, f"{name!r} has no array or string at index {i}")
        up[i] = self._store_at(name, cur, idx[2], v, pos)
        top = self._get(name, pos)
        if type(top) is _CapturedList:
            top.text = None
        self._check_nest(top, pos)
        self._set(name, top, pos)

    def _store_at(self, name, cur, idx, v, pos):
        """値 cur（None なら変数 name の値）の idx の所を v にした値を返す（配列はその場で書き換える）。

        文字列の 1 バイトには 0〜255 の整数か 1 バイトの文字列を書き、末尾より先なら NUL で伸ばす。
        """
        top = cur is None
        if idx[0] == 'slicetarget':
            r = self._store_slice(name, cur, idx[1], idx[2], v, pos)
            if top and self._is_arr(r) and self._is_arr(v) and any(self._is_arr(x) for x in v):
                self._check_nest(r, pos)
            return r
        i = self._sint(idx, pos, 'an index')
        if i < 0:
            raise _mini_err(pos, f"negative index {i} in assignment")
        if i >= self.MAX_ARRAY:
            raise _mini_err(pos, f"array index {i} exceeds the maximum length {self.MAX_ARRAY}")
        arr = self._get(name, pos) if top else cur
        if self._is_str(arr):
            if self._is_arr(v):
                b = -1
            elif self._is_str(v):
                b = v[0] if len(v) == 1 else -1
            else:
                b = _mini_signed(v)
            if not 0 <= b <= 255:
                raise _mini_err(pos, "a byte of a string must be a value from 0 to 255 or a one-byte string")
            if i >= len(arr):
                arr = arr + b'\0' * (i + 1 - len(arr))
            return arr[:i] + bytes((b,)) + arr[i + 1:]
        if not self._is_arr(arr):
            raise _mini_err(pos, f"{name!r} is not an array or a string")
        v = _mini_copy(v)       # `m[3] = m` は伸ばす前の m
        if type(arr) is _CapturedList:
            arr.text = None
        if i >= len(arr):
            arr.extend([0] * (i + 1 - len(arr)))
        arr[i] = v
        if top and self._is_arr(v):
            self._check_nest(arr, pos)
        return arr

    def _tick(self, pos):
        """実行した文を 1 つ数え、上限を超えたらエラー。caxx.c の mini_tick() と同じ。

        パス1の最初の反復で超えたら、前方参照として許した名前を綴り間違いの疑いとして覚える。
        """
        self.steps += 1
        if self.steps > self.MAX_STEPS:
            st = self.state
            if st is not None and st.relax.pas == 1 and st.relax.relax_optimistic:
                st._mini_suspects.update(self.fallback_names)
            raise _mini_err(pos, f"mini language ran more than {self.MAX_STEPS} statements; "
                                 f"assuming a runaway loop")

    def exec_block(self, body):
        """文の並びを順に実行する。"""
        for st in body:
            self._exec(st)

    def _loop_body(self, body):
        """ループの本体を 1 回実行する（`.break` なら偽）。"""
        try:
            self.exec_block(body)
        except _MiniContinue:
            pass
        except _MiniBreak:
            return False
        return True

    def _reporting(self):
        """`.raise` / `.echo` を出してよいか。"""
        st = self.state
        return st is not None and st.should_report_errors() and not st.relax.pass1_size_mode

    def _invoke(self, fname, args, pos, need_value):
        """関数を名前で探して呼ぶ。need_value なら値の無い戻りをエラーにする。"""
        fn = self._lookup(fname, pos)
        names = [a[1] if a[0] == 'named' else None for a in args]
        ret = self.call(fn, [self.eval(a[2] if a[0] == 'named' else a, pos) for a in args], pos, names)
        if need_value and ret is None:
            raise _mini_err(pos, f"{fname!r} returned no value; give it a '.return <expression>'")
        return ret

    def _exec(self, st):
        """文 1 個を実行する。"""
        kind = st[0]
        pos = st[-1]
        self._tick(pos)
        if kind == 'assign':
            _, name, idx, val, _ = st
            self._store(name, idx, self.eval(val, pos), pos)
        elif kind == 'callassign':
            _, name, idx, fname, args, _ = st
            self._store(name, idx, self._invoke(fname, args, pos, True), pos)
        elif kind == 'emit':
            for x in st[1]:
                ws = _mini_flat(self.eval(x, pos))
                for w in ws:
                    if len(self.out) >= self.MAX_EMIT:
                        raise _mini_err(pos, f"'.emit' produced more than {self.MAX_EMIT} words")
                    self.out.append(w)
        elif kind == 'raise':
            v = self.eval(st[1], pos)
            for w in _mini_leaves(v):
                if self._is_str(w):
                    raise _mini_err(pos, "'.raise' needs a number, not a string")
                if not self._reporting():
                    continue
                lo = int(w) & 0xFFFFFFFFFFFFFFFF
                code = lo - (1 << 64) if lo >> 63 else lo
                print(f"Line {self.state.ln} Error code {code} ", end="", file=sys.stderr)
                if 0 <= code < len(self.state.errors):
                    print(f"{self.state.errors[code]}", end='', file=sys.stderr)
                print(": ", file=sys.stderr)
                self.state.had_error = True
        elif kind == 'echo':
            parts = [self._echo_value(self.eval(x, pos)) for x in st[1]]
            if self._reporting():
                self._echo_out(parts)
        elif kind == 'call':
            self._invoke(st[1], st[2], pos, False)
        elif kind == 'break':
            raise _MiniBreak()
        elif kind == 'continue':
            raise _MiniContinue()
        elif kind == 'return':
            raise _MiniReturn(None if st[1] is None else self.eval(st[1], pos))
        elif kind == 'nonlocal':
            top = self.frames[-1]
            for nm in st[1]:
                if nm in top['vars']:
                    raise _mini_err(pos, f"{nm!r} is already local; '.nonlocal' must come before it is set")
                if nm in top['global']:
                    raise _mini_err(pos, f"{nm!r} is already '.global'")
                top['nonlocal'].add(nm)
        elif kind == 'global':
            # `.let` で決めたグローバルをこの関数の中で読み書きする（caxx.c の MS_GLOBAL と同じ）。
            top = self.frames[-1]
            for nm in st[1]:
                if nm in top['vars']:
                    raise _mini_err(pos, f"{nm!r} is already local; '.global' must come before it is set")
                if nm in top['nonlocal']:
                    raise _mini_err(pos, f"{nm!r} is already '.nonlocal'")
                if self.state is None or nm not in self.state.mini_globals:
                    raise _mini_err(pos, f"'.global {nm}' needs '.let {nm}=...' in the pattern file")
                top['global'].add(nm)
        elif kind == 'if':
            _, cond, then_b, else_b, _ = st
            self.exec_block(then_b if self._truth(cond, pos) else else_b)
        elif kind == 'while':
            _, cond, body, _ = st
            while self._truth(cond, pos):
                self._tick(pos)
                if not self._loop_body(body):
                    break
        elif kind == 'for':
            _, var, args, body, _ = st
            vs = [self._sint(a, pos, 'a range bound') for a in args]
            start, stop, step = (0, vs[0], 1) if len(vs) == 1 else \
                (vs[0], vs[1], 1) if len(vs) == 2 else vs
            if step == 0:
                raise _mini_err(pos, "range() step must not be zero")
            i = start
            while (i < stop) if step > 0 else (i > stop):
                self._tick(pos)
                self._set(var, _mini_wrap(i), pos)
                if not self._loop_body(body):
                    break
                i += step
        elif kind == 'forin':
            _, var, expr, body, _ = st
            arr = self.eval(expr, pos)
            if not self._is_arr(arr) and not self._is_str(arr):
                raise _mini_err(pos, f"'.for {var} in' needs an array or a string")
            # 写しを回るので、本体で配列を書き換えても順番は変わらない。
            for elem in _mini_copy(arr):
                self._tick(pos)
                self._set(var, self._copy(elem), pos)
                if not self._loop_body(body):
                    break
        else:
            raise _mini_err(pos, "bad statement")

    def _lookup(self, name, pos):
        """呼び出す関数を名前で探す（内側の定義から外側へ）。"""
        fn = self.frames[-1]['func'] if self.frames else None
        while fn is not None:
            if name in fn.children:
                return fn.children[name]
            fn = fn.parent
        fn = self.state.func_defs.get(name)
        if fn is None:
            raise _mini_err(pos, f"no function named {name!r}")
        return fn

    @staticmethod
    def _bind(func, args, names, pos):
        """引数を {引数名: 値} に割り当てる（names は名前つきの引数の名前、位置の引数は None）。

        既定値はここでは入れない。caxx.c の mini_bind_args() と同じ検査・同じ順。
        """
        np = len(func.params)
        npos = sum(nm is None for nm in names)
        req = sum(d is None for d in func.defaults)
        if npos > np or (npos < req and npos == len(args)):
            raise _mini_err(pos, f"{func.name!r} takes {np if req == np else f'{req} to {np}'} argument(s), "
                                 f"got {npos}")
        got = dict(zip(func.params, args[:npos]))
        for nm, v in zip(names[npos:], args[npos:]):
            if nm not in func.params:
                raise _mini_err(pos, f"{func.name!r} has no parameter {nm!r}")
            if nm in got:
                raise _mini_err(pos, f"{func.name!r} got the argument {nm!r} twice")
            got[nm] = v
        for nm, d in zip(func.params, func.defaults):
            if nm not in got and d is None:
                raise _mini_err(pos, f"{func.name!r} needs the argument {nm!r}")
        return got

    def call(self, func, args, pos, names=None):
        """関数を 1 回呼ぶ（新しいスコープを積み、入れ子の深さを検査する）。

        省いた引数の既定値は、書いた順に、呼ばれた関数の枠で評価する（前の引数を読める）。
        """
        if len(self.frames) >= self.MAX_DEPTH:
            raise _mini_err(pos, f"call nesting deeper than {self.MAX_DEPTH}; assuming runaway recursion")
        got = self._bind(func, args, names or [None] * len(args), pos)
        fr = {'vars': {nm: self._copy(v) for nm, v in got.items()},
              'nonlocal': set(), 'global': set(), 'func': func}
        self.frames.append(fr)
        try:
            for nm, d in zip(func.params, func.defaults):
                if nm not in got:
                    fr['vars'][nm] = self._copy(self.eval(d, (func.file, func.line)))
            self.exec_block(func.body or [])
        except _MiniReturn as r:
            return r.value
        finally:
            self.frames.pop()
        return None

    def run(self, func, args, pos, names=None):
        """`.call` の入口。関数を走らせ、(出力ワードの並び, 戻り値) を返す。"""
        self.out = []
        self.steps = 0
        self.frames = []
        self.fallback_names = set()
        ret = self.call(func, args, pos, names)
        return self.out, ret


_ASMTEXT_SHOW = {'\n': '\\n', '\t': '\\t', '\r': '\\r', '\\': '\\\\', '"': '\\"'}


def asmtext_escaped(s):
    """テキストを 1 行の診断に収まる形にエスケープする（改行を `\\n` に）。"""
    return ''.join(_ASMTEXT_SHOW.get(c, c) for c in s)


def _dq_end(s, i):
    """s[i] の `"` から始まる文字列の閉じ `"` の直後（閉じなければ末尾）。中の `\\` は次を逃がす。"""
    n = len(s)
    j = i + 1
    while j < n:
        if s[j] == '\\' and j + 1 < n:
            j += 2
        elif s[j] == '"':
            return j + 1
        else:
            j += 1
    return n


class ObjectGenerator:
    """binary_list（出力欄）からその行のワード列を作る。

    要素はカンマ区切りで、数値式・文字列テンプレート `"..."`・繰り返し `@@[n,...]`・
    ミニ言語の `.call f(...)`。頭の `;` は値が 0 なら出さず、`;;` は評価だけ、空要素は整列。
    """

    def __init__(self, state, expr_eval):
        self.state = state
        self.expr_eval = expr_eval
        self.call_text = None

    def replace_percent_with_index(self, s):
        """`%%` を繰り返しの番号に、`%0` でその番号を 0 に戻す（文字列の中は触らない）。"""
        count = 0
        result = []
        i = 0
        while i < len(s):
            if s[i] == '"':
                j = _dq_end(s, i)
                result.append(s[i:j])
                i = j
            elif s.startswith('%%', i):
                result.append(str(count))
                count += 1
                i += 2
            elif s.startswith('%0', i):
                count = 0
                i += 2
            else:
                result.append(s[i])
                i += 1
        return ''.join(result)

    def e_p(self, pattern):
        """`@@[n, 中身]` の繰り返しを展開する。返り値は (展開後, 中身が空か)。"""
        result = []
        has_content = False
        i = 0
        n_pat = len(pattern)
        while i < n_pat:
            if pattern.startswith('@@[', i):
                i += 3
                depth = 1
                expr_start = i
                comma_pos = -1
                while i < n_pat and depth > 0:
                    c = pattern[i]
                    if c == '"':
                        i = _dq_end(pattern, i)
                        continue
                    if c == '[':
                        depth += 1
                    elif c == ']':
                        depth -= 1
                        if depth == 0:
                            break
                    elif c == ',' and depth == 1 and comma_pos == -1:
                        comma_pos = i
                    i += 1
                if comma_pos < 0:
                    self.state.diag(" error - @@[...]: missing ',' separating count and pattern.", set_error=True)
                    result.append('@@[')
                    has_content = True
                    continue
                st = self.state
                prior = st.error_undefined_label
                st.error_undefined_label = False
                n, _idx = self.expr_eval.expression_pat(pattern[expr_start:comma_pos], 0)
                rep_undef = st.error_undefined_label
                st.error_undefined_label = prior or rep_undef
                if rep_undef or _is_undef_derived(n):
                    n = 0
                try:
                    n_int = int(n)
                except (ValueError, OverflowError):
                    n_int = 0
                if n_int > 1 << 24:
                    st.diag(f" error - @@[n,...]: repeat count {n_int} exceeds maximum {1 << 24}.", set_error=True)
                    n_int = 0
                if n_int > 0:
                    has_content = True
                    expanded_rep, _ = self.e_p(pattern[comma_pos + 1:i])
                    result.append(','.join([expanded_rep] * n_int))
                i += 1
            elif pattern[i] == '"':
                j = _dq_end(pattern, i)
                result.append(pattern[i:j])
                has_content = True
                i = j
            else:
                result.append(pattern[i])
                has_content = True
                i += 1
        return ''.join(result), not has_content

    def _mini_diag(self, msg):
        """ミニ言語からのエラーを診断として出す。"""
        if not self.state.relax.pass1_size_mode:
            self.state.diag(msg, set_error=True)

    @staticmethod
    def _mini_close(s, k):
        """s[k] の開き括弧に対応する閉じ括弧の位置（`"..."` は飛ばす）。返り値は (位置, 深さ)。"""
        depth = 0
        while k < len(s) and s[k] != chr(0):
            if s[k] == '"':
                k = ObjectGenerator._mini_skip_str(s, k)
                continue
            if s[k] in '([':
                depth += 1
            elif s[k] in ')]':
                depth -= 1
                if depth == 0:
                    break
            k += 1
        return k, depth

    def _mini_args(self, tz, name, in_array):
        """NUL で終わる tz をカンマ区切りの配列の要素として読む（失敗は None）。

        前の `;` は値が 0 か空のとき、`;;` はいつも、その要素を除く（binary_list と同じ）。
        """
        out = []
        a = 0
        while True:
            a = StringUtils.skipspc(tz, a)
            if a >= len(tz) or tz[a] == chr(0):
                break
            if tz[a] == ',':
                a += 1
                continue
            b = a
            while tz[a] == ';':
                a += 1
            v, z = self._mini_arg_one(tz, StringUtils.skipspc(tz, a), name, in_array)
            if v is None:
                return None
            if a == b or (a == b + 1 and v and v != [0]):
                out.append(v)
            a = z
            a = StringUtils.skipspc(tz, a)
            if a < len(tz) and tz[a] == ',':
                a += 1
                continue
            break
        return out

    def mini_call(self, s, idx):
        """`.call 名前(引数, ...)` を実行し、生まれたワード列を返す（引数はパターン層の式）。

        戻り値が文字列なら、そのテキスト（NUL の手前まで）を self.call_text に残す
        （`.textmode` で -V に出すため。caxx.c の mini_call_binary() の rettxt と同じ）。
        """
        self.call_text = None
        words, ret, idx = self._mini_run(s, idx)
        if words is None:
            return [], idx
        if isinstance(ret, bytes):
            self.call_text = ret.split(b'\0', 1)[0].decode('utf-8', 'surrogateescape')
        return _mini_words(words, ret), idx

    def _mini_run(self, s, idx):
        """s[idx] からの `.call` を実行する。返り値は (.emit のワード列, 返り値, 次の位置)。誤りならワード列が None。

        caxx.c の mini_run_call() と同じ。
        """
        idx = StringUtils.skipspc(s, idx + 5)
        j = idx
        while j < len(s) and s[j] in _WORD_CHARS:
            j += 1
        name = s[idx:j]
        idx = StringUtils.skipspc(s, j)
        if not name or idx >= len(s) or s[idx] != '(':
            self._mini_diag(" error - '.call' needs 'name(argument, ...)'.")
            return None, None, len(s)
        k, depth = self._mini_close(s, idx)
        if depth != 0 or k >= len(s):
            self._mini_diag(f" error - '.call {name}': unbalanced parentheses.")
            return None, None, len(s)
        arg_text = s[idx + 1:k]
        idx = k + 1
        fn = self.state.func_defs.get(name)
        if fn is None:
            self._mini_diag(f" error - '.call': no function named {name!r} "
                            f"(define it with '.func {name}(...) ... .endfunc').")
            return None, None, idx
        args, names = self._mini_call_args(fn, arg_text + chr(0), name)
        if args is None:
            return None, None, idx
        try:
            with _mini_stack():
                words, ret = MiniInterp(self.state, self.expr_eval).run(fn, args, (fn.file, fn.line), names)
        except MiniLangError as e:
            self._mini_diag(f" error - {e}")
            return None, None, idx
        except RecursionError:
            self._mini_diag(f" error - '.call {name}': expression nesting too deep.")
            return None, None, idx
        return words, ret, idx

    def _mini_arg_call(self, t, a, name):
        """引数か配列の要素の `.call g(...)`: g の返り値。`.emit` のワードがあれば、返り値も続けた配列。

        caxx.c の mini_arg_call() と同じ。
        """
        words, ret, a = self._mini_run(t, a)
        if words is None:
            return None, len(t)
        a = StringUtils.skipspc(t, a)
        if t[a] not in (',', chr(0)):
            self._mini_diag(f" error - '.call {name}': unexpected text after a '.call' in the argument list.")
            return None, len(t)
        if words or ret is None:
            ret = words + (ret if isinstance(ret, list) else [] if ret is None else [ret])
        return ret, a

    def _mini_list_text(self, s):
        """`.sub` の並びの綴り s の `@@[]` と `%%` を開く（binary_list と同じ順）。"""
        if '@@[' in s:
            s = self.expr_eval.sub_expand(self.e_p(s)[0])
        return self.replace_percent_with_index(s)

    @staticmethod
    def _mini_skip_str(s, k):
        """s[k] の `"` から始まる文字列の次の位置（閉じなければ行末）。caxx.c の mini_skip_str()。"""
        k += 1
        while k < len(s) and s[k] != chr(0):
            if s[k] == '\\' and k + 1 < len(s):
                k += 2
            elif s[k] == '"':
                return k + 1
            else:
                k += 1
        return k

    def _mini_call_args(self, fn, tz, name):
        """`.call` の引数の並びを読む。返り値は (値の並び, 名前つきの引数の名前の並び。位置の引数は None)。

        失敗は (None, None)。綴りを調べるだけの引数（fn.valued が偽）は、値を計算しない。
        caxx.c の mini_call_args() と同じ。
        """
        out, names = [], []
        a = 0
        while True:
            a = StringUtils.skipspc(tz, a)
            if a >= len(tz) or tz[a] == chr(0):
                break
            if tz[a] == ',':
                a += 1
                continue
            nm = None
            k = a
            while tz[k] in _WORD_CHARS:
                k += 1
            e = StringUtils.skipspc(tz, k)
            if k > a and tz[e] == '=' and tz[e + 1] != '=':
                nm = tz[a:k]
                a = StringUtils.skipspc(tz, e + 1)
            elif names and names[-1] is not None:
                self._mini_diag(f" error - '.call {name}': a positional argument cannot follow a named one.")
                return None, None
            pi = fn.params.index(nm) if nm in fn.params else len(out) if nm is None else -1
            v, a = self._mini_arg_one(tz, a, name, False,
                                      not 0 <= pi < len(fn.params) or fn.valued[pi])
            if v is None:
                return None, None
            out.append(v)
            names.append(nm)
            a = StringUtils.skipspc(tz, a)
            if a < len(tz) and tz[a] == ',':
                a += 1
                continue
            break
        return out, names

    def _mini_symname_at(self, t, a, table):
        """t[a] からの引数が table のシンボル名 1 つだけ（後ろが `,` か終わり）なら (名前, 次の位置)。

        caxx.c の mini_symname_at() と同じ規則である。
        """
        k = a
        while k < len(t) and t[k] in _WORD_CHARS:
            k += 1
        if k == a:
            return None
        e = StringUtils.skipspc(t, k)
        if e < len(t) and t[e] not in (',', chr(0)):
            return None
        key = StringUtils.upper(t[a:k])
        return (key, e) if key in table else None

    def _mini_strsym_at(self, t, a):
        """文字列シンボルの名前 1 つだけの引数か。"""
        return self._mini_symname_at(t, a, self.state.strsymbols)

    def _mini_arrsym_value(self, key, name):
        """配列シンボルを引数の配列に（数は整数、文字列は `"..."` と同じに逃げ記号を開く）。

        caxx.c の mini_arrsym_value() と同じ規則である。
        """
        out = []
        for it in self.state.arrsymbols[key]:
            if isinstance(it, str):
                v, _ = self._mini_arg_str('"' + it + '"' + chr(0), 0, name)
                if v is None:
                    return None
                out.append(v)
            else:
                out.append(_mini_wrap(0 if _is_undef_derived(it) else it))
        return out

    def _mini_arg_str(self, t, a, name):
        """`"..."` の引数を文字列に（逃げ記号は `\\\\` `\\"` `\\n` `\\t`）。caxx.c の mini_arg_str() と同じ。"""
        out = []
        k = a + 1
        while True:
            if k >= len(t) or t[k] == chr(0):
                self._mini_diag(f" error - '.call {name}': unterminated string "
                                f"in the argument list.")
                return None, len(t)
            c = t[k]
            if c == '"':
                return _mb(''.join(out)), k + 1
            if c == '\\':
                e = t[k + 1] if k + 1 < len(t) else chr(0)
                if e not in _MINI_ESC:
                    self._mini_diag(f" error - '.call {name}': unknown escape in a "
                                    f"string in the argument list.")
                    return None, len(t)
                out.append(_MINI_ESC[e])
                k += 2
            else:
                out.append(c)
                k += 1

    def _mini_arg_one(self, t, a, name, in_array, valued=True):
        """`.call` の引数を 1 つ読む。返り値は (値, 次の位置)、失敗は (None, _)。caxx.c の mini_arg_one()。

        `[...]` 配列（入れ子にできる。in_array はその段）、`"..."` 文字列、文字列シンボル・配列シンボルの
        名前 1 つ、それ以外はパターン層の式。パターン変数 1 つだけなら、値に拾った綴りを付ける
        （valued が偽なら値は計算せず、綴りだけを渡す）。
        """
        if t[a] == '[':
            if in_array >= MiniInterp.MAX_NEST:
                self._mini_diag(f" error - '.call {name}': arrays nest too deeply (more than "
                                f"{MiniInterp.MAX_NEST} levels).")
                return None, len(t)
            return self._mini_arg_array(t, a, name, in_array + 1)
        if t[a] == '"':
            return self._mini_arg_str(t, a, name)
        if t[a] == '.' and _SUB_NONNUM.match(t, a):
            return self._mini_arg_call(t, a, name)
        hit = self._mini_strsym_at(t, a)
        if hit is not None:
            key, a = hit
            v, _ = self._mini_arg_str('"' + self.state.strsymbols[key] + '"' + chr(0), 0, name)
            return v, a
        hit = self._mini_symname_at(t, a, self.state.arrsymbols)
        if hit is not None:
            key, a = hit
            return self._mini_arrsym_value(key, name), a
        w = self._mini_whole_global(t, a)
        if w is not None:
            return w
        n = PatternMatcher._var_name_at(t, a)
        e = StringUtils.skipspc(t, a + n)
        if n and t[a:a + n] in self.state.vars_sub:
            # `.sub` の並び: 丸ごとは配列（文字列 1 つなら文字列）、`r[0]` はその要素。
            sub, idx = None, _sub_index_end(t, a + n) if t[a + n] == '[' else -1
            if t[e] in (',', chr(0)) and not self.state.vars_sub[t[a:a + n]][1]:
                sub = self.expr_eval.sub_expand(t[a:a + n])
            elif idx > 0 and t[StringUtils.skipspc(t, idx)] in (',', chr(0)):
                sub, e = self.expr_eval.sub_item(t[a:a + n], t, a + n)
            if sub is not None:
                if idx < 0 and not valued:
                    return _captured(0, self.state.vars_text.get(t[a:a + n], '')), e
                sub = self._mini_list_text(sub)
                v = self._mini_args(sub + chr(0), name, in_array + 1)
                if v is None:
                    return None, len(t)
                if len(_split_top(sub)) == 1 and len(v) == 1:
                    v = v[0]
                return (v if idx > 0 else _captured(v, self.state.vars_text.get(t[a:a + n], ''))), e
        cap = self.state.vars_text.get(t[a:a + n], '') if (
            n and t[e] in (',', chr(0)) and t[a:a + n] in self.state.varnames) else None
        if cap is not None and not valued:
            return _captured(0, cap), e
        v, a = self.expr_eval.expression_pat(t, a)
        v = _mini_wrap(0 if _is_undef_derived(v) else v)
        return (v if cap is None else _captured(v, cap)), a

    def _mini_whole_global(self, t, a):
        """t[a] からが配列か文字列のグローバル 1 つだけ（`.global(名前)`。後ろが `,` か終わり）なら (値の写し, 次の位置)。

        `.call` の引数と binary_list の要素で、添字なしの配列を丸ごと使うため。caxx.c の mini_whole_global() と同じ。
        """
        if t[a:a + 2] not in ('#<', '#>'):
            return None
        k = a + 2
        if t[a + 1] == '>':
            k = self._mini_close(t, k)[0] + 1
        e = k
        while e < len(t) and t[e] in _WORD_CHARS:
            e += 1
        z = StringUtils.skipspc(t, e)
        cur = self.state.mini_globals.get(t[k:e])
        if not isinstance(cur, (list, bytes)) or (z < len(t) and t[z] not in (',', chr(0))):
            return None
        if t[a + 1] == '>':
            cur = self.expr_eval.mini_ahead_ref(t, a + 2)[0]
            if cur is None:
                return 0, z
        return _mini_copy(cur), z

    def _mini_arg_array(self, t, a, name, depth):
        """`[e1, e2, ...]` の引数を配列に（要素の書き方は _mini_arg_one と同じ）。"""
        k, bal = self._mini_close(t, a)
        if bal != 0 or k >= len(t) or t[k] != ']':
            self._mini_diag(f" error - '.call {name}': unbalanced '[' in the "
                            f"argument list.")
            return None, len(t)
        out = self._mini_args(t[a + 1:k] + chr(0), name, depth)
        return (None, len(t)) if out is None else (out, k + 1)

    _TXT_CONVS = (('float', 3), ('hex', 0), ('dec', 1), ('bin', 2))

    @staticmethod
    def _arr_split(q):
        """配列リテラルをトップレベルのカンマで項目に割る（文字列・入れ子の中では割らない）。"""
        items = []
        i = 1
        n = len(q)
        while i < n:
            while i < n and q[i] in ' \t':
                i += 1
            if i >= n or q[i] == ']':
                break
            b = i
            depth = 0
            inq = False
            while i < n:
                c = q[i]
                if inq:
                    if c == '\\' and i + 1 < n:
                        i += 1
                    elif c == '"':
                        inq = False
                elif c == '"':
                    inq = True
                elif c in '[(':
                    depth += 1
                elif c == ')':
                    depth -= 1
                elif c == ']':
                    if depth == 0:
                        break
                    depth -= 1
                elif c == ',' and depth == 0:
                    break
                i += 1
            items.append(q[b:i].rstrip(' \t'))
            if i < n and q[i] == ',':
                i += 1
            else:
                break
        return items

    @staticmethod
    def _txt_template_inner(q):
        """文字列テンプレートの外側のダブルクォートを外す（中の逃げ記号はそのまま）。"""
        i = 1
        while i < len(q):
            if q[i] == '\\' and i + 1 < len(q):
                i += 2
            elif q[i] == '"':
                break
            else:
                i += 1
        return q[1:i]

    _RADIX_FMT = {16: 'x', 10: 'd', 2: 'b'}

    @staticmethod
    def _txt_radix(v, radix):
        """値をその基数の数字だけで書く（未定義は `UNDEF`）。caxx.c の txt_radix() と同じ。"""
        if _undef(v):
            return 'UNDEF'
        n = int(v)
        return ('-' if n < 0 else '') + format(abs(n), ObjectGenerator._RADIX_FMT[radix])

    _TXT_FLOAT_PREC = 34

    @classmethod
    def _txt_float_parts(cls, neg, digits, exp10):
        """`.float` の出力を符号・数字列・指数から組み立てる。"""
        digits = digits.rstrip('0') or '0'
        n = len(digits)
        if -6 <= exp10 < cls._TXT_FLOAT_PREC:
            if exp10 >= n - 1:
                body = digits + '0' * (exp10 - (n - 1)) + '.0'
            elif exp10 >= 0:
                body = digits[:exp10 + 1] + '.' + digits[exp10 + 1:]
            else:
                body = '0.' + '0' * (-exp10 - 1) + digits
        else:
            frac = digits[1:] if n > 1 else '0'
            body = '%s.%se%s%02d' % (digits[0], frac, '-' if exp10 < 0 else '+', abs(exp10))
        return ('-' + body) if neg else body

    @classmethod
    def _txt_float(cls, v):
        """`{{.float(x)}}` — 有効数字 34 桁・偶数丸めの 10 進で書く（`16` は `16.0`、範囲外は指数形式）。"""
        if isinstance(v, float):
            if not math.isfinite(v):
                return 'nan' if v != v else ('inf' if v > 0 else '-inf')
            d = Context(prec=cls._TXT_FLOAT_PREC).create_decimal(Decimal(v))
        else:
            d = Context(prec=cls._TXT_FLOAT_PREC).create_decimal(Decimal(int(v)))
        sign, digits, dexp = d.as_tuple()
        digits = ''.join(str(x) for x in digits) or '0'
        return cls._txt_float_parts(sign == 1, digits, len(digits) - 1 + dexp)

    @staticmethod
    def _txt_close(s, i, o='(', c=')'):
        """i から数えて対応する閉じ括弧の位置（無ければ -1）。"""
        depth = 0
        while i < len(s):
            if s[i] == o:
                depth += 1
            elif s[i] == c:
                depth -= 1
                if depth == 0:
                    return i
            i += 1
        return -1

    @classmethod
    def _txt_conv_name(cls, s):
        """`{{ }}` の中の変換名（`.hex` `.dec` `.bin` `.float`）。返り値は (長さ, 種類) か (0, -1)。"""
        u = StringUtils.upper(s)
        for name, kind in cls._TXT_CONVS:
            if u.startswith(StringUtils.upper(name)) and s[len(name):len(name) + 1] == '(':
                return len(name), kind
        return 0, -1

    def _txt_emit_expr(self, parts, expr, kind, inner=None):
        """`{{ }}` の 1 個を評価してテキストとして積む（inner は診断に出す中身）。"""
        st = self.state
        saved_undef = st.error_undefined_label
        st.error_undefined_label = False
        st.expr_missing = False
        v, end = self.expr_eval.expression_pat(expr, 0)
        _pat_missing(st, 'text template', expr[:end])
        _pat_trailing(st, 'text template',
                      "the expression in '{{%s}}'" % (expr if inner is None else inner), expr, end)
        st.error_undefined_label = saved_undef or st.error_undefined_label
        if _undef(v):
            parts.append('UNDEF')
        elif kind == 3:
            parts.append(self._txt_float(v))
        else:
            parts.append(self._txt_radix(v, {0: 16, 2: 2}.get(kind, 10)))

    def _txt_render(self, s):
        """文字列テンプレートを展開する（置き換えるのは `{{ }}` の中だけ）。

        単独の名前は 文字列シンボル → 配列シンボル → 式 の順で解く（数値の `.set` は
        式としてしか引かないので、ただの単語が数値に化けない。欲しいときは `{{#NAME}}`）。
        """
        parts = []
        i = 0
        st = self.state
        while i < len(s):
            c = s[i]
            if c == '\\' and i + 1 < len(s):
                parts.append(StringUtils._STR_ESC.get(s[i + 1], s[i + 1]))
                i += 2
                continue
            e = s.find('}}', i + 2) if s.startswith('{{', i) else -1
            if e < 0:
                parts.append(c)
                i += 1
                continue
            inner = s[i + 2:e]
            i = e + 2
            j = len(inner) - len(inner.lstrip(' '))
            if inner[j:j + 1] == '.':
                rest = inner[j + 1:]
                en = self._txt_exp_call(rest)
                if en is not None:
                    parts.append(self._txt_exp_text(en))
                    continue
                nm, ix = self._txt_index_call(rest)
                if nm is not None:
                    parts.append(self._txt_index_text(nm, ix))
                    continue
                nl, kind = self._txt_conv_name(rest)
                if nl:
                    cp = self._txt_close(inner, j + 1 + nl)
                    if cp > 0:
                        self._txt_emit_expr(parts, inner[j + 2 + nl:cp], kind, inner)
                        _pat_trailing(st, 'text template',
                                      "'%s' in '{{%s}}'" % (inner[j:cp + 1], inner), inner, cp + 1)
                        continue
            nm, ix = self._txt_bare_indexed(inner)
            if nm is not None:
                parts.append(self._txt_indexed_text(nm, ix))
                continue
            bare = self._txt_bare_name(inner)
            if bare is not None and (bare in st.strsymbols or bare in st.arrsymbols):
                parts.append(self._txt_name_text(bare))
                continue
            self._txt_emit_expr(parts, inner, -1)
        return ''.join(parts)

    _IDENT_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')

    @classmethod
    def _txt_bare_indexed(cls, inner):
        """`{{名前[式]}}` の形なら (名前, 添字の綴り)、違えば (None, None)。"""
        t = inner.strip()
        m = cls._IDENT_RE.match(t) if t.isascii() else None
        if m is None:
            return None, None
        i = m.end()
        while i < len(t) and t[i] in ' \t':
            i += 1
        if i >= len(t) or t[i] != '[':
            return None, None
        cb = cls._txt_close(t, i, '[', ']')
        if cb < 0 or t[cb + 1:].strip() != '':
            return None, None
        return m.group(), t[i + 1:cb]

    @staticmethod
    def _txt_bare_name(inner):
        """`{{名前}}` の形ならその名前（大文字）。"""
        t = inner.strip()
        if not t.isascii() or not ObjectGenerator._IDENT_RE.fullmatch(t):
            return None
        return StringUtils.upper(t)

    def _txt_name_text(self, name):
        """`{{名前}}` を解決してテキストにする。"""
        st = self.state
        key = StringUtils.upper(name)
        if key in st.strsymbols:
            return st.strsymbols[key]
        if key in st.arrsymbols:
            return ','.join(v if isinstance(v, str) else self._txt_radix(v, 10)
                            for v in st.arrsymbols[key])
        v = name.translate(_ALOWER)
        if v == name and v in st.varnames:
            return self._txt_radix(st.vars.get(v, VAR_UNDEF), 10)
        return name

    def _txt_array_key(self, name, form):
        """配列シンボルの名前を大文字に（配列でなければ診断して None）。"""
        key = StringUtils.upper(name)
        if key not in self.state.arrsymbols:
            self.state.diag(f" error - '{key}' is not an array symbol; "
                            f"'{form % key}' needs '.set {key} = [...]'.",
                            set_error=True)
            return None
        return key

    def _txt_indexed_text(self, name, idxtext):
        """`{{配列[添字]}}` を解決してテキストにする。"""
        key = self._txt_array_key(name, '%s[...]')
        n = None if key is None else self._arr_index_of(key, idxtext)
        if n is None:
            return ''
        it = self.state.arrsymbols[key][n]
        return it if isinstance(it, str) else self._txt_radix(it, 10)

    @classmethod
    def _txt_paren_arg(cls, s, kw, need_paren):
        """`{{.kw 引数}}` / `{{.kw(引数)}}` の引数の綴り（形が違えば None）。"""
        if StringUtils.upper(s[:len(kw)]) != kw:
            return None
        rest = s[len(kw):]
        if rest[:1] not in (' ', '\t', '('):
            return None
        rest = rest.strip()
        if rest[:1] != '(':
            return None if need_paren else rest
        cp = cls._txt_close(rest, 0)
        if cp < 0 or rest[cp + 1:].strip() != '':
            return None
        return rest[1:cp]

    @classmethod
    def _txt_index_call(cls, s):
        """`{{.index 名前[添字]}}` と `{{.index(名前[添字])}}` を読む。"""
        rest = cls._txt_paren_arg(s, 'INDEX', False)
        return (None, None) if rest is None else cls._txt_bare_indexed(rest)

    def _txt_index_text(self, name, idxtext):
        """`{{.index 配列[添字]}}` — 添字そのものを 10 進で書く（名前から番号を引く）。"""
        key = self._txt_array_key(name, '.index %s[...]')
        n = None if key is None else self._arr_index_of(key, idxtext)
        return '' if n is None else self._txt_radix(n, 10)

    @classmethod
    def _txt_exp_call(cls, s):
        """`{{.exp(変数)}}` の変数名（形が違えば None）。"""
        nm = cls._txt_paren_arg(s, 'EXP', True)
        if nm is None:
            return None
        nm = nm.strip()
        return nm if nm and PatternMatcher._var_name_at(nm, 0) == len(nm) else None

    def _txt_exp_text(self, name):
        """`{{.exp(変数)}}` — 変数が捕捉した綴りをソースに書かれていたまま出す。"""
        if name not in self.state.varnames:
            self.state.diag(f" error - '{name}' is not a pattern variable; "
                            f"'.exp({name})' needs '{name}' captured in the "
                            f"instruction field.", set_error=True)
            return ''
        return self.state.vars_text.get(name, '')

    @staticmethod
    def _txt_quoted_text(t):
        """添字に書かれた文字列リテラルを中身に開く（`arrb["CX"]` は `arrb[CX]` と同じ）。"""
        delim = '\\"' if t.startswith('\\"') else '"' if t.startswith('"') else None
        if delim is None:
            return None
        out = []
        i = len(delim)
        while i < len(t):
            if t.startswith(delim, i):
                return ''.join(out) if t[i + len(delim):].strip() == '' else None
            if t[i] == '\\' and i + 1 < len(t):
                out.append(StringUtils._STR_ESC.get(t[i + 1], t[i + 1]))
                i += 2
            else:
                out.append(t[i])
                i += 1
        return None

    def _arr_index_of(self, key, idxtext):
        """配列の添字を整数にする。

        文字列シンボルの名前（中身を読み直す）→ パターン変数 → その配列の項目名 →
        同名の数値シンボル → 式 の順。
        """
        st = self.state
        arr = st.arrsymbols[key]
        t = (idxtext or '').strip()
        q = self._txt_quoted_text(t)
        if q is not None:
            t = q.strip()
        nm = self._txt_bare_name(t)
        if nm is not None and nm in st.strsymbols:
            t = st.strsymbols[nm].strip()
            nm = self._txt_bare_name(t)
        v = t.translate(_ALOWER)
        if nm is not None and not (v == t and v in st.varnames):
            for k, it in enumerate(arr):
                if isinstance(it, str) and StringUtils.upper(it) == nm:
                    return k
            if nm in st.symbols:
                return self._arr_index_check(key, arr, st.symbols[nm])
        saved_undef = st.error_undefined_label
        st.error_undefined_label = False
        v, _ = self.expr_eval.expression_pat(t, 0)
        st.error_undefined_label = saved_undef or st.error_undefined_label
        return self._arr_index_check(key, arr, v)

    def _arr_index_check(self, key, arr, v):
        """添字が範囲内か（範囲外は報告、未定義は報告済みなので黙って None）。caxx.c の txt_arr_index_check()。"""
        if _undef(v):
            return None
        try:
            n = int(v)
        except (OverflowError, ValueError, TypeError):
            n = -1
        if n < 0 or n >= len(arr):
            self.state.diag(f" error - index {n} is out of range for array symbol "
                            f"'{key}' (0..{len(arr) - 1}).", set_error=True)
            return None
        return n

    def _drop_refs_at(self, wi):
        """出力ワード wi について積んだラベル参照を捨てる（出さない要素の分）。"""
        e = self.state.elf
        e.label_refs_seen = [r for r in e.label_refs_seen if r[2] != wi]

    def _obj_text_elem(self, s, qs, objl, txtacc, dispacc, skip):
        """binary_list の `"..."`（テキストテンプレート）を 1 つ出す。返り値は閉じ `"` の次の位置。"""
        st = self.state
        src = s[qs:].split(chr(0), 1)[0]
        txt = self._txt_render(self._txt_template_inner(src))
        if not skip(txt == ''):
            mask = (1 << st.bts) - 1 if st.bts > 0 else 0xFF
            vals = list(txt.encode('utf-8', errors='surrogateescape'))
            if (any(v > mask for v in vals) and not st.relax.pass1_size_mode
                    and st.should_report_errors()):
                st.diag(f" warning - text template: one or more bytes exceed "
                        f"the output word width ({st.bts} bit(s)) and were "
                        f"truncated (high bits discarded): {txt!r}", set_error=False)
            objl += vals
            txtacc.append(txt)
            dispacc.append('"%s"' % asmtext_escaped(txt))
        closed = False
        idx = qs + 1
        while idx < len(s) and s[idx] != chr(0):
            if s[idx] == '\\' and idx + 1 < len(s):
                idx += 2
            elif s[idx] == '"':
                idx += 1
                closed = True
                break
            else:
                idx += 1
        if not closed and not st.relax.pass1_size_mode and st.should_report_errors():
            st.diag(f" warning - unterminated string literal in pattern "
                    f"encoding field: {src!r}", set_error=False)
        return StringUtils.skipspc(s, idx)

    def _obj_call_elem(self, s, idx, objl, txtacc, dispacc, skip):
        """binary_list の `.call f(...)` を 1 つ出す。返り値は次の位置。"""
        st = self.state
        e = st.elf
        e.current_word_idx = e.widx_base + len(objl)
        words, idx = self.mini_call(s, idx)
        if skip(len(words) == 1 and words[0] == 0):
            words = []
        elif st.textmode and self.call_text is not None and not skip(self.call_text == ''):
            # `.textmode` では文字列の戻り値をテキストとしても出す（-V と -b の両方）。
            txtacc.append(self.call_text)
            dispacc.append('"%s"' % asmtext_escaped(self.call_text))
        if not words:
            wi = e.current_word_idx
            self._drop_refs_at(wi)
            e.insn_reloc_hint.pop(wi, None)
            e.insn_reloc_hint.pop(('v', wi), None)
        objl += words
        e.current_word_idx = -1
        return idx

    def _obj_expr_elem(self, s, idx, objl, skip):
        """binary_list の式を 1 つ評価して出す。返り値は次の位置。"""
        st = self.state
        e = st.elf
        e.current_word_idx = e.widx_base + len(objl)
        if st.relax.pas == 1:
            st.relax.pass1_size_mode = True
        el = idx
        st.expr_missing = False
        x, idx = self.expr_eval.expression_pat(s, idx)
        _pat_missing(st, 'binary_list', s[el:idx])
        if st.relax.pas == 1:
            st.relax.pass1_size_mode = False
            st.error_undefined_label = False
        if skip(x == 0):
            self._drop_refs_at(e.current_word_idx)
        else:
            objl.append(x)
        return idx

    def makeobj(self, s):
        """binary_list を評価してその行のワード列を返す。

        先に `@@[]` と `%%` を展開し、カンマで 1 要素ずつ見る。`"..."` はテキスト
        テンプレート（UTF-8 の 1 バイトが 1 ワード、幅を超えるバイトは警告して切る）、
        `.call` はミニ言語、ほかは式。`;` 付きは値が 0（文字列なら空）のとき飛ばし、
        `;;` 付きは評価して捨てる。
        """
        st = self.state
        e = st.elf
        txtacc = []
        dispacc = []
        s, z = self.e_p(self.expr_eval.sub_expand(s))
        s = self.expr_eval.sub_expand(s)            # `@@[n, r]` の中
        s = self.replace_percent_with_index(s) + chr(0)
        idx = 0
        objl = []
        if z:
            return objl
        st._in_binary_list = True
        prior_undef = st.error_undefined_label
        st.error_undefined_label = False
        try:
            while idx < len(s) and s[idx] != chr(0):
                if s[idx] == ',':
                    idx += 1
                    continue
                semicolon = drop = False
                if s[idx] == ';':
                    semicolon = True
                    idx += 1
                    if idx < len(s) and s[idx] == ';':
                        drop = True
                        idx += 1

                def skip(is_zero, drop=drop, semicolon=semicolon):
                    # この要素を出さないか（`;;` は常に、`;` は値が 0 のとき）。
                    return drop or (semicolon and is_zero)

                qs = StringUtils.skipspc(s, idx)
                if qs < len(s) and s[qs] == '"':
                    idx = self._obj_text_elem(s, qs, objl, txtacc, dispacc, skip)
                elif StringUtils.upper(s[idx:idx + 5]) == '.CALL' and (
                        idx + 5 >= len(s) or s[idx + 5] not in _WORD_CHARS):
                    idx = self._obj_call_elem(s, idx, objl, txtacc, dispacc, skip)
                elif (w := self._mini_whole_global(s, qs)) is not None:
                    # 配列か文字列のグローバルは、丸ごと（要素ごと、1 バイトごとに）出す。
                    ws, idx = _mini_flat(w[0]), w[1]
                    objl += [] if skip(ws == [0]) else ws
                else:
                    idx = self._obj_expr_elem(s, idx, objl, skip)
                if idx < len(s) and s[idx] == ',':
                    idx += 1
                    continue
                _pat_trailing(st, 'binary_list', 'an element', s, idx)
                break
        finally:
            e.current_word_idx = -1
            st._in_binary_list = False
            if st.relax.pas == 1:
                st.relax.pass1_size_mode = False
            st.error_undefined_label = st.error_undefined_label or prior_undef
            if txtacc:
                st.asmtext = ''.join(txtacc)
                st.asmtext_disp = ','.join(dispacc)
        return objl


def _pat_trailing(state, what, after, text, idx, allowed=''):
    """パターンファイルの式の後ろに残った文字をエラーにする（黙って捨てない）。caxx.c の pat_trailing()。

    空白・タブ・NUL だけか、残りが allowed のどれかで始まるなら何もしない。
    """
    rest = text[idx:].replace(chr(0), '').strip(' \t')
    if not rest or rest[0] in allowed:
        return False
    state.diag(f" error - {what}: unexpected text after {after}: {rest!r}.", set_error=True)
    return True


def _pat_missing(state, what, text):
    """パターンファイルの式で因子が欠けていれば（`1+` `n|`）エラーにする。caxx.c の pat_missing()。"""
    if not state.expr_missing:
        return False
    state.expr_missing = False
    t = text.replace(chr(0), '').strip(' \t')
    state.diag(f" error - {what}: an operand is missing in the expression {t!r}.", set_error=True)
    return True


def _is_ident(t):
    """ASCII の識別子（英字か `_` で始まり、英数字と `_` が続く）か。"""
    return t.isascii() and ObjectGenerator._IDENT_RE.fullmatch(t) is not None


def bare_name_of(text):
    """欄が裸の名前 1 個だけならその綴り（大文字化しない）、違えば None。"""
    t = (text or '').strip()
    return t if _is_ident(t) else None


def arr_items_from_text(expr_eval, q):
    """`[...]` を配列シンボルの項目に（`"..."` と裸の名前は文字列、ほかは式の値、空は 0）。"""
    out = []
    for item in ObjectGenerator._arr_split(q):
        nm = None if item.startswith('"') else bare_name_of(item)
        if item.startswith('"'):
            out.append(ObjectGenerator._txt_template_inner(item))
        elif nm is not None:
            out.append(nm)
        else:
            out.append(expr_eval.expression_pat(item, 0)[0] if item else 0)
    return out


def split_top_commas(text):
    """トップレベルのカンマだけで割る（括弧・ブラケットの中では割らない）。"""
    items = []
    buf = []
    depth = 0
    for ch in text:
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            if depth > 0:
                depth -= 1
        elif ch == ',' and depth == 0:
            items.append(''.join(buf).strip())
            buf = []
            continue
        buf.append(ch)
    items.append(''.join(buf).strip())
    return items


def _set_name_token(t):
    """集合リストの 1 項目として読める名前なら大文字にして返す。"""
    t = t.strip()
    if not t or not t.isascii() or t[0] in DIGIT or ' ' in t or '\t' in t:
        return None
    return StringUtils.upper(t)


def set_items_dedupe(items):
    """順序を保ったまま重複を落とす。"""
    return list(dict.fromkeys(items))


def set_literal_from_text(state, text):
    """`r0,r1,r2`（2 項目以上）を集合として読む。集合の項目は展開し、名前でない項目があれば None。"""
    parts = split_top_commas(text)
    if len(parts) < 2:
        return None
    items = []
    for p in parts:
        nm = _set_name_token(p)
        if nm is None:
            return None
        arr = state.arrsymbols.get(nm)
        if arr is not None:
            items.extend(arr)
        else:
            items.append(nm)
    return set_items_dedupe(items)


def _set_operand(state, t):
    """集合式のオペランド（既存の集合を指す識別子だけ。`-&|` は名前にも現れるため）。"""
    t = t.strip()
    if not _is_ident(t):
        return None
    arr = state.arrsymbols.get(StringUtils.upper(t))
    return None if arr is None else set_items_dedupe(list(arr))


def set_expr_from_text(state, text):
    """集合式 `a&b` `a|b` `a^b` `a+b` `a-b` を左から右へ計算する（読めなければ None）。

    結果は毎回新しいリストなので `.set a = a|b` のような自己参照も安全。
    """
    toks = re.split('([' + re.escape(SET_OPS) + '])', text)
    if len(toks) < 3:
        return None
    acc = _set_operand(state, toks[0])
    if acc is None:
        return None
    for k in range(1, len(toks) - 1, 2):
        op = toks[k]
        rhs = _set_operand(state, toks[k + 1])
        if rhs is None:
            return None
        if op == '&':
            acc = [x for x in acc if x in rhs]
        elif op in '|+':
            acc = acc + [x for x in rhs if x not in acc]
        elif op == '^':
            acc = [x for x in acc if x not in rhs] + [x for x in rhs if x not in acc]
        else:
            acc = [x for x in acc if x not in rhs]
    return acc


def symbol_set_from_text(state, dst_upper, value_field):
    """値欄を集合として解釈して配列シンボルにする（中身が変わったときだけ世代番号を進める）。"""
    items = set_expr_from_text(state, value_field)
    if items is None:
        items = set_literal_from_text(state, value_field)
    if items is None:
        return False
    if state.arrsymbols.get(dst_upper) != items:
        state.arrsymbols[dst_upper] = items
        state.arrgen += 1
    return True


def symbol_copy_from_name(state, dst_upper, value_field):
    """値欄が裸の名前のときの `.set`。

    配列・文字列シンボルなら独立したコピー、どちらでもなければその名前を持つ文字列シンボル。
    """
    t = bare_name_of(value_field)
    if t is None:
        return False
    src = StringUtils.upper(t)
    if src in state.arrsymbols:
        if src != dst_upper:
            state.arrsymbols[dst_upper] = list(state.arrsymbols[src])
            state.arrgen += 1
    elif src in state.strsymbols:
        if src != dst_upper:
            state.strsymbols[dst_upper] = state.strsymbols[src]
    else:
        state.strsymbols[dst_upper] = t
    return True


class VLIWProcessor:
    """VLIW / EPIC のバンドルを組み立てる（`!!` で結んだ命令をスロットに詰め、空きは NOP）。"""

    def __init__(self, state, expr_eval, binary_writer):
        self.state = state
        self.expr_eval = expr_eval
        self.binary_writer = binary_writer
        self.relocs_func = None         # Assembler._line_relocations（-o のリロケーション）
        self.slot_func = None           # Assembler.lineassemble_slot（1 スロットを組む）

    def linking(self):
        """-o のパス2（リロケーションを積むとき）か。"""
        return bool(self.state.elf.objfile) and self.state.relax.pas == 2

    def _track_slot(self, base, full=False):
        """-o のパス2で、次のスロットの参照をバンドルの中のワード位置 base から積む。

        full なら行の頭と同じに、積んだ参照も捨てる（caxx.c の vliw_track_slot() と同じ）。
        """
        st = self.state
        if not self.linking():
            return
        e = st.elf
        if full:
            e.label_refs_seen = []
            e.insn_reloc_hint = {}
            e.ref_rtypes = {}
            e.sub_fields = []
            st._elf_field_breaks = set()
            st._elf_data_fields = set()
        e.tracking = True
        e.current_word_idx = -1
        e.var_to_label = {}
        e.capturing_var = None
        e.widx_base = base
        if base:
            # 前のスロットの欄と、同じラベルを読むこのスロットの欄を 1 つにまとめない。
            st._elf_field_breaks.add(base)

    def _track_end(self):
        """スロットの参照の追跡を止める。"""
        e = self.state.elf
        e.tracking = False
        e.widx_base = 0

    def _slot(self, line, idx, k, base, full=False):
        """書いた順 k 番目のスロットを line の idx から組む。返り値は slot_func() のもの。

        -o の参照はバンドルの中のワード位置 base から積む（full は _track_slot() のもの）。
        """
        vl = self.state.vliw
        vl.slot = k
        vl.pos = vl.posmap[k] if vl.posmap and k < len(vl.posmap) else k
        self._track_slot(base, full)
        try:
            return self.slot_func(line, idx)
        finally:
            self._track_end()

    def _rewind_globals(self):
        """ミニ言語のグローバルを行の頭の状態へ戻す。"""
        st = self.state
        if st.mini_line_snap is not None:
            st.mini_globals = _mini_gcopy(st.mini_line_snap)

    def _rebuild(self, line):
        """束を先頭のスロットから組み直す（-o の参照も行の頭の状態へ戻す）。"""
        idxs, objl, flag, idx = self._slot(line, 0, 0, 0, full=True)
        return bool(flag) and self.vliwprocess(line, idxs, objl, idx)

    def _has_refs(self):
        """リロケーションにする参照が積んであるか。"""
        e = self.state.elf
        return self.linking() and (any(r[2] >= 0 for r in e.label_refs_seen) or bool(e.sub_fields))

    def _bundle_relocs(self, values, vb=None):
        """バンドルのワード列 values に、決め方 vb（_VBundle）で -o のリロケーションを付ける。"""
        if values and self._has_refs():
            self.state.elf.vliw_bundle = vb
            try:
                self.relocs_func(values)
            finally:
                self.state.elf.vliw_bundle = None

    def _write(self, words):
        """ワードの並びをいまの番地に書き出し、番地を進める。"""
        st = self.state
        for cnt, b in enumerate(words):
            self.binary_writer.outbin(st.pc + cnt, b)
        st.pc += len(words)

    def _remap_refs(self, fn):
        """-o の参照・ヒント・欄の境目・入れ子の欄のワード位置を fn で付け替える（caxx.c の vliw_remap_refs()）。"""
        st = self.state
        e = st.elf
        e.label_refs_seen = [(nm, v, fn(w) if w >= 0 else w) for (nm, v, w) in e.label_refs_seen]
        e.insn_reloc_hint = {((k[0], fn(k[1])) if isinstance(k, tuple) else fn(k)): v
                             for k, v in e.insn_reloc_hint.items()}
        st._elf_field_breaks = {fn(w) for w in st._elf_field_breaks}
        st._elf_data_fields = {fn(w) for w in st._elf_data_fields}
        e.sub_fields = [(fn(f[0]),) + f[1:] for f in e.sub_fields]

    def _reorder(self, objs, perm):
        """並べ方 perm（新しい k 番目に置く書いた順の命令）で命令のまとまりを並べ替える。

        命令は何スロットでもよい。-o のパス2では、参照のワード位置を命令の新しい位置へ付け替え、
        命令の頭を欄の境目にする（caxx.c の vliw_reorder() と同じ）。
        """
        if perm == list(range(len(objs))):
            return objs
        if self.linking():
            old, new = [], [0] * len(objs)
            o = 0
            for ob in objs:
                old.append(o)
                o += len(ob)
            o = 0
            for j in perm:
                new[j] = o
                o += len(objs[j])

            def fn(w):
                for j, ob in enumerate(objs):
                    if old[j] <= w < old[j] + len(ob):
                        return new[j] + w - old[j]
                return w
            self._remap_refs(fn)
            self.state._elf_field_breaks |= {b for b in new if b}
        return [objs[j] for j in perm]

    def vliwprocess(self, line, idxs, objl, idx):
        """1 バンドルを組み立てて出力する。idxs・objl は組み終えた先頭のスロット、idx はその次の位置。

        残りのスロットを組み、インデックスコードの並びで `.epic` を引いてテンプレートと並べ方を決める。
        `.vliw` の組み方が fixed なら _emit_fixed()、var / pack なら _emit_flow() が書き出す。
        命令の式がまだ組んでいない命令の `変数[k]` を読めば、1 回目の写しを読んで組み直す。
        """
        vl = self.state.vliw
        r = self._collect(line, idxs, objl, idx)
        if r is None:
            return False
        objs, idxlst, opv, stops = r
        if vl.opv_fwd and vl.opv_full is None and vl.opv_cur is not None:
            vl.opv_full = opv
            vl.opv_cur = []
            self._rewind_globals()
            return self._rebuild(line)
        emit = self._emit_fixed if vl.mode == 'fixed' else self._emit_flow
        return emit(line, objs, idxlst, opv, stops)

    def _collect(self, line, idxs, objl, idx):
        """バンドルの残りのスロットを組む。誤りは None（診断済み）。

        返り値は (命令のワード列の並び, 索引の並び, 変数の写しの並び, 途中の停止)。変数の写しは命令を組んだ
        直後のもので、テンプレートの式と命令の式の `変数[k]` が読む。途中の停止（`!!!!` の後ろに命令か `!!` が
        続く）は、ビット k がスロット k の後ろ。
        """
        st = self.state
        vl = st.vliw
        objs, idxlst, opv = [objl], [idxs], [self._opsnap()]
        if vl.opv_cur is not None:
            vl.opv_cur = opv
        vl.stop = 0
        stops = 0
        while True:
            idx = StringUtils.skipspc(line, idx)
            c = line[idx] if idx < len(line) else ''
            if c == VLIW_STOP:
                idx += 1
                vl.stop = 1
            elif c == VLIW_SEP or (vl.stop and c != ''):
                if vl.stop:
                    stops |= 1 << (len(objs) - 1)
                    vl.stop = 0
                if c == VLIW_SEP:
                    idx += 1
                peek = line[idx:].lstrip()
                # 空のスロット（`ad!!`、`ad!! !!!!`）はエラー。
                if peek[:1] in ('', VLIW_SEP, VLIW_STOP, VLIW_NEST):
                    st.diag(_VLIW_EMPTY_SLOT_MSG, set_error=True)
                    return None
                if peek.startswith('.'):
                    st.diag(_VLIW_DIR_SLOT_MSG, set_error=True)
                    return None
                idxs, objl, flag, idx = self._slot(line, idx, len(objs), sum(len(o) for o in objs))
                if not flag:
                    return None
                objs.append(objl)
                idxlst.append(idxs)
                opv.append(self._opsnap())
            elif c == VLIW_NEST:
                st.diag(_VLIW_NO_SUB_MSG, set_error=True)
                return None
            else:
                return objs, idxlst, opv, stops

    def epic_row(self, idxlst, stops):
        """索引の並びに当たる `.epic` の行（無ければ診断を出して None）。"""
        st = self.state
        k = next((k for k in st.vliw.slotset if _epic_match(k, idxlst, stops)), None)
        if k is None:
            st.diag(" error - No vliw instruction-set defined.", set_error=True)
        return k

    def _emit_flow(self, line, objs, idxlst, opv, stops):
        """var / pack の束: `.epic` でテンプレートの語と並べ方を決め、_vliw_emit_var() で書き出す。"""
        st = self.state
        vl = st.vliw
        tpl = None
        if vl.templatebits:
            idxlst = [int(v) for v in idxlst]
            k = self.epic_row(idxlst, stops)
            if k is None:
                return False
            if k[4]:
                st.diag(" error - VLIW: format= of .epic works only in the fixed mode "
                        "and in nested bundles.", set_error=True)
                return False
            x = self.epic_template(k, opv)
            perm = _epic_order(k, idxlst)
            r = self._repos(perm, line)
            if r is not None:
                return r
            objs = self._reorder(objs, perm)
            u = st.bts
            if abs(vl.templatebits) % u:
                st.diag(f" error - .vliw: the var and pack modes need template= that is "
                        f"a multiple of the word bits ({u}).", set_error=True)
                return False
            tb = abs(vl.templatebits) // u
            tpl = _i2w(int(x) & ((1 << (u * tb)) - 1), tb, u, st.endian == 'little')
        return self._vliw_emit_var(line, objs, tpl)

    def _emit_fixed(self, line, objs, idxlst, opv, stops):
        """fixed の束: 命令をスロットに詰め、空きを NOP で埋め、テンプレートと合わせて書き出す。"""
        st = self.state
        vl = st.vliw
        if vl.instbits == 0:
            st.diag(" error - .vliw: insn= is zero; cannot compute instruction slots.", set_error=True)
            return False
        idxlst = [int(v) for v in idxlst]
        has_t = vl.has_template()
        k = self.epic_row(idxlst, stops) if has_t else [[[0]], "0", 0, None, 0]
        if k is None:
            return False
        f = self._fixed_format(k[4])
        if f is None:
            return False
        templ = self.epic_template(k, opv) & ((1 << bin(f.tmask).count('1')) - 1)
        if f.slots and max(f.widths) > vl.instbits:
            st.diag(f" error - .vliw slots: a slot mask must have 1 to {vl.instbits} bits set "
                    f"(the instruction bits).", set_error=True)
            return False
        # 並べ方（`.epic` の第 3 欄）: k 番目に置く命令。2 スロット以上の命令はまとまりで動く。
        perm = _epic_order(k, idxlst) if has_t else list(range(len(objs)))
        r = self._repos(perm, line)
        if r is not None:
            return r
        objs = self._reorder(objs, perm)
        if not f.masks:
            st.diag(f" error - .vliw: template= ({abs(vl.templatebits)}) "
                    f"leaves no room for instruction slots in a {f.bits}-bit packet "
                    f"(insn={vl.instbits}).", set_error=True)
            return False
        values = self._fill_slots(objs, f)
        if values is None:
            return False
        u = st.bts
        little = st.endian == 'little'
        nb = _vw(f.bits, u)
        if self._has_refs():
            # リロケーションの位置は `reloc=` の決め方（_vbundle()）。宣言が無ければ、スロットがソースの順に
            # バイト単位で並ぶ形（テンプレートが無く、命令のビット数がワードの倍数で、バンドルに余りが無く、
            # スロット 0 が上位ならビッグエンディアン、下位ならリトルエンディアン）は欄のワード位置、ほかの形
            # （`slots=` の束も）は IA-64 の psABI と同じくバンドルの番地＋スロットの番号で、PC 相対の欄は
            # バンドルの頭から数える（caxx.c の vliwprocess() と同じ）。
            vb = self._vbundle(f.offs[:-1], f.sizes, f.masks, f.widths, nb,
                               not f.slots and vl.templatebits == 0 and vl.instbits % u == 0
                               and f.bits == len(f.masks) * vl.instbits and little == vl.lowfirst)
            if vb is not None:
                self._bundle_relocs(values, vb)
        res = _vliw_deposit(f.tmask, templ)
        for j, m in enumerate(f.masks):
            res |= _vliw_deposit(m, _w2i(values[f.offs[j]:f.offs[j + 1]], f.sizes[j], u, little))
        self._write(_i2w(res, nb, u, little))
        return True

    def _fixed_format(self, num):
        """`.epic` の番号 num の fixed の束の形（使えなければ診断を出して None）。

        番号の `.vliw format=`、0 なら `slots=`、無ければ `.vliw` の並び（slots が偽）。bits は束のビット数、
        tmask・masks はテンプレートとスロットの置き場のマスク、widths・sizes はスロットのビット数とワード数、
        offs はスロットの頭のワード位置（最後は全体のワード数）。
        """
        st = self.state
        vl = st.vliw
        n, bits = vl.instbits, abs(vl.bits)
        lay = vl.format(num)
        if num and lay is None:
            st.diag(f" error - VLIW: no .vliw format={num}.", set_error=True)
            return None
        if lay is not None:
            tmask, masks, bits = lay[0], list(lay[1]), lay[2] or bits
            # 形式のマスクは束のビット数の中（外のビットを黙って捨てない。caxx.c の vliwprocess()）。
            if max([tmask] + masks).bit_length() > bits:
                st.diag(" error - .vliw slots: a mask has bits beyond the bundle bits.", set_error=True)
                return None
            widths = [bin(m).count('1') for m in masks]
        else:
            t = abs(vl.templatebits)
            tmask = ((1 << t) - 1) << (max(bits - t, 0) if vl.templatebits < 0 else 0)
            count = max((bits - t) // n, 0)
            low = max(vl.templatebits, 0)
            masks = [((1 << n) - 1) << (n * (j if vl.lowfirst else count - 1 - j) + low) for j in range(count)]
            widths = [n] * count
        sizes = [_vw(wd, st.bts) for wd in widths]
        return SimpleNamespace(slots=lay is not None, bits=bits, tmask=tmask, masks=masks, widths=widths,
                               sizes=sizes, offs=list(itertools.accumulate([0] + sizes)))

    def _fill_slots(self, objs, f):
        """命令を並べ、空いたスロットを NOP で埋めたワード列（誤りは None）。f は _fixed_format() の形。"""
        st = self.state
        values = [m for j in objs for m in j]
        total = f.offs[-1]
        if len(values) > total:
            # 入りきらない命令は黙って落とさずにエラー（caxx.c と同じ）。
            st.diag(f" error - VLIW: the packet's instructions take {len(values)} "
                    f"byte(s) but its slots hold only {total}.", set_error=True)
            return values[:total]
        rest = []
        if f.slots:
            # 命令はスロットの境目で始まり境目で終わる（幅の違うスロットのため）。
            end = 0
            for o in objs:
                end += len(o)
                if end not in f.offs:
                    st.diag(f" error - VLIW: an instruction of {len(o)} byte(s) does not end on a "
                            f"slot boundary of the slots= bundle.", set_error=True)
                    return None
            sizes = f.sizes[f.offs.index(len(values)):]
        else:
            full, rem = divmod(total - len(values), f.sizes[0])
            sizes = f.sizes[:full]
            rest = st.vliw.nopw(rem, st.bts, st.endian == 'little')
        pad = self._vliw_nops(len(objs), len(objs) + len(sizes), sizes)
        return None if pad is None else values + pad + rest

    def _vbundle(self, offs, sizes, masks, widths, nb, auto_word):
        """束のリロケーションの位置の決め方（_VBundle）を作る（caxx.c の vliw_bundle_new() と同じ）。

        offs・sizes はスロット k の命令のワードの頭と数、masks・widths はバンドルの値の中のスロット k の
        ビットとその幅、nb はバンドルのワード数。`reloc=` が無ければ auto_word なら欄のワード位置、
        偽ならバンドルの番地＋スロットの番号（PC 相対はバンドルの頭から）。宣言の位置が式なら、スロットごとに
        `!!@`（と `!!#`）をスロットの番号にして評価する。作れなければ診断を出して None。
        """
        st = self.state
        vl = st.vliw
        decl = vl.reloc
        if decl is None:
            if auto_word:
                return _VBundle(offs, sizes, masks, widths, nb, True, None, True, '')
            return _VBundle(offs, sizes, masks, widths, nb, False, list(range(len(offs))), False, '')
        pos, base, fn = decl
        if fn and fn not in st.func_defs:
            st.diag(f" error - .vliw reloc: no function named '{fn}'.", set_error=True)
            return None
        deltas = None
        if pos != 'word':
            deltas = []
            saved = (vl.pos, vl.pos_used, vl.slot)
            prior = st.error_undefined_label
            st.error_undefined_label = False
            bad = False
            try:
                for k in range(len(offs)):
                    vl.pos = vl.slot = k
                    st.expr_missing = False
                    x, idx = self.expr_eval.expression_pat(pos, 0)
                    if k == 0 and (_pat_missing(st, '.vliw reloc', pos)
                                   or _pat_trailing(st, '.vliw reloc', 'the position', pos, idx)):
                        bad = True
                        break
                    deltas.append(int(x))
            except (OverflowError, ValueError):
                st.diag(" error - .vliw reloc: non-finite position.", set_error=True)
                return None
            finally:
                vl.pos, vl.pos_used, vl.slot = saved
            if st.error_undefined_label and st.should_report_errors():
                st.had_error = True
            st.error_undefined_label = prior or st.error_undefined_label
            if bad:
                return None
        return _VBundle(offs, sizes, masks, widths, nb, pos == 'word', deltas, base == 'offset', fn)

    def _opsnap(self):
        """いまの変数の束縛を写し取る（テンプレートの式の `変数[k]` のため）。"""
        st = self.state
        return (dict(st.vars), dict(st.vars_undef), dict(st.vars_float))

    def epic_template(self, k, opv, level=0):
        """当たった `.epic` の行 k のテンプレートの式を評価する（caxx.c と同じ）。

        opv は書いた順の命令ごとの変数の写しで、式の `変数[k]` が読む。いちばん外の束（level が 0）では
        `!!#` と `!!@`、段 level の入れ子では `!!@` とその段の番号・位置を 0 にして読む。
        """
        st = self.state
        vl = st.vliw
        if level:
            vl.nest[level][1:] = [0, 0]
        else:
            vl.slot = 0
        pos0, used0 = vl.pos, vl.pos_used
        vl.pos = 0
        prior = st.error_undefined_label
        st.error_undefined_label = False
        st.tpl_opvars = opv
        st.expr_missing = False
        try:
            x, idx = self.expr_eval.expression_pat(k[1], 0)
        finally:
            st.tpl_opvars = None
            vl.pos, vl.pos_used = pos0, used0
        if k[1].strip(' \t'):
            _ = _pat_missing(st, '.epic', k[1]) or _pat_trailing(st, '.epic', 'the template', k[1], idx)
        if st.error_undefined_label and st.should_report_errors():
            st.had_error = True
        st.error_undefined_label = prior or st.error_undefined_label
        return x

    def _repos(self, perm, line):
        """`!!@` を読んだ命令があり、並べ方 perm で順が変わったとき、並べた後の位置で束を組み直す
        （caxx.c の vliw_repos()）。組み直した vliwprocess() の結果を返し、組み直さなければ None。
        """
        vl = self.state.vliw
        if not (vl.pos_used or 0 in vl.used_at) or vl.posmap is not None or perm == list(range(len(perm))):
            return None
        vl.posmap = [perm.index(q) for q in range(len(perm))]
        self._rewind_globals()
        if vl.opv_cur is not None:
            vl.opv_cur = []
        return self._rebuild(line)

    def _vliw_nops(self, first, total, sizes):
        """長さが sizes（ワード数の並び）の NOP を作る（caxx.c の vliw_nops() と同じ）。

        `.vliw` の NOP の欄が命令なら、それを `!!#` = first, first+1, ...、`!!!` = total で
        パターンから組む。組めないかスロットの長さと違えば None。
        """
        st = self.state
        vl = st.vliw
        if not vl.noptext:
            return [b for z in sizes for b in vl.nopw(z, st.bts, st.endian == 'little')]
        out = []
        saved = (vl.cnt, vl.slot, vl.pos)
        try:
            vl.cnt = total
            for k, size in enumerate(sizes):
                vl.slot = vl.pos = first + k
                _i, o, ok, _x = self.slot_func(vl.noptext, 0)
                if not ok:
                    st.diag(f" error - VLIW: the NOP instruction '{vl.noptext}' does not assemble.", set_error=True)
                    return None
                if len(o) != size:
                    st.diag(f" error - VLIW: the NOP instruction '{vl.noptext}' takes {len(o)} "
                            f"byte(s) but a slot holds {size}.", set_error=True)
                    return None
                out += o
        finally:
            vl.cnt, vl.slot, vl.pos = saved
        return out

    def _vliw_emit_var(self, line, objs, tpl):
        """var / pack の組み方でバンドルを書き出す（caxx.c の vliw_emit_var() と同じ）。

        命令はソースの順に低い番地から並べ、埋めない。tpl はテンプレートの語のバイト（無ければ None）で、
        テンプレートのビット数が負なら命令の前、正なら後ろに置く。pack では、バンドルが今の
        フェッチパケット（`.vliw` のバンドルのビット数）の境目をまたぐなら、残りを埋めて（_pack_pad()）、
        バンドルを次のフェッチパケットの頭で組み直す。
        """
        st = self.state
        vl = st.vliw
        u = st.bts
        lead = tpl if tpl and vl.templatebits < 0 else []
        values = lead + [m for j in objs for m in j]
        if tpl and not lead:
            values += tpl
        # 大きさは u ビット（.bits）のワードで数える。
        if vl.bits % u or vl.instbits % u:
            st.diag(f" error - .vliw: the var and pack modes need bits= and insn= that are "
                    f"multiples of the word bits ({u}).", set_error=True)
            return False
        fp = vl.bits // u
        if len(values) > fp:
            st.diag(f" error - VLIW: the packet's instructions take {len(values)} "
                    f"byte(s) but its slots hold only {fp}.", set_error=True)
            values = values[:fp]
        off = st.pc % fp
        if vl.mode == 'pack' and off and off + len(values) > fp:
            return self._pack_pad(fp - off) and self._rebuild(line)
        if lead and self.linking():
            # 命令の前にテンプレートの語を置いたぶん、参照のワード位置をずらす。
            self._remap_refs(lambda w: w + len(lead))
        if vl.reloc is None:
            self._bundle_relocs(values)
        elif self._has_refs():
            # `reloc=` の決め方: スロットは命令（並べ替えた後の順）、バンドルは書き出すワードの並び。
            sizes = [len(ob) for ob in objs]
            offs = list(itertools.accumulate([len(lead)] + sizes))[:-1]
            nb = len(values)
            little = st.endian == 'little'
            masks = [((1 << (z * u)) - 1) << ((f if little else nb - f - z) * u) for f, z in zip(offs, sizes)]
            vb = self._vbundle(offs, sizes, masks, [z * u for z in sizes], nb, True)
            if vb is not None:
                self._bundle_relocs(values, vb)
        self._write(values)
        return True

    def _pack_pad(self, room):
        """フェッチパケットの残り room ワードを NOP で埋める（NOP の `!!#` は 0 から、`!!!` は NOP の数）。

        いまの番地で定義したばかりのラベルは、埋めた後ろへ移す。NOP が組めなければ偽。
        """
        st = self.state
        vl = st.vliw
        size = vl.instbits // st.bts
        full, rem = divmod(room, size)
        # 組み直すバンドルと埋める NOP は、バンドルの前のグローバルから（caxx.c と同じ）。
        self._rewind_globals()
        pad = self._vliw_nops(0, full, [size] * full)
        if pad is None:
            return False
        old = st.pc
        self._write(vl.nopw(rem, st.bts, st.endian == 'little') + pad)
        if st.vliw_pend_at == (old, st.current_section):
            for name in st.vliw_pend:
                e = st.labels.get(name)
                if e is not None and e[0] == old and e[1] == st.current_section:
                    e[0] = st.pc
            st.vliw_pend_at = (st.pc, st.current_section)
        return True


class AssemblyDirectiveProcessor:
    """アセンブリソース側の組み込みディレクティブ（`DB` などはパターンファイルが定義する）。

    どのハンドラを呼ぶかは Assembler._ADIR_TABLE が名前で決める。ハンドラは
    (大文字化する前の名前 l1, 引数 l2) を受け取る。
    """

    def __init__(self, state, expr_eval, binary_writer, label_manager, parser):
        self.state = state
        self.expr_eval = expr_eval
        self.binary_writer = binary_writer
        self.label_manager = label_manager
        self.parser = parser

    def labelc_processing(self, l, ll):
        """`.labelc` — ラベルに使える文字を増やす。"""
        if ll:
            self.state.lwordchars = ALPHABET + DIGIT + ll
        return

    def label_processing(self, l):
        """行頭の `label:` と `label: .equ 式[::型]` を処理し、残りの行を返す。

        `.equ` のラベルは（型が無ければ）再配置を持たない定数。
        """
        if l == "":
            return ""
        st = self.state
        label, idx = self.parser.get_label_word(l, 0)
        lidx = idx
        if not (label != "" and idx > 0 and l[idx - 1] == ':'):
            return l
        # `:` の直後が行末・空白・コメントのときだけラベル（`r1:0 = ...` はラベルでない）。
        # caxx.c の adir_label_processing() と同じ。
        if idx < len(l) and l[idx] not in ' \t;':
            return l
        e, idx = StringUtils.get_param_to_spc(l, StringUtils.skipspc(l, idx))
        if e.translate(_AUPPER) != '.EQU':
            if self.label_manager.put_value(label, st.pc, st.current_section, is_equ=False) is False:
                return ""
            at = (st.pc, st.current_section)
            if st.vliw_pend_at != at:
                st.vliw_pend, st.vliw_pend_at = [], at
            st.vliw_pend.append(label)
            st.label_text = l[:lidx]
            return l[lidx:]
        reloc_type = None
        expr_part = l[idx:].strip(' \t')     # 落とすのはスペースとタブだけ（caxx.c と同じ）
        if '::' in expr_part:
            expr_part, rt_str = (p.strip(' \t') for p in expr_part.split('::', 1))
            rt_str = rt_str.translate(_ALOWER)
            reloc_type = _reloc_named(st, elf_machine_table(st), rt_str)
            if reloc_type is None:
                st.diag(f" warning - unknown reloctype '{rt_str}' in .EQU"
                        f" for machine {st.elf.machine}", set_error=False)
        st.error_undefined_label = False
        saved_mode = st.relax.pass1_size_mode
        if st.relax.pas == 1:
            st.relax.pass1_size_mode = True
        track = reloc_type is None
        if track:
            st._equ_sections_touched = set()
        try:
            u, equ_end = self.expr_eval.expression_asm(expr_part, 0)
        finally:
            st.relax.pass1_size_mode = saved_mode
            touched = st._equ_sections_touched
            st._equ_sections_touched = None
        if track and touched and len(touched) > 1 and st.should_report_errors():
            st.diag(f" warning - .EQU '{label}': expression combines labels from "
                    f"multiple sections ({', '.join(sorted(touched))}) without an "
                    f"explicit ::reloctype; the resulting constant assumes a specific "
                    f"section layout and will NOT be relocated by the linker.", set_error=False)
        if st.error_undefined_label and st.should_report_errors():
            st.diag(f" error - .EQU '{label}': expression contains undefined label.", set_error=True)
        self._dir_trailing(f".EQU '{label}'", expr_part, equ_end)
        self.label_manager.put_value(label, u, st.current_section, is_equ=True, reloc_type=reloc_type)
        if st.textmode:
            st.label_text = l[:lidx]
            return l[lidx:]
        return ""

    _STR_ESC1 = {'0': '\0', 't': '\t', 'n': '\n', 'r': '\r', '\\': '\\', '"': '"'}

    def _string_words(self, l2, idx):
        """l2[idx] の `"` から始まる文字列を出力ワードの値の列に読む。caxx.c の string_words() と同じ。

        `.ascii` / `.asciz` と `.db` で共通。エスケープは `\\0 \\t \\n \\r \\\\ \\"`・`\\xHH`・
        `\\uXXXX`・`\\UXXXXXXXX`、ほかの文字は UTF-8 のバイト。返り値は (値の列, 閉じ `"` の
        次の位置（閉じなければ None）, ワード幅を超えた値があったか, 誤りの文面か None)。
        """
        idx += 1
        mask = (1 << self.state.bts) - 1 if self.state.bts > 0 else 0xFF
        vals = []
        n = len(l2)
        while idx < n and l2[idx] != '"':
            e = l2[idx + 1:idx + 2] if l2[idx] == '\\' else ''
            if e in self._STR_ESC1 and e:
                vals.append(ord(self._STR_ESC1[e]))
                idx += 2
            elif e in ('x', 'X'):
                j = idx = idx + 2
                while idx < n and idx < j + 2 and l2[idx] in _HEXCHARS:
                    idx += 1
                if idx == j:
                    return (vals, idx, any(v > mask for v in vals),
                            f" error - '\\x' escape requires at least one hex digit in string: {l2!r}")
                vals.append(int(l2[j:idx], 16))
            elif e in ('u', 'U'):
                nd = 4 if e == 'u' else 8
                j = idx = idx + 2
                while idx < n and idx < j + nd and l2[idx] in _HEXCHARS:
                    idx += 1
                if idx - j != nd:
                    return (vals, idx, any(v > mask for v in vals),
                            f" error - '\\{e}' escape requires "
                            f"{nd} hex digits in string: {l2!r}")
                try:
                    vals.append(ord(chr(int(l2[j:idx], 16))))
                except (ValueError, OverflowError):
                    return (vals, idx, any(v > mask for v in vals),
                            f" error - invalid \\u/\\U escape in string: {l2!r}")
            else:
                vals.extend(l2[idx].encode('utf-8', errors='surrogateescape'))
                idx += 1
        trunc = any(v > mask for v in vals)
        return vals, (None if idx >= n else idx + 1), trunc, None

    def asciistr(self, l2):
        """`.ascii` / `.asciz` の文字列をバイト列にする。"""
        if l2 == '' or l2[0] != '"':
            return False
        st = self.state
        vals, idx, truncated, err = self._string_words(l2, 0)
        for v in vals:
            self.binary_writer.outbin(st.pc, v)
            st.pc += 1
        if err is not None:
            st.diag(err, set_error=False)
            return False
        if idx is None:
            st.diag(f" warning - unterminated string literal in .ASCII/.ASCIZ: {l2!r}", set_error=False)
        else:
            self._dir_trailing(".ASCII/.ASCIZ", l2, idx)
        if truncated and st.should_report_errors():
            st.diag(f" warning - .ASCII/.ASCIZ: one or more characters exceed the output word "
                    f"width ({st.bts} bit(s)) and were truncated (high bits discarded): "
                    f"{l2!r}", set_error=False)
        return True

    def export_processing(self, l1, l2):
        """`.export` / `.global` — ラベルを TSV / ELF へ出す指定（`名前::型` で型も付く）。"""
        st = self.state
        for name, _f in self._sym_decl_scan(l2, 1):
            st.decl_binds[name] = st.decl_binds.get(name, 0) | 1
        if not st.should_report_errors():
            return
        idx = 0
        l2 += chr(0)
        while idx < len(l2) and l2[idx] != chr(0):
            idx = StringUtils.skipspc(l2, idx)
            s, idx = self.parser.get_label_word(l2, idx)
            if s == "":
                break
            rt_str, idx = self._type_suffix(l2, idx)
            if rt_str:
                rtype = _reloc_named(st, elf_machine_table(st), rt_str)
                if rtype is None:
                    st.diag(f" warning - unknown reloc type '{rt_str}' in .GLOBAL"
                            f" for machine {st.elf.machine}", set_error=False)
                else:
                    ent = st.labels.get(s)
                    if ent is not None:
                        ent.extend([None] * (5 - len(ent)))
                        ent[4] = rtype
            v = self.label_manager.get_value(s)
            sec = self.label_manager.get_section(s)
            lentry = st.labels.get(s)
            st.export_labels[s] = [v, sec, lentry is not None and lentry[2]]
            idx = StringUtils.skipspc(l2, idx)
            if l2[idx:idx + 1] == ',':
                idx += 1
        return

    def _dir_trailing(self, name, text, idx):
        """指令の引数の後ろに残った文字（空白とタブ以外）をエラーにする。caxx.c の dir_trailing()。

        VLIW の区切り（内部の文字）は書いたとおりの `!!` / `!!!!` に戻して見せる。
        """
        rest = text[idx:].strip(' \t')
        if not rest:
            return False
        rest = re.sub(VLIW_NEST + '+', lambda m: _sub_sep_text(len(m.group(0))), rest)
        rest = rest.replace(VLIW_STOP, '!!!!').replace(VLIW_SEP, '!!')
        self.state.diag(f" error - {name}: unexpected text after the argument: {rest!r}.",
                        set_error=True)
        return True

    def _int_arg(self, name, l2):
        """指令の整数の引数を 1 つ読む（後ろの文字・未定義・非有限は診断して None）。

        未定義を含む `.equ` の値（番兵）も未定義として扱う（caxx.c の u256_is_undef()）。
        """
        st = self.state
        st.error_undefined_label = False
        x, idx = self.expr_eval.expression_asm(l2, 0)
        if self._dir_trailing(name, l2, idx):
            return None
        if st.error_undefined_label or _undef(x):
            st.diag(f" error - {name} argument contains undefined label.", set_error=True)
            return None
        try:
            return int(x)
        except (OverflowError, ValueError):
            st.diag(f" error - {name} argument is non-finite or invalid.", set_error=True)
            return None

    _RES_UNITS = {'.RESB': 1, '.RESW': 2, '.RESD': 4, '.RESQ': 8}

    def resb_processing(self, l1, l2):
        """`.resb` / `.resw` / `.resd` / `.resq` — バイトを出さず領域だけ予約する。"""
        name = StringUtils.upper(l1)
        mul = self._RES_UNITS[name]
        x = self._int_arg(name, l2)
        if x is None:
            return
        if x < 0:
            self.state.diag(f" error - {name} requires a non-negative count, got {x}.", set_error=True)
        elif x > (1 << 28) // mul:
            self.state.diag(f" error - {name} count {x} (x{mul}) exceeds maximum "
                            f"{1 << 28} words.", set_error=True)
        else:
            self.state.pc += x * mul
        return

    def zero_processing(self, l1, l2):
        """`.zero` — ゼロバイトを並べる。"""
        x = self._int_arg(".ZERO", l2)
        if x is None:
            return
        if x < 0:
            self.state.diag(f" error - .ZERO requires a non-negative count, got {x}.", set_error=True)
        elif x > 1 << 28:
            self.state.diag(f" error - .ZERO count {x} exceeds maximum {1 << 28}.", set_error=True)
        else:
            for _ in range(x):
                self.binary_writer.outbin(self.state.pc, 0x00, listing=False)
                self.state.pc += 1
        return

    def ascii_processing(self, l1, l2):
        """`.ascii` — 文字列のバイト列を出す。"""
        return self.asciistr(l2)

    def asciiz_processing(self, l1, l2):
        """`.asciz` — 文字列のバイト列と末尾の 0 を出す。"""
        if not self.asciistr(l2):
            self.state.diag(" error - .ASCIZ requires a quoted string.", set_error=True)
            return False
        self.binary_writer.outbin(self.state.pc, 0x00)
        self.state.pc += 1
        return True

    # `.db` 〜 `.dz` の 1 つの値のワード数（`.do` `.dy` `.dz` は NASM と同じ名前）。
    _DATA_UNITS = {'.DB': 1, '.DW': 2, '.DD': 4, '.DQ': 8,
                   '.DO': 16, '.DY': 32, '.DZ': 64}
    # 値を取り込む内部の変数名（パターン変数とは重ならない）。
    _DATA_VAR = '\x01data'

    def data_processing(self, l1, l2):
        """`.db` 〜 `.dz` — 式の値をワード列にする。caxx.c の adir_data()。

        1 つの値は 1〜64 ワードで `.bits` のバイト順に並ぶ。`.db` だけは `"..."` も書ける。
        ワード列は binary_list と同じ経路で書くので -o では同じ規則でリロケーションが付く
        （`.vliw` の中では直接書く）。誤りの値も 0 のワードを出し、行の大きさを保つ。
        """
        name = StringUtils.upper(l1)
        n = self._DATA_UNITS[name]
        st = self.state
        st._data_dir_line = True
        bts = st.bts
        nbits = n * bts
        wmask = (1 << bts) - 1
        fmask = (1 << nbits) - 1
        report = st.should_report_errors()
        tracking = st.elf.tracking
        objl = []
        idx = StringUtils.skipspc(l2, 0)
        if idx >= len(l2):
            if report:
                st.diag(f" error - {name} requires at least one value.", set_error=True)
            return []
        while True:
            idx = StringUtils.skipspc(l2, idx)
            if idx >= len(l2):
                if report:
                    st.diag(f" error - {name}: missing value after ','.", set_error=True)
                break
            if l2[idx] == '"':
                if n != 1:
                    if report:
                        st.diag(f" error - {name}: string literals are allowed only in .DB.",
                                set_error=True)
                    break
                vals, idx2, _trunc, err = self._string_words(l2, idx)
                if err is not None:
                    if report:
                        st.diag(err, set_error=True)
                    break
                if idx2 is None:
                    if report:
                        st.diag(f" error - {name}: unterminated string literal.", set_error=True)
                    break
                if _trunc and report:
                    st.diag(f" warning - {name}: one or more characters exceed the output word "
                            f"width ({bts} bit(s)) and were truncated (high bits discarded).",
                            set_error=False)
                objl += [v & wmask for v in vals]
                idx = idx2
            else:
                st.error_undefined_label = False
                if tracking:
                    st.elf.var_to_label.pop(self._DATA_VAR, None)
                    st.elf.capturing_var = self._DATA_VAR
                if st.relax.pas == 1:
                    st.relax.pass1_size_mode = True
                _start = idx
                st._sec_frame = True
                try:
                    x, idx = self.expr_eval.expression_asm(l2, idx)
                finally:
                    st._sec_frame = False
                    st.elf.capturing_var = None
                    if st.relax.pas == 1:
                        st.relax.pass1_size_mode = False
                _undef_hit = (st.error_undefined_label or _undef(x)) and st.relax.pas != 1
                st.error_undefined_label = False
                if idx == _start:
                    if report:
                        st.diag(f" error - {name}: missing value.", set_error=True)
                    break
                if tracking:
                    _elf_v2l_finish(st, self._DATA_VAR, l2[_start:idx].strip(' \t'),
                                    self.expr_eval.loc_counter_value)
                v = 0
                xr = 0
                if _undef_hit:
                    if report:
                        st.diag(f" error - {name} argument contains undefined label.",
                                set_error=True)
                elif not _undef(x):
                    try:
                        v = int(x)
                    except (OverflowError, ValueError):
                        if report:
                            st.diag(f" error - {name} argument is non-finite or invalid.",
                                    set_error=True)
                        v = 0
                    xr = v
                    v = _float_int(v)      # 256 ビットの符号付きとして読む（6.4 節）
                    if not (-(1 << (nbits - 1)) <= v <= fmask):
                        if report:
                            st.diag(f" error - {name}: value out of range "
                                    f"({nbits}-bit field).", set_error=True)
                        v = 0
                u = v & fmask
                words = [(u >> (bts * k)) & wmask for k in range(n)]
                if st.endian == 'big':
                    words.reverse()
                base = len(objl)
                objl += words
                if tracking:
                    # 絶対型にするのは「ラベル＋定数」で `$$` を含まない欄だけ（`.dd ext-$$` は推測へ）。
                    _ent = st.elf.var_to_label.get(self._DATA_VAR)
                    if (isinstance(_ent, tuple) and len(_ent) == 2
                            and '$$' not in l2[_start:idx]):
                        st._elf_data_fields.add(base)
                    if base > 0:
                        st._elf_field_breaks.add(base)
                if tracking and not _undef_hit:
                    for k in range(n):
                        st.elf.current_word_idx = base + k
                        self.expr_eval.elf_note_var_ref(self._DATA_VAR, xr)
                    st.elf.current_word_idx = -1
            idx = StringUtils.skipspc(l2, idx)
            if idx >= len(l2):
                break
            if l2[idx] == ',':
                idx += 1
                continue
            self._dir_trailing(name, l2, idx)
            break
        # `.vliw` があってもふつうの行と同じく返す（-o のリロケーション・-g・-v が付く。
        # 以前は自分で書き出していたので、VLIW のパターンでは .dd ext に型が付かなかった）。
        return objl

    def section_processing(self, l1, l2):
        """`.section` / `.segment` — セクションを切り替える（`.text` のような短縮形は無い）。

        名前は 1 語。後ろの `,"aw"` などはエラーにする（caxx.c の adir_section()）。
        """
        st = self.state
        e = 0
        while e < len(l2) and l2[e] not in ' \t,':
            e += 1
        if e < len(l2) and self._dir_trailing(".SECTION", l2, e):
            return
        if l2 == '':
            return
        old = st.sections.setdefault(st.current_section, [0, 0, 0, False])
        entry_pc = old[2]
        tentative = st.pc - entry_pc
        if tentative > 0:
            old[1] += tentative
            st.section_ranges.append((st.current_section, entry_pc, tentative))
        st.current_section = l2
        cur = st.sections.get(l2)
        if cur is None:
            st.sections[l2] = [st.pc, 0, st.pc, False]
        else:
            start = st.pc if cur[1] == 0 and not cur[3] else min(cur[0], st.pc)
            st.sections[l2] = [start, cur[1], st.pc, False]
        return

    def align_processing(self, l1, l2):
        """`.align` — 整列する（引数なしなら前回か既定の値）。"""
        st = self.state
        if l2 != '':
            u = self._int_arg(".ALIGN", l2)
            if u is None:
                return
            if u <= 0:
                st.diag(f" error - .ALIGN requires a positive value, got {u}.", set_error=True)
                return
            st.align = u
        rel = (self.label_manager._section_relative_offset(st.current_section, st.pc)
               if _sectioned(st) else None)
        base = rel if rel is not None else st.pc
        st.pc += self.binary_writer.align_(base) - base
        return

    def endsection_processing(self, l1, l2):
        """`.endsection` / `.endsegment` — セクションを閉じる。"""
        st = self.state
        cs = st.current_section
        if cs not in st.sections:
            st.diag(f" error - .ENDSECTION without matching .SECTION for '{cs}'.", set_error=True)
            return
        start, _size, entry_pc, _closed = st.sections[cs]
        block = st.pc - entry_pc
        if block < 0:
            st.diag(f" warning - ENDSECTION: computed block size {block} < 0 for "
                    f"'{cs}'; keeping previous size.", set_error=False)
            return
        if block > 0:
            st.section_ranges.append((cs, entry_pc, block))
        st.sections[cs] = [start, _size + block, st.pc, True]
        return

    @staticmethod
    def _type_suffix(l2, idx):
        """`名前::型` の `::型` を読む。返り値は (型の綴り（小文字、無ければ ''）, 次の位置)。"""
        if idx > 0 and l2[idx - 1] == ':' and l2[idx:idx + 1] == ':':
            idx -= 1
        rt = ''
        if l2[idx:idx + 2] == '::':
            idx += 2
            b = idx
            while idx < len(l2) and l2[idx] not in ' \t,:' + chr(0):
                idx += 1
            rt = l2[b:idx].strip().translate(_ALOWER)
        if l2[idx:idx + 1] == ':':
            idx += 1
        return rt, idx

    def extern_processing(self, l1, l2):
        """`.extern 名前[::型], ...` — シンボルを外部と結び付ける。"""
        st = self.state
        idx = 0
        l2 = l2 + chr(0)
        while idx < len(l2) and l2[idx] != chr(0):
            idx = StringUtils.skipspc(l2, idx)
            name, idx = self.parser.get_label_word(l2, idx)
            if not name:
                break
            mach = elf_machine_table(st)
            reloc_type = mach['extern_default']
            explicit = False
            rt_str, idx = self._type_suffix(l2, idx)
            if rt_str:
                reloc_type = _reloc_named(st, mach, rt_str)
                if reloc_type is None:
                    st.diag(f" warning - unknown reloc type '{rt_str}' in .EXTERN"
                            f" for machine {st.elf.machine}", set_error=False)
                else:
                    explicit = True
            existing = st.labels.get(name)
            if explicit:
                st.extern_untyped.discard(name)
            elif existing is None:
                st.extern_untyped.add(name)
            if existing is None:
                st.labels[name] = [0, '.text', False, True, reloc_type]
            elif existing[3]:
                if len(existing) >= 5 and explicit:
                    existing[4] = reloc_type
            else:
                st.diag(f" warning - .EXTERN: '{name}' is already defined"
                        f" locally; ignoring extern declaration", set_error=False)
            idx = StringUtils.skipspc(l2, idx)
            if l2[idx:idx + 1] == ',':
                idx += 1
        return

    def _sym_decl_scan(self, l2, nfields):
        """シンボル属性ディレクティブの `名前[::欄...], ...` を [(名前, 欄のリスト)] に切り出す。"""
        out = []
        idx = 0
        buf = l2 + chr(0)
        while idx < len(buf) and buf[idx] != chr(0):
            idx = StringUtils.skipspc(buf, idx)
            name, idx = self.parser.get_label_word(buf, idx)
            if not name:
                break
            if idx > 0 and buf[idx - 1] == ':' and buf[idx:idx + 1] == ':':
                idx -= 1
            fields = []
            while len(fields) < nfields and buf[idx:idx + 2] == '::':
                idx += 2
                b = idx
                while idx < len(buf) and buf[idx] not in ' \t,:' + chr(0):
                    idx += 1
                fields.append(buf[b:idx].strip())
            fields += [''] * (nfields - len(fields))
            if buf[idx:idx + 1] == ':':
                idx += 1
            out.append((name, fields))
            idx = StringUtils.skipspc(buf, idx)
            if buf[idx:idx + 1] == ',':
                idx += 1
        return out

    def _sym_decl_num(self, dname, name, text, lo, hi):
        """シンボル属性の数値欄を lo..hi の整数として読む（だめなら診断して None）。"""
        st = self.state
        if not text:
            st.diag(f" error - {dname}: a number is required for '{name}'.", set_error=True)
            return None
        st.error_undefined_label = False
        v, _idx = self.expr_eval.expression_asm(text, 0)
        undef = _is_undef_derived(v)
        try:
            v = int(v)
        except (OverflowError, ValueError):
            v = None
        if st.error_undefined_label or undef or v is None or v < lo or v > hi:
            st.diag(f" error - {dname}: value for '{name}' must be an integer "
                    f"in {lo}..{hi}, got '{text}'.", set_error=True)
            v = None
        st.error_undefined_label = False
        return v

    def _sym_declare_extern(self, name):
        """その名前を（未定義なら）外部シンボルとして登録する。"""
        st = self.state
        if name not in st.labels:
            st.extern_untyped.add(name)
            st.labels[name] = [0, '.text', False, True, elf_machine_table(st)['extern_default']]

    def _cfi_num(self, op, text):
        """CFI 指令の数の引数（定数でなければ診断して None）。"""
        st = self.state
        st.error_undefined_label = False
        v, _idx = self.expr_eval.expression_asm(text, 0)
        undef = st.error_undefined_label or _is_undef_derived(v)
        st.error_undefined_label = False
        try:
            v = int(v)
        except (OverflowError, ValueError, TypeError):
            v = None
        if undef or v is None:
            st.diag(f" error - .cfi_{op}: '{text}' is not a constant.", set_error=True)
            return None
        return v

    def _cfi_reg(self, op, text):
        """CFI 指令のレジスタの引数（`.elfcfi reg` の名前か、0 以上の数）。"""
        r = self.state.elf.decl_cfireg.get(text.translate(_ALOWER))
        if r is not None:
            return r
        v = self._cfi_num(op, text)
        if v is not None and v < 0:
            self.state.diag(f" error - .cfi_{op}: '{text}' is not a register.", set_error=True)
            return None
        return v

    def cfi_processing(self, l1, l2):
        """`.cfi_*` — CFI の指令をその位置（セクション先頭からのワード数）と一緒に記録する。

        記録はパス2で -o のときだけ。`.eh_frame` は write_elf_obj() が組む。caxx.c の dir_cfi()。
        """
        st = self.state
        if not (st.should_report_errors() and st.elf.objfile):
            return
        op = l1[5:].translate(_ALOWER)
        spec = _CFI_OPS.get(op)
        if spec is None:
            st.diag(f" error - unknown CFI directive '{l1}'.", set_error=True)
            return
        if op == 'sections':
            return
        e = st.elf
        args = [a.strip() for a in l2.split(',')] if l2.strip() else []
        sec = st.current_section
        off = self.label_manager._section_relative_offset(sec, st.pc)
        if off is None:
            off = st.pc
        if op == 'startproc':
            if e.cfi_cur is not None:
                st.diag(" error - .cfi_startproc: the previous .cfi_startproc has "
                        "no .cfi_endproc.", set_error=True)
            elif args and [a.translate(_ALOWER) for a in args] != ['simple']:
                st.diag(f" error - .cfi_startproc: unknown argument '{l2.strip()}'.", set_error=True)
            else:
                e.cfi_cur = {'sec': sec, 'start': off, 'end': off, 'simple': bool(args),
                             'ops': [], 'ra': None, 'signal': False, 'pers': None, 'lsda': None}
            return
        cur = e.cfi_cur
        if cur is None:
            st.diag(f" error - .cfi_{op}: not inside .cfi_startproc.", set_error=True)
            return
        if sec != cur['sec']:
            st.diag(f" error - .cfi_{op}: the section changed inside the function.", set_error=True)
            return
        if spec == '*':
            if not args:
                st.diag(f" error - .cfi_{op}: at least one argument is required.", set_error=True)
                return
        elif len(args) != len(spec):
            st.diag(f" error - .cfi_{op}: {len(spec)} argument(s) expected.", set_error=True)
            return
        vals = []
        for k, a in enumerate(args):
            kind = '*' if spec == '*' else spec[k]
            if kind == 'r':
                v = self._cfi_reg(op, a)
            elif kind == 's':
                v = a
            else:
                v = self._cfi_num(op, a)
                if v is not None and kind == '*' and not 0 <= v <= 255:
                    st.diag(f" error - .cfi_{op}: '{a}' is not a byte.", set_error=True)
                    v = None
            if v is None:
                return
            vals.append(v)
        if op == 'endproc':
            cur['end'] = off
            e.cfi_fdes.append(cur)
            e.cfi_cur = None
        elif op == 'return_column':
            cur['ra'] = vals[0]
        elif op == 'signal_frame':
            cur['signal'] = True
        elif op in ('personality', 'lsda'):
            if not 0 <= vals[0] <= 255:
                st.diag(f" error - .cfi_{op}: '{args[0]}' is not an encoding byte.", set_error=True)
                return
            cur['pers' if op == 'personality' else 'lsda'] = \
                None if vals[0] == 0xff else (vals[0], vals[1])
        else:
            cur['ops'].append((off, op, tuple(vals)))
        return

    def type_processing(self, l1, l2):
        """`.type` — ELF シンボルの種別（STT_*、名前か 0..15）。"""
        if self.state.should_report_errors():
            for name, f in self._sym_decl_scan(l2, 1):
                kind = f[0].translate(_ALOWER)
                if not kind:
                    self.state.diag(f" error - .TYPE: a symbol type is required for "
                                    f"'{name}'.", set_error=True)
                    continue
                v = ELF_SYM_TYPES.get(kind)
                if v is None:
                    v = self._sym_decl_num('.TYPE', name, kind, 0, 15)
                if v is not None:
                    _sym_attr_slot(self.state, name)[_SA_TYPE] = v
        return

    def size_processing(self, l1, l2):
        """`.size` — シンボルの大きさ（ワード数。出力時に幅をかける）。"""
        if self.state.should_report_errors():
            for name, f in self._sym_decl_scan(l2, 1):
                v = self._sym_decl_num('.SIZE', name, f[0], 0, 0x7FFFFFFFFFFFFFFF)
                if v is not None:
                    a = _sym_attr_slot(self.state, name)
                    a[_SA_SIZE_SET] = 1
                    a[_SA_SIZE] = v
        return

    def weak_processing(self, l1, l2):
        """`.weak` — 弱シンボル（STB_WEAK）にする。"""
        st = self.state
        record = st.should_report_errors()
        for name, _f in self._sym_decl_scan(l2, 0):
            self._sym_declare_extern(name)
            st.decl_binds[name] = st.decl_binds.get(name, 0) | 2
            if not record:
                continue
            _sym_attr_slot(st, name)[_SA_WEAK] = 1
            lentry = st.labels[name]
            if not lentry[3]:
                st.export_labels[name] = [self.label_manager.get_value(name),
                                          self.label_manager.get_section(name), lentry[2]]
        return

    def coffdecl_processing(self, l1, l2):
        """ソースの `.coffsection`・`.coffsymbol` — 書き方はパターンファイルと同じで、そちらの行に勝つ。"""
        if self.state.should_report_errors():
            e = self.state.elf
            h, a = re.match(r'([^ \t]*)(.*)', l2.strip(' \t'), re.S).groups()
            if StringUtils.upper(l1) == '.COFFSECTION':
                self.directive_proc._coffsection_put(e.decl_coffsec_src, h, a)
            else:
                self.directive_proc._coffsymbol_put(e.decl_coffsym_src, h, a)
        return

    _VIS_DIRS = {'.HIDDEN': 2, '.PROTECTED': 3, '.INTERNAL': 1}

    def visibility_processing(self, l1, l2):
        """`.hidden` / `.protected` / `.internal` — 可視性を書く。"""
        vis = self._VIS_DIRS[StringUtils.upper(l1)]
        if self.state.should_report_errors():
            for name, _f in self._sym_decl_scan(l2, 0):
                a = _sym_attr_slot(self.state, name)
                a[_SA_OTHER] = (a[_SA_OTHER] & ~0x03) | vis
        return

    def other_processing(self, l1, l2):
        """`.other` — st_other バイトを丸ごと置き換える。"""
        if self.state.should_report_errors():
            for name, f in self._sym_decl_scan(l2, 1):
                v = self._sym_decl_num('.OTHER', name, f[0], 0, 255)
                if v is not None:
                    _sym_attr_slot(self.state, name)[_SA_OTHER] = v
        return

    def comm_processing(self, l1, l2):
        """`.comm 名前::大きさ[::整列]` — 共通シンボル（SHN_COMMON）にする。"""
        st = self.state
        record = st.should_report_errors()
        for name, f in self._sym_decl_scan(l2, 2):
            self._sym_declare_extern(name)
            if not record:
                continue
            sz = self._sym_decl_num('.COMM', name, f[0], 0, 0x7FFFFFFFFFFFFFFF)
            if sz is None:
                continue
            al = 1
            if f[1]:
                al = self._sym_decl_num('.COMM', name, f[1], 0, 0x40000000)
                if al is None:
                    continue
                if al & (al - 1):
                    st.diag(" error - .COMM: alignment must be 0 or a power "
                            f"of two, got '{al}' for '{name}'.", set_error=True)
                    continue
            a = _sym_attr_slot(st, name)
            a[_SA_COMMON] = a[_SA_SIZE_SET] = 1
            a[_SA_SIZE] = sz
            a[_SA_ALIGN] = al
            if a[_SA_TYPE] == 0:
                a[_SA_TYPE] = 1
        return

    def reloctype_processing(self, l1, l2):
        """`.reloctype 8bit,16bit,32bit,64bit` — このソースでの幅推測の型を上書きする。"""
        st = self.state
        mach = elf_machine_table(st)
        if not mach['named']:
            st.diag(f" warning - .RELOCTYPE: no relocation type is known for "
                    f"machine {st.elf.machine}; declare them with .elftype", set_error=False)
            return
        for i, raw in enumerate(l2.split(',') if l2 else []):
            if i >= 4:
                st.diag(" warning - .RELOCTYPE: too many arguments (only "
                        "4 widths -- 8/16/32/64-bit -- are supported)", set_error=False)
                break
            name = raw.strip().translate(_ALOWER)
            if not name:
                continue
            rtype = _reloc_named(st, mach, name)
            if rtype is None:
                st.diag(f" warning - unknown reloc type '{name}' in "
                        f".RELOCTYPE for machine {st.elf.machine}", set_error=False)
                continue
            want = 1 << i
            actual = mach['reloc_bytes'].get(rtype)
            if actual is not None and actual != want:
                st.diag(f" warning - .RELOCTYPE: '{name}' is a "
                        f"{actual * 8}-bit relocation type, but was given "
                        f"in the {want * 8}-bit position; ignored", set_error=False)
                continue
            st.elf.reloctype_override[want] = rtype
        return

    def org_processing(self, l1, l2):
        """`.org 番地[,p]` — ロケーションカウンタを設定する（`,p` は隙間を `.padding` で埋める）。

        -o / -E では後ろへ戻せない（GNU as と同じ。caxx.c の adir_org()）。
        """
        st = self.state
        st.error_undefined_label = False
        u, idx = self.expr_eval.expression_asm(l2, 0)
        fill = l2[idx:idx + 2].translate(_AUPPER) == ',P'
        if self._dir_trailing(".ORG", l2, idx + 2 if fill else idx):
            return
        if st.error_undefined_label or _undef(u):
            st.diag(" error - .ORG argument contains undefined label.", set_error=True)
            return
        try:
            u = int(u)
        except (OverflowError, ValueError):
            st.diag(" error - .ORG argument is non-finite or invalid.", set_error=True)
            return
        if u < 0:
            st.diag(f" error - .ORG address must be non-negative, got {u}.", set_error=True)
            return
        if (st.elf.objfile or st.expfile_elf) and u < st.pc:
            st.diag(f" error - .ORG moves the location counter backwards (from "
                    f"{st.pc} to {u}); an ELF object (-o, -E) cannot "
                    f"hold that.", set_error=True)
            return
        if fill and u > st.pc:
            count = u - st.pc
            if count > 1 << 28:
                st.diag(f" error - .ORG ,P fill count {count} exceeds maximum {1 << 28}.", set_error=True)
                return
            for i in range(count):
                self.binary_writer.outbin(i + st.pc, st.padding, listing=False)
        st.pc = u
        return


# マクロ層で落とす空白はスペースとタブだけ（caxx.c の m_ 系の関数と同じ。引数なしの strip() は使わない）。
_MACRO_MAX_DEPTH = 200
_MACRO_MAX_ITER = 1000000
_MACRO_MAX_LINES = 2000000
_MACRO_MAX_INCLUDE_DEPTH = 64

_MACRO_KEYWORDS = frozenset((
    'if', 'then', 'else', 'elif', 'while', 'def', 'return', 'set', 'local',
    'break', 'continue', 'error', 'warning', 'echo', 'include', 'undef',
))


class MacroError(Exception):
    """マクロ展開中のエラー。位置を含む文言を持つ。"""

    def __init__(self, msg):
        super().__init__(msg)
        self.msg = msg


class _MacroBreak(Exception):
    """`!break` を `!while` へ伝える。"""


class _MacroContinue(Exception):
    """`!continue` を `!while` へ伝える。"""


class _MacroReturn(Exception):
    """`!return` を呼び出し元へ伝える（値を持つ）。"""

    def __init__(self, value):
        super().__init__(value)
        self.value = value


class _MacroFunc:
    """`!def` で定義されたマクロ 1 個（引数名・既定値・本文・定義位置）。"""

    __slots__ = ('name', 'params', 'defaults', 'body', 'pos')

    def __init__(self, name, params, defaults, body, pos):
        self.name = name
        self.params = params
        self.defaults = defaults
        self.body = body
        self.pos = pos


def _sext_tick_at(s, i):
    """その位置の `'` が符号拡張演算子か（直後が数字か `(`）。"""
    j = StringUtils.skipspc(s, i + 1)
    return j < len(s) and (_ad(s[j]) or s[j] == '(')


def _fmt_pos(pos):
    """診断に出す「ファイル:行」。"""
    return f"{pos[0]}:{pos[1]}"


def _strip_comment(text, pat_mode=False):
    """マクロ行のコメントを落とす（ソースは `;`、パターンは `/*`。文字列の中は触らない）。"""
    quote = ''
    i = 0
    while i < len(text):
        c = text[i]
        if quote:
            if c == '\\':
                i += 2
                continue
            if c == quote:
                quote = ''
        elif c == '"' or (c == "'" and text.find("'", i + 1) >= 0):
            quote = c
        elif (c == '/' and text[i + 1:i + 2] == '*') if pat_mode else c == ';':
            return text[:i].rstrip(' \t')
        i += 1
    return text.rstrip(' \t')


class _ExprParser:
    """マクロ層の式（値は整数と文字列、演算子は C に倣う）を評価する再帰下降。

    本体の評価器とは `%` の符号（被除数の符号）と `'` の結合位置が違う。`@` `'` `*(x,y)` は
    本体と同じ実装を呼ぶ。suppress は短絡・三項で読み飛ばす側（診断を出さない）。
    """

    __slots__ = ('s', 'i', 'n', 'pp', 'pos', 'suppress')

    def __init__(self, text, pp, pos):
        self.s = text
        self.i = 0
        self.n = len(text)
        self.pp = pp
        self.pos = pos
        self.suppress = 0

    def err(self, msg):
        """現在位置を添えて MacroError にする。"""
        raise MacroError(f"{_fmt_pos(self.pos)}: macro expression: {msg} in {self.s!r}")

    def skip(self):
        """空白を飛ばす。"""
        self.i = StringUtils.skipspc(self.s, self.i)

    def peek(self, n=1):
        """先の文字を消費せずに見る。"""
        self.skip()
        return self.s[self.i:self.i + n]

    def eat(self, tok):
        """次がそのトークンなら消費して真（英字で終わるトークンは語の途中では当たらない）。"""
        self.skip()
        if not self.s.startswith(tok, self.i):
            return False
        if _aa(tok[-1]):
            j = self.i + len(tok)
            if j < self.n and (_aan(self.s[j]) or self.s[j] == '_'):
                return False
        self.i += len(tok)
        return True

    def expect(self, tok):
        """そのトークンを必ず消費する。"""
        if not self.eat(tok):
            self.err(f"expected {tok!r}")

    def at_end(self):
        """読み切ったか。"""
        self.skip()
        return self.i >= self.n

    def parse(self):
        """式を 1 個解析して値を返す。"""
        v = self.ternary()
        if not self.at_end():
            self.err(f"unexpected trailing text {self.s[self.i:]!r}")
        return v

    def skipped(self, fn):
        """fn を読み飛ばす側として評価する（診断を出さない）。"""
        self.suppress += 1
        try:
            return fn()
        finally:
            self.suppress -= 1

    def ternary(self):
        """`?:`（選ばれなかった側は読み飛ばす）。"""
        c = self.logic_or()
        if not self.eat('?'):
            return c
        if _truth(c):
            a = self.ternary()
            self.expect(':')
            self.skipped(self.ternary)
            return a
        self.skipped(self.ternary)
        self.expect(':')
        return self.ternary()

    def logic_or(self):
        """`||`（短絡）。"""
        v = self.logic_and()
        while self.eat('||'):
            if _truth(v):
                self.skipped(self.logic_and)
                v = 1
            else:
                v = 1 if _truth(self.logic_and()) else 0
        return v

    def logic_and(self):
        """`&&`（短絡）。"""
        v = self.sext()
        while self.eat('&&'):
            if not _truth(v):
                self.skipped(self.sext)
                v = 0
            else:
                v = 1 if _truth(self.sext()) else 0
        return v

    def sext(self):
        """`'` — 符号拡張。マクロ層ではビット演算より緩く `&&` よりきつい（C の優先順位に倣うため）。"""
        v = self.bit_or()
        while True:
            self.skip()
            if self.s[self.i:self.i + 1] != "'" or not _sext_tick_at(self.s, self.i):
                break
            self.i += 1
            t = self.bit_or()
            v, warn, go = op_sext(_as_int(self, v), _as_int(self, t))
            if warn and not self.suppress:
                self.pp.warn(f"{_fmt_pos(self.pos)}: {warn}")
            if not go:
                break
        return v

    def _bitop(self, sub, op, fn):
        """`|` `^` `&` の 1 段（`||` `&&` は食べない）。"""
        v = sub()
        while True:
            self.skip()
            if op != '^' and self.s.startswith(op + op, self.i):
                break
            if not self.eat(op):
                return v
            v = fn(_as_int(self, v), _as_int(self, sub()))
        return v

    def bit_or(self):
        return self._bitop(self.bit_xor, '|', int.__or__)

    def bit_xor(self):
        return self._bitop(self.bit_and, '^', int.__xor__)

    def bit_and(self):
        return self._bitop(self.equality, '&', int.__and__)

    def equality(self):
        """`==` `!=`。"""
        v = self.relational()
        while True:
            if self.eat('=='):
                v = 1 if _cmp_eq(v, self.relational()) else 0
            elif self.eat('!='):
                v = 0 if _cmp_eq(v, self.relational()) else 1
            else:
                return v

    def relational(self):
        """`<` `<=` `>` `>=`。"""
        v = self.shift()
        while True:
            self.skip()
            if self.eat('<='):
                v = 1 if _cmp_lt_eq(self, v, self.shift(), True) else 0
            elif self.eat('>='):
                v = 1 if _cmp_lt_eq(self, self.shift(), v, True) else 0
            elif self.eat('<'):
                v = 1 if _cmp_lt_eq(self, v, self.shift(), False) else 0
            elif self.eat('>'):
                v = 1 if _cmp_lt_eq(self, self.shift(), v, False) else 0
            else:
                return v

    def shift(self):
        """`<<` `>>`（シフト量は 0..4096）。"""
        v = self.additive()
        while True:
            op = '<<' if self.eat('<<') else '>>' if self.eat('>>') else None
            if op is None:
                return v
            r = _as_int(self, self.additive())
            if r < 0 or r > 4096:
                if not self.suppress:
                    self.err("shift count out of range")
                r = 0
            v = _as_int(self, v) << r if op == '<<' else _as_int(self, v) >> r

    def additive(self):
        """`+` `-`（どちらかが文字列なら `+` は連結）。"""
        v = self.multiplicative()
        while True:
            self.skip()
            c = self.s[self.i:self.i + 1]
            if c == '+':
                self.i += 1
                r = self.multiplicative()
                v = _mnorm(_as_str(v) + _as_str(r)) if isinstance(v, str) or isinstance(r, str) else v + r
            elif c == '-':
                self.i += 1
                v = _as_int(self, v) - _as_int(self, self.multiplicative())
            else:
                return v

    def multiplicative(self):
        """`*` `/` `%`（`/` `%` は C と同じゼロ方向の切り捨て。文字列 `*` 整数は繰り返し）。"""
        v = self.unary()
        while True:
            self.skip()
            c = self.s[self.i:self.i + 1]
            if c == '*':
                self.i += 1
                r = self.unary()
                if isinstance(v, str) and isinstance(r, int):
                    v = v * max(0, r)
                elif isinstance(v, int) and isinstance(r, str):
                    v = r * max(0, v)
                else:
                    v = _as_int(self, v) * _as_int(self, r)
            elif c in ('/', '%'):
                self.i += 1
                r = _as_int(self, self.unary())
                if r == 0:
                    if not self.suppress:
                        self.err("division by zero" if c == '/' else "modulo by zero")
                    v = 0
                else:
                    v = (_c_div if c == '/' else _c_mod)(_as_int(self, v), r)
            else:
                return v

    def unary(self):
        """単項 `!` `~` `-` `+` `@` と `*(x, n)`。"""
        self.skip()
        if self.eat('!'):
            return 0 if _truth(self.unary()) else 1
        if self.eat('~'):
            return ~_as_int(self, self.unary())
        if self.eat('-'):
            return -_as_int(self, self.unary())
        if self.eat('+'):
            return self.unary()
        if self.eat('@'):
            return op_msb(_as_int(self, self.unary()))
        if self.s.startswith('*(', self.i):
            self.i += 2
            x = self.ternary()
            self.expect(',')
            n = self.ternary()
            self.expect(')')
            v, err = op_byte(_as_int(self, x), _as_int(self, n))
            if err and not self.suppress:
                self.err(err)
            return v
        return self.primary()

    def primary(self):
        """項（数・文字列・名前・`(式)`・`$` `$$`・`defined(名前)`・関数呼び出し）。"""
        self.skip()
        if self.i >= len(self.s):
            self.err("unexpected end of expression")
        c = self.s[self.i]
        if c == '(':
            self.i += 1
            v = self.ternary()
            self.expect(')')
            return v
        if c == '"':
            return self.read_string('"')
        if c == "'":
            t = self.read_string("'")
            return _mb(t)[0] if len(_mb(t)) == 1 else t
        if c == '$':
            self.i += 2 if self.s[self.i + 1:self.i + 2] == '$' else 1
            return self.pp.loc_counter(self.pos)
        if _ad(c):
            return self.read_number()
        if c == '_' or _aa(c):
            name = self.read_ident()
            if name == 'defined':
                self.expect('(')
                inner = self.read_ident()
                self.expect(')')
                return 1 if self.pp.is_defined(inner) else 0
            if self.peek() == '(':
                self.i += 1
                args = []
                if self.peek() == ')':
                    self.i += 1
                else:
                    while True:
                        args.append(self.ternary())
                        if not self.eat(','):
                            self.expect(')')
                            break
                return 0 if self.suppress else self.pp.call_value(name, args, self.pos)
            return 0 if self.suppress else self.pp.lookup(name, self.pos)
        self.err(f"unexpected character {c!r}")

    def read_ident(self):
        """識別子を 1 個読む。"""
        self.skip()
        j = self.i
        while j < len(self.s) and (_aan(self.s[j]) or self.s[j] == '_'):
            j += 1
        if j == self.i:
            self.err("expected a name")
        name = self.s[self.i:j]
        self.i = j
        return name

    _NUM_PFX = {'x': (16, '0123456789abcdefABCDEF_'), 'b': (2, '01_'), 'o': (8, '01234567_')}

    def read_number(self):
        """整数リテラル（10 進・`0x`・`0b`・`0o`、`_` 可）を読む。"""
        s = self.s
        j = self.i
        pfx = self._NUM_PFX.get(s[j + 1:j + 2].translate(_ALOWER)) if s[j] == '0' else None
        if pfx:
            base, digits = pfx
            k = j + 2
            while k < len(s) and s[k] in digits:
                k += 1
            txt = s[j + 2:k]
        else:
            base = 10
            k = j
            while k < len(s) and (_ad(s[k]) or s[k] == '_'):
                k += 1
            txt = s[j:k]
        txt = txt.replace('_', '')
        if txt == '':
            self.err("malformed number")
        self.i = k
        try:
            return int(txt, base)
        except ValueError:
            self.err("malformed number")

    _STR_ESC = {'n': '\n', 't': '\t', 'r': '\r', '0': '\0', '\\': '\\', '"': '"', "'": "'"}

    def read_string(self, q):
        """文字列リテラルを読む（`'A'` は呼び出し側で 1 バイトなら文字コードにする）。"""
        s = self.s
        j = self.i + 1
        out = []
        while j < len(s):
            ch = s[j]
            if ch == '\\' and j + 1 < len(s):
                out.append(self._STR_ESC.get(s[j + 1], s[j + 1]))
                j += 2
                continue
            if ch == q:
                self.i = j + 1
                return ''.join(out)
            out.append(ch)
            j += 1
        self.err("unterminated string literal")


def _truth(v):
    """マクロ層での真偽（文字列は空でなければ真）。"""
    return v != '' if isinstance(v, str) else v != 0


def _as_int(p, v):
    """値を整数として要求する（読み飛ばし中は 0）。"""
    if isinstance(v, str):
        if getattr(p, 'suppress', 0):
            return 0
        p.err(f"expected an integer, got the string {v!r}")
    return v


def _as_str(v):
    """値を文字列として読む。"""
    return v if isinstance(v, str) else str(v)


def _echo_write(items):
    """`!echo` / `.echo` の出力を標準エラーへ書く（マクロ層とミニ言語で同じ体裁）。"""
    print(' '.join(_as_str(x) for x in items), file=sys.stderr)


_ECHO_CACHE = {}


def _echo_str_unescape(s):
    """`.echo` の文字列リテラルのエスケープを開く。返り値は (文字列, 誤りか None)。"""
    out = []
    k = 0
    n = len(s)
    while k < n:
        c = s[k]
        if c != '\\':
            out.append(c)
            k += 1
            continue
        if k + 1 >= n:
            return None, "dangling '\\' in a string"
        e = _MINI_ESC.get(s[k + 1])
        if e is None:
            return None, f"unknown escape '\\{s[k + 1]}' in a string"
        out.append(e)
        k += 2
    return ''.join(out), None


def _echo_items_parse(text):
    """`.echo(項目, ...)` の引数を [('s', 文字列) か ('e', 式)] に割る。返り値は (並び, 誤りか None)。"""
    n = len(text)
    i = StringUtils.skipspc(text, 0)
    if i >= n or text[i] != '(':
        return None, "needs '.echo(item, item, ...)'"
    i += 1
    start = i
    end = -1
    depth = 0
    instr = False
    while i < n:
        c = text[i]
        if instr:
            if c == '\\':
                i += 2
                continue
            if c == '"':
                instr = False
        elif c == '"':
            instr = True
        elif c in '([{':
            depth += 1
        elif c in ')]}':
            if depth == 0 and c == ')':
                end = i
                break
            if depth > 0:
                depth -= 1
        i += 1
    if end < 0:
        return None, "missing ')'"
    if text[end + 1:].strip(' \t'):
        return None, "unexpected text after '.echo(...)'"
    inner = text[start:end]

    parts = []
    buf = []
    depth = 0
    instr = False
    k = 0
    m = len(inner)
    while k < m:
        c = inner[k]
        if instr:
            buf.append(c)
            if c == '\\' and k + 1 < m:
                buf.append(inner[k + 1])
                k += 2
                continue
            if c == '"':
                instr = False
            k += 1
            continue
        if c == '"':
            instr = True
        elif c in '([{':
            depth += 1
        elif c in ')]}':
            if depth > 0:
                depth -= 1
        elif c == ',' and depth == 0:
            parts.append(''.join(buf))
            buf = []
            k += 1
            continue
        buf.append(c)
        k += 1
    parts.append(''.join(buf))
    if len(parts) == 1 and parts[0].strip(' \t') == '':
        return [], None

    items = []
    for p in parts:
        p = p.strip(' \t')
        if p == '':
            return None, "empty item in the argument list"
        if p[0] != '"':
            items.append(('e', p))
            continue
        j = 1
        while j < len(p) and p[j] != '"':
            j += 2 if p[j] == '\\' else 1
        if j >= len(p):
            return None, f"unterminated string: '{p}'"
        if j != len(p) - 1:
            return None, f"unexpected text after a string: '{p}'"
        sv, err = _echo_str_unescape(p[1:j])
        if err is not None:
            return None, err
        items.append(('s', sv))
    return items, None


def _echo_items_cached(text):
    """同じ `.echo` 行の解析結果を覚えて使い回す。"""
    ent = _ECHO_CACHE.get(text)
    if ent is None:
        ent = _echo_items_parse(text)
        if len(_ECHO_CACHE) >= 65536:
            _ECHO_CACHE.clear()
        _ECHO_CACHE[text] = ent
    return ent


def _cmp_eq(a, b):
    """`==` の比較（整数と文字列は等しくない。文字列はバイトで比べる）。"""
    if isinstance(a, str) != isinstance(b, str):
        return False
    return _mb(a) == _mb(b) if isinstance(a, str) else a == b


def _cmp_lt_eq(p, a, b, or_equal):
    """`<` と `<=` の比較（文字列と整数は比べられない）。"""
    if isinstance(a, str) != isinstance(b, str):
        if getattr(p, 'suppress', 0):
            return False
        p.err("cannot order a string against an integer")
    if isinstance(a, str):
        a, b = _mb(a), _mb(b)
    return (a <= b) if or_equal else (a < b)


def _c_div(a, b):
    """C と同じゼロ方向の切り捨て除算（`-7/2 == -3`）。"""
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def _c_mod(a, b):
    """C と同じ剰余（被除数の符号。`-7%3 == -1`）。"""
    return a - _c_div(a, b) * b


class MacroPreprocessor:
    """行指向のマクロ層（アセンブル前のソース間変換）。

    文は行頭の `!`（`!def` `!if` `!while` `!set` ...）、補間は `!{式}`（`!{式:04x}` は
    Python の書式指定）。ソース側は前回のリラクゼーション反復のラベル値・`$$` を読める
    （収束はリラクゼーションが強制する）。パターン側（pat_mode）にはラベルも `$$` も無い。
    数は多倍長（caxx.c は int64。食い違うのは 64bit を超えるときだけ）。
    """

    def __init__(self, state=None, pat_mode=False):
        self.state = state
        self.pat_mode = pat_mode
        self.reset()

    def reset(self):
        """状態をすべて初期化する。"""
        self.enabled = True
        self.had_error = False
        self._reported = set()
        self.reset_pass()

    def reset_pass(self):
        """1 パスぶんの状態を初期化する（定義・スコープ・出力）。"""
        self.funcs = {}
        self.declared = set()
        self.globals = {}
        self.scopes = [self.globals]
        self.out = []
        self.depth = 0
        self.uid = 0
        self.include_stack = []
        self._expand_key = None

    def scope(self):
        """現在のスコープ（変数の辞書）。"""
        return self.scopes[-1]

    def asm_label(self, name):
        """ラベルの値を引く。返り値は (種別, 値)。

        'val' 前回の反復の値がある / 'unk' 名前はあるが値がまだ無い / 'no' 無い（パターン側は常に）。
        """
        if self.pat_mode or self.state is None:
            return ('no', 0)
        values = self.state._macro_label_values
        if values is None:
            return ('unk', 0)
        if name in values:
            return ('val', values[name])
        if name in (self.state._macro_label_names or ()):
            return ('unk', 0)
        return ('no', 0)

    def loc_counter(self, pos):
        """`$` / `$$` の値（前回の反復で記録した行ごとの PC。パターン側ではエラー）。"""
        if self.pat_mode or self.state is None:
            raise MacroError(f"{_fmt_pos(pos)}: '$'/'$$' is not available in "
                             f"pattern-file macros (there is no location counter "
                             f"before the source is assembled)")
        lst = (self.state._macro_line_pcs or {}).get(self._expand_key)
        i = len(self.out)
        return lst[i] if lst and i < len(lst) else 0

    def lookup(self, name, pos):
        """名前を解決する。内側のスコープから外側へたどる。"""
        for sc in reversed(self.scopes):
            if name in sc:
                return sc[name]
        if name in self.funcs:
            raise MacroError(f"{_fmt_pos(pos)}: macro '{name}' used as a variable "
                             f"(call it as '{name}(...)')")
        kind, v = self.asm_label(name)
        if kind != 'no':
            return v
        raise MacroError(f"{_fmt_pos(pos)}: undefined macro variable '{name}'")

    def is_defined(self, name):
        """その名前が定義済みか。"""
        return (name in self.funcs or any(name in sc for sc in self.scopes)
                or self.asm_label(name)[0] == 'val')

    def assign(self, name, value):
        """`!set` の代入。内側から外側へ探し、無ければ現在のスコープに作る。"""
        for sc in reversed(self.scopes):
            if name in sc:
                sc[name] = value
                return
        self.scope()[name] = value

    def eval(self, text, pos):
        """マクロ式を 1 個評価する。"""
        text = text.strip(' \t')
        if text == '':
            raise MacroError(f"{_fmt_pos(pos)}: empty macro expression")
        return _ExprParser(text, self, pos).parse()

    def call_value(self, name, args, pos):
        """マクロを式として呼び、`!return` の値を得る。"""
        if name in _BUILTINS:
            return _BUILTINS[name](self, args, pos)
        if name not in self.funcs:
            raise MacroError(f"{_fmt_pos(pos)}: call to undefined macro '{name}'")
        mark = len(self.out)
        value = self.invoke(self.funcs[name], args, pos)
        if len(self.out) != mark:
            emitted = self.out[mark]
            del self.out[mark:]
            raise MacroError(f"{_fmt_pos(pos)}: macro '{name}' emits source text "
                             f"({emitted[0].strip(' \t')!r}) but was called from inside an "
                             f"expression, where there is nowhere to put it")
        return value

    def invoke(self, fn, args, pos):
        """マクロを 1 回展開する。引数を束縛し、新しいスコープで本文を走らせる。"""
        nreq = len(fn.params) - sum(1 for d in fn.defaults if d is not None)
        if len(args) > len(fn.params) or len(args) < nreq:
            raise MacroError(f"{_fmt_pos(pos)}: macro '{fn.name}' takes "
                             f"{nreq}..{len(fn.params)} argument(s), got {len(args)}")
        if self.depth >= _MACRO_MAX_DEPTH:
            raise MacroError(f"{_fmt_pos(pos)}: macro recursion deeper than "
                             f"{_MACRO_MAX_DEPTH} while expanding '{fn.name}'")

        local = {}
        self.scopes.append(local)
        try:
            for k, pname in enumerate(fn.params):
                if k < len(args):
                    local[pname] = args[k]
                else:
                    local[pname] = self.eval(fn.defaults[k], pos)
            self.uid += 1
            local['__id__'] = self.uid
            local['__name__'] = fn.name

            self.depth += 1
            try:
                self.exec_block(fn.body)
            except _MacroReturn as r:
                return r.value
            except (_MacroBreak, _MacroContinue):
                raise MacroError(f"{_fmt_pos(pos)}: '!break'/'!continue' outside a "
                                  f"'!while' loop in macro '{fn.name}'")
            finally:
                self.depth -= 1
            return 0
        finally:
            self.scopes.pop()

    def interpolate(self, text, pos):
        """行の中の `!{式}` を展開する。`\\!{` はリテラルな `!{`。"""
        if '!{' not in text:
            return text
        out = []
        i = 0
        n = len(text)
        while i < n:
            if text[i] == '\\' and text.startswith('!{', i + 1):
                out.append('!{')
                i += 3
                continue
            if not text.startswith('!{', i):
                out.append(text[i])
                i += 1
                continue
            j = i + 2
            depth = 1
            quote = ''
            while j < n:
                c = text[j]
                if quote:
                    if c == '\\':
                        j += 2
                        continue
                    if c == quote:
                        quote = ''
                elif c == "'" and _sext_tick_at(text, j):
                    pass
                elif c in '"\'':
                    quote = c
                elif c == '{':
                    depth += 1
                elif c == '}':
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if j >= n:
                raise MacroError(f"{_fmt_pos(pos)}: unterminated '!{{' in line")
            body = text[i + 2:j]
            out.append(self.format_value(body, pos))
            i = j + 1
        return ''.join(out)

    def format_value(self, body, pos):
        """`!{式:書式}` の書式指定（Python の書式ミニ言語。文面は caxx.c と同じ）を適用する。

        指定の前後の空白は落とすので `!{5: d}` は書けない。`!{0:c}` は NUL（caxx.c は空文字）。
        """
        spec = None
        quote = ''
        par = 0
        k = 0
        while k < len(body):
            c = body[k]
            if quote:
                if c == '\\':
                    k += 2
                    continue
                if c == quote:
                    quote = ''
                k += 1
                continue
            if c in '"\'':
                quote = c
            elif c in '([':
                par += 1
            elif c in ')]':
                par -= 1
            elif c == ':' and par == 0:
                if '?' in body[:k]:
                    k += 1
                    continue
                spec = body[k + 1:].strip(' \t')
                body = body[:k]
                break
            k += 1
        v = self.eval(body, pos)
        if spec:
            try:
                if isinstance(v, str) and spec[-1:] in ('d', 'x', 'X', 'o', 'b'):
                    raise ValueError
                return format(v, spec)
            except (ValueError, TypeError, OverflowError):
                raise MacroError(f"{_fmt_pos(pos)}: bad format spec ':{spec}' "
                                 f"for value {v!r}")
        return _as_str(v)

    @staticmethod
    def statement_word(text):
        """行頭の `!` 文のキーワードと残りを取り出す。"""
        t = text.lstrip(' \t')
        if not t.startswith('!') or t.startswith('!!'):
            return None, None
        j = 1
        while j < len(t) and (_aan(t[j]) or t[j] == '_'):
            j += 1
        if j == 1:
            return None, None
        return t[1:j], t[j:]

    def parse_block(self, lines, i, depth):
        """1 ブロックを構文木にする。入れ子の深さに上限がある。"""
        nodes = []
        n = len(lines)
        while i < n:
            text, fn, ln = lines[i]
            pos = (fn, ln)
            stripped = text.strip(' \t')

            if stripped.startswith('}') and depth > 0:
                return nodes, i

            word, rest = self.statement_word(_strip_comment(text, self.pat_mode))
            if word is None:
                nodes.append(('text', text, pos))
                i += 1
                continue

            lw = _alow(word)
            if lw not in _MACRO_KEYWORDS and word not in self.funcs \
                    and word not in self.declared and not self.looks_like_call(rest):
                nodes.append(('text', text, pos))
                i += 1
                continue

            if lw in ('if', 'while', 'def'):
                node, i = getattr(self, 'parse_' + lw)(lines, i, depth)
                nodes.append(node)
                continue
            if lw in ('else', 'elif', 'then'):
                raise MacroError(f"{_fmt_pos(pos)}: '!{word}' without a matching '!if'")
            nodes.append(self.parse_simple(lw, word, rest, pos))
            i += 1
        if depth > 0:
            fn, ln = (lines[-1][1], lines[-1][2]) if lines else ('?', 0)
            raise MacroError(f"{fn}:{ln}: unexpected end of file: a macro block "
                             f"opened with '{{' is never closed")
        return nodes, i

    @staticmethod
    def looks_like_call(rest):
        """行の残りがマクロ呼び出しの形か。"""
        return rest.strip(' \t').startswith('(')

    def parse_simple(self, lw, word, rest, pos):
        """単純文 1 個を解析する。"""
        r = rest.strip(' \t')
        if lw == 'set':
            if '=' not in rest:
                raise MacroError(f"{_fmt_pos(pos)}: '!set' needs 'name = expression'")
            name, expr = rest.split('=', 1)
            return ('set', name.strip(' \t'), expr, pos)
        if lw == 'local':
            if '=' in rest:
                name, expr = rest.split('=', 1)
                return ('local', name.strip(' \t'), expr, pos)
            return ('local', r, None, pos)
        if lw == 'return':
            return ('return', r or None, pos)
        if lw in ('break', 'continue'):
            return (lw, pos)
        if lw in ('undef', 'error', 'warning', 'echo', 'include'):
            return (lw, r, pos)
        return ('call', word, r, pos)

    def parse_header(self, text, kw, pos):
        """ブロック文のヘッダの中身（`!if` / `!elif` は `!then` の前まで）。開き `{` は行の最後に要る。"""
        body = text.strip(' \t')[len(kw) + 1:].rstrip(' \t')
        if not body.endswith('{'):
            raise MacroError(f"{_fmt_pos(pos)}: '!{kw}' header must end with '{{'")
        body = body[:-1]
        if kw in ('if', 'elif'):
            k = _alow(body).rfind('!then')
            if k < 0:
                raise MacroError(f"{_fmt_pos(pos)}: '!{kw}' needs '!then' before '{{'")
            body = body[:k]
        return body.strip(' \t')

    def parse_if(self, lines, i, depth):
        """`!if` / `!elif` / `!else` の連なりを解析する。"""
        text, fn, ln = lines[i]
        pos = (fn, ln)
        cond = self.parse_header(_strip_comment(text, self.pat_mode), 'if', pos)
        arms = []
        else_body = None
        while True:
            body, i = self.parse_block(lines, i + 1, depth + 1)
            arms.append((cond, body))
            if i >= len(lines):
                raise MacroError(f"{_fmt_pos(pos)}: '!if' block is never closed with '}}'")
            close, cfn, cln = lines[i]
            cpos = (cfn, cln)
            tail = _strip_comment(close, self.pat_mode).strip(' \t')[1:].strip(' \t')
            if tail == '' or tail.startswith(';'):
                return ('if', arms, else_body, pos), i + 1
            w, rest = self.statement_word(tail)
            if w is None:
                raise MacroError(f"{_fmt_pos(cpos)}: unexpected text after '}}': {tail!r}")
            if _alow(w) == 'elif':
                cond = self.parse_header(tail, 'elif', cpos)
                continue
            if _alow(w) == 'else':
                r = rest.strip(' \t')
                if r.startswith('!if'):
                    cond = self.parse_header(r, 'if', cpos)
                    continue
                if not r.startswith('{'):
                    raise MacroError(f"{_fmt_pos(cpos)}: '!else' must be followed by '{{'")
                else_body, i = self.parse_block(lines, i + 1, depth + 1)
                if i >= len(lines):
                    raise MacroError(f"{_fmt_pos(cpos)}: '!else' block is never closed")
                self._check_trailer(lines, i)
                return ('if', arms, else_body, pos), i + 1
            raise MacroError(f"{_fmt_pos(cpos)}: unexpected '!{w}' after '}}'")

    def _check_trailer(self, lines, i):
        """ブロックを閉じる `}` の後ろに余計な文字があればエラー。"""
        trailer = _strip_comment(lines[i][0], self.pat_mode).strip(' \t')[1:].strip(' \t')
        if trailer and not trailer.startswith(';'):
            raise MacroError(f"{lines[i][1]}:{lines[i][2]}: unexpected text after "
                             f"'}}': {trailer!r}")

    def parse_while(self, lines, i, depth):
        """`!while` を解析する。"""
        text, fn, ln = lines[i]
        pos = (fn, ln)
        cond = self.parse_header(_strip_comment(text, self.pat_mode), 'while', pos)
        body, i = self.parse_block(lines, i + 1, depth + 1)
        if i >= len(lines):
            raise MacroError(f"{_fmt_pos(pos)}: '!while' block is never closed with '}}'")
        self._check_trailer(lines, i)
        return ('while', cond, body, pos), i + 1

    def parse_def(self, lines, i, depth):
        """`!def 名前(p1, p2=既定値, ...) {` を解析する。"""
        text, fn, ln = lines[i]
        pos = (fn, ln)
        t = _strip_comment(text, self.pat_mode).strip(' \t')[4:].strip(' \t')
        if not t.rstrip(' \t').endswith('{'):
            raise MacroError(f"{_fmt_pos(pos)}: '!def' header must end with '{{'")
        t = t.rstrip(' \t')[:-1].strip(' \t')
        if '(' not in t or not t.endswith(')'):
            raise MacroError(f"{_fmt_pos(pos)}: '!def' needs 'name(p1, p2, ...)'")
        name, plist = t.split('(', 1)
        name = name.strip(' \t')
        plist = plist[:-1].strip(' \t')
        if not name or not (_aa(name[0]) or name[0] == '_') \
                or not all(_aan(c) or c == '_' for c in name):
            raise MacroError(f"{_fmt_pos(pos)}: bad macro name {name!r}")
        if _alow(name) in _MACRO_KEYWORDS or name in _BUILTINS:
            raise MacroError(f"{_fmt_pos(pos)}: '{name}' is a reserved macro name")
        params, defaults = [], []
        if plist:
            for p in plist.split(','):
                p = p.strip(' \t')
                if '=' in p:
                    pn, dv = p.split('=', 1)
                    params.append(pn.strip(' \t'))
                    defaults.append(dv.strip(' \t'))
                else:
                    params.append(p)
                    defaults.append(None)
                if not params[-1] or not (_aa(params[-1][0]) or params[-1][0] == '_'):
                    raise MacroError(f"{_fmt_pos(pos)}: bad parameter name "
                                     f"{params[-1]!r} in '!def {name}'")
        seen = None
        for k, p in enumerate(params):
            if defaults[k] is None and seen:
                raise MacroError(f"{_fmt_pos(pos)}: parameter '{p}' without a default "
                                 f"follows '{seen}' which has one")
            if defaults[k] is not None:
                seen = p

        self.declared.add(name)
        body, i = self.parse_block(lines, i + 1, depth + 1)
        if i >= len(lines):
            raise MacroError(f"{_fmt_pos(pos)}: '!def {name}' block is never closed")
        self._check_trailer(lines, i)
        return ('def', _MacroFunc(name, params, defaults, body, pos), pos), i + 1

    def emit(self, text, pos):
        """展開結果の 1 行を出力に積む。"""
        if len(self.out) >= _MACRO_MAX_LINES:
            raise MacroError(f"{_fmt_pos(pos)}: macro expansion produced more than "
                             f"{_MACRO_MAX_LINES} lines; assuming a runaway macro")
        self.out.append((text, pos[0], pos[1]))

    def exec_block(self, nodes):
        """文の並びを順に実行する。"""
        for node in nodes:
            self.exec_node(node)

    def exec_node(self, node):
        """文 1 個を実行する。"""
        kind = node[0]

        if kind == 'text':
            _, text, pos = node
            self.emit(self.interpolate(text, pos), pos)
            return

        if kind == 'if':
            _, arms, else_body, _pos = node
            for cond, body in arms:
                if _truth(self.eval(cond, _pos)):
                    self.exec_block(body)
                    return
            if else_body is not None:
                self.exec_block(else_body)
            return

        if kind == 'while':
            _, cond, body, pos = node
            count = 0
            while _truth(self.eval(cond, pos)):
                count += 1
                if count > _MACRO_MAX_ITER:
                    raise MacroError(f"{_fmt_pos(pos)}: '!while' ran more than "
                                     f"{_MACRO_MAX_ITER} iterations; assuming it "
                                     f"never terminates")
                try:
                    self.exec_block(body)
                except _MacroContinue:
                    continue
                except _MacroBreak:
                    break
            return

        if kind == 'def':
            _, fn, pos = node
            prev = self.funcs.get(fn.name)
            if prev is not None and prev.body and prev.pos != fn.pos:
                self.warn(f"{_fmt_pos(pos)}: macro '{fn.name}' redefined "
                          f"(previous definition at {_fmt_pos(prev.pos)})")
            self.funcs[fn.name] = fn
            return

        if kind == 'set':
            _, name, expr, pos = node
            self.assign(name, self.eval(expr, pos))
            return

        if kind == 'local':
            _, name, expr, pos = node
            self.scope()[name] = self.eval(expr, pos) if expr is not None else 0
            return

        if kind == 'undef':
            _, name, pos = node
            self.funcs.pop(name, None)
            for sc in reversed(self.scopes):
                if name in sc:
                    del sc[name]
                    break
            return

        if kind == 'call':
            _, name, argtext, pos = node
            if name not in self.funcs:
                raise MacroError(f"{_fmt_pos(pos)}: call to undefined macro '{name}'")
            args = self.parse_args(argtext, pos)
            self.invoke(self.funcs[name], args, pos)
            return

        if kind == 'return':
            _, expr, pos = node
            raise _MacroReturn(self.eval(expr, pos) if expr else 0)

        if kind == 'break':
            raise _MacroBreak()

        if kind == 'continue':
            raise _MacroContinue()

        if kind == 'error':
            _, expr, pos = node
            raise MacroError(f"{_fmt_pos(pos)}: {_as_str(self.eval(expr, pos))}")

        if kind == 'warning':
            _, expr, pos = node
            self.warn(f"{_fmt_pos(pos)}: {_as_str(self.eval(expr, pos))}")
            return

        if kind == 'echo':
            _, expr, pos = node
            if self.state is None or self.state.relax.pas != 1:
                _echo_write([self.eval(expr, pos)])
            else:
                self.eval(expr, pos)
            return

        if kind == 'include':
            _, expr, pos = node
            self.do_include(self.eval(expr, pos), pos)
            return

        raise MacroError(f"internal: unknown macro node {kind!r}")

    def parse_args(self, argtext, pos):
        """マクロ呼び出しの引数を解析する。"""
        t = argtext.strip(' \t')
        if t.startswith(';') or t == '':
            return []
        if not t.startswith('('):
            raise MacroError(f"{_fmt_pos(pos)}: macro call needs parentheses")
        p = _ExprParser(t, self, pos)
        p.expect('(')
        args = []
        if p.peek() == ')':
            p.i += 1
        else:
            while True:
                args.append(p.ternary())
                if not p.eat(','):
                    p.expect(')')
                    break
        rest = p.s[p.i:].strip(' \t')
        if rest and not rest.startswith(';'):
            raise MacroError(f"{_fmt_pos(pos)}: unexpected text after macro call: "
                             f"{rest!r}")
        return args

    def do_include(self, name, pos):
        """`!include` — 展開時にテキストを取り込む。"""
        if not isinstance(name, str):
            raise MacroError(f"{_fmt_pos(pos)}: '!include' needs a file name string")
        path = name
        if not os.path.isabs(path):
            base = os.path.dirname(pos[0]) if pos[0] else ''
            if base:
                path = os.path.join(base, path)
        try:
            real = os.path.abspath(path)
        except OSError:
            real = path
        if real in self.include_stack:
            raise MacroError(f"{_fmt_pos(pos)}: circular '!include' of {name!r}")
        if len(self.include_stack) >= _MACRO_MAX_INCLUDE_DEPTH:
            raise MacroError(f"{_fmt_pos(pos)}: '!include' nested deeper than "
                             f"{_MACRO_MAX_INCLUDE_DEPTH}")
        try:
            with open(path, 'rt', encoding='utf-8', errors='surrogateescape') as f:
                raw = f.readlines()
        except OSError as e:
            raise MacroError(f"{_fmt_pos(pos)}: cannot '!include' {name!r}: {e}")
        # 行末の `\` の継続もソースと同じにつなぐ（caxx.c の m_read_lines()）。
        raw = StringUtils.join_backslash_continuations(raw)
        lines = [(t.rstrip('\r\n'), path, k + 1) for k, t in enumerate(raw)]
        self.include_stack.append(real)
        try:
            nodes, _ = self.parse_block(lines, 0, 0)
            self.exec_block(nodes)
        finally:
            self.include_stack.pop()

    def warn(self, msg):
        """`!warning` の出力。"""
        if msg in self._reported:
            return
        self._reported.add(msg)
        diag(f" warning - {msg}", set_error=False, force=True)

    def fail(self, msg):
        """マクロ展開を失敗として記録する。"""
        if msg not in self._reported:
            self._reported.add(msg)
            diag(f" error - {msg}", set_error=False, force=True)
        self.had_error = True
        if self.state is not None:
            self.state.had_error = True

    def contains_macros(self, raw):
        """ソース側に展開すべきものがあるか（軽い前判定）。"""
        return any('!' in t or t.lstrip(' \t').startswith('}') for t in raw)

    @staticmethod
    def has_interpolation(t):
        """その行に `!{...}` の補間があるか。"""
        i = t.find('!{')
        while i >= 0:
            if i == 0 or t[i - 1] != '\\':
                return True
            i = t.find('!{', i + 2)
        return False

    def has_macro_constructs(self, raw):
        """パターン側に展開すべきものがあるか（軽い前判定）。"""
        for t in raw:
            s = t.lstrip(' \t')
            if s.startswith('}'):
                return True
            if self.has_interpolation(t):
                return True
            word, rest = self.statement_word(s)
            if word is None:
                continue
            if _alow(word) in _MACRO_KEYWORDS or word in self.funcs \
                    or word in self.declared or self.looks_like_call(rest):
                return True
        return False

    def expand(self, raw, filename):
        """行の並びをマクロ展開して [(行, ファイル, 行番号)] を返す。

        展開すべきものが無ければ解析せずにそのまま返す（マクロを使わない場合の速さ）。
        """
        lines = [(t.rstrip('\r\n'), filename, k + 1) for k, t in enumerate(raw)]
        if not self.enabled:
            return lines
        texts = [t for t, _, _ in lines]
        engaged = (self.has_macro_constructs(texts) if self.pat_mode
                   else self.contains_macros(texts))
        if not engaged:
            return lines
        if self.had_error:
            return []
        saved_out = self.out
        saved_expand_key = self._expand_key
        self._expand_key = filename
        self.out = []
        saved_reclimit = sys.getrecursionlimit()
        need = _MACRO_MAX_DEPTH * 40 + 1000
        if saved_reclimit < need:
            sys.setrecursionlimit(need)
        try:
            nodes, _ = self.parse_block(lines, 0, 0)
            self.exec_block(nodes)
            result = self.out
        except MacroError as e:
            self.fail(e.msg)
            result = []
        except _MacroReturn:
            self.fail(f"{filename}: '!return' outside a macro definition")
            result = []
        except (_MacroBreak, _MacroContinue):
            self.fail(f"{filename}: '!break'/'!continue' outside a '!while' loop")
            result = []
        except RecursionError:
            self.fail(f"{filename}: macro expansion recursed too deeply")
            result = []
        finally:
            sys.setrecursionlimit(saved_reclimit)
            self.out = saved_out
            self._expand_key = saved_expand_key
        return result


def _bi_check(pp, args, pos, name, lo, hi=None):
    """組み込み関数の引数の数を検査する。"""
    hi = lo if hi is None else hi
    if not (lo <= len(args) <= hi):
        raise MacroError(f"{_fmt_pos(pos)}: {name}() takes {lo}..{hi} argument(s), "
                         f"got {len(args)}")


def _bi_len(pp, a, pos):
    """`len(s)` — 文字列の長さ。"""
    _bi_check(pp, a, pos, 'len', 1)
    return len(_mb(a[0])) if isinstance(a[0], str) else len(str(a[0]))


def _bi_hex(pp, a, pos):
    """`hex(n)` — 16 進表記。"""
    _bi_check(pp, a, pos, 'hex', 1, 2)
    v = a[0]
    if isinstance(v, str):
        raise MacroError(f"{_fmt_pos(pos)}: hex() needs an integer")
    width = a[1] if len(a) > 1 else 0
    if not isinstance(width, int):
        raise MacroError(f"{_fmt_pos(pos)}: hex() width must be an integer")
    return ('-' if v < 0 else '') + format(abs(v), 'x').rjust(width, '0')


def _bi_str(pp, a, pos):
    """`str(v)` — 文字列化。"""
    _bi_check(pp, a, pos, 'str', 1)
    return _as_str(a[0])


def _bi_int(pp, a, pos):
    """`int(v)` — 整数化。"""
    _bi_check(pp, a, pos, 'int', 1, 2)
    if isinstance(a[0], int):
        return a[0]
    base = a[1] if len(a) > 1 else 0
    if not isinstance(base, int):
        raise MacroError(f"{_fmt_pos(pos)}: int() base must be an integer")
    # ASCII だけを数として読む（caxx.c の m_py_int() と同じ受理範囲）。
    if not a[0].isascii():
        raise MacroError(f"{_fmt_pos(pos)}: int({a[0]!r}) is not a number")
    try:
        return int(a[0].strip(), base)
    except ValueError:
        raise MacroError(f"{_fmt_pos(pos)}: int({a[0]!r}) is not a number")


def _bi_case(pp, a, pos, name):
    """`upper(s)` / `lower(s)`（バイト単位、ASCII だけ）。"""
    _bi_check(pp, a, pos, name, 1)
    b = _mb(_as_str(a[0]))
    return _mt(b.upper() if name == 'upper' else b.lower())


def _bi_substr(pp, a, pos):
    """`substr(s, start[, len])`（バイト単位、範囲は切り詰める）。"""
    _bi_check(pp, a, pos, 'substr', 2, 3)
    s = _mb(_as_str(a[0]))
    start = a[1]
    if not isinstance(start, int):
        raise MacroError(f"{_fmt_pos(pos)}: substr() index must be an integer")
    ln = len(s)
    start = min(max(start, 0), ln)
    if len(a) > 2:
        if not isinstance(a[2], int):
            raise MacroError(f"{_fmt_pos(pos)}: substr() length must be an integer")
        cnt = a[2]
    else:
        cnt = ln - start
    cnt = min(max(cnt, 0), ln - start)
    return _mt(s[start:start + cnt])


def _bi_abs(pp, a, pos):
    """`abs(n)`。"""
    _bi_check(pp, a, pos, 'abs', 1)
    if isinstance(a[0], str):
        raise MacroError(f"{_fmt_pos(pos)}: abs() needs an integer")
    return abs(a[0])


def _bi_minmax(pp, a, pos, name):
    """`min(...)` / `max(...)`（同じ値なら先のもの）。"""
    _bi_check(pp, a, pos, name, 1, 64)
    p = _ExprParser('', pp, pos)
    best = a[0]
    for v in a[1:]:
        lt = _cmp_lt_eq(p, v, best, False)
        if lt if name == 'min' else (not lt and not _cmp_eq(v, best)):
            best = v
    return best


def _bi_uid(pp, a, pos):
    """`uid()` — 展開ごとに違う番号（生成したラベル名の衝突を避ける）。"""
    _bi_check(pp, a, pos, 'uid', 0)
    pp.uid += 1
    return pp.uid


def _bi_label(pp, a, pos):
    """`label(name)` — ラベルの値（前回の反復の値）。"""
    _bi_check(pp, a, pos, 'label', 1)
    name = a[0]
    if not isinstance(name, str):
        raise MacroError(f"{_fmt_pos(pos)}: label() needs a string")
    kind, v = pp.asm_label(name)
    if kind == 'no':
        raise MacroError(f"{_fmt_pos(pos)}: no such label or .equ: '{name}'")
    return v


_BUILTINS = {
    'len': _bi_len, 'hex': _bi_hex, 'str': _bi_str, 'int': _bi_int,
    'upper': lambda pp, a, pos: _bi_case(pp, a, pos, 'upper'),
    'lower': lambda pp, a, pos: _bi_case(pp, a, pos, 'lower'),
    'substr': _bi_substr, 'abs': _bi_abs,
    'min': lambda pp, a, pos: _bi_minmax(pp, a, pos, 'min'),
    'max': lambda pp, a, pos: _bi_minmax(pp, a, pos, 'max'),
    'uid': _bi_uid, 'label': _bi_label,
}


def _ref_groups(refs, breaks=frozenset()):
    """ラベル参照 (名前, 値, ワード位置) を、同じラベルが続くワードごとに (名前, 値, 頭の位置, ワード数) へ束ねる。

    同じ（ラベル, 位置）は最初の 1 つだけ。違うラベルが重なるワードは捨てる。breaks の位置では必ず切る。
    """
    at = {}
    for nm, v, w in sorted(refs, key=lambda r: r[2]):
        at.setdefault(w, {}).setdefault(nm, v)
    groups = []
    for w, d in at.items():
        if len(d) != 1:
            continue
        (nm, v), = d.items()
        g = groups[-1] if groups else None
        if g and g[0] == nm and g[2] + g[3] == w and w not in breaks:
            g[3] += 1
        else:
            groups.append([nm, v, w, 1])
    return groups


class _LineRelocs:
    """1 行のワード列 objl に、照合中に見えたラベル参照からリロケーションを付ける（-o のパス2）。

    参照を（ラベル, 位置）で束ね、ラベル差（`('d', 位置)` のヒント）→ `.reloc` の型の欄 →
    `.reloctype` と幅の推測 の順に型を決めて state.elf.relocations に積む。RELA では欄を 0 にする。
    caxx.c の lineassemble() の同じ部分と同じ規則である。Assembler._line_relocations() が行ごとに作る。
    """

    def __init__(self, asm, objl):
        st = asm.state
        self.asm = asm
        self.st = st
        self.objl = objl
        self.bpw = max(1, (st.bts + 7) // 8)
        self.sec = st.current_section
        self.completed_words = 0
        self.entry_pc = 0
        if self.sec in st.sections:
            self.completed_words, self.entry_pc = st.sections[self.sec][1:3]
        self.mach = elf_machine_table(st)
        self.rmap = {**self.mach['width_guess'], **st.elf.reloctype_override}
        self.pc_rel = self.mach['pc_rel']
        # 加数の単位（byte ならワードのバイト数を掛ける）。
        self.scale = 1 if self.mach['unit'] == 'word' else self.bpw
        self.bts = st.bts
        self.wm = (1 << self.bts) - 1
        self.little = st.endian == 'little'
        # 束の中のリロケーションの位置の決め方（VLIWProcessor._vbundle()。ふつうの行は None）。
        self.vb = st.elf.vliw_bundle
        self.is_rela = self.mach['is_rela']

    def run(self):
        """参照を束ねて 1 群ずつ処理する。"""
        st = self.st
        for group in _ref_groups([r for r in st.elf.label_refs_seen if r[2] >= 0], st._elf_field_breaks):
            self._group(*group)
        # 入れ子のバンドルの語の中の型の欄（_SubRelocs が積んだ順）。
        for widx, lname, rtype, addend, fdecl, nbytes, pair, nest in st.elf.sub_fields:
            self._field(lname, widx, rtype, addend, fdecl[0], pair, fdecl, nbytes, nest)

    # -- 欄の読み書き --
    def _wsh(self, k, nw):
        """欄の k 番目のワードの、欄の値の中でのシフト量（バイト順に従う）。"""
        return self.bts * k if self.little else self.bts * (nw - 1 - k)

    def _field_raw(self, first, nwords):
        """欄のワード列を 1 つの整数に読み、符号を付ける。"""
        rv = _w2i(self.objl[first:first + nwords], nwords, self.bts, self.little)
        fb = nwords * self.bts
        if fb > 0 and rv >= (1 << (fb - 1)):
            rv -= (1 << fb)
        return rv

    def _zero(self, first, nwords):
        """RELA では加数を項目が持つので欄は 0 で出す（GNU as と llvm-mc の形）。"""
        objl = self.objl
        for k in range(nwords):
            if first + k < len(objl):
                objl[first + k] = 0

    def _clear_mask(self, w, nw, mask):
        """命令欄のマスクのビットだけを消す。"""
        objl = self.objl
        for k in range(nw):
            objl[w + k] = int(objl[w + k]) & ~((mask >> self._wsh(k, nw)) & self.wm) & self.wm

    def _vdelta(self, w, quiet=False):
        """出力ワード w の欄のリロケーションの位置の、行（束）の頭からのバイト（caxx.c の vb_delta()）。

        束の中では `reloc=` の決め方（_VBundle）で、`word` は欄の本当のワード位置、式はスロットの値。
        `word` でスロットがバンドルのワードにそろわなければ診断を出して（quiet なら出さずに）ワード位置のまま。
        """
        vb = self.vb
        if vb is None:
            return w * self.bpw
        k = vb.slot_of(w)
        if not vb.word:
            return vb.deltas[k]
        b = vb.wmap(k, self.bts, self.little)
        if b is None:
            if not quiet:
                self.st.diag(f" error - .vliw reloc: slot {k} of the bundle does not lie on whole words, "
                             f"so 'word' cannot place a relocation in it.", set_error=True)
            return w * self.bpw
        return (b + w - vb.offs[k]) * self.bpw

    def _sec_off(self, w):
        """出力ワード w の欄のリロケーションのセクションの中のバイト位置（束の中は _vdelta()）。"""
        return (self.completed_words + (self.st.pc - self.entry_pc)) * self.bpw + self._vdelta(w)

    def _pcw(self, w):
        """出力ワード w の欄の PC 相対の基点（リンカが引く位置）の、行（束）の頭からのワード数。

        ふつうの行と `reloc=` の PC の基点 offset はリロケーションの位置（バイトはワードに切り捨て）、
        bundle は束の頭で 0。
        """
        vb = self.vb
        if vb is not None and not vb.pcoff:
            return 0
        return self._vdelta(w, True) // self.bpw

    def _word_off(self, w):
        """出力ワード w のセクションの中のワード位置。"""
        return self.completed_words + (self.st.pc + w - self.entry_pc)

    def _put(self, off, sym, rtype, addend, nbytes, fmask=0, w=None, wmask=None):
        """リロケーションを 1 つ積む。

        w は欄の（最初の）ワード位置。束の中なら `reloc=` の関数で型を (型, スロットの番号) から選び、
        位置が式の束の REL では、wmask（欄の窓の中のマスク）があれば書き戻しの在りか（_Nest）を持たせる
        （fmask が _Nest なら、その入れ子の語をスロットの中に置いたもの）。caxx.c の elf_put_reloc() と同じ。
        """
        vb = self.vb
        if vb is not None and w is not None:
            k = vb.slot_of(w)
            if vb.fn:
                r = self.asm._elf_call_func('.vliw reloc', vb.fn, [rtype, k])
                if r is not None:
                    rtype = r
            if wmask is not None and not vb.word and not self.is_rela:
                n = self._rel_nest(k, w, nbytes, wmask, fmask if isinstance(fmask, _Nest) else None)
                if n is not None:
                    fmask = n
        self.st.elf.relocations.append((self.sec, off, sym, rtype, addend, nbytes, fmask))

    def _rel_nest(self, k, w, nbytes, wmask, sub):
        """位置が式の束の REL の書き戻しの在りか: バンドルの値のスロット k の命令の中の、ワード位置 w から
        nbytes バイトの欄（マスク wmask）。sub は入れ子の語の欄（w が語の頭）。いちばん外の段の位置は
        リロケーションの位置から束の頭までのバイト。欄がスロットをはみ出せば診断を出して None。
        """
        vb = self.vb
        d = w - vb.offs[k]
        lv0 = (vb.masks[k], vb.widths[k], vb.nb, vb.deltas[k])
        nw = sub.levels[0][2] if sub is not None else max(1, nbytes // self.bpw)
        if d < 0 or d + nw > vb.sizes[k]:
            self.st.diag(f" error - .vliw reloc: a relocated field crosses slot {k} of the bundle, so REL "
                         f"cannot write its addend back.", set_error=True)
            return None
        if sub is not None:
            l0 = sub.levels[0]
            return _Nest((lv0, (l0[0], l0[1], l0[2], d)) + sub.levels[1:], sub.d0, sub.iw, sub.mask)
        return _Nest((lv0,), d, nw, wmask)

    # -- ラベルの性質 --
    def _local_here(self, nm):
        """同じセクションの局所ラベル（外部・.equ・.global・.weak でない）か。"""
        st = self.st
        le = st.labels.get(nm)
        return (le is not None and not le[3] and not le[2] and le[1] and le[1] == self.sec
                and nm not in st.decl_binds)

    def _src_type(self, le, nm, nbytes):
        """参照の型（文の `名前@型名` かラベルの型。幅が合うときだけ。型を書かない .extern は除く）。"""
        src = _ref_rtype(self.st, nm, le)
        if src is not None and not _ref_untyped(self.st, nm):
            ex = self.mach['reloc_bytes'].get(src)
            if ex is None or ex == nbytes:
                return src
        return None

    def _no_pcrel_type(self, num_bytes, lname):
        """PC 相対の型が無いときの -d の知らせ。"""
        if self.st.debug:
            self.st.diag(
                f" warning - no PC-relative relocation type for a "
                f"{num_bytes}-byte reference to '{lname}'; relocation "
                f"omitted.", set_error=False)

    # -- 1 群の処理 --
    def _group(self, lname, abs_w, first_widx, num_words):
        st = self.st
        num_bytes = num_words * self.bpw
        _dinfo = st.elf.insn_reloc_hint.get(('d', first_widx))
        if _dinfo is not None:
            self._diff(_dinfo, abs_w, first_widx, num_words, num_bytes)
            return

        _hint = st.elf.insn_reloc_hint.get(first_widx)
        lentry = st.labels.get(lname)
        _src_rtype = _ref_rtype(st, lname, lentry)
        _forced_rtype = None
        if _hint is not None:
            _hint_rtype, _hint_addend, _hint_fmask, _hint_pair = _hint
            if _src_rtype is not None and not _ref_untyped(st, lname):
                _hint_rtype = _src_rtype
            _fdecl = insn_reloc_field_decl(st, _hint_rtype)
            # `.reloc` の第 4 欄があれば、その行の欄のマスクはそれ。
            if _fdecl is not None and _hint_fmask:
                _fdecl = (_hint_fmask,) + tuple(_fdecl[1:])
            if _fdecl is None:
                _forced_rtype = _hint_rtype
            else:
                self._field(lname, first_widx, _hint_rtype, _hint_addend, _hint_fmask,
                            _hint_pair, _fdecl)
                return
        self._guess(lname, abs_w, first_widx, num_words, num_bytes, _forced_rtype, _src_rtype)

    def _put_pcrel(self, lname, first_widx, num_words, addend):
        """ラベルのデータの欄を PC 相対にする（加数はワード数）。型は参照の型か、その幅の PC 相対の型。

        どちらでもその幅の `diff=` があれば対にし、引く項はこの欄のアンカー（llvm-mc が RISC-V の
        `.quad ext-.` に付ける形）。
        """
        mach = self.mach
        num_bytes = num_words * self.bpw
        rtype = self._src_type(self.st.labels.get(lname), lname, num_bytes)
        pair = mach['diff'].get(num_bytes) if rtype is None else None
        if pair is not None:
            rtype = pair[0]
        elif rtype is None:
            rtype = _reloc_data_pcrel(mach, num_bytes)
            if rtype is None:
                self._no_pcrel_type(num_bytes, lname)
                return
        if self.is_rela:
            self._zero(first_widx, num_words)
        off = self._sec_off(first_widx)
        self._put(off, lname, rtype, addend * self.scale, num_bytes, w=first_widx,
                  wmask=(1 << (num_words * self.bts)) - 1)
        if pair is not None:
            self._put(off, _elf_anchor_at(self.st, self.sec, off), pair[1], 0, num_bytes, w=first_widx)

    def _diff_from_pc(self, terms, cst, first_widx, num_words):
        """「ラベル − `$$`」（`pcguess=1`）を片付けて真。同じセクションのラベルなら欄の値のまま、
        違えば PC 相対で加数は定数部（caxx.c の lineassemble() と同じ）。
        """
        plus = next((n for sg, n in terms if sg > 0), None)
        if len(terms) != 2 or plus is None or (-1, '$$') not in terms:
            return False
        le = self.st.labels.get(plus)
        if le is None or le[3] or le[1] != self.sec:
            self._put_pcrel(plus, first_widx, num_words, cst)
        return True

    def _diff_to_here(self, terms, cst, first_widx, num_words):
        """`pcguess=1` でその幅の `diff=` が無いときの、型の無い「ラベル − いまのセクションのラベル」は、
        その位置からの PC 相対（GNU as と llvm-mc の形）。加数は定数部に「欄の位置 − 引くラベルの位置」を
        足したもの（caxx.c の lineassemble() と同じ）。片付けたら真。
        """
        plus = next((n for sg, n in terms if sg > 0), None)
        minus = next((n for sg, n in terms if sg < 0), None)
        le = self.st.labels.get(minus) if minus is not None else None
        if (not self.mach['pcrel_guess'] or len(terms) != 2 or plus is None or le is None or le[3]
                or not le[1] or le[1] != self.sec
                or self.mach['diff'].get(num_words * self.bpw) is not None):
            return False
        at = self.asm.label_manager._section_relative_offset(self.sec, int(le[0]))
        if at is None:
            return False
        # 加数の基点はリンカが引く位置（束の中は `reloc=` の PC の基点）。
        self._put_pcrel(plus, first_widx, num_words, cst + self._word_off(0) + self._pcw(first_widx) - at)
        return True

    def _diff(self, dinfo, abs_w, first_widx, num_words, num_bytes):
        """ラベル差（ラベルの 1 次結合）。足す項には足す型、引く項には引く型を同じ位置に。

        定数部は最初の足す項（無ければ最初の引く項に符号を反転して）の加数。
        """
        st = self.st
        mach = self.mach
        bpw = self.bpw
        if first_widx >= len(self.objl):
            return
        terms, rtype, cst, fmask = dinfo
        if rtype is None and self._diff_from_pc(terms, cst, first_widx, num_words):
            return
        # 緩和しない機種で、全ラベルが 1 つのセクションにあり足す項と引く項の数が同じ差は
        # 定数（欄の値のまま。caxx.c の lineassemble() と同じ）。
        if not _elf_relaxing(st) and sum(sg for sg, _n in terms) == 0:
            les = [st.labels.get(n) for _sg, n in terms]
            if all(le is not None and not le[3] and le[1] for le in les) and len({le[1] for le in les}) == 1:
                return
        if rtype is None and self._diff_to_here(terms, cst, first_widx, num_words):
            return
        pair = mach['diff'].get(num_bytes) if rtype is None else mach['diff_t'].get(rtype)
        if pair is None:
            if st.debug:
                text = ''.join(('+' if sg > 0 else '-') + n for sg, n in terms).removeprefix('+')
                st.diag(f" warning - no diff= pair for the difference "
                        f"'{text}'; relocation omitted.", set_error=False)
            return
        w, nb, fdecl = first_widx, num_bytes, None
        if rtype is not None:
            # 型付きの差: 欄は `mask=` があればその位置と幅、無ければこの参照のワード列。
            addend = cst * self.scale
            fdecl = mach['field'].get(rtype)
            if fdecl is not None:
                if fmask:
                    fdecl = (fmask,) + tuple(fdecl[1:])
                w += fdecl[1] // bpw
                nb = mach['reloc_bytes'].get(rtype, 0) or num_bytes
                nw = max(1, nb // bpw)
                if self.is_rela and w + nw <= len(self.objl):
                    self._clear_mask(w, nw, fdecl[0])
        else:
            addend = (self._field_raw(first_widx, num_words) - int(abs_w)) * self.scale
            if self.is_rela:
                self._zero(first_widx, num_words)
        off = self._sec_off(w)
        # 足す項を先に（SET 型のように欄を上書きする足す型が先に効くように）。加数を持ち、REL で
        # 書き戻すのは最初の項目だけ（束の中の書き戻しの在りかもこれだけに）。
        window = fdecl[0] if fdecl is not None else (1 << (max(1, nb // bpw) * self.bts)) - 1
        for k, (sg, n) in enumerate(sorted(terms, key=lambda t: t[0] <= 0)):
            self._put(off, n, pair[0] if sg > 0 else pair[1], 0 if k else addend if sg > 0 else -addend, nb,
                      fmask if fdecl is not None else 0, w=w, wmask=None if k else window)

    def _resolve_field(self, lname, fw, nw, rtype, addend, fmask, fsh, nest):
        """`resolve`: 同じセクションの局所ラベルへの PC 相対の欄。リンカが書く値（ラベル + 加数 − 位置）を
        シフトしてマスクへ詰め、リロケーションは出さない（収まらなければエラー。caxx.c の lineassemble() と同じ）。
        """
        st = self.st
        mach = self.mach
        at = int(st.labels[lname][0])
        lw = self.asm.label_manager._section_relative_offset(self.sec, at)
        # `.section` の無いソースでは範囲の記録が無いので番地のまま。
        val = ((at if lw is None else lw) - self._word_off(0) - self._pcw(fw)) * self.scale + addend
        sv = val >> fsh
        nb = bin(fmask).count('1')
        fits = ((nb >= 64 or -(1 << (nb - 1)) <= sv < (1 << (nb - 1)))
                and not (0 < fsh < 63 and val & ((1 << fsh) - 1)))
        # `encode=` の第 3 欄が 1 の型は、収まるかを関数が確かめる。
        if not fits and rtype not in mach['encode_rng'] and st.should_report_errors():
            st.diag(f" error - the reference to '{lname}' resolved in its section does not fit the field.  "
                    f"[{st.current_file}:{st.ln}]", set_error=True)

        def fill(iv):
            # ビットが並び替わる型（AArch64 の adr、RISC-V の B / J）は `encode=`。
            fn = mach['encode'].get(rtype)
            if fn is None:
                return (iv & ~fmask) | _field_deposit(fmask, sv)
            r = self.asm._elf_call_func('.elftype encode', fn, [iv, val])
            return iv if r is None else int(r)

        objl = self.objl
        if nest is not None:
            _nest_apply(objl, fw, nest, self.bts, self.little, fill)
        else:
            iv = fill(_w2i(objl[fw:fw + nw], nw, self.bts, self.little))
            objl[fw:fw + nw] = _i2w(iv, nw, self.bts, self.little)

    def _field(self, lname, first_widx, rtype, addend, fmask, pair, fdecl, insn_bytes=0, nest=None):
        """`.reloc` で型が決まり `mask=` の欄を持つ参照。

        insn_bytes が 0 でなければ欄の語のバイト数（入れ子のバンドルの語。型の幅の代わり）。nest は
        入れ子のバンドルの中の欄の在りか（_Nest）で、欄の値は語から取り出した命令の窓の上で読み書きし、
        リロケーションの記録にも持たせる（REL の書き戻しのため）。
        """
        st = self.st
        mach = self.mach
        objl = self.objl
        bpw = self.bpw
        _fmask, _foff, _fsh, _fbias = fdecl
        if nest is not None:
            _fmask = nest.mask
        _insn_bytes = insn_bytes or mach['reloc_bytes'].get(rtype, 4)
        _insn_words = max(1, _insn_bytes // bpw)
        _fw = first_widx + _foff // bpw
        # PC 相対の型の欄の値は、パターンが `$$`（行・バンドルの頭。objl の 0 番目）から
        # 数えたもの。欄が頭に無い（`mask=` のオフセット、バンドルの 2 つ目以降の
        # スロット）ときは、リンカが引く位置との差を加数に足す（caxx.c の lineassemble()）。
        # 束の中では `reloc=` の PC の基点から（bundle ならリンカもバンドルの頭から数えるので差は無い）。
        _pcd = self._pcw(_fw) * self.scale if rtype in self.pc_rel else 0
        if (rtype in mach['resolve'] and not _elf_relaxing(st) and _fw + _insn_words <= len(objl)
                and self._local_here(lname)):
            self._resolve_field(lname, _fw, _insn_words, rtype, addend * self.scale + _fbias + _pcd,
                                _fmask, _fsh, nest)
            return
        if nest is not None:
            _nest_apply(objl, _fw, nest, self.bts, self.little, lambda iv: iv & ~_fmask)
        elif _fw + _insn_words <= len(objl):
            self._clear_mask(_fw, _insn_words, _fmask)
        _sec_rel_h = self._sec_off(_fw)
        # 加数は「オペランドの値 − ラベルの値」に補正を足したもの（PC 相対なら _pcd も）。
        self._put(_sec_rel_h, lname, rtype, addend * self.scale + _fbias + _pcd, _insn_bytes,
                  fmask if nest is None else nest, w=_fw, wmask=_fmask)
        # `.reloc` の追加の再配置（同じシンボルと加数。`anchor` の型はこの位置の
        # アンカーを指し、加数は補正だけ）。
        for _prt_p, _poff_p in (pair or ()):
            _pfd = insn_reloc_field_decl(st, _prt_p)
            if _pfd is None:
                continue
            _pbytes = mach['reloc_bytes'].get(_prt_p, 0) or 4
            _pwords = max(1, _pbytes // bpw)
            _pw = first_widx + _poff_p // bpw
            if _pw + _pwords > len(objl):
                continue
            if mach['is_rela']:
                self._clear_mask(_pw, _pwords, _pfd[0])
            _panc = _prt_p in mach.get('anchor', ())
            _psym = (_elf_anchor_at(st, self.sec, _sec_rel_h) if _panc else lname)
            _ppcd = self._pcw(_pw) * self.scale if (_prt_p in self.pc_rel and not _panc) else 0
            self._put(self._sec_off(_pw), _psym, _prt_p,
                      (0 if _panc else addend * self.scale) + _pfd[3] + _ppcd, _pbytes, w=_pw, wmask=_pfd[0])

    def _guess_type(self, lname, first_widx, num_bytes, forced_rtype, src_rtype):
        """普通の参照の型。返り値は (型, 幅からの推測か)。推測でない型は絶対／PC 相対の選び直しにかけない。

        `.reloctype` はその幅の推測の型（型を書かない `.extern` の既定の型も）を上書きする（caxx.c と同じ）。
        """
        if forced_rtype is not None:
            return forced_rtype, False
        # 型を書かない `.extern` で機種の既定の型が無い（0）ものは、型の無い参照として幅で推測する
        # （以前は型 0 を使ってリロケーションを黙って落としていた。caxx.c の lineassemble() と同じ）。
        untyped = _ref_untyped(self.st, lname)
        if src_rtype == 0 and untyped:
            src_rtype = None
        overridden = self.st.elf.reloctype_override.get(num_bytes) is not None
        # `.db` などの欄は式の値そのものなので、推測の型は同じ幅の絶対型にする（x86-64 の
        # 4 バイトの推測は rel32 向けの PC 相対のため）。caxx.c の lineassemble() と同じ。
        if first_widx in self.st._elf_data_fields and not overridden and (src_rtype is None or untyped):
            abs_type = _reloc_same_width(self.mach, num_bytes, False)
            if abs_type is not None:
                return abs_type, False
        if src_rtype is not None and not (overridden and untyped):
            expected = self.mach['reloc_bytes'].get(src_rtype)
            if expected is None or expected == num_bytes:
                return src_rtype, False
        return self.rmap.get(num_bytes, 0), not overridden

    def _guess(self, lname, abs_w, first_widx, num_words, num_bytes, forced_rtype, src_rtype):
        """型を `.reloctype` / ラベルの型 / 幅の推測で決める普通の参照。"""
        st = self.st
        mach = self.mach
        objl = self.objl
        rtype, is_guess = self._guess_type(lname, first_widx, num_bytes, forced_rtype, src_rtype)
        if first_widx >= len(objl):
            return
        if rtype == 0:
            # `.db` などの行では -d が無くても知らせる（caxx.c と同じ）。
            if st.debug or st._data_dir_line:
                st.diag(
                    f" warning - no relocation type available for a {num_bytes}-byte "
                    f"reference to '{lname}'; relocation omitted.", set_error=False)
            return

        sec_rel = self._sec_off(first_widx)
        words = objl[first_widx:first_widx + num_words]
        raw_val = _w2i(words, len(words), self.bts, self.little)

        if (isinstance(abs_w, float) and not math.isfinite(abs_w)) or \
           _is_undef_derived(abs_w):
            return

        _field_bits = num_words * self.bts
        if _field_bits > 0 and raw_val >= (1 << (_field_bits - 1)):
            raw_val -= (1 << _field_bits)

        abs_wi = int(abs_w)

        if (is_guess and rtype in self.pc_rel
                and raw_val == abs_wi):
            _alt = _reloc_same_width(mach, num_bytes, False)
            if _alt is not None:
                rtype = _alt

        # 欄がオペランドの値（ラベル＋綴りの定数）を持たなければ、パターンが変位を計算した
        # として PC 相対の型にする（欄の幅のビットで比べる）。caxx.c の lineassemble() と同じ。
        _pcg_d = raw_val - (abs_wi + st.elf.insn_reloc_hint.get(('v', first_widx), 0))
        if 0 < _field_bits < 64:
            _pcg_d &= (1 << _field_bits) - 1
        if (is_guess and mach['pcrel_guess']
                and rtype not in self.pc_rel
                and _pcg_d != 0):
            _alt = _reloc_data_pcrel(mach, num_bytes)
            if _alt is not None:
                rtype = _alt

        # `unaligned=`: 位置が欄の幅の倍数でなければその型（SPARC の UA64。llvm-mc と同じ）。
        _ua = mach.get('unaligned', {}).get(rtype)
        if _ua is not None and num_bytes > 0 and sec_rel % num_bytes != 0:
            rtype = _ua

        # `resolve`: この型が同じセクションの局所ラベルを指すなら、欄はパターンが
        # 書いたまま（-b と同じ計算）でリロケーションは出さない（緩和する機種は除く）。
        # `mask=` の無い型（x86-64 の pc32 など）はここで見る。caxx.c と同じ。
        if rtype in mach['resolve'] and not _elf_relaxing(st) and self._local_here(lname):
            return

        # 加数はワードで求めてから単位（.elf unit）に直す。
        if rtype in self.pc_rel:
            # 束の中では PC は `reloc=` の PC の基点（bundle ならバンドルの頭。リンカもそこから数える）。
            _P_at = st.pc + self._pcw(first_widx)
            _P_adj = self.asm.label_manager._section_relative_offset(st.current_section, _P_at)
            _P_w = _P_adj if _P_adj is not None else _P_at
            # 欄は幅で切られているので、綴りの定数を除いた部分（位置と変位の基点の差）を
            # 欄の幅で符号付きに折り返す（caxx.c の lineassemble() と同じ）。
            _cst = st.elf.insn_reloc_hint.get(('v', first_widx), 0)
            _pd = raw_val - abs_wi + _P_w - _cst
            if 0 < _field_bits < 64:
                _pd &= (1 << _field_bits) - 1
                if _pd >= (1 << (_field_bits - 1)):
                    _pd -= 1 << _field_bits
            addend = (_cst + _pd) * self.scale
        else:
            addend = (raw_val - abs_wi) * self.scale

        # REL では書き出しのときに加数を欄へ書き戻す。
        if mach['is_rela']:
            self._zero(first_widx, num_words)
        self._put(sec_rel, lname, rtype, addend, num_bytes, w=first_widx,
                  wmask=(1 << (num_words * self.bts)) - 1)


class _SubRelocs:
    """段 level の入れ子のバンドルの命令の -o の参照を、組んだ語の中へ移す（caxx.c の sub_relocs()）。

    仮のワード位置 (level << 20) + (j << 12) + d に積んだ参照を、ふつうの行と同じく（ラベル, 続く
    ワード）で束ねる。型の欄（`.reloc` の型に `mask=` があるもの）は、命令のワード列の中で
    数えた欄のマスクを命令の値のビットに直し、その段の `nest=` のスロットのマスクへ詰めて
    語の中のマスクにして、state.elf.sub_fields に積む（_field()）。ほかの参照は、命令の 1 ワードが語の
    1 バイトにそのまま移るときだけ、そのワード位置へ付け替える（_plain()）。深い段の入れ子が積んだ語の中の
    欄（仮のワード位置にあるもの）も、同じくこの段の語の中のマスクへ移す（_deeper()）。
    語は出力 out の最後の (ビット数 + 7) ÷ 8 ワードで、関数が出したときは欄のビットの行き先を確かめて
    移す（_probe()）。base0 はこのスロットの（外の）ワード位置、gpre は関数を呼ぶ前のミニ言語のグローバル。
    """

    def __init__(self, asm, level, perm, w, out, base0, shape, gpre):
        st = asm.state
        self.asm, self.st, self.e = asm, st, st.elf
        self.w, self.out, self.base0, self.gpre = w, out, base0, gpre
        self.bits, _n, _tm, self.sms, self.fn = shape
        self.dname = f'.vliw nest={level}'
        self.sw0 = level << 20
        # 大きさは u ビット（.bits）のワードで数える。
        self.u = st.bts
        self.wm = (1 << self.u) - 1
        self.bpw = max(1, (self.u + 7) // 8)
        self.little = st.endian == 'little'
        self.nb = _vw(self.bits, self.u)
        # 語は出力の最後の nb ワードとして積む（関数が欄を動かしたら後で付け替える）。
        self.wo = max(len(out) - self.nb, 0)
        # スロット s の命令の幅はマスクの立っているビットの数。
        self.swidth = [bin(m).count('1') for m in self.sms]
        self.slot_of = {j: s for s, j in enumerate(perm)}
        self.mach = elf_machine_table(st)
        self.used = 0               # 参照の欄が占める語のビット

    def _err(self, msg):
        self.st.diag(f" error - VLIW: {msg}", set_error=True)
        return False

    def _beyond(self, lname):
        return self._err(f"the field of the relocation to '{lname}' goes beyond the "
                         f"instruction in a nested bundle ({self.dname}).")

    def _sh(self, k, nw):
        """nw ワードの並びのワード k の、値の中のシフト量。"""
        return self.u * (k if self.little else nw - 1 - k)

    def _words_of(self, rtype):
        """型 rtype の欄のワード数。"""
        return max(1, (self.mach['reloc_bytes'].get(rtype, 0) or 4) // self.bpw)

    def _word_mask(self, fmask, iw, d0, s):
        """スロット s の命令のワード d0 から iw ワードの欄のマスク fmask を、語の中のマスクに直す（はみ出せば None）。"""
        ib = _vw(self.swidth[s], self.u)
        vm = 0
        for k in range(iw):
            b = (fmask >> self._sh(k, iw)) & self.wm
            if b:
                if not 0 <= d0 + k < ib:
                    return None
                vm |= b << self._sh(d0 + k, ib)
        return None if vm >> self.swidth[s] else _vliw_deposit(self.sms[s], vm)

    def _add_field(self, m, lname, rtype, addend, rest, xs, nest):
        """語の中のマスク m の欄を積む。rest は宣言の (シフト, 補正)、xs は追加の再配置。"""
        self.e.sub_fields.append((self.base0 + self.wo, lname, rtype, addend, (m, 0) + tuple(rest), self.nb,
                                  tuple(xs), nest))
        self.used |= m

    def run(self):
        """参照を移す。移せなければ診断を出して偽。"""
        refs, hints, subf = self._take()
        if not refs and not subf:
            return True
        st = self.st
        e = self.e
        # この段で積むものの頭と、前からあるヒントと境目（_probe() はこの段が積んだものだけを付け替える）。
        # br_add はこの段が足す欄の境目（前からある境目と同じ番地でも別に数える。caxx.c の elf_breaks の br0 から後ろ）。
        self.sf0, self.rf0 = len(e.sub_fields), len(e.label_refs_seen)
        self.hk0, self.br0 = set(e.insn_reloc_hint), set(st._elf_field_breaks)
        self.br_add = []
        for lname, lval, wi, nw in _ref_groups(refs):
            hint = hints.get(wi)
            fdecl = None
            if hint is not None and ('d', wi) not in hints:
                rtype = _ref_rtype(st, lname, st.labels.get(lname))
                if rtype is None or _ref_untyped(st, lname):
                    rtype = hint[0]
                fdecl = insn_reloc_field_decl(st, rtype)
            if not (self._plain(lname, lval, wi, nw, hints) if fdecl is None
                    else self._field(lname, wi, rtype, hint, fdecl)):
                return False
        if not all(self._deeper(*f) for f in subf):
            return False
        return not (self.fn and self.used) or self._probe()

    def _take(self):
        """仮のワード位置に積んだ (参照, ヒント, 入れ子の欄) を取り出し、state からは除く。"""
        e = self.e
        sw0 = self.sw0
        refs = [r for r in e.label_refs_seen if r[2] >= sw0]
        hints = {k: v for k, v in e.insn_reloc_hint.items() if (k[1] if isinstance(k, tuple) else k) >= sw0}
        subf = [f for f in e.sub_fields if f[0] >= sw0]
        self.asm._sub_discard(sw0)
        return refs, hints, subf

    def _field(self, lname, wi, rtype, hint, fdecl):
        """型の欄を語の中の欄にする。

        欄は参照のあるワードから数え（`mask=` のオフセットは命令の頭から欄までの距離とみなす）、`.reloc` の
        追加の再配置 `型@k` は語の頭から k − オフセット のバイトに置く（関数が語の前に出したワード。関数の
        出力の中に限る）。
        """
        j, d0 = (wi - self.sw0) >> 12, (wi - self.sw0) & 0xfff
        s = self.slot_of[j]
        _rt, addend, hmask, pairs = hint
        fmask, foff, *rest = fdecl
        fmask = hmask or fmask
        iw = max(1, self.mach['reloc_bytes'].get(rtype, 4) // self.bpw)
        m = self._word_mask(fmask, iw, d0, s)
        if m is None:
            return self._beyond(lname)
        xs = []
        for prt, k in pairs:
            xo = (k - foff) // self.bpw
            if self.wo + xo < 0 or self.wo + xo + self._words_of(prt) > len(self.out):
                return self._err(f"the extra relocation of .reloc to '{lname}' inside a nested "
                                 f"bundle ({self.dname}) must fall on the words that the function "
                                 f"'{self.fn}' puts before the bundle word.")
            xs.append((prt, xo * self.bpw))
        self._add_field(m, lname, rtype, addend, rest, xs,
                        _Nest(((self.sms[s], self.swidth[s], self.nb, 0),), d0, iw, fmask))
        return True

    def _plain(self, lname, lval, wi, nw, hints):
        """型の欄でない参照を、語のワード位置へ付け替える。"""
        st = self.st
        e = self.e
        j, d0 = (wi - self.sw0) >> 12, (wi - self.sw0) & 0xfff
        s = self.slot_of[j]
        ks = []
        for d in range(d0, d0 + nw):
            m = self._word_mask(self.wm, 1, d, s)
            k = next((k for k in range(self.nb) if m == self.wm << self._sh(k, self.nb)), None)
            if k is None or (ks and k != ks[-1] + 1):
                return self._err(f"the relocation to '{lname}' inside a nested bundle ({self.dname}) "
                                 f"must take whole bytes of the bundle word, or a field type "
                                 f"(.reloc with mask=).")
            ks.append(k)
            self.used |= m
        for vw, k in enumerate(ks, wi):
            at = self.base0 + self.wo + k
            e.label_refs_seen.append((lname, lval, at))
            for key in (vw, ('v', vw), ('d', vw)):
                if key in hints:
                    e.insn_reloc_hint[(key[0], at) if isinstance(key, tuple) else at] = hints[key]
        first = self.base0 + self.wo + ks[0]
        st._elf_field_breaks.add(first)
        self.br_add.append(first)
        return True

    def _deeper(self, wi, lname, rtype, addend, fdecl, fnb, xs, nest):
        """深い段の入れ子の語の中の欄を、この段の語の中の欄へ移す（その語はこの段の命令 j の d0 バイト目）。

        深い段の追加の再配置（関数がその語の前に出したワード、つまりこの段の命令 j の中）は、
        命令 j の中の型の欄としてこの段の語に付ける。
        """
        j, d0 = (wi - self.sw0) >> 12, (wi - self.sw0) & 0xfff
        s = self.slot_of[j]
        slot = (self.sms[s], self.swidth[s], self.nb)
        m = self._word_mask(fdecl[0], fnb, d0, s)
        if m is None:
            return self._beyond(lname)
        self._add_field(m, lname, rtype, addend, fdecl[2:], (), nest.outer(*slot, d0))
        for prt, xb in xs:
            if prt in self.mach['anchor']:
                return self._err(f"an extra relocation of .reloc with an anchor type cannot be "
                                 f"used inside a nested bundle of the second or deeper level ({self.dname}).")
            pfd = insn_reloc_field_decl(self.st, prt)
            p0 = d0 + xb // self.bpw
            piw = self._words_of(prt)
            pm = self._word_mask(pfd[0], piw, p0, s)
            if pm is None:
                return self._beyond(lname)
            self._add_field(pm, lname, prt, addend, pfd[2:], (), _Nest((slot + (0,),), p0, piw, pfd[0]))
        return True

    def _probe(self):
        """関数が欄のビットを動かしたとき、欄と参照を出力の本当の位置へ移す（caxx.c の sub_probe()）。

        出力の最後の nb ワードの欄のビットが語と同じ値でも、関数が差し込んだほかのビットが偶然同じ値なだけの
        ことがある（2026-12-10 まで値だけで比べていて、RELA で消す欄のビットを取り違えた）ので、いつも行き先を
        確かめる。値が同じで、どのビットも語のそのビットに出るなら、語はそのまま出力の最後にあり何も動かさない。
        """
        dest = self._bit_dests()
        if dest is None:
            return False
        nb, u, wo = self.nb, self.u, self.wo
        same = (len(self.out) >= nb
                and not ((_w2i(self.out[wo:], nb, u, self.little) ^ self.w) & self.used))
        if same and all(d == (wo + (b // u if self.little else nb - 1 - b // u), b % u) for b, d in dest.items()):
            return True
        return self._move_fields(dest) and self._move_refs(dest)

    def _bit_dests(self):
        """欄のビット → 出力の (ワード, ビット)。決まらなければ診断を出して None。

        語の used のビットを 1 つずつ変えて関数を呼び（ミニ言語のグローバルは呼ぶ前の gpre から）、出力で変わる
        ビットがちょうど 1 つならそれが行き先。
        """
        st = self.st
        gpost = st.mini_globals
        base = [int(v) & self.wm for v in self.out]
        dest = {}
        try:
            for b in range(self.bits):
                if not (self.used >> b) & 1:
                    continue
                st.mini_globals = _mini_gcopy(gpost if self.gpre is None else self.gpre)
                try:
                    now = [v & self.wm for v in self.asm._sub_call(self.fn, self.w ^ (1 << b))]
                except (MiniLangError, RecursionError):
                    now = []
                moved = [(k, i) for k, (p, q) in enumerate(zip(now, base)) for i in range(self.u)
                         if ((p ^ q) >> i) & 1]
                if len(now) != len(base) or len(moved) != 1:
                    self._err(f"the function '{self.fn}' of {self.dname} must move each bit of a relocated "
                              f"field to one bit of its output (bit {b} of the bundle word does not).")
                    return None
                dest[b] = moved[0]
        finally:
            st.mini_globals = gpost
        return dest

    def _move_fields(self, dest):
        """型の欄を、欄のビットの行き先を含むワードの並び [o0, o0 + n) の頭へ移し、語から欄のビットを拾う
        位置の並び（_Nest の段のマスクの代わり）を外の段に足す。"""
        e = self.e
        for q in range(self.sf0, len(e.sub_fields)):
            _pos, lname, rtype, addend, fdecl, _enb, xs, nest = e.sub_fields[q]
            bs = [b for b in range(self.bits) if (fdecl[0] >> b) & 1]
            if not bs:
                continue
            ks = [dest[b][0] for b in bs]
            o0 = min(ks)
            n = max(ks) - o0 + 1
            if n * self.u > 256:
                return self._err(f"the function '{self.fn}' of {self.dname} spreads a relocated field over more than "
                                 f"256 bits of its output.")
            at = {b: self._sh(dest[b][0] - o0, n) + dest[b][1] for b in bs}
            mout = 0
            for v in at.values():
                mout |= 1 << v
            ptab = tuple(at.get(b, -1) for b in range(self.bits))
            xs = tuple((prt, xb + (self.wo - o0) * self.bpw) for prt, xb in xs)
            e.sub_fields[q] = (self.base0 + o0, lname, rtype, addend, (mout,) + tuple(fdecl[1:]), n, xs,
                               _Nest(((ptab, self.bits, n, 0),) + nest.levels, nest.d0, nest.iw, nest.mask))
        return True

    def _move_refs(self, dest):
        """型の無い参照を、語のワードのビットがそのまま出力の 1 ワードへ移るときだけ、そのワードへ付け替える。"""
        st = self.st
        e = self.e
        moved = {}
        for q in range(self.rf0, len(e.label_refs_seen)):
            lname, lval, pos = e.label_refs_seen[q]
            sh = self._sh(pos - self.base0 - self.wo, self.nb)
            o = dest.get(sh, (None,))[0]
            if o is None or any(dest.get(sh + i) != (o, i) for i in range(self.u)):
                return self._err(f"the function '{self.fn}' of {self.dname} must move a relocated byte of the bundle "
                                 f"word to one word of its output, or use a field type (.reloc with mask=).")
            moved[pos] = self.base0 + o
            e.label_refs_seen[q] = (lname, lval, self.base0 + o)
        if moved:
            mv = lambda p: moved.get(p, p)
            e.insn_reloc_hint = {(((k[0], mv(k[1])) if isinstance(k, tuple) else mv(k))
                                  if k not in self.hk0 else k): v for k, v in e.insn_reloc_hint.items()}
            # 前からある境目は残し、この段が足した境目を動かす（外の束のスロットの頭と同じ番地の境目も。
            # 以前は集合の上で 1 つに潰れて動かず、隣り合う型の無い参照が 1 つの欄に束ねられて落ちた）。
            st._elf_field_breaks = self.br0 | {mv(b) for b in self.br_add}
        return True


class _DwarfSections:
    """`-g` の `.debug_info` / `.debug_abbrev` / `.debug_line`（DWARF 4。行表は line_map から）。

    addr_size は番地の大きさ、rtype はその幅の絶対型。番地の欄は REL なら値、RELA なら 0 を置く。
    """

    # DW_TAG_compile_unit と DW_TAG_label の略号の属性: (DW_AT_*, DW_FORM_*)。
    _CU_ATTRS = ((0x25, 0x08), (0x13, 0x05), (0x03, 0x08), (0x1b, 0x08),    # producer language name comp_dir
                 (0x11, 0x01), (0x12, 0x07), (0x10, 0x17))                  # low_pc high_pc stmt_list
    _LABEL_ATTRS = ((0x03, 0x08), (0x11, 0x01))                             # name low_pc

    def __init__(self, asm, w, addr_size, rtype):
        self.asm, self.w, self.addr_size, self.rtype = asm, w, addr_size, rtype
        self.line_map = asm.state.elf.line_map

    def build(self):
        """([(名前, 中身)], [(リロケーションのセクション名, 相手の名前, 中身)])。"""
        parts = self.parts()
        return ([(name, data) for name, data, _r in parts],
                [(self.w.rela_prefix + name, name, self._pack_relocs(entries)) for name, _d, entries in parts if entries])

    def parts(self):
        """[(名前, 中身, [(位置, セクションの番号, 加数)])]。stmt_at に .debug_info の中の行表の位置の欄を残す。"""
        labels = self._labels()
        return [('.debug_abbrev', self._abbrev(bool(labels)), []), ('.debug_info', *self._info(labels)),
                ('.debug_line', *self._line())]

    def _pack(self, fmt, *vals):
        return struct.pack(self.w.pk + fmt, *vals)

    def _addr(self, out, relas, base, sidx, off):
        """out の後ろにセクション sidx の番地 off の欄を置き、リロケーションを足す（base は out の頭の位置）。"""
        relas.append((base + len(out), sidx, off))
        v = 0 if self.w.is_rela else off & ((1 << (self.addr_size * 8)) - 1)
        out += self._pack('I' if self.addr_size == 4 else 'Q', v)

    def _pack_relocs(self, entries):
        w = self.w
        if w.is_rela:
            return b''.join(self.asm._elf_pack_rela(w, off, sidx, self.rtype, add) for off, sidx, add in entries)
        return b''.join(self.asm._elf_pack_rel(w, off, sidx, self.rtype) for off, sidx, _add in entries)

    def _labels(self):
        """局所のラベルの (名前, セクションの番号, バイト位置)。"""
        out = []
        for name, le in sorted(self.asm.state.labels.items()):
            if le[2] or le[3]:
                continue
            try:
                byte_addr = int(le[0]) * self.w.bpw
            except (TypeError, ValueError, OverflowError):
                continue
            sidx, off = self.asm._locate(self.w, byte_addr, le[1])
            if sidx is not None:
                out.append((name, sidx, off))
        return out

    def _abbrev(self, children):
        out = b''
        for code, tag, kids, attrs in ((1, 0x11, children, self._CU_ATTRS), (2, 0x0a, False, self._LABEL_ATTRS)):
            out += _cfi_uleb(code) + _cfi_uleb(tag) + bytes([kids])
            out += b''.join(_cfi_uleb(at) + _cfi_uleb(form) for at, form in attrs + ((0, 0),))
        return out + _cfi_uleb(0)

    def _info(self, labels):
        w = self.w
        sec, _pc, src, _ln = self.line_map[0]
        sidx = w.sec_name_to_idx.get(sec, 1 if w.csecs else None)
        size = w.csecs[sidx - 1].byte_size if sidx else 0
        base = 11                   # 長さ・版・略号の位置・番地の大きさ
        relas = []
        die = bytearray(_cfi_uleb(1))
        die += b"axx general assembler (DWARF4)\0" + self._pack('H', 0x8001)
        die += (src or "(source)").encode() + b'\0' + os.getcwd().encode() + b'\0'
        if sidx:
            self._addr(die, relas, base, sidx, 0)
        else:
            die += bytes(self.addr_size)
        die += self._pack('Q', size & 0xFFFFFFFFFFFFFFFF)
        self.stmt_at = base + len(die)
        die += self._pack('I', 0)
        for name, lsec, off in labels:
            die += _cfi_uleb(2) + name.encode() + b'\0'
            self._addr(die, relas, base, lsec, off)
        if labels:
            die += _cfi_uleb(0)
        body = self._pack('H', 4) + self._pack('I', 0) + bytes([self.addr_size]) + die
        return self._pack('I', len(body)) + body, relas

    def _line(self):
        w = self.w
        files = {}
        rows = defaultdict(list)
        for sec, wpc, src, ln in self.line_map:
            fidx = files.setdefault(src or "(source)", len(files) + 1)
            sidx = w.sec_name_to_idx.get(sec)
            if sidx is not None:
                rows[sidx].append((wpc, fidx, ln))
        # min_inst_length, max_ops, default_is_stmt, line_base, line_range, opcode_base,
        # standard_opcode_lengths, include_directories（空）。
        head = bytearray([1, 1, 1, 0xfb, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0])
        for src in files:
            head += src.encode() + bytes(4)
        head += b'\0'
        relas = []
        prog = bytearray()
        for sidx in sorted(rows):
            self._line_program(prog, relas, 10 + len(head), sidx, sorted(rows[sidx], key=lambda r: r[0]))
        body = self._pack('H', 4) + self._pack('I', len(head)) + head + prog
        return self._pack('I', len(body)) + body, relas

    def _line_program(self, prog, relas, base, sidx, rows):
        """セクション sidx の行 (ワード番地, ファイル, 行番号) の並びの行番号プログラムを prog に足す。"""
        w = self.w
        csec = w.csecs[sidx - 1]

        def byte_off(wpc):
            return (self.asm._addr_to_word_offset(csec.name, wpc) or 0) * w.bpw

        cur_off, cur_file, cur_line = byte_off(rows[0][0]), 1, 1
        prog += b'\0' + _cfi_uleb(1 + self.addr_size) + b'\x02'         # DW_LNE_set_address
        self._addr(prog, relas, base, sidx, cur_off)
        for wpc, fidx, ln in rows:
            off = byte_off(wpc)
            if fidx != cur_file:
                prog += b'\x04' + _cfi_uleb(fidx)                       # DW_LNS_set_file
                cur_file = fidx
            if ln != cur_line:
                prog += b'\x03' + _cfi_sleb(ln - cur_line)              # DW_LNS_advance_line
                cur_line = ln
            if off > cur_off:
                prog += b'\x02' + _cfi_uleb(off - cur_off)              # DW_LNS_advance_pc
                cur_off = off
            prog += b'\x01'                                             # DW_LNS_copy
        if csec.byte_size > cur_off:
            prog += b'\x02' + _cfi_uleb(csec.byte_size - cur_off)
        prog += b'\0\x01\x01'                                           # DW_LNE_end_sequence


class _EhFrame:
    """ソースの `.cfi_*` から組む `.eh_frame`。caxx.c の build_eh_frame() と同じ。

    CIE の欄は `.elfcfi`、初期命令は `.elfcfi init`、FDE の開始番地は 4 バイトの PC 相対型。`diff4=` が
    あれば（relax）長さと位置の進みを足す型・引く型の対で書き、`.Lcfi` の局所シンボルを使う。
    """

    # `.elfcfi init` に書けない指令。
    _NOT_INIT = frozenset(('startproc', 'endproc', 'sections', 'return_column', 'signal_frame', 'personality',
                           'lsda', 'adjust_cfa_offset', 'rel_offset', 'remember_state', 'restore_state'))

    def __init__(self, asm, w):
        self.asm, self.w = asm, w
        self.e = asm.state.elf
        self.psize = 8 if w.is_elf64 else 4
        self.relax = asm._cfi_relax(w.mach)
        self.pcrel4 = _reloc_data_pcrel(w.mach, 4)
        self.data = bytearray()
        self.relocs = []            # (位置, シンボル番号, 型, 加数)
        self.cies = {}              # CIE の中身を決める値 → 位置

    def _err(self, msg):
        self.asm.state.diag(" error - " + msg, set_error=True)

    def _u32(self, v):
        return struct.pack(self.w.pk + 'I', v & 0xFFFFFFFF)

    def build(self):
        """(バイト列, リロケーションの並び)。"""
        e = self.e
        if e.decl_cfi is None:
            self._err("CFI: the pattern file has no .elfcfi declaration.")
            return b'', []
        self.ra0, self.code, self.da, pad = e.decl_cfi
        self.pad = pad or self.psize
        if self.pcrel4 is None:
            self._err("CFI: no 4-byte PC-relative relocation type for the "
                      "FDE address; declare one with .elftype.")
            return b'', []
        if self.relax and self.code != 1:
            self._err("CFI: relocated advances need a code alignment factor of 1.")
            return b'', []
        self.init_ops = []
        for t in e.decl_cfiinit:
            op = self._init_op(t)
            if op is None:
                self._err(f".elfcfi init: cannot use '{t}'.")
                return b'', []
            self.init_ops.append(op)
        for fde in e.cfi_fdes:
            if fde['sec'] in self.w.sec_name_to_idx:
                self._fde(fde)
            else:
                self._err(f"CFI: section '{fde['sec']}' of a function is not in the output.")
        return bytes(self.data), self.relocs

    def _init_op(self, text):
        """`.elfcfi init` の 1 命令を (指令, 値の組) に読む（使えなければ None）。"""
        name, _sp, rest = text.partition(' ')
        op = name.translate(_ALOWER)
        spec = _CFI_OPS.get(op)
        args = [a.strip() for a in rest.split(',')] if rest.strip() else []
        if spec is None or op in self._NOT_INIT or (spec != '*' and len(args) != len(spec)):
            return None
        vals = []
        for a in args:
            v = self.e.decl_cfireg.get(a.translate(_ALOWER))
            if v is None:
                m = re.match(r'^([+-]?)(0[xX][0-9a-fA-F]+|[0-9]+)$', a)
                if m is None:
                    return None
                v = int(m[2], 16 if m[2][:2] in ('0x', '0X') else 10)
                if m[1] == '-':
                    v = -v
            if spec == '*' and not 0 <= v <= 255:
                return None
            vals.append(v)
        return op, tuple(vals)

    def _run_ops(self, ops, stt, body):
        """CFI の命令を body に足す。"""
        for op, vals in ops:
            b = _cfi_op_bytes(op, vals, stt, self.da)
            if isinstance(b, str):
                self._err(f"CFI: .cfi_{op}: {b}.")
            else:
                body += b

    def _pointer(self, enc, symname, at):
        """位置 at に置く、符号化 enc のポインタ（中身は 0）のリロケーションを足し、その大きさを返す。"""
        n = _cfi_ptr_size(enc, self.psize)
        kind = enc & 0x70
        if n == 0 or kind not in (0x00, 0x10):
            self._err(f"CFI: pointer encoding 0x{enc:02x} is not supported.")
            return n
        rtype = (_reloc_data_pcrel if kind == 0x10 else _reloc_data_abs)(self.w.mach, n)
        sym = self.w.sym_name_to_idx.get(symname)
        if not rtype:
            self._err(f"CFI: no relocation type for a {n}-byte pointer (encoding 0x{enc:02x}).")
        elif sym is None:
            self._err(f"CFI: unknown symbol '{symname}'.")
        else:
            self.relocs.append((at, sym, rtype, 0))
        return n

    def _emit(self, body):
        """長さの欄を付け、詰めて足す。"""
        body += bytes(-(4 + len(body)) % self.pad)
        self.data += self._u32(len(body)) + body

    def _cie(self, fde, ra):
        """その FDE が使う CIE の位置（無ければ足す）。"""
        pers, lsda = fde['pers'], fde['lsda']
        key = (ra, fde['signal'], fde['simple'], pers, lsda[0] if lsda else None)
        if key in self.cies:
            return self.cies[key]
        start = self.cies[key] = len(self.data)
        ver = 1 if ra <= 255 else 3
        aug = 'z' + ('P' if pers else '') + ('L' if lsda else '') + 'R' + ('S' if fde['signal'] else '')
        body = bytearray(self._u32(0) + bytes([ver]) + aug.encode() + b'\0')
        body += _cfi_uleb(self.code) + _cfi_sleb(self.da)
        body += bytes([ra]) if ver == 1 else _cfi_uleb(ra)
        n = _cfi_ptr_size(pers[0], self.psize) if pers else 0
        body += _cfi_uleb((1 + n if pers else 0) + bool(lsda) + 1)
        if pers:
            body.append(pers[0])
            body += bytes(self._pointer(pers[0], pers[1], start + 4 + len(body)))
        if lsda:
            body.append(lsda[0])
        body.append(0x1b)
        if not fde['simple']:
            self._run_ops(self.init_ops, [0, 0, []], body)
        self._emit(body)
        return start

    def _fde(self, fde):
        w = self.w
        sec, lsda = fde['sec'], fde['lsda']
        cie = self._cie(fde, self.ra0 if fde['ra'] is None else fde['ra'])
        start = len(self.data) + 4
        stt = [0, 0, []]
        if not fde['simple']:
            self._run_ops(self.init_ops, stt, bytearray())
            stt[2] = []
        lo, hi = fde['start'] * w.bpw, fde['end'] * w.bpw
        body = bytearray(self._u32(start - cie))
        if self.relax:
            self.relocs.append((start + 4, w.cfi_synth_idx[(sec, lo)], self.pcrel4, 0))
            body += bytes(4)
            self._distance(body, start, sec, lo, hi)
        else:
            self.relocs.append((start + 4, w.sec_name_to_idx[sec], self.pcrel4, lo))
            body += self._u32(0 if w.is_rela else lo) + self._u32(hi - lo)
        if lsda:
            body += _cfi_uleb(_cfi_ptr_size(lsda[0], self.psize))
            body += bytes(self._pointer(lsda[0], lsda[1], start + len(body)))
        else:
            body += _cfi_uleb(0)
        cur = lo
        for off, op, vals in fde['ops']:
            at = off * w.bpw
            if at < cur:
                self._err(f"CFI: a .cfi_{op} is placed before the previous one.")
                continue
            if at > cur:
                if self.relax:
                    body.append(0x04)
                    self._distance(body, start, sec, cur, at)
                else:
                    self._advance(body, at - cur)
                cur = at
            self._run_ops([(op, vals)], stt, body)
        self._emit(body)

    def _distance(self, body, start, sec, lo, hi):
        """局所シンボルの差 hi − lo を、足す型・引く型の対で書く 4 バイトの欄を足す。"""
        at = start + len(body)
        for b, rtype in zip((hi, lo), self.relax):
            self.relocs.append((at, self.w.cfi_synth_idx[(sec, b)], rtype, 0))
        body += bytes(4)

    def _advance(self, body, d):
        """位置を d バイト進める DW_CFA_advance_loc* を足す。"""
        if d % self.code != 0:
            self._err(f"CFI: an advance of {d} bytes is not a multiple of the code alignment factor {self.code}.")
        f = d // self.code
        if f < 64:
            body.append(0x40 | f)
        elif f <= 0xff:
            body += bytes([0x02, f])
        elif f <= 0xffff:
            body += b'\x03' + struct.pack(self.w.pk + 'H', f)
        else:
            body += b'\x04' + self._u32(f)


class Assembler:
    """アセンブラ全体の組み立てと駆動（入口は run()）。部品をつなぎ、パス1とパス2を回して出力を書く。"""

    def __init__(self):
        st = self.state = AssemblerState()
        self.parser = Parser(st)
        self.var_manager = VariableManager(st)
        self.label_manager = LabelManager(st)
        self.symbol_manager = SymbolManager(st)
        self.expr_eval = ExpressionEvaluator(st, self.var_manager, self.label_manager,
                                             self.symbol_manager, self.parser)
        self.binary_writer = BinaryWriter(st)
        self.directive_proc = DirectiveProcessor(st, self.expr_eval)
        self.pattern_matcher = PatternMatcher(st, self.expr_eval, self.var_manager,
                                              self.symbol_manager, self.parser)
        self.pat_macro_proc = MacroPreprocessor(st, pat_mode=True)
        self.pattern_reader = PatternFileReader(self.parser, self.pat_macro_proc)
        self.obj_gen = ObjectGenerator(st, self.expr_eval)
        self.vliw_proc = VLIWProcessor(st, self.expr_eval, self.binary_writer)
        self.vliw_proc.relocs_func = self._line_relocations
        self.vliw_proc.slot_func = self.lineassemble_slot
        self.asm_directive_proc = AssemblyDirectiveProcessor(st, self.expr_eval, self.binary_writer,
                                                             self.label_manager, self.parser)
        self.asm_directive_proc.directive_proc = self.directive_proc
        self.macro_proc = MacroPreprocessor(st)
        self._imp_sections: list = []      # (名前, 開始, 大きさ) をファイルの順に
        d = self.asm_directive_proc
        self._adir_table = {n: (getattr(d, h) if h != 'include_asm' else self.include_asm, kind)
                            for names, h, kind in self._ADIR_TABLE for n in names}

    def include_asm(self, l1, l2):
        """ソース側の `.include`（相対パスはいまのファイルの場所から）。"""
        st = self.state
        s = StringUtils.get_string(l2)
        if not s:
            raw = l2.strip()
            fallback = StringUtils.get_param_to_spc(raw, 0)[0] if raw else ''
            if not fallback:
                st.diag(f" error - .INCLUDE directive has no filename: {l2!r}", set_error=True)
                return
            st.diag(f" warning - .INCLUDE filename not quoted: {fallback!r}. "
                    "Please use double quotes.", set_error=False)
            s = fallback
        if s != "stdin" and not os.path.isabs(s):
            cur = st.current_file
            if cur and cur not in ("(stdin)", ""):
                s = os.path.join(os.path.dirname(os.path.abspath(cur)), s)
        self.fileassemble(s)

    def _dir_line_done(self, l, l2, idx):
        """ディレクティブ行を処理し終えたときの後片付け。"""
        if self.state.textmode:
            return self._passthru_line(l, l2, idx)
        return 0, [], True, idx

    _DIR_SCALAR_FIELDS = ('endian', 'bts', 'padding', 'swordchars')
    _DIR_DICT_FIELDS = ('symbols', 'check_constraints', 'reloc_constraints',
                        'reloc_masks', 'reloc_pairs', 'enum_defs')

    def _snap_dirstate(self):
        """照合中のディレクティブ行が変えうる状態を写し取る。"""
        st = self.state
        snap = {f: getattr(st, f) for f in self._DIR_SCALAR_FIELDS}
        snap.update((f, dict(getattr(st, f))) for f in self._DIR_DICT_FIELDS)
        snap['vliw'] = st.vliw.save()
        return snap

    def _restore_dirstate(self, snap):
        """_snap_dirstate() の状態へ戻す。"""
        st = self.state
        for f in self._DIR_SCALAR_FIELDS:
            setattr(st, f, snap[f])
        for f in self._DIR_DICT_FIELDS:
            setattr(st, f, dict(snap[f]))
        st.vliw.load(snap['vliw'])

    def _clear_vars(self):
        """パターン変数の束縛を消す。"""
        st = self.state
        st.vars, st.vars_undef, st.vars_float, st.vars_text, st.vars_sub = {}, {}, {}, {}, {}

    _MATCH_EXC = (ArithmeticError, KeyError, IndexError, ValueError,
                  TypeError, AttributeError, OverflowError, struct.error)

    # ソース側の組み込みディレクティブ: (大文字の名前の組, ハンドラ名, 種類)。種類は
    # 'dir'（処理して行を閉じる）/ 'data'（ワード列を返す）/ 'ascii' / 'include'。
    _ADIR_TABLE = (
        (('.SECTION', '.SEGMENT'), 'section_processing', 'dir'),
        (('.ENDSECTION', '.ENDSEGMENT'), 'endsection_processing', 'dir'),
        (('.RESB', '.RESW', '.RESD', '.RESQ'), 'resb_processing', 'dir'),
        (('.ZERO',), 'zero_processing', 'dir'),
        (('.DB', '.DW', '.DD', '.DQ', '.DO', '.DY', '.DZ'), 'data_processing', 'data'),
        (('.ASCII',), 'ascii_processing', 'ascii'),
        (('.ASCIZ',), 'asciiz_processing', 'ascii'),
        (('.INCLUDE',), 'include_asm', 'include'),
        (('.ALIGN',), 'align_processing', 'dir'),
        (('.ORG',), 'org_processing', 'dir'),
        (('.LABELC',), 'labelc_processing', 'dir'),
        (('.EXTERN',), 'extern_processing', 'dir'),
        (('.RELOCTYPE',), 'reloctype_processing', 'dir'),
        (('.EXPORT', '.GLOBAL'), 'export_processing', 'dir'),
        (('.TYPE',), 'type_processing', 'dir'),
        (('.SIZE',), 'size_processing', 'dir'),
        (('.WEAK',), 'weak_processing', 'dir'),
        (('.HIDDEN', '.PROTECTED', '.INTERNAL'), 'visibility_processing', 'dir'),
        (('.OTHER',), 'other_processing', 'dir'),
        (('.COMM',), 'comm_processing', 'dir'),
        (('.COFFSECTION', '.COFFSYMBOL'), 'coffdecl_processing', 'dir'),
    )

    @staticmethod
    def _slot_has_sub(line, idx):
        """idx から始まるスロットが `!!&` で結んだ入れ子のバンドルか。"""
        j = idx
        while j < len(line) and line[j] not in (VLIW_SEP, VLIW_STOP):
            if line[j] == VLIW_NEST:
                return True
            j += 1
        return False

    def _line_dir_reset(self):
        """行の頭（束ならスロットと入れ子の命令の頭も）で、照合の走査が処理したディレクティブの状態
        （`.check`・`.reloc`・`.enum`・`.free` とパターンファイルのシンボル）を戻す（caxx.c の line_dir_reset()）。

        束の 2 つ目以降のスロットも 1 行と同じく、前のスロットを照合したときの宣言を持ち越さない。
        """
        st = self.state
        if st.hoist_rows and st.hdrsnap is not None:
            self._hdrsnap_restore()
            st.freed_subs.clear()
        else:
            for d in (st.check_constraints, st.reloc_constraints,
                      st.reloc_masks, st.reloc_pairs, st.enum_defs,
                      st.freed_subs):
                d.clear()
            st.symbols = dict(st.patsymbols)

    def lineassemble_slot(self, line, idx):
        """1 スロットを組む。`nest=` があり、スロットが `!!&` で結んだ命令なら入れ子のバンドル。

        スロットの頭でディレクティブの状態を行の頭と同じに戻す（_line_dir_reset()）。
        """
        self._line_dir_reset()
        self._vliw_pre()
        if self.state.vliw.sub is not None and self._slot_has_sub(line, idx):
            return self._nest(line, idx, 1)
        return self.lineassemble2(line, idx)

    def _sub_count(self, line, idx, level):
        """idx から始まる段 level の入れ子のバンドルの命令の数（段 level の区切りの数 + 1）。"""
        n = 1
        j = idx
        while j < len(line) and line[j] not in (VLIW_SEP, VLIW_STOP):
            if line[j] == VLIW_NEST:
                r = self._sub_run(line, j)
                if r < level:
                    break
                if r == level:
                    n += 1
                j += r
                continue
            j += 1
        return n

    @staticmethod
    def _sub_run(line, j):
        """j から続く入れ子の区切りの印の数（`!!&` なら 1、`!!&&` なら 2 …）。"""
        k = j
        while k < len(line) and line[k] == VLIW_NEST:
            k += 1
        return k - j

    def _nest(self, line, idx, level):
        """idx から始まる段 level の単位を組む（caxx.c の nest_unit()）。

        段 level の区切り（`&` が level 個）で結んだものは段 level の入れ子のバンドル。無ければ、
        深い段の区切りがあれば段 level + 1 の単位、それも無ければ命令 1 つ。深い段ほど強く結ぶ。
        段 level の単位は、それより浅い区切り・スロットの区切り・行の終わりで終わる。
        """
        deeper = False
        j = idx
        while j < len(line) and line[j] not in (VLIW_SEP, VLIW_STOP):
            if line[j] == VLIW_NEST:
                r = self._sub_run(line, j)
                if r < level:
                    break
                if r == level:
                    return self._subbundle(line, idx, level)
                deeper = True
                j += r
                continue
            j += 1
        if deeper:
            return self._nest(line, idx, level + 1)
        return self.lineassemble2(line, idx)

    def _sub_collect(self, line, idx, level, posmap):
        """段 level の入れ子のバンドルの命令（段 level + 1 の単位）を 1 つずつ組む。

        -o のパス2では、書いた順 j 番目の命令の参照を仮のワード位置 (level << 20) + (j << 12) から積む。
        `!!@` は posmap があればその位置、無ければ書いた順の番号。返り値は
        (成否, 命令のワード列の並び, 索引の並び, 変数の写しの並び, 次の位置)。
        """
        st = self.state
        vl = st.vliw
        e = st.elf
        trk = self.vliw_proc.linking()
        base0 = e.widx_base
        objs, idxlst, opv = [], [], []
        vl.opv_cur = opv
        prev_in_sub = st._in_sub
        st._in_sub = True
        try:
            while True:
                j = StringUtils.skipspc(line, idx)
                if j >= len(line) or line[j] in (VLIW_SEP, VLIW_STOP, VLIW_NEST):
                    st.diag(_VLIW_EMPTY_SLOT_MSG, set_error=True)
                    return False, objs, idxlst, opv, j
                # 入れ子の命令のディレクティブ（`ad !!& .org 6`）は、組む（実行する）前にエラー。
                if line[j] == '.':
                    st.diag(_VLIW_DIR_SLOT_MSG, set_error=True)
                    return False, objs, idxlst, opv, j
                if trk:
                    self.vliw_proc._track_slot((level << 20) + (len(objs) << 12))
                k = len(objs)
                vl.pos = posmap[k] if posmap is not None and k < len(posmap) else k
                vl.nest[level][1:] = [k, vl.pos]
                # 入れ子の命令の頭でもディレクティブの状態を行の頭と同じに戻す。
                self._line_dir_reset()
                self._vliw_pre()
                idxs, objl, flag, idx = self._nest(line, j, level + 1)
                if not flag:
                    return False, objs, idxlst, opv, idx
                objs.append(objl)
                idxlst.append(int(idxs))
                opv.append(self.vliw_proc._opsnap())
                j = StringUtils.skipspc(line, idx)
                if self._sub_run(line, j) == level:
                    idx = j + level
                    continue
                return True, objs, idxlst, opv, j
        finally:
            st._in_sub = prev_in_sub
            if trk:
                e.widx_base = base0
                e.current_word_idx = -1

    def _sub_discard(self, sw0):
        """仮のワード位置 sw0 から後ろに積んだ -o の参照・ヒント・欄の境目・入れ子の欄を捨てる。"""
        st = self.state
        e = st.elf
        e.label_refs_seen = [r for r in e.label_refs_seen if r[2] < sw0]
        e.insn_reloc_hint = {k: v for k, v in e.insn_reloc_hint.items()
                             if (k[1] if isinstance(k, tuple) else k) < sw0}
        st._elf_field_breaks = {b for b in st._elf_field_breaks if b < sw0}
        st._elf_data_fields = {b for b in st._elf_data_fields if b < sw0}
        e.sub_fields = [f for f in e.sub_fields if f[0] < sw0]

    def _subbundle(self, line, idx, level):
        """段 level の入れ子のバンドルを組む（_subbundle_body()）。組む間、段 level の命令の数・番号・位置を
        `!!!(n)`・`!!#(n)`・`!!@(n)` のために覚える（caxx.c の subbundle()）。
        """
        vl = self.state.vliw
        if not vl.nest:
            vl.pos_outer = vl.pos
        vl.nest[level] = [self._sub_count(line, idx, level), 0, 0]
        try:
            return self._subbundle_body(line, idx, level)
        finally:
            del vl.nest[level]
            vl.used_at.discard(level)

    def _subbundle_body(self, line, idx, level):
        """段 level の区切りで結んだ命令を、その段の `nest=` の入れ子のバンドルとして 1 語に組む
        （caxx.c の subbundle()）。

        命令は _sub_order() が組んで並べ、スロットのマスクとテンプレートのマスクへ詰める。関数があれば
        (値, !!#, !!!) で呼び、出したワードを返す。返り値は lineassemble2() と同じ形（インデックスは 0）。
        """
        st = self.state
        decl = st.vliw.sub_decl(level)
        if decl is None:
            st.diag(f" error - '{_sub_sep_text(level)}' joins the instructions of a nested bundle of "
                    f"level {level}, but the pattern file has no .vliw nest={level}.", set_error=True)
            return 0, [], False, idx
        base0 = st.elf.widx_base
        r, idx = self._sub_order(line, idx, level, decl)
        if r is None:
            return 0, [], False, idx
        objs, opv, k, perm, shape = r
        bits, _n, tm, sms, fn = shape
        x = self.vliw_proc.epic_template(k, opv, level)
        u = st.bts
        little = st.endian == 'little'
        w = _vliw_deposit(tm, int(x) & ((1 << bin(tm).count('1')) - 1))
        for s, j in enumerate(perm):
            w |= _vliw_deposit(sms[s], _w2i(objs[j], _vw(bin(sms[s]).count('1'), u), u, little))
        trk = self.vliw_proc.linking()
        gpre = None
        if fn:
            dname = f'.vliw nest={level}'
            if fn not in st.func_defs:
                st.diag(f" error - {dname}: no function named '{fn}'.", set_error=True)
                return 0, [], False, idx
            gpre = _mini_gcopy(st.mini_globals) if trk else None
            try:
                out = self._sub_call(fn, w)
            except MiniLangError as e:
                st.diag(f" error - {e}", set_error=True)
                return 0, [], False, idx
            except RecursionError:
                st.diag(f" error - {dname}: '{fn}': expression nesting too deep.", set_error=True)
                return 0, [], False, idx
        else:
            out = _i2w(w, _vw(bits, u), u, little)
        if trk and not _SubRelocs(self, level, perm, w, out, base0, shape, gpre).run():
            return 0, [], False, idx
        return 0, out, True, idx

    def _sub_call(self, fn, w):
        """入れ子の束の値 w で `func=` の関数 fn を (値) で呼び、出したワード（返り値も）を返す。"""
        st = self.state
        f = st.func_defs[fn]
        with _mini_stack():
            words, ret = MiniInterp(st, self.expr_eval).run(f, [w], (f.file, f.line))
        return [_mini_wrap(v) for v in _mini_words(words, ret)]

    def _sub_order(self, line, start, level, decl):
        """段 level の入れ子の命令を組み、索引の並びで `.epic` を引いて並べ方を決める。

        命令は索引（第 4 欄）を持つパターン行だけで組む（深い段の入れ子は索引 0 の 1 つの命令）。命令が
        まだ組んでいない命令の `変数[k]` を読めば 1 回目の写しを読んで、`!!@` を読み並べ方で順が変われば
        並べた後の位置で、組み直す（ミニ言語のグローバルと -o の参照はこの入れ子の前へ戻す）。
        返り値は ((命令のワード列の並び, 変数の写しの並び, `.epic` の行, 並べ方, 形) か None, 次の位置)。
        """
        st = self.state
        vl = st.vliw
        g0 = _mini_gcopy(st.mini_globals)
        pos0, used0 = vl.pos, vl.pos_used
        # 入れ子の中の命令の式の `変数[k]` はこの入れ子の命令を読む（外の束の文脈は後で戻す）。
        opv0 = (vl.opv_cur, vl.opv_full, vl.opv_fwd, vl.opv_n)
        vl.opv_full, vl.opv_fwd, vl.opv_n = None, False, self._sub_count(line, start, level)
        posmap = None

        def rewind():
            if self.vliw_proc.linking():
                self._sub_discard(level << 20)
            st.mini_globals = _mini_gcopy(g0)

        try:
            while True:
                vl.pos_used = False
                vl.used_at.discard(level)
                ok, objs, idxlst, opv, idx = self._sub_collect(line, start, level, posmap)
                if not ok:
                    return None, idx
                if vl.opv_fwd and vl.opv_full is None:
                    vl.opv_full = opv
                    rewind()
                    continue
                k = self.vliw_proc.epic_row(idxlst, 0)
                # 副命令の error_patterns が成り立った（診断を出して語が空）なら、重ねて出さない。
                if k is None or (st.had_error and any(not o for o in objs)):
                    return None, idx
                shape = self._sub_shape(k[4], level, decl)
                if shape is None:
                    return None, idx
                perm = _epic_order(k, idxlst)
                if not self._sub_fits(objs, perm, shape):
                    return None, idx
                if ((vl.pos_used or level in vl.used_at) and posmap is None
                        and perm != list(range(len(perm)))):
                    posmap = [perm.index(q) for q in range(len(perm))]
                    rewind()
                    continue
                return (objs, opv, k, perm, shape), idx
        finally:
            vl.pos, vl.pos_used = pos0, used0
            vl.opv_cur, vl.opv_full, vl.opv_fwd, vl.opv_n = opv0

    def _sub_shape(self, num, level, decl):
        """`.epic` の番号 num の入れ子の束の形（使えなければ診断を出して None）。

        番号があれば、その `.vliw format=` のマスクをこの段の `nest=`（decl）のマスクの代わりに使う
        （束のビット数を書いていればそのビット数）。
        """
        if not num:
            return decl
        st = self.state
        dname = f'.vliw nest={level}'
        bits, n, _tm, _sms, fn = decl
        lay = st.vliw.formats.get(num)
        if lay is None:
            st.diag(f" error - VLIW: no .vliw format={num}.", set_error=True)
            return None
        bits = lay[2] or bits
        if bits > 256 or max((lay[0],) + lay[1]).bit_length() > bits:
            st.diag(f" error - VLIW: .vliw format={num} does not fit a nested bundle "
                    f"of {dname} (at most 256 bits and the masks within the bits).", set_error=True)
            return None
        if any(bin(m).count('1') > n for m in lay[1]):
            st.diag(f" error - VLIW: a slot mask of .vliw format={num} must have "
                    f"1 to {n} bits set (the instruction bits of {dname}).", set_error=True)
            return None
        return bits, n, lay[0], lay[1], fn

    def _sub_fits(self, objs, perm, shape):
        """並べた命令の数と長さが、入れ子の束のスロットに合うか（合わなければ診断を出す）。"""
        st = self.state
        _bits, n, _tm, sms, _fn = shape
        # スロット s の命令はそのマスクの幅を入れる u ビット（.bits）のワードの数。
        sizes = [_vw(bin(m).count('1'), st.bts) for m in sms]
        if len(objs) <= len(sms) and all(len(objs[j]) == sizes[q] for q, j in enumerate(perm)):
            return True
        if len(set(sizes)) <= 1:
            st.diag(f" error - VLIW: a nested bundle holds at most {len(sms)} instruction(s) "
                    f"of {n} bits each.", set_error=True)
        else:
            st.diag(f" error - VLIW: a nested bundle holds at most {len(sms)} instruction(s), "
                    f"each of the bytes of its slot ({', '.join(map(str, sizes))}).", set_error=True)
        return False

    def lineassemble2(self, line, idx):
        """1 命令（VLIW なら 1 スロット）をアセンブルする。返り値は (インデックス, ワード列, 成否, 次の位置)。

        候補のパターンをすべて照合し、特異度スコアが最良のものの error_patterns を評価して、
        通れば binary_list からワード列を作る。
        """
        st = self.state
        l, idx = StringUtils.get_param_to_spc(line, idx)
        l2, idx = StringUtils.get_param_to_eon(line, idx)
        # 落とすのはスペースとタブだけ（caxx.c の lineassemble2_impl() と同じ）。
        l = l.rstrip(' \t').replace(' ', '')
        l2 = l2.rstrip(' \t')
        # 未定義ラベルの印はこの命令の評価だけのもの（前の行から持ち越さない）。
        st.error_undefined_label = False
        # 組み込みディレクティブ（`.org $$+4` など）は通し番地で読む。
        st._sec_frame = False

        lu = StringUtils.upper(l)
        if st.textmode and lu in _TEXTMODE_TEXT_ONLY_DIRS:
            return self._passthru_line(l, l2, idx)
        h, kind = self._adir_table.get(lu, (None, None))
        if h is None and lu.startswith('.CFI_'):
            h, kind = self.asm_directive_proc.cfi_processing, 'dir'
        if kind == 'dir':
            h(l, l2)
            return self._dir_line_done(l, l2, idx)
        if kind == 'data':
            return 0, h(l, l2), True, idx
        if kind == 'ascii':
            if not h(l, l2) and st.should_report_errors():
                st.diag(f" error - {lu}: failed to process string argument: {l2!r}", set_error=True)
            return 0, [], True, idx
        if kind == 'include':
            h(l, l2)
            st.comment_text = ''
            st.indent_text = ''
            return 0, [], True, idx

        if l == "":
            if st.textmode and (st.label_text or st.comment_text):
                return 0, [], True, idx
            return 0, [], False, idx

        # ここからはパターンの照合。-o / -E ではセクション相対で読む（_sec_frame）。
        st._sec_frame = True
        lin = StringUtils.reduce_spaces((l + ' ' + l2) if l2 else l)
        best, hit_sentinel, idxs, first_match_exc, exc_log = self._match_line(lin)

        if best is not None and exc_log and (st.verbose or st.debug):
            _other_plns = sorted({e[0] for e in exc_log if e[0] != best['pln']})
            if _other_plns:
                st.diag(f" warning - {len(_other_plns)} other candidate pattern(s) at line(s) "
                        f"{_other_plns} raised an exception during matching and were skipped "
                        f"in favor of pattern line {best['pln']}.  "
                        f"[{st.current_file}:{st.ln}]", set_error=False)

        objl = []
        se = oerr = False
        pln, pl = 0, ""
        if best is not None:
            idxs, objl, oerr = self._assemble_best(best)
            pln, pl = best['pln'], best['pat']
        elif hit_sentinel:
            pass
        elif first_match_exc is not None:
            pln, pl = first_match_exc
            oerr = True
        else:
            se = True

        if se and st.passthru:
            return self._passthru_line(l, l2, idx)

        if st.should_report_errors():
            _loc = f"  [{st.current_file}:{st.ln}]"
            if st.error_undefined_label:
                st.had_error = True
                st.diag(f" error - Undefined label in expression.{_loc}", set_error=False)
                return 0, [], False, idx
            if se:
                st.had_error = True
                st.diag(f" error - Syntax error.{_loc}", set_error=False)
                return 0, [], False, idx
            if oerr:
                st.had_error = True
                st.diag(f" error - Illegal syntax in assemble line or pattern line.{_loc}", set_error=False)
                if st.debug:
                    st.diag(f"   (pattern {pln}: {pl})", set_error=False)
                return 0, [], False, idx

        return idxs, objl, True, idx

    @staticmethod
    def _mnemonic_at_head(lin, pfx, closed):
        """ソース行 lin（空白は飛ばす）の頭が、パターンの先頭大文字列 pfx か。

        closed（書式の大文字列がそこで閉じる）なら、続く文字が語を続けないときだけ真。
        """
        k = 0
        for ci, ch in enumerate(lin):
            if ch == ' ':
                continue
            if _AUP1.get(ch, ch) != pfx[k]:
                return False
            k += 1
            if k == len(pfx):
                return not (closed and ci + 1 < len(lin) and lin[ci + 1] in _WORD_CHARS)
        return False

    def _match_line(self, lin):
        """ソース行 lin を候補のパターンすべてと照合し、特異度スコアが最良のものを選ぶ。

        候補は always（鍵の無い行とディレクティブ）と索引で引いた行を行番号順に合流させたもの。
        ディレクティブ行はその場で処理する（持ち上げた範囲は 1 度だけ処理して写しを取る）。
        返り値は (採択の記録か None, 番兵行 `::` に当たったか, 番兵のインデックス,
        最初に例外を出した (行番号, 行), 例外の記録)。
        """
        st = self.state
        self._vliw_pre()
        _isdir = st.pat_isdir
        _pat = st.pat
        _dirfn = st.pat_dirfn
        _always = st.pat_always
        _cand = _pat_candidates(st.pat_index, st.pat_maxkey, lin)
        _na = len(_always)
        _nc = len(_cand)
        _hoist = st.hoist_rows
        _ai = st.hoist_first_ai if (_hoist and st.hdrsnap is not None) else 0
        _ci2 = 0
        _hoist_diag0 = st.diag_count
        _vl = st.vliw
        best = None
        hit_sentinel = False
        idxs = 0
        first_match_exc = None
        exc_log = []

        if st.unordered:
            # `.unordered` ではディレクティブ行を決めておいた順に全部処理してから、パターンだけを試す。
            for _row in st.pat_dirorder:
                self._clear_vars()
                _fn = _dirfn[_row]
                if _fn is not None:
                    _fn(_pat[_row])

        while True:
            if _ai < _na:
                _row = _always[_ai]
                if _ci2 < _nc and _cand[_ci2] < _row:
                    _row = _cand[_ci2]
                    _ci2 += 1
                    _from_always = False
                else:
                    _ai += 1
                    _from_always = True
            elif _ci2 < _nc:
                _row = _cand[_ci2]
                _ci2 += 1
                _from_always = False
            else:
                break

            i = _pat[_row]
            pln = _row + 1

            if _hoist and st.hdrsnap is None and _row >= _hoist:
                if st.diag_count != _hoist_diag0:
                    _hoist = 0
                    st.hoist_rows = 0
                else:
                    self._hdrsnap_take()

            if i is None:
                continue

            if _isdir[_row]:
                self._clear_vars()
                _fn = _dirfn[_row]
                if _fn is not None and _fn(i):
                    continue

            if not any(i):
                continue

            # `nest=` があるとき（その行までに処理したとき）、索引（第 4 欄）を持つ行は入れ子の
            # バンドルの中だけ、持たない行は外だけ。
            if _vl.sub is not None and i[0] != '' and (len(i) > 3 and i[3] != '') != st._in_sub:
                continue

            if i[0] == '':
                hit_sentinel = True
                if best is None:
                    self._clear_vars()
                    idxs, _ = self.expr_eval.expression_pat(i[3], 0)
                break

            if _from_always:
                _pfx, _closed = _lead_caps(i[0])
                if _pfx and not self._mnemonic_at_head(lin, _pfx, _closed):
                    continue

            self._clear_vars()
            st.error_undefined_label = False
            st.expcaps = CAPS_ASM
            saved = self.pattern_matcher._try_save()

            _cand_diags = []
            try:
                st._in_match_attempt = True
                st.diag_capture_begin()
                _match_result = self.pattern_matcher.match0(lin, i[0])
            except self._MATCH_EXC as _pat_exc:
                _match_result = False
                if first_match_exc is None:
                    first_match_exc = (pln, i)
                exc_log.append((pln, i, type(_pat_exc).__name__, str(_pat_exc)))
            finally:
                st._in_match_attempt = False
                _cand_diags = st.diag_capture_take()

            if _match_result is True:
                score = self.pattern_matcher.last_match_score
                if best is None or score < best['score']:
                    best = {
                        'score': score,
                        'pln':   pln,
                        'pat':   i,
                        'vars':  dict(st.vars),
                        'vars_undef': dict(st.vars_undef),
                        'vars_float': dict(st.vars_float),
                        'vars_text': dict(st.vars_text),
                        'vars_sub': dict(st.vars_sub),
                        'refs':  st.elf.label_refs_seen[saved[5]:],
                        'v2l':   dict(st.elf.var_to_label),
                        'hint':  dict(st.elf.insn_reloc_hint),
                        'rrt':   dict(st.elf.ref_rtypes),
                        'dir':   self._snap_dirstate(),
                        'error_undefined_label': st.error_undefined_label,
                        'diags': _cand_diags,
                    }

                self.pattern_matcher._try_restore(saved)

            st.error_undefined_label = False
        return best, hit_sentinel, idxs, first_match_exc, exc_log

    def _assemble_best(self, best):
        """採択したパターン best の状態（束縛・ディレクティブ・-o の参照）を戻し、
        error_patterns を見て、通れば binary_list からワード列を作る。

        先に長さだけを測って pc_instr_end（`$.`）を決める。返り値は (インデックス, ワード列,
        評価で例外が出たか)。パス1の例外は長さだけを測る形でやり直す（前方参照のため）。
        """
        st = self.state
        i = best['pat']
        idxs = 0
        objl = []
        oerr = False

        self._restore_dirstate(best['dir'])
        st.vars = dict(best['vars'])
        st.vars_undef = dict(best['vars_undef'])
        st.vars_float = dict(best['vars_float'])
        st.vars_text = dict(best['vars_text'])
        st.vars_sub = dict(best['vars_sub'])
        st.elf.label_refs_seen.extend(best['refs'])
        st.elf.var_to_label = dict(best['v2l'])
        st.elf.insn_reloc_hint = dict(best['hint'])
        st.elf.ref_rtypes = dict(best['rrt'])
        st.error_undefined_label = best['error_undefined_label']
        st.diag_replay(best['diags'])
        st.expcaps = CAPS_ASM
        # ミニ言語のグローバルは、長さの測定・本番・やり直しのどれもこの行の前の値から始める。
        # 残るのは本番（error_patterns が通ったとき）の結果だけ（caxx.c の lineassemble2_impl() と同じ）。
        _g0 = _mini_gcopy(st.mini_globals)

        try:
            st.pc_instr_start = st.pc
            st.pc_instr_end = st.pc_instr_start
            _probe_sm_saved = st.relax.pass1_size_mode
            _probe_refs_len = len(st.elf.label_refs_seen)
            _probe_widx_saved = st.elf.current_word_idx
            _probe_hint_saved = dict(st.elf.insn_reloc_hint)
            st.relax.pass1_size_mode = True
            try:
                st.mini_globals = _mini_gcopy(_g0)
                _probe_objl = self.obj_gen.makeobj(i[2])
                st.pc_instr_end = st.pc_instr_start + len(_probe_objl)
            except Exception:
                pass
            finally:
                st.relax.pass1_size_mode = _probe_sm_saved
                del st.elf.label_refs_seen[_probe_refs_len:]
                st.elf.current_word_idx = _probe_widx_saved
                st.elf.insn_reloc_hint = _probe_hint_saved
                st.error_undefined_label = best['error_undefined_label']
            st.mini_globals = _mini_gcopy(_g0)
            err_triggered, _err_code = self.directive_proc.error(i[1])
            st.mini_globals = _mini_gcopy(_g0)
            if not err_triggered:
                objl = self.obj_gen.makeobj(i[2])
            idxs, _ = self.expr_eval.expression_pat(i[3], 0)
        except self._MATCH_EXC as _exc:
            if st.relax.pas == 1:
                if st.debug:
                    print(f" [pass1 forward-ref fallback] {type(_exc).__name__}: {_exc}", file=sys.stderr)
                    traceback.print_exc()
                try:
                    st.relax.pass1_size_mode = True
                    st.mini_globals = _mini_gcopy(_g0)
                    objl = self.obj_gen.makeobj(i[2])
                    idxs, _ = self.expr_eval.expression_pat(i[3], 0)
                except self._MATCH_EXC:
                    objl = []
                finally:
                    st.relax.pass1_size_mode = False
                    st.error_undefined_label = False
            else:
                oerr = True
        return idxs, objl, oerr

    def _text_words(self, txt):
        """テキストを出力ワードの並びにする（UTF-8 の 1 バイトが 1 ワード）。"""
        words = list(txt.encode('utf-8', errors='surrogateescape'))
        _word_mask = (1 << self.state.bts) - 1 if self.state.bts > 0 else 0xFF
        if (any(_v > _word_mask for _v in words)
                and not self.state.relax.pass1_size_mode
                and self.state.should_report_errors()):
            self.state.diag(f" warning - .passthru: one or more bytes exceed the "
                            f"output word width ({self.state.bts} bit(s)) and were "
                            f"truncated (high bits discarded): {txt!r}", set_error=False)
        return words

    def _passthru_line(self, l, l2, idx):
        """`.passthru` のとき、当たらなかった行をそのまま出す。"""
        txt = ((l + ' ' + l2) if l2 else l).translate(_SRC_UNESC)
        self.state.error_undefined_label = False
        objl = self._text_words(txt)
        self.state.asmtext = txt
        self.state.asmtext_disp = '"%s"' % asmtext_escaped(txt)
        return 0, objl, True, idx

    def lineassemble(self, line, indent=None):
        """ソース 1 文を処理する（ラベル・`!!` の分解・テキスト置換モード・-o のリロケーション）。

        indent は `::` で並べた 2 つ目からの文の、`.textmode` の字下げ（行の頭の空白）。
        """
        st = self.state
        _ind = line[:len(line) - len(line.lstrip(' \t'))] if indent is None else indent
        _ind = _ind[:511]
        st.indent_text = _ind if st.textmode else ''
        line = StringUtils.normalize_ws(line)
        line, _cmt = StringUtils.split_comment_asm(line)
        st.comment_text = _cmt if st.textmode else ''
        if line == '' and not st.comment_text:
            return False
        if VLIW_BADSUB in line:
            if st.should_report_errors():
                st.diag(_VLIW_BADSUB_MSG, set_error=True)
            return False

        self._line_dir_reset()

        st.label_text = ''
        st._data_dir_line = False
        line = self.asm_directive_proc.label_processing(line)
        # `#>名前` の先読み: ラベルを除いて空でない行を数え、組み終えたらグローバルの値を積む。
        la = st.lookahead
        if la.names and line.strip(' \t'):
            la.line = la.count
            try:
                return self._lineassemble_rest(line)
            finally:
                la.record(st.mini_globals)
        return self._lineassemble_rest(line)

    def _lineassemble_rest(self, line):
        """lineassemble() のラベルの後ろ（`!!` の分解・テキスト置換モード・-o のリロケーション）。"""
        st = self.state
        # 束の先頭のスロットのディレクティブ（`.org 6 !! ad ...`）も、2 つ目以降のスロットと同じくエラー。
        # 組むとディレクティブを実行してしまう（以前は黙って空のスロットにし、`.org` は束の後ろにだけ効いた）
        # ので、組む前に見る（caxx.c の lineassemble_rest()）。
        if line.lstrip(' \t')[:1] == '.' and StringUtils.get_param_to_eon(line, 0)[1] < len(line):
            st.diag(_VLIW_DIR_SLOT_MSG, set_error=True)
            return False
        # 命令の数（`!!!`）。束の途中の停止 `!!!! !!` の間の空白は数えない。
        _vparts = line.replace(VLIW_STOP, VLIW_SEP).split(VLIW_SEP)
        st.vliw.cnt = sum(1 for _p in _vparts if _p.strip(' ') != '')
        st.vliw.slot = 0
        st.vliw.pos = 0
        st.vliw.pos_used = False
        st.vliw.posmap = None
        st.vliw.opv_cur = [] if (VLIW_SEP in line or VLIW_STOP in line) else None
        st.vliw.opv_full = None
        st.vliw.opv_fwd = False
        st.vliw.opv_n = st.vliw.cnt
        st.vliw.nest = {}
        st.vliw.pos_outer = 0
        st.vliw.used_at = set()

        if st.elf.objfile and st.relax.pas == 2:
            e = st.elf
            e.tracking = True
            e.label_refs_seen = []
            e.current_word_idx = -1
            e.var_to_label = {}
            e.capturing_var = None
            e.insn_reloc_hint = {}
            e.ref_rtypes = {}
            e.sub_fields = []
            st._elf_field_breaks = set()
            st._elf_data_fields = set()

        # pack でバンドルを組み直すときに、ミニ言語のグローバルをバンドルの前の値へ戻す。
        st.mini_line_snap = _mini_gcopy(st.mini_globals)
        try:
            idxs, objl, flag, idx = self.lineassemble_slot(line, 0)
        finally:
            st.elf.tracking = False
            st._sec_frame = False

        if not flag:
            # 先頭のスロットが空の行（`!!ad ...`、`!!!!` だけ）はエラー（caxx.c の lineassemble()）。
            _vl = line.lstrip(' \t')
            if _vl[:1] in (VLIW_SEP, VLIW_STOP, VLIW_NEST) and st.should_report_errors():
                st.diag(_VLIW_EMPTY_SLOT_MSG, set_error=True)
            return False

        if st.textmode and not st.vliw.flag:
            self._textmode_decorate(objl)

        if (st.eol and objl and not st.vliw.flag
                and not st._data_dir_line):
            objl.append(ord('\n'))

        # `.vliw` の無いパターンファイルで `!!` が続く行はエラー（caxx.c の lineassemble()）。
        _vrest = line[idx:].lstrip(' ')
        if not st.vliw.flag and _vrest[:1] in (VLIW_SEP, VLIW_STOP):
            if st.should_report_errors():
                st.diag(_VLIW_NO_VLIW_MSG, set_error=True)
            return False
        # `nest=` の無いパターンファイルで `!!&` が続く行もエラー（caxx.c の lineassemble()）。
        if _vrest[:1] == VLIW_NEST:
            if st.should_report_errors():
                st.diag(_VLIW_NO_SUB_MSG, set_error=True)
            return False

        if not st.vliw.flag or (idx >= len(line) or line[idx] not in (VLIW_SEP, VLIW_STOP)):
            of = len(objl)
            if (st.elf.objfile and st.relax.pas == 2 and objl
                    and (st.elf.label_refs_seen or st.elf.sub_fields)):
                self._line_relocations(objl)

            if st.elf.gen_debug and st.relax.pas == 2 and of > 0:
                st.elf.line_map.append(
                    (st.current_section, st.pc,
                     st.current_file, st.ln))

            for cnt in range(of):
                self.binary_writer.outbin(st.pc + cnt, objl[cnt])
            st.pc += of
        else:
            vflag = False
            try:
                vflag = self.vliw_proc.vliwprocess(line, idxs, objl, idx)
            except Exception as _vliw_exc:
                if st.should_report_errors():
                    st.diag(" error - Some error(s) in vliw definition.", set_error=True)

                    if st.verbose or st.debug:
                        print(f"   ({type(_vliw_exc).__name__}: {_vliw_exc})", file=sys.stderr)
            return vflag

        return True

    def _line_relocations(self, objl):
        """この行のワード列 objl に、-o のリロケーションを付ける（_LineRelocs）。"""
        _LineRelocs(self, objl).run()

    def _textmode_decorate(self, objl):
        """`.textmode` で、行のラベル・コメント・字下げの綴りをワード列の前後に足す。"""
        st = self.state
        if st.label_text and (st.asmtext is not None or not objl):
            _lpfx = st.label_text
            _ltxt = st.asmtext
            if _ltxt:
                _lpfx += ' '
            _lbytes = list(_lpfx.encode('utf-8', errors='surrogateescape'))
            objl[0:0] = _lbytes
            st.asmtext = _lpfx + (_ltxt or '')
            st.asmtext_disp = '"%s"' % asmtext_escaped(st.asmtext)
            self._shift_refs(len(_lbytes))

        if st.comment_text and (st.asmtext is not None or not objl):
            _ctxt = st.comment_text
            _cur = st.asmtext or ''
            _csfx = (' ' + _ctxt) if _cur else _ctxt
            objl.extend(self._text_words(_csfx))
            st.asmtext = _cur + _csfx
            st.asmtext_disp = '"%s"' % asmtext_escaped(st.asmtext)

        if st.indent_text and st.asmtext:
            _itxt = st.indent_text
            _ibytes = list(_itxt.encode('utf-8', errors='surrogateescape'))
            objl[0:0] = _ibytes
            st.asmtext = _itxt + st.asmtext
            st.asmtext_disp = '"%s"' % asmtext_escaped(st.asmtext)
            self._shift_refs(len(_ibytes))

    def _shift_refs(self, n):
        """行の頭に n ワード足したぶん、積んだラベル参照のワード位置をずらす。"""
        if n:
            self.state.elf.label_refs_seen = [
                (nm, v, (w + n) if w >= 0 else w) for (nm, v, w) in self.state.elf.label_refs_seen]

    def lineassemble0(self, line):
        """1 行を処理する外枠。`::` で並べた文は 1 つずつ組む（行番号は同じ。split_statements()）。"""
        cleaned = line.replace('\n', '').replace('\r', '')
        stmts = StringUtils.split_statements(cleaned)
        if len(stmts) < 2:
            f = self._statement0(stmts[0] if stmts else '', cleaned, None)
        else:
            _ind = cleaned[:len(cleaned) - len(cleaned.lstrip(' \t'))]
            f = True
            for k, s in enumerate(stmts):
                f = self._statement0(s, s, _ind if k else None) and f
        self.state.ln += 1
        return f

    def _statement0(self, text, shown, indent):
        """1 文を処理する。shown は -v の一覧に出す綴り。診断の重複の抑止は文ごと。"""
        st = self.state
        st._diag_line_seen.clear()
        _show = (st.relax.pas == 2 and st.verbose) or st.relax.pas == 0
        if _show:
            # 外側の行（.include）の一覧が閉じていなければここで改行する（caxx.c の listing_open）。
            if st._listing_open:
                print("")
            st.cl = shown
            print("%016x " % st.pc, end='')
            print(f"{st.current_file} {st.ln} {st.cl} //", end='')
            st._listing_open = True
        st.asmtext = None
        st.asmtext_disp = None
        f = self.lineassemble(text, indent)
        # `.textmode` の -V は、-b に書いたバイト列をそのまま標準出力に出す（.emit の分も）。
        _tb = self.binary_writer.text_bytes
        if _tb:
            sys.stdout.write(bytes(_tb).decode('utf-8', 'surrogateescape'))
            _tb.clear()
        if st.asmtext is not None and st.relax.pas in (0, 2):
            if _show:
                print(' %s' % (st.asmtext_disp or ''), end='')
            elif st.text_output and not st.textmode:
                print(st.asmtext)
        st.asmtext = None
        st.asmtext_disp = None
        if _show and st._listing_open:
            print("")
        if _show:
            st._listing_open = False
        return f

    def register_elfdecls(self, pat):
        """パターンファイル中の ELF 記述ディレクティブを先に読んでおく。"""
        for i in pat:
            if i and i[0] in _ELF_DECL_HANDLERS:
                getattr(self.directive_proc, _ELF_DECL_HANDLERS[i[0]])(i)
        self.check_elfdecls()

    def elf_desc_text(self):
        """`--elfdesc` — 実効の ELF マシン記述を `.elf builtin=0` から始まる宣言の形で返す。

        組み込みの表なしで同じ ELF が出る。型は名前（無ければ番号）。caxx.c の elf_desc_print() と同じ。
        """
        st = self.state
        e = st.elf
        tbl = elf_machine_table(st)
        named = tbl['named']

        def tname(rt):
            nm = tbl['reverse'].get(rt, '')
            if nm and named.get(nm) == rt:
                return nm
            return str(rt)

        nm = tbl['name']
        l = ".elf builtin=0 machine=%d" % e.machine
        if nm and nm != "machine %d" % e.machine:
            l += ' name="%s"' % nm if ' ' in nm else ' name=' + nm
        l += " class=%d rela=%d pcguess=%d" % (64 if tbl['elfclass'] == 2 else 32,
                                               1 if tbl['is_rela'] else 0,
                                               1 if tbl['pcrel_guess'] else 0)
        if e.decl_relax is not None:
            l += " relax=%d" % e.decl_relax
        l += " unit=%s" % tbl['unit']
        if tbl['rinfo']:
            l += " rinfo=%s" % tbl['rinfo']
        out = [l]
        l = ".elf "
        # 型 0（その幅には型が無い）は書かない。
        for nb in sorted(tbl['width_guess']):
            if tbl['width_guess'][nb]:
                l += "data%d=%s " % (nb, tname(tbl['width_guess'][nb]))
        out.append(l + "extern=%s dwarf=%s" % (tname(tbl['extern_default']), tname(tbl['dwarf_abs'])))
        if tbl['diff']:
            out.append(".elf " + ' '.join("diff%d=%s,%s" % (w, tname(tbl['diff'][w][0]), tname(tbl['diff'][w][1]))
                                           for w in sorted(tbl['diff'])))
        hdr = [k for k in _ELF_HDR_KEYS if k in e.decl_hdr]
        if hdr:
            out.append(".elf " + ' '.join("%s=0x%x" % (k, e.decl_hdr[k]) for k in hdr))

        def attrs(rt):
            a = ''
            if rt in tbl['field']:
                m, off, sh, bias = tbl['field'][rt]
                a += " mask=0x%x" % m
                for k, v in (('offset', off), ('shift', sh), ('bias', bias)):
                    if v:
                        a += " %s=%d" % (k, v)
            if rt in tbl['resolve']:
                a += " resolve"
            if rt in tbl['anchor']:
                a += " anchor"
            if rt in tbl['unaligned']:
                a += " unaligned=%s" % tname(tbl['unaligned'][rt])
            if rt in tbl['diff_t']:
                a += " diff=%s,%s" % (tname(tbl['diff_t'][rt][0]), tname(tbl['diff_t'][rt][1]))
            for crt, csym in tbl['extra'].get(rt, ()):
                a += " extra=%s%s" % (tname(crt), ",1" if csym else '')
            if rt in tbl['encode']:
                a += " encode=%s%s" % (tbl['encode'][rt], ',1' if rt in tbl['encode_rng'] else '')
            return a

        for tn, rt in named.items():
            w = tbl['reloc_bytes'].get(rt, 0)
            line = ".elftype %s = %d" % (tn, rt)
            if w:
                line += " width=%d" % w
            # 同じ番号の別名には、幅と PC 相対だけを書く。
            a = (" pc" if rt in tbl['pc_rel'] else '') + (attrs(rt) if tname(rt) == tn else '')
            out.append(line + a)
        # 名前の無い型の性質は番号で書く。
        rts = set()
        for k in ('field', 'resolve', 'anchor', 'unaligned', 'diff_t', 'extra', 'encode'):
            rts.update(tbl[k])
        for rt in sorted(rts):
            if tname(rt) == str(rt):
                a = attrs(rt)
                if a:
                    out.append(".elftype %d%s" % (rt, a))
        if e.decl_cfi is not None:
            ra, ca, da, pad = e.decl_cfi
            out.append(".elfcfi ra=%d code=%d data=%d%s" % (ra, ca, da, " pad=%d" % pad if pad else ''))
        for t in e.decl_cfiinit:
            out.append(".elfcfi init %s" % t)
        if e.decl_cfireg:
            out.append(".elfcfi reg " + ' '.join("%s=%d" % (nm, e.decl_cfireg[nm])
                                                   for nm in sorted(e.decl_cfireg)))
        for sn in sorted(set(e.decl_sec) | set(e.decl_link)):
            line = ".elfsection %s " % sn
            a = ''
            if sn in e.decl_sec:
                d = e.decl_sec[sn]
                a += " flags=0x%x" % d[0]
                for k, key in ((1, 'type'), (2, 'align'), (3, 'entsize')):
                    if d[k] is not None:
                        a += " %s=%d" % (key, d[k])
            if sn in e.decl_link:
                for key, v in zip(('link', 'info'), e.decl_link[sn]):
                    if v or key == 'link':
                        a += ' %s="%s"' % (key, v) if ' ' in v else ' %s=%s' % (key, v)
            out.append(line + a[1:])
        for (gn, sig, fl, mem) in e.decl_group.values():
            out.append(".elfgroup %s sig=%s flags=0x%x members=%s" % (gn, sig, fl, ','.join(mem)))
        return '\n'.join(out) + '\n'

    def coff_desc_text(self):
        """`--elfdesc --objfmt coff` — COFF の宣言。caxx.c の coff_desc_print() と同じ並びと書式。"""
        e = self.state.elf
        out = []

        def line(head, d, keys):
            a = ''
            for k, fmt in keys:
                v = d.get(k)
                if v is not None:
                    v = fmt % v
                    a += ' %s="%s"' % (k, v) if ' ' in v else ' %s=%s' % (k, v)
            out.append(head + a)

        if e.decl_coff:
            line('.coff', e.decl_coff, (
                ('machine', '0x%x'), ('flags', '0x%x'), ('time', '%d'), ('align', '%d'), ('builtin', '%d'),
                ('bigobj', '%d'), ('weak', '%d'), ('aligncomm', '%d'), ('filealign', '%d'),
                ('endian', '%s'), ('prefix', '%s'), ('secrel', '%s'), ('file', '%s'), ('weakname', '%s'),
                ('opthdr', '%s')))
        for nm, d in e.decl_cofftype.items():
            line('.cofftype %s = %d' % (nm, d['type']), {
                **{k: v or None for k, v in d.items()},
                'pair': None if d['pair'] is None else str(d['pair']) + (d['pairfn'] and ',' + d['pairfn'])}, (
                ('width', '%d'), ('add', '%d'), ('mask', '0x%x'), ('shift', '%d'), ('offset', '%d'), ('encode', '%s'),
                ('pair', '%s')))
            out[-1] += (' noadd' if d['noadd'] else '') + (' index' if d['index'] else '')
        sel = {v: k for k, v in _COFF_SELECT.items()}
        for nm, d in e.decl_coffsec.items():
            line('.coffsection ' + nm, {**d, 'select': sel.get(d.get('select'))}, (
                ('flags', '0x%x'), ('set', '0x%x'), ('clear', '0x%x'), ('align', '%d'), ('vaddr', '0x%x'),
                ('vsize', '0x%x'), ('checksum', '0x%x'), ('symclass', '%d'), ('comdat', '%s'),
                ('select', '%s'), ('assoc', '%s'), ('name', '%s')))
        for nm, d in e.decl_coffsym.items():
            line('.coffsymbol ' + nm + (' = %d' % d['value'] if 'value' in d else ''), d, (
                ('name', '%s'), ('class', '%d'), ('type', '%d'), ('section', '%d'), ('aux', '%s'), ('weak', '%d'),
                ('omit', '%d'), ('default', '%s')))
        return ''.join(l + '\n' for l in out)

    def check_elfdecls(self):
        """ELF 記述の宣言に未知の型や無い関数が無いかを検査する（-o のときだけ）。"""
        if not self.state.elf.objfile:
            return
        st = self.state
        e = st.elf
        tbl = elf_machine_table(st)
        named = tbl['named']
        checks = [('.elf data', e.decl_width[w]) for w in sorted(e.decl_width)]
        checks += [(dn, t) for dn, t in (('.elf extern', e.decl_extern), ('.elf dwarf', e.decl_dwarf)) if t]
        checks += [('.elftype mask', t) for t in e.decl_field]
        checks += [('.elftype extra', tt) for t, comps in e.decl_extra.items() for tt in (t,) + tuple(comps)]
        checks += [('.elf diff', tt) for w in sorted(e.decl_diff) for tt in e.decl_diff[w]]
        checks += [('.elftype diff', tt) for t, pair in e.decl_diff_t.items() for tt in (t,) + pair]
        checks += [('.elftype unaligned', tt) for t, u in e.decl_unaligned.items() for tt in (t, u)]
        checks += [('.elftype encode', t) for t in e.decl_encode]
        for dname, t in checks:
            if _elf_decl_type(st, named, t) is None:
                st.diag(f" warning - {dname}: unknown relocation type '{t}' "
                        f"for {tbl['name']}; ignored.", set_error=False)
        fchk = [('.elftype encode', fn) for fn in e.decl_encode.values()]
        if e.coff:
            fchk += [('.cofftype ' + k, d[f]) for d in e.decl_cofftype.values()
                     for k, f in (('encode', 'encode'), ('pair', 'pairfn')) if d[f]]
            t = e.decl_coff.get('secrel')
            if t and _elf_decl_type(st, named, t) is None:
                st.diag(f" error - .coff secrel: unknown relocation type '{t}'.", set_error=True)
        if e.decl_rinfo:
            fchk.append(('.elf rinfo', e.decl_rinfo))
        for dname, fn in fchk:
            f = st.func_defs.get(fn)
            if f is None:
                st.diag(f" error - {dname}: no function named '{fn}'.", set_error=True)
            elif len(f.params) != 2:
                st.diag(f" error - {dname}: function '{fn}' must take 2 arguments.", set_error=True)

    def setpatsymbols(self, pat):
        """パターンファイルが定義するシンボルを先に集める（ソースのラベルとの衝突を検査するため）。"""
        st = self.state
        fresh = {}
        st.strsymbols = {}
        st.arrsymbols = {}
        st.arrgen += 1

        def drop(key):
            fresh.pop(key, None)
            st.strsymbols.pop(key, None)
            st.arrsymbols.pop(key, None)
            st.arrgen += 1

        for i in pat:
            if not i:
                continue
            nm = i[0]
            if nm == '.set':
                if len(i) >= 2 and i[1]:
                    key = StringUtils.upper(i[1])
                    st.symbols = dict(fresh)
                    value_field = i[2] if len(i) >= 3 else ''
                    if not self.directive_proc._setsym_special(key, value_field, bump=False):
                        fresh[key] = self.expr_eval.expression_pat(value_field, 0)[0] if value_field else 0
                elif len(i) >= 3 and i[2]:
                    fresh[StringUtils.upper(i[2])] = 0
            elif nm == '.clear set':
                if len(i) >= 3 and i[2] != '':
                    drop(StringUtils.upper(i[2]))
                else:
                    fresh = {}
                    st.strsymbols = {}
                    st.arrsymbols = {}
                    st.arrgen += 1
            elif nm == '.clear map':
                for n in self.directive_proc.clrmap_names(i):
                    drop(n)
            elif nm == '.map':
                if not st.unordered:
                    st.symbols = dict(fresh)
                    self.directive_proc.map_apply(i, into=fresh, set_check=False)
            elif nm == '.free':
                names = (i[2] if len(i) >= 3 and i[2] else (i[1] if len(i) >= 2 else ''))
                for n in names.split(','):
                    if n.strip():
                        drop(StringUtils.upper(n.strip()))
            elif nm == '.bits':
                self.directive_proc.bits(i)
        st.patsymbols = fresh
        st.symbols = dict(fresh)

    def fileassemble(self, fn):
        """ソースファイル 1 つを 1 行ずつアセンブルする（`.include` は 100 段まで、循環はエラー）。"""
        st = self.state
        if not st.fnstack:
            self.macro_proc.reset_pass()
        if len(st.fnstack) >= 100:
            st.diag(f" error - .INCLUDE nesting depth exceeds 100: '{fn}'", set_error=True)
            return

        def absname(f, special):
            try:
                return f if f in special else os.path.abspath(f)
            except Exception:
                return f
        abs_fn = absname(fn, ("stdin", ""))
        if any(abs_fn == absname(a, ("stdin", "", "(stdin)")) for a in st.fnstack):
            st.diag(f" error - circular .INCLUDE detected: '{fn}' is already being assembled.", set_error=True)
            return

        _caller_file = st.current_file
        st.fnstack.append(fn)
        st.lnstack.append(st.ln)
        # 現在のファイルを切り替えるのは開けた後（開けない診断には .include の行の場所が付く）。
        _self_file = fn

        try:
            if fn == "stdin":
                if self.state.stdin_tmp_path is None:
                    fd, tmp_path = tempfile.mkstemp(prefix="axx_", suffix=".tmp", text=True)
                    os.close(fd)
                    self.state.stdin_tmp_path = tmp_path
                    af = self.file_input_from_stdin()
                    with open(self.state.stdin_tmp_path, "wb") as stdintmp:
                        stdintmp.write(af)
                fn = self.state.stdin_tmp_path

            try:
                with open(fn, "rt", encoding="utf-8", errors="surrogateescape") as f:
                    af = f.readlines()
            except OSError as e:
                self.state.diag(f" error - cannot open source file '{fn}': {e}",
                                set_error=True)
                return
            except UnicodeDecodeError as e:
                self.state.diag(f" error - source file '{fn}' is not valid UTF-8: {e}",
                                set_error=True)
                return
            self.state.current_file = _self_file
            self.state.ln = 1
            af = StringUtils.join_backslash_continuations(af)

            _expkey = self.state.current_file
            _line_pcs = []
            self.state._macro_line_pcs_cur[_expkey] = _line_pcs
            _mlines = self.macro_proc.expand(af, self.state.current_file)
            # 行末の `!!` で続く VLIW のパケットと、次のコードのある行が `!!` で始まる行は、
            # パケットの最後の行まで（ファイルの最後で途切れたら最後の行まで）つないで組む。
            # つないだぶんは空行にし、行番号を保つ（caxx.c の fileassemble() と同じ）。
            # _vnext[k] は k より後ろで最初にコードのある行が `!!` で始まるか。
            _vnext = [False] * len(_mlines)
            _vl = False
            for _mk in range(len(_mlines) - 1, -1, -1):
                _vnext[_mk] = _vl
                _vk = StringUtils.vliw_lead(_mlines[_mk][0])
                if _vk >= 0:
                    _vl = _vk == 1
            _vpend = None
            for _mk, (_mtext, _mfile, _mln) in enumerate(_mlines):
                _line_pcs.append(self.state.pc)
                self.state.current_file = _mfile
                self.state.ln = _mln
                if _vpend is not None:
                    _mtext = _vpend + ' ' + _mtext
                    _vpend = None
                if _mk + 1 < len(_mlines):
                    _vpend = StringUtils.vliw_continued(_mtext, _vnext[_mk])
                    if _vpend is not None:
                        _mtext = ''
                self.lineassemble0(_mtext)
        finally:
            self.state.fnstack.pop()
            self.state.current_file = _caller_file
            self.state.ln = self.state.lnstack.pop()

    def file_input_from_stdin(self):
        """ソースが `stdin` のとき標準入力をバイトのまま読む（一時ファイル経由で普通に読む）。"""
        return sys.stdin.buffer.read()

    _IMP_HEX_RE = re.compile(r'[ \t]*([+-]?)(?:0[xX])?([0-9A-Fa-f]+)[ \t]*\Z')

    @classmethod
    def _imp_hex(cls, s):
        """インポートファイルの値の欄（空白・符号・`0x` は任意、16 進、|値| < 2**192）。caxx.c の imp_parse_hex()。"""
        m = cls._IMP_HEX_RE.match(s)
        if not m:
            return None
        v = int(m.group(2), 16)
        if v >= 1 << 192:
            return None
        return -v if m.group(1) == '-' else v

    def imp_label(self, l):
        """`-i` のインポートファイルの 1 行（セクションの行か `ラベル[::型]\t値`）を取り込む。"""
        l = l.rstrip('\r\n')
        if not l:
            return False
        fields = l.split('\t')
        if len(fields) >= 3:
            start = self._imp_hex(fields[1])
            size = self._imp_hex(fields[2])
            if start is None or size is None:
                return False
            self._imp_sections.append((fields[0], start, size))
            return True
        if len(fields) != 2 or not fields[0]:
            return False
        label = fields[0]
        reloc_type = None
        if '::' in label:
            label, rt_str = label.split('::', 1)
            reloc_type = _reloc_named(self.state, elf_machine_table(self.state), rt_str)
            if reloc_type is None:
                self.state.diag(f" warning - unknown reloc type '{rt_str}' for imported label '{label}'", set_error=False)
        if not label:
            return False
        v = self._imp_hex(fields[1])
        if v is None:
            return False
        # セクションの行はファイルに書かれた順に見る（caxx.c と同じ）。
        section = next((sn for sn, start, size in self._imp_sections
                        if ((start <= v < start + size) if size > 0 else (size == 0 and v == start))),
                       '.text')
        entry = [v // max(1, (self.state.bts + 7) // 8), section, False, True]
        if reloc_type is not None:
            entry.append(reloc_type)
        self.state.labels[label] = entry
        return True

    def printaddr(self, pc):
        """リスティングの行頭のアドレスを出す。"""
        print("%016x: " % pc, end='')

    def _section_word_ranges(self, name):
        """そのセクションが占めるワード範囲の並び。"""
        ranges = [(rs, rl) for (rn, rs, rl) in self.state.section_ranges if rn == name]
        if ranges:
            return ranges
        entry = self.state.sections.get(name)
        return [(entry[0], entry[1])] if entry and entry[1] > 0 else []

    def _addr_to_word_offset(self, name, word_pc):
        """絶対番地をそのセクションの中のワード位置に直す（範囲外は None）。"""
        if not self.state.sections:
            return word_pc
        cum = 0
        for rs, rl in self._section_word_ranges(name):
            if rs <= word_pc <= rs + rl:
                return cum + (word_pc - rs)
            cum += rl
        return None

    def _locate(self, w, byte_addr, sec_name=None):
        """バイト番地を (セクションの番号（1 から）, 中のバイト位置) に直す（どのセクションにも無ければ (None, 0)）。

        番地が境目にあるときのため、sec_name のセクションを先に見る。
        """
        word_pc = byte_addr // w.bpw
        first = w.sec_name_to_idx.get(sec_name)
        order = ([(sec_name, first)] if first is not None else []) + [(s.name, i) for i, s in enumerate(w.csecs, 1)]
        for name, i in order:
            off = self._addr_to_word_offset(name, word_pc)
            if off is not None:
                return i, off * w.bpw
        return None, 0

    def _build_dwarf_sections(self, w, machine):
        """`-g` の `.debug_*` を組む（_DwarfSections）。返り値は (セクション, そのリロケーション) の並び。"""
        dw = self._dwarf(w, machine)
        return dw.build() if dw else ([], [])

    def _dwarf(self, w, machine):
        """`-g` の _DwarfSections（出せなければ None）。"""
        st = self.state
        if not st.elf.gen_debug or not st.elf.line_map:
            return None
        if not w.mach['dwarf_abs']:
            st.diag(f" warning - DWARF debug info (-g) needs an absolute "
                    f"relocation type for machine {machine}; declare it with .elf dwarf. "
                    f"Skipping debug sections.", set_error=False)
            return None
        size = 8 if w.is_elf64 else 4
        types = (w.mach['dwarf_abs'], w.mach['named'].get('abs%d' % (size * 8)))
        rtype = next((t for t in types if t is not None and w.mach['reloc_bytes'].get(t) == size), None)
        if rtype is None:
            st.diag(f" warning - DWARF debug info (-g) needs a {size}-byte absolute "
                    f"relocation, which {w.mach['name']} does not have; "
                    f"skipping debug sections.", set_error=False)
            return None
        return _DwarfSections(self, w, size, rtype)

    def _elf_call_func(self, dname, fname, args):
        """`encode=` / `rinfo=` のミニ言語の関数を呼び、返した数を返す（失敗は None）。caxx.c の elf_call_func()。"""
        fn = self.state.func_defs.get(fname)
        if fn is None:
            return None
        try:
            with _mini_stack():
                _words, ret = MiniInterp(self.state, self.expr_eval).run(fn, list(args), (fn.file, fn.line))
        except MiniLangError as e:
            self.state.diag(f" error - {dname}: {e}", set_error=True)
            return None
        except RecursionError:
            self.state.diag(f" error - {dname}: '{fname}': expression nesting too deep.",
                            set_error=True)
            return None
        if ret is None or isinstance(ret, (list, bytes)):
            self.state.diag(f" error - {dname}: function '{fname}' must return a number.",
                            set_error=True)
            return None
        return _mini_wrap(ret)

    def _cfi_relax(self, mach):
        """CFI の範囲をリロケーションで書くか（`diff4=` があるとき）。"""
        if not _elf_relaxing(self.state):
            return None
        return mach['diff'].get(4) if self.state.elf.cfi_fdes else None

    def _cfi_points(self, bpw):
        """リンカ緩和の機種で CFI が局所シンボルを要る (セクション, バイト位置) の並び。caxx.c の cfi_points() と同じ。

        各 FDE の先頭・位置の進む命令の位置・終わりを、初めて現れた順に。
        """
        out = []
        seen = set()
        for fde in self.state.elf.cfi_fdes:
            sec = fde['sec']
            pts = [fde['start'] * bpw]
            cur = fde['start'] * bpw
            for (off, _op, _v) in fde['ops']:
                ob = off * bpw
                if ob > cur:
                    pts.append(ob)
                    cur = ob
            pts.append(fde['end'] * bpw)
            for b in pts:
                if (sec, b) not in seen:
                    seen.add((sec, b))
                    out.append((sec, b))
        return out

    def _elf_r_info(self, sym, rtype, is_elf64):
        """r_info を組む。`rinfo=` があればその関数、無ければ ELF の決まりの形。"""
        fn = elf_machine_table(self.state)['rinfo']
        if fn:
            v = self._elf_call_func('.elf rinfo', fn, [sym, rtype])
            v = 0 if v is None else v
            return v & (0xFFFFFFFFFFFFFFFF if is_elf64 else 0xFFFFFFFF)
        if is_elf64:
            return (sym << 32) | (rtype & 0xffffffff)
        return ((sym & 0xffffff) << 8) | (rtype & 0xff)

    class _CSec:
        """ELF へ書くセクション 1 つぶん（名前・位置・中身・属性）。"""
        __slots__ = ('name', 'byte_start', 'data', 'byte_size', 'flags',
                     'sh_type', 'align', 'entsize', 'nobits')

        def __init__(self, name, byte_start, data, flags, sh_type, align, entsize):
            self.name = name
            self.byte_start = byte_start
            self.data = data
            self.byte_size = len(data)
            self.flags = flags
            self.sh_type = sh_type
            self.align = align
            self.entsize = entsize
            self.nobits = sh_type == 8      # COFF では Characteristics から決め直す

    # 中身の大きさに -b と同じ上限を置く（caxx.c の write_elf_obj() と同じ数え方）。
    _MAX_OUTPUT_BYTES = 1 << 30

    def write_elf_obj(self, path: str, machine: int = 62) -> None:
        """ELF 再配置可能オブジェクトを書く（セクション・シンボル表・リロケーション、-g なら DWARF）。

        マシン記述は elf_machine_table() の実表から取る。型の決まらない参照はリロケーションを出さない。
        仕事は段ごとのメソッドに分け、共有する値は w（SimpleNamespace）に持つ。
        """
        w = self._elf_begin(machine)
        if not self._elf_sections(w):
            return
        if self.state.elf.coff:
            # COFF の加数の書き込みは _coff_patch() が行うので、REL の書き戻しはしない。
            w.is_rela = True
            # `extra=` は COFF の型があるものだけを _coff_relocs() が添える。
            w.extra = w.mach['extra']
            w.mach = dict(w.mach, extra={})
            self._elf_relocs(w)
            self._coff_write(w, path, machine)
            return
        self._elf_relocs(w)
        self._elf_groups(w)
        w.dbg_prog, w.dbg_rela = self._build_dwarf_sections(w, machine)
        self._elf_names(w)
        self._elf_symbols(w)
        self._elf_reloc_data(w)
        self._elf_layout(w)
        if not self._elf_write(w, path, machine):
            return
        _dbg_msg = f", {len(w.dbg_prog)} debug section(s)" if w.dbg_prog else ""
        _reloc_kind = "rela" if w.is_rela else "rel"
        print(f"elf: wrote {path} ({w.ncs} section(s), {w.nrela} {_reloc_kind} section(s), "
              f"{len(w.syms)} symbol(s){_dbg_msg})",
              file=sys.stderr)

    def _elf_begin(self, machine):
        """ELF の形を決める（クラス・バイト順・ヘッダの欄）。"""
        st = self.state
        w = SimpleNamespace()
        w.bpw = max(1, (st.bts + 7) // 8)
        w.buf = self.binary_writer._buffer
        w.is_le = (st.endian != 'big')
        w.pk = '<' if w.is_le else '>'
        w.order = 'little' if st.endian == 'little' else 'big'
        w.mach = elf_machine_table(st)
        _native_elfclass = w.mach['elfclass']
        _elfclass = st.elf.elf_class or _native_elfclass
        if _elfclass != _native_elfclass:
            st.diag(
                f" warning - -f forced ELF{'64' if _elfclass == 2 else '32'} for "
                f"machine {machine}, whose conventional class is "
                f"ELF{'64' if _native_elfclass == 2 else '32'}; writing a "
                f"non-default (but well-formed) combination.",
                set_error=False)
        w.is_elf64 = (_elfclass == 2)
        w.is_rela = w.mach['is_rela']
        w.ehdr_size = 64 if w.is_elf64 else 52
        w.word_mask = 0xFFFFFFFFFFFFFFFF if w.is_elf64 else 0xFFFFFFFF
        w.hdr = st.elf.decl_hdr
        w.word_align = 8 if w.is_elf64 else 4
        w.sym_entsize = 24 if w.is_elf64 else 16
        w.rela_sh_type = 4 if w.is_rela else 9
        w.rel_entsize = (24 if w.is_elf64 else 12) if w.is_rela else (16 if w.is_elf64 else 8)
        w.rela_prefix = '.rela' if w.is_rela else '.rel'
        # `unit=word` ならシンボルの値と大きさはワード単位で書く。
        w.word_unit = (w.mach['unit'] == 'word')
        w.bpw_sym = 1 if w.word_unit else w.bpw
        return w

    def _elf_extract(self, w, w_start, w_count):
        """ワード w_start から w_count 個を、隙間は `.padding` で埋めたバイト列にする。"""
        bpw = w.bpw
        if w_count * bpw == 0:
            return b''
        pad = int(self.state.padding) & ((1 << self.state.bts) - 1)
        data = bytearray(pad.to_bytes(bpw, w.order) * w_count if pad else w_count * bpw)
        for pos, val in w.buf.items():
            if w_start <= pos < w_start + w_count:
                off = (pos - w_start) * bpw
                data[off:off + bpw] = (val & ((1 << (8 * bpw)) - 1)).to_bytes(bpw, w.order)
        return bytes(data)

    def _elf_sections(self, w):
        """出力するセクション（csecs）を集める。大きすぎれば診断して偽。"""
        st = self.state
        bpw = w.bpw
        buf = w.buf
        # .section を使わないとき、暗黙の .text は語 0 から最後の位置カウンタまで（末尾の .org で
        # 進めた分も入れる。caxx.c の write_elf_obj() の _end_w と同じ）。
        _end_w = st.pc if isinstance(st.pc, int) and st.pc > 0 else 0
        if st.sections:
            _tot_w = sum(rl for _sn in st.sections for _rs, rl in self._section_word_ranges(_sn))
        else:
            _tot_w = max(max(buf.keys(), default=-1) + 1, _end_w)
        if _tot_w * bpw > self._MAX_OUTPUT_BYTES:
            st.diag(f" error - output size {_tot_w * bpw} bytes exceeds maximum "
                    f"{self._MAX_OUTPUT_BYTES}. Check for incorrect .ORG or address "
                    f"values.", set_error=True, force=True)
            return False

        csecs = []
        max_w = max(buf.keys(), default=-1)
        if not st.sections:
            w_count = max(max_w + 1 if max_w >= 0 else 0, _end_w)
            _fl0, _sht0, _al0, _es0 = _elf_section_attrs(st, '.text')
            csecs.append(self._CSec('.text', 0, self._elf_extract(w, 0, w_count), _fl0, _sht0,
                                    _al0, _es0))
        else:
            for sname in list(st.sections.keys()):
                ranges = self._section_word_ranges(sname)
                w0 = ranges[0][0] if ranges else st.sections[sname][0]
                data = b''.join(self._elf_extract(w, rs, rl) for rs, rl in ranges)
                flags, _sht, _al, _es = _elf_section_attrs(st, sname)
                csecs.append(self._CSec(sname, w0 * bpw, data, flags, _sht, _al, _es))
        w.csecs = csecs
        w.ncs = len(csecs)
        w.sec_name_to_idx = {s.name: i + 1 for i, s in enumerate(csecs)}
        return True

    def _elf_relocs(self, w):
        """リロケーションをセクションごとに集め、REL なら加数を欄へ書き戻す。"""
        st = self.state
        bpw = w.bpw
        csecs = w.csecs
        rela_entries = defaultdict(list)
        _extra_w = w.mach['extra']
        for (sname, off, sym_name, rtype, addend, nbytes, fmask) in st.elf.relocations:
            sidx = w.sec_name_to_idx.get(sname, 0)
            if sidx:
                rela_entries[sidx].append((off, sym_name, rtype, addend, nbytes, fmask))
                # `extra=` の添えるリロケーション。同じ位置、加数 0。
                for (_crt, _csym) in _extra_w.get(rtype, ()):
                    rela_entries[sidx].append(
                        (off, sym_name if _csym else None, _crt, 0, nbytes, 0))
            elif st.should_report_errors():
                st.diag(f" error - relocation references unknown section '{sname}'; dropped from output.",
                        set_error=True)

        if not w.is_rela:
            _wmask_r = (1 << st.bts) - 1
            _enc_w = w.mach['encode']

            def _wsh(k, nw):
                return st.bts * (k if w.is_le else (nw - 1 - k))

            def _rd_field(patched, off, nw):
                # 欄の nw ワードを 1 つの値に読む。
                v = 0
                for k in range(nw):
                    v |= (int.from_bytes(patched[off + k * bpw: off + (k + 1) * bpw], w.order)
                          & _wmask_r) << _wsh(k, nw)
                return v

            def _wr_field(patched, off, nw, v):
                # 値を欄の nw ワードへ書き戻す。
                for k in range(nw):
                    patched[off + k * bpw: off + (k + 1) * bpw] = \
                        ((v >> _wsh(k, nw)) & _wmask_r).to_bytes(bpw, w.order)

            for sidx, entries in rela_entries.items():
                csec = csecs[sidx - 1]
                patched = bytearray(csec.data)
                # 同じ位置に複数の項目があるとき（`diff=` の対、`extra=`）は
                # 最初の項目の加数だけを書き戻す。後の項目の 0 で消さないため。入れ子のバンドルの
                # 中の欄（_Nest）は語の頭に別々の欄を持つので、どれも書き戻す。
                _written = set()
                for (off, _sym_name, _rtype, addend, nbytes, _fmask) in entries:
                    if off in _written and not isinstance(_fmask, _Nest):
                        continue
                    _written.add(off)
                    _fd = w.mach['field'].get(_rtype)
                    _enc = _enc_w.get(_rtype)
                    if isinstance(_fmask, _Nest):
                        # 入れ子のバンドルの中の欄: 語から命令の窓を取り出して書く。
                        def _wfn(iv, _m=_fmask.mask, _sh=(_fd[2] if _fd else 0), _a=addend, _e=_enc):
                            if _e is not None:
                                return self._elf_call_func('.elftype encode', _e, [iv, _a])
                            return (iv & ~_m) | _field_deposit(_m, _a >> _sh)
                        self._nest_patch(w, patched, off, _fmask, _wfn)
                        continue
                    if _fd is not None and _fmask:
                        _fd = (_fmask,) + tuple(_fd[1:])
                    if _enc is not None or _fd is not None:
                        # `encode=` の関数が (欄の値, 加数) から新しい欄を作るか、命令欄の型なら
                        # 加数をシフトしてマスクのビットへ下から詰める（欄の外はそのまま）。
                        _nw = max(1, nbytes // bpw)
                        if not (0 <= off and off + _nw * bpw <= len(patched)):
                            continue
                        _iv = _rd_field(patched, off, _nw)
                        if _enc is not None:
                            _iv = self._elf_call_func('.elftype encode', _enc, [_iv, addend])
                            if _iv is None:
                                continue
                        else:
                            _iv = (_iv & ~_fd[0]) | _field_deposit(_fd[0], addend >> _fd[2])
                        _wr_field(patched, off, _nw, _iv)
                        continue
                    if 0 <= off and off + nbytes <= len(patched):
                        patched[off:off + nbytes] = \
                            (addend & ((1 << (nbytes * 8)) - 1)).to_bytes(nbytes, w.order)
                csec.data = bytes(patched)

        w.rela_entries = rela_entries
        w.rela_sec_order = [i + 1 for i in range(len(csecs)) if (i + 1) in rela_entries]
        w.nrela = len(w.rela_sec_order)

    def _nest_patch(self, w, data, off, nest, fn):
        """入れ子のバンドルの中の欄の値 iv を fn(iv) に替える。欄が無ければ偽。"""
        bpw, u = w.bpw, self.state.bts
        # 語の頭は、いちばん外の段の位置（リロケーションの位置から語の頭までのバイト）だけ前。
        nb = nest.levels[0][2]
        o = off - nest.levels[0][3]
        if not (0 <= o and o + nb * bpw <= len(data)):
            return False
        wds = [int.from_bytes(data[o + k * bpw: o + (k + 1) * bpw], w.order) & ((1 << u) - 1) for k in range(nb)]
        if not _nest_apply(wds, 0, nest, u, w.order == 'little', fn):
            return False
        for k, x in enumerate(wds):
            data[o + k * bpw: o + (k + 1) * bpw] = x.to_bytes(bpw, w.order)
        return True

    def _elf_groups(self, w):
        """`.elfgroup` のグループ（SHT_GROUP）。メンバーより前に要る（gABI）ので、セクション
        ヘッダ表の先頭に置き、残りの番号を G だけずらす。"""
        st = self.state
        csecs = w.csecs
        _groups = []
        for (_gn, _gsig, _gfl, _gmem) in st.elf.decl_group.values():
            _nums = []
            for _m in _gmem:
                _k = next((i + 1 for i, cs in enumerate(csecs)
                           if cs.name.translate(_ALOWER) == _m.translate(_ALOWER)), None)
                if _k is None:
                    st.diag(f" warning - .elfgroup: member section '{_m}' of group "
                            f"'{_gn}' is not in the output; ignored.", set_error=False)
                elif _k not in _nums:
                    _nums.append(_k)
            if _nums:
                _groups.append((_gn, _gsig, _gfl, _nums))
            else:
                st.diag(f" warning - .elfgroup: group '{_gn}' has no member in the "
                        f"output; not written.", set_error=False)
        w.groups = _groups
        w.G = len(_groups)
        w.grp_members = set()
        for (_gn, _gsig, _gfl, _nums) in _groups:
            for _k in _nums:
                csecs[_k - 1].flags |= 0x200
                w.grp_members.add(_k)

    def _elf_names(self, w):
        """セクション名の文字列表（.shstrtab）と各名前の位置。"""
        st = self.state
        shstrtab = bytearray(b'\x00')

        def _shname(nm):
            off = len(shstrtab)
            shstrtab.extend(nm.encode() + b'\x00')
            return off
        w.sec_name_offs = [_shname(s.name) for s in w.csecs]
        w.rela_name_offs = [_shname(w.rela_prefix + w.csecs[sidx - 1].name) for sidx in w.rela_sec_order]
        w.symtab_name_off = _shname('.symtab')
        w.strtab_name_off = _shname('.strtab')
        w.shstrtab_name_off = _shname('.shstrtab')
        w.dbg_prog_name_offs = [_shname(dname) for (dname, _ddata) in w.dbg_prog]
        w.dbg_rela_name_offs = [_shname(rname) for (rname, _tname, _rdata) in w.dbg_rela]
        w.grp_name_offs = [_shname(g[0]) for g in w.groups]
        # 節番号が SHN_LORESERVE (0xff00) 以上になるなら、st_shndx は SHN_XINDEX にして本当の
        # 番号を `.symtab_shndx` に置く（どのセクションにもセクションシンボルがあるので数で決まる）。
        w.need_xidx = (w.ncs + w.G) >= 0xff00
        # `.cfi_*` があれば `.eh_frame` とそのリロケーションセクションを足す。
        if st.elf.cfi_cur is not None:
            st.diag(" error - .cfi_startproc without .cfi_endproc.", set_error=True)
        w.has_eh = bool(st.elf.cfi_fdes)
        w.eh_name_off = w.ehr_name_off = 0
        if w.has_eh:
            w.eh_name_off = _shname('.eh_frame')
            w.ehr_name_off = _shname(w.rela_prefix + '.eh_frame')
        w.xidx_name_off = _shname('.symtab_shndx') if w.need_xidx else 0
        w.shstrtab = bytes(shstrtab)

    def _elf_pack_sym(self, w, st_name, st_info, st_other, st_shndx, st_value, st_size):
        """Elf32_Sym / Elf64_Sym を 1 つ組む。"""
        st_value &= w.word_mask
        st_size &= w.word_mask
        if w.is_elf64:
            return struct.pack(f'{w.pk}IBBHQQ', st_name, st_info, st_other, st_shndx, st_value, st_size)
        return struct.pack(f'{w.pk}IIIBBH', st_name, st_value, st_size, st_info, st_other, st_shndx)

    def _elf_symbols(self, w):
        """シンボル表（.symtab / .strtab）を組む。局所 → `.Lcfi` → `.Lanchor` → 外部 → 大域の順。

        名前 → 番号（sym_name_to_idx、`.Lcfi` は cfi_synth_idx）はリロケーションが使う。
        """
        st = self.state
        bpw = w.bpw
        csecs = w.csecs
        G = w.G
        word_mask = w.word_mask
        strtab = bytearray(b'\x00')
        syms = []
        sym_xidx = []
        sym_name_to_idx = {}

        def _find_shndx(byte_addr, sec_name=None):
            i, off = self._locate(w, byte_addr, sec_name)
            if i is not None:
                return i + G, off
            if csecs:
                best_i = 0
                best_start = csecs[0].byte_start
                for i, s in enumerate(csecs):
                    if s.byte_start <= byte_addr and s.byte_start >= best_start:
                        best_i = i
                        best_start = s.byte_start
                sym_val = byte_addr - csecs[best_i].byte_start
                if sym_val < 0:
                    sym_val = 0
                return best_i + 1 + G, sym_val
            return 0xfff1, byte_addr

        def _psym(nm, info, oth, shndx, special, val, sz):
            # special は SHN_ABS / SHN_COMMON などの特別な番号。それ以外で
            # 0xff00 以上の節番号は SHN_XINDEX にし、本当の番号を控える。
            if not special and shndx >= 0xff00:
                sym_xidx.append(shndx)
                shndx = 0xffff
            else:
                sym_xidx.append(0)
            syms.append(self._elf_pack_sym(w, nm, info, oth, shndx, val, sz))

        def _name(nm):
            off = len(strtab)
            strtab.extend(nm.encode() + b'\x00')
            return off

        def _label_sym(name, val, sec, is_equ, equ_has_reloc, bind):
            # ラベル（局所か大域）のシンボル。再配置を持たない .equ は SHN_ABS。
            _special = True
            if is_equ and not equ_has_reloc:
                shndx, sym_val = 0xfff1, val
            else:
                shndx, sym_val = _find_shndx(val * bpw, sec)
                _special = not csecs
                if w.word_unit:
                    sym_val = int(sym_val) // bpw
            sym_val = int(sym_val) & word_mask
            _sa = _sym_attr(st, name)
            shndx, sym_val, _sz = _sym_common_override(
                st, name, w.bpw_sym, shndx, sym_val, _sym_size_of(st, name, w.bpw_sym))
            sym_name_to_idx[name] = len(syms)
            _psym(_name(name), _sym_st_info(st, name, bind), _sa[_SA_OTHER], shndx,
                  _special or bool(_sa[_SA_COMMON]), int(sym_val) & word_mask, _sz)

        _psym(0, 0, 0, 0, True, 0, 0)
        for i in range(w.ncs):
            _psym(0, 0x03, 0, i + 1 + G, False, 0, 0)

        # リンカ緩和の機種の CFI が使う局所シンボル（.Lcfi<n>）。
        _cfi_synth = {}
        if self._cfi_relax(w.mach):
            for _n, _pt in enumerate(self._cfi_points(bpw)):
                _nm = '.Lcfi%d' % _n
                while _nm in st.labels or _nm in st.export_labels:
                    _nm += '_'
                _cfi_synth[_pt] = _nm

        export_keys = set(st.export_labels.keys())
        labels = sorted(st.labels.items())

        for name, le in labels:
            if name in export_keys or le[3]:
                continue
            _label_sym(name, le[0], le[1], le[2], le[2] and _lbl_rtype(le) is not None, 0)

        w.cfi_synth_idx = {}
        for (_csec, _cb), _nm in _cfi_synth.items():
            if _csec not in w.sec_name_to_idx:
                continue
            w.cfi_synth_idx[(_csec, _cb)] = len(syms)
            _psym(_name(_nm), 0, 0, w.sec_name_to_idx[_csec] + G, False,
                  (_cb // bpw if w.word_unit else _cb) & word_mask, 0)

        # アンカー（.Lanchor<n>）。対のリロケーションと `ラベル − $$` の引く項が指す。
        for _anm, _asec, _aoff in st.elf.anchors:
            if _asec not in w.sec_name_to_idx:
                continue
            sym_name_to_idx[_anm] = len(syms)
            _psym(_name(_anm), 0, 0, w.sec_name_to_idx[_asec] + G, False,
                  (_aoff // bpw if w.word_unit else _aoff) & word_mask, 0)

        w.first_global = len(syms)

        for name, le in labels:
            if not le[3] or name in export_keys:
                continue
            _sa = _sym_attr(st, name)
            _shndx, _sval, _sz = _sym_common_override(
                st, name, w.bpw_sym, 0, 0, _sym_size_of(st, name, w.bpw_sym))
            sym_name_to_idx[name] = len(syms)
            _psym(_name(name), _sym_st_info(st, name, 1), _sa[_SA_OTHER], _shndx, True,
                  int(_sval) & word_mask, _sz)

        for name, ee in sorted(st.export_labels.items()):
            if _is_undef_derived(ee[0]):
                continue
            _label_sym(name, ee[0], ee[1], ee[2],
                       ee[2] and _lbl_rtype(st.labels.get(name, [])) is not None, 1)

        w.syms = syms
        w.symtab = b''.join(syms)
        w.strtab = bytes(strtab)
        w.sym_xidx = sym_xidx
        w.sym_name_to_idx = sym_name_to_idx

    def _elf_pack_rela(self, w, r_offset, r_sym, r_type, r_addend):
        """Elf_Rela を 1 つ組む（加数は欄の幅に収める）。"""
        r_info = self._elf_r_info(r_sym, r_type, w.is_elf64)
        bits = 63 if w.is_elf64 else 31
        r_addend = min((1 << bits) - 1, max(-(1 << bits), r_addend))
        return struct.pack(f'{w.pk}QQq' if w.is_elf64 else f'{w.pk}IIi', r_offset, r_info, r_addend)

    def _elf_pack_rel(self, w, r_offset, r_sym, r_type):
        """Elf_Rel を 1 つ組む。"""
        r_info = self._elf_r_info(r_sym, r_type, w.is_elf64)
        return struct.pack(f'{w.pk}QQ' if w.is_elf64 else f'{w.pk}II', r_offset, r_info)

    def _elf_reloc_data(self, w):
        """リロケーションセクションの中身と `.eh_frame`（ソースの `.cfi_*` から）。"""
        st = self.state
        # `rinfo=` が r_info の形を決めているときは、型欄の幅の警告は出さない。
        if not w.is_elf64 and not w.mach['rinfo']:
            _warned_rt = set()
            _warned_sym = False
            for sidx in w.rela_sec_order:
                for (_off, _sn, _rt, _ad, _nb, _fm) in w.rela_entries[sidx]:
                    if _rt > 0xFF and _rt not in _warned_rt:
                        _warned_rt.add(_rt)
                        st.diag(
                            f" warning - relocation type {_rt} does not fit the "
                            f"8-bit type field of an ELF32 r_info; it is written "
                            f"as {_rt & 0xFF}.", set_error=False)
                    if not _warned_sym and w.sym_name_to_idx.get(_sn, 0) > 0xFFFFFF:
                        _warned_sym = True
                        st.diag(
                            " warning - more than 16777215 symbols: the symbol "
                            "index does not fit the 24-bit field of an ELF32 "
                            "r_info.", set_error=False)

        def pack_all(entries):
            if w.is_rela:
                return b''.join(self._elf_pack_rela(w, off, w.sym_name_to_idx.get(sn, 0), rt, ad)
                                for (off, sn, rt, ad, _nb, _fm) in entries)
            return b''.join(self._elf_pack_rel(w, off, w.sym_name_to_idx.get(sn, 0), rt)
                            for (off, sn, rt, _ad, _nb, _fm) in entries)
        w.rela_datas = [pack_all(w.rela_entries[sidx]) for sidx in w.rela_sec_order]

        w.eh_data, w.eh_rdata = b'', b''
        if w.has_eh:
            w.eh_data, _eh_r = _EhFrame(self, w).build()
            if w.is_rela:
                w.eh_rdata = b''.join(self._elf_pack_rela(w, o, si, rt, a) for (o, si, rt, a) in _eh_r)
            else:
                w.eh_rdata = b''.join(self._elf_pack_rel(w, o, si, rt) for (o, si, rt, _a) in _eh_r)

    @staticmethod
    def _align_up(x, a):
        return (x + a - 1) & ~(a - 1)

    def _elf_layout(self, w):
        """ファイルの中の位置（各セクション・表・ヘッダ表）とセクション番号を決める。"""
        st = self.state
        G = w.G
        ncs, nrela = w.ncs, w.nrela
        _align_up = self._align_up

        offset = w.ehdr_size
        w.sec_offsets = []
        for s in w.csecs:
            # ファイル内の位置も sh_addralign に合わせる（16 を下限）。
            # `.elfsection` で 64 などの大きな整列を書いたセクションも、
            # GNU as と同じくファイル上でその境界から始まる。
            _al_f = s.align if s.align is not None else _elf_default_align(s.sh_type)
            offset = _align_up(offset, max(16, _al_f or 1))
            w.sec_offsets.append(offset)
            if s.sh_type != 8:
                offset += s.byte_size

        w.rela_offsets = []
        for rd in w.rela_datas:
            offset = _align_up(offset, 8)
            w.rela_offsets.append(offset)
            offset += len(rd)

        w.symtab_off = _align_up(offset, 8)
        offset = w.symtab_off + len(w.symtab)
        w.strtab_off = offset
        offset += len(w.strtab)
        w.shstrtab_off = offset
        offset += len(w.shstrtab)

        base_idx = ncs + nrela + 3 + G
        w.dbg_prog_offsets = []
        w.dbg_prog_shndx = {}
        for i, (dname, ddata) in enumerate(w.dbg_prog):
            offset = _align_up(offset, 1)
            w.dbg_prog_offsets.append(offset)
            w.dbg_prog_shndx[dname] = base_idx + 1 + i
            offset += len(ddata)
        w.dbg_rela_offsets = []
        for i, (rname, tname, rdata) in enumerate(w.dbg_rela):
            offset = _align_up(offset, 8)
            w.dbg_rela_offsets.append(offset)
            offset += len(rdata)

        ndbg = len(w.dbg_prog) + len(w.dbg_rela)
        w.total_shdrs = 1 + ncs + nrela + 3 + ndbg + G
        w.shstrndx = ncs + nrela + 3 + G
        w.symtab_shidx = ncs + nrela + 1 + G
        w.strtab_shidx = ncs + nrela + 2 + G

        # グループの中身: フラグの語、続いてメンバーのセクション番号（メンバーの
        # リロケーションセクションも同じグループに入れる）。sh_info は署名の
        # シンボル番号。署名がセクション名ならそのセクションシンボル。
        w.rela_hidx = {sidx: ncs + 1 + ri + G for ri, sidx in enumerate(w.rela_sec_order)}
        w.grp_datas = []
        w.grp_info = []
        for (_gn, _gsig, _gfl, _nums) in w.groups:
            _words = [_gfl] + [_k + G for _k in _nums] + [w.rela_hidx[_k] for _k in _nums if _k in w.rela_hidx]
            w.grp_datas.append(b''.join(struct.pack(f'{w.pk}I', x & 0xFFFFFFFF) for x in _words))
            _si = w.sym_name_to_idx.get(_gsig)
            if _si is None:
                _si = next((i + 1 for i, cs in enumerate(w.csecs) if cs.name == _gsig), None)
            if _si is None:
                st.diag(f" warning - .elfgroup: signature symbol '{_gsig}' of group "
                        f"'{_gn}' is not in the symbol table.", set_error=False)
                _si = 0
            w.grp_info.append(_si)
        w.grp_offsets = []
        for gd in w.grp_datas:
            offset = _align_up(offset, 4)
            w.grp_offsets.append(offset)
            offset += len(gd)

        w.eh_off = w.ehr_off = w.eh_shidx = 0
        w.eh_fl, w.eh_ty, w.eh_al, w.eh_es = _elf_section_attrs(st, '.eh_frame')
        if w.eh_al is None:
            w.eh_al = (st.elf.decl_cfi[3] if st.elf.decl_cfi and st.elf.decl_cfi[3]
                       else (8 if w.is_elf64 else 4))
        if w.has_eh:
            offset = _align_up(offset, max(1, w.eh_al))
            w.eh_off = offset
            offset += len(w.eh_data)
            offset = _align_up(offset, 8)
            w.ehr_off = offset
            offset += len(w.eh_rdata)
            w.eh_shidx = w.total_shdrs
            w.total_shdrs += 2

        w.xidx_data = b''
        w.xidx_off = 0
        w.xidx_shidx = 0
        if w.need_xidx:
            w.xidx_data = b''.join(struct.pack(f'{w.pk}I', x & 0xFFFFFFFF) for x in w.sym_xidx)
            offset = _align_up(offset, 4)
            w.xidx_off = offset
            offset += len(w.xidx_data)
            w.xidx_shidx = w.total_shdrs
            w.total_shdrs += 1

        w.shdr_off = _align_up(offset, 8)

    def _elf_shidx_of(self, w, text, sname, what):
        """`link=` の sh_link / sh_info。値はセクション名か数（10 進か 0x 付き 16 進）。"""
        if not text:
            return 0
        t = text.strip()
        if (t.isascii() and t.isdigit()):
            return int(t, 10)
        if t[:2].translate(_ALOWER) == '0x' and len(t) > 2 and all(c in '0123456789abcdefABCDEF' for c in t[2:]):
            return int(t, 16)
        tl = t.translate(_ALOWER)
        for i, cs in enumerate(w.csecs):
            if cs.name.translate(_ALOWER) == tl:
                return i + 1 + w.G
        for ri, sidx in enumerate(w.rela_sec_order):
            if (w.rela_prefix + w.csecs[sidx - 1].name).translate(_ALOWER) == tl:
                return w.ncs + 1 + ri + w.G
        if tl == '.symtab':
            return w.symtab_shidx
        if tl == '.strtab':
            return w.strtab_shidx
        if tl == '.shstrtab':
            return w.shstrndx
        for dname in w.dbg_prog_shndx:
            if dname.translate(_ALOWER) == tl:
                return w.dbg_prog_shndx[dname]
        self.state.diag(f" warning - .elfsection link: {what} of '{sname}': no section "
                        f"named '{t}'; written as 0.", set_error=False)
        return 0

    def _elf_write(self, w, path, machine):
        """決めた位置どおりにファイルへ書く（開けなければ診断して偽）。"""
        st = self.state
        pk = w.pk
        is_elf64 = w.is_elf64
        G = w.G

        def _pack_ehdr(e_type, e_machine, e_shoff, e_shnum, e_shstrndx):
            hdr = w.hdr
            ident = (b'\x7fELF'
                     + bytes([2 if is_elf64 else 1, 1 if w.is_le else 2, 1,
                              hdr.get('osabi', st.elf.osabi) & 0xFF, hdr.get('abiversion', 0) & 0xFF])
                     + b'\x00' * 7)
            # e_phoff は 0、プログラムヘッダは無い。e_shentsize は 64 / 40。
            return ident + struct.pack(pk + ('HHIQQQIHHHHHH' if is_elf64 else 'HHIIIIIHHHHHH'),
                                       hdr.get('type', e_type) & 0xFFFF, e_machine,
                                       hdr.get('version', 1) & 0xFFFFFFFF,
                                       hdr.get('entry', 0) & w.word_mask, 0, e_shoff,
                                       hdr.get('flags', 0) & 0xFFFFFFFF, w.ehdr_size, 0, 0,
                                       64 if is_elf64 else 40, e_shnum, e_shstrndx)

        def _pack_shdr(sh_name, sh_type, sh_flags, sh_addr, sh_offset,
                       sh_size, sh_link, sh_info, sh_addralign, sh_entsize):
            return struct.pack(pk + ('IIQQQQIIQQ' if is_elf64 else 'IIIIIIIIII'),
                               sh_name, sh_type, sh_flags, sh_addr, sh_offset,
                               sh_size, sh_link, sh_info, sh_addralign, sh_entsize)

        try:
            _elf_file = open(path, 'wb')
        except OSError as _e:
            st.diag(f" error - cannot create ELF output file '{path}': {_e}", set_error=True)
            return False
        with _elf_file as f:
            def put(at, data):
                # at の位置まで 0 で詰めて data を書く。
                f.write(b'\x00' * (at - f.tell()))
                f.write(data)

            # SHN_LORESERVE 以上の数は 0 番目のセクションヘッダに置く（ELF の決まり）。
            f.write(_pack_ehdr(1, machine, w.shdr_off,
                               0 if w.total_shdrs >= 0xff00 else w.total_shdrs,
                               0xffff if w.shstrndx >= 0xff00 else w.shstrndx))
            for i, s in enumerate(w.csecs):
                put(w.sec_offsets[i], b'' if s.sh_type == 8 else s.data)
            for i, rd in enumerate(w.rela_datas):
                put(w.rela_offsets[i], rd)
            put(w.symtab_off, w.symtab)
            f.write(w.strtab)
            f.write(w.shstrtab)
            for i, (dname, ddata) in enumerate(w.dbg_prog):
                put(w.dbg_prog_offsets[i], ddata)
            for i, (rname, tname, rdata) in enumerate(w.dbg_rela):
                put(w.dbg_rela_offsets[i], rdata)
            for i, gd in enumerate(w.grp_datas):
                put(w.grp_offsets[i], gd)
            if w.has_eh:
                put(w.eh_off, w.eh_data)
                put(w.ehr_off, w.eh_rdata)
            if w.need_xidx:
                put(w.xidx_off, w.xidx_data)
            put(w.shdr_off, _pack_shdr(0, 0, 0, 0, 0,
                                       w.total_shdrs if w.total_shdrs >= 0xff00 else 0,
                                       w.shstrndx if w.shstrndx >= 0xff00 else 0, 0, 0, 0))

            for i, gd in enumerate(w.grp_datas):
                f.write(_pack_shdr(
                    w.grp_name_offs[i], 17, 0, 0, w.grp_offsets[i], len(gd),
                    w.symtab_shidx, w.grp_info[i], 4, 4))

            for i, s in enumerate(w.csecs):
                _al_i = s.align if s.align is not None else _elf_default_align(s.sh_type)
                _lk_t, _inf_t = st.elf.decl_link.get(s.name.translate(_ALOWER), ('', ''))
                f.write(_pack_shdr(
                    w.sec_name_offs[i], s.sh_type, s.flags, 0,
                    w.sec_offsets[i], s.byte_size,
                    self._elf_shidx_of(w, _lk_t, s.name, 'sh_link'),
                    self._elf_shidx_of(w, _inf_t, s.name, 'sh_info'), _al_i, s.entsize))

            for ri, sidx in enumerate(w.rela_sec_order):
                f.write(_pack_shdr(
                    w.rela_name_offs[ri], w.rela_sh_type,
                    0x40 | (0x200 if sidx in w.grp_members else 0), 0,
                    w.rela_offsets[ri], len(w.rela_datas[ri]),
                    w.symtab_shidx, sidx + G, w.word_align, w.rel_entsize))

            f.write(_pack_shdr(
                w.symtab_name_off, 2, 0, 0,
                w.symtab_off, len(w.symtab),
                w.strtab_shidx, w.first_global, w.word_align, w.sym_entsize))
            f.write(_pack_shdr(
                w.strtab_name_off, 3, 0, 0,
                w.strtab_off, len(w.strtab), 0, 0, 1, 0))
            f.write(_pack_shdr(
                w.shstrtab_name_off, 3, 0, 0,
                w.shstrtab_off, len(w.shstrtab), 0, 0, 1, 0))

            for i, (dname, ddata) in enumerate(w.dbg_prog):
                f.write(_pack_shdr(
                    w.dbg_prog_name_offs[i], 1, 0, 0,
                    w.dbg_prog_offsets[i], len(ddata), 0, 0, 1, 0))
            for i, (rname, tname, rdata) in enumerate(w.dbg_rela):
                f.write(_pack_shdr(
                    w.dbg_rela_name_offs[i], w.rela_sh_type, 0x40, 0,
                    w.dbg_rela_offsets[i], len(rdata),
                    w.symtab_shidx, w.dbg_prog_shndx.get(tname, 0),
                    w.word_align, w.rel_entsize))
            if w.has_eh:
                f.write(_pack_shdr(
                    w.eh_name_off, w.eh_ty, w.eh_fl, 0, w.eh_off, len(w.eh_data),
                    0, 0, w.eh_al, w.eh_es))
                f.write(_pack_shdr(
                    w.ehr_name_off, w.rela_sh_type, 0x40, 0, w.ehr_off, len(w.eh_rdata),
                    w.symtab_shidx, w.eh_shidx, w.word_align, w.rel_entsize))
            if w.need_xidx:
                f.write(_pack_shdr(
                    w.xidx_name_off, 18, 0, 0, w.xidx_off, len(w.xidx_data),
                    w.symtab_shidx, 0, 4, 4))
        return True

    # ---- COFF（`--objfmt coff`）-------------------------------------------
    # セクションとリロケーションを集めるところまでは ELF と同じで、ここから先が COFF の形。
    # 機種やリンカで変わることは、どれも `.coff`・`.cofftype`・`.coffsection`・`.coffsymbol` の宣言から取る。
    # 決まりは Microsoft の PE/COFF 仕様。caxx.c の coff_write() と同じ規則である。

    def _coff_err(self, text):
        self.state.diag(f" error - COFF: {text}", set_error=True)

    @staticmethod
    def _coff_hits(tbl, key, name):
        """表 tbl の行のうち key（name を表の綴りにしたもの）に当たるものを、強い順に (行, `*` に当たった綴りか None)。"""
        hits = [(len(k) + 2 * (k[-1:] != '*'), d, name[len(k) - 1:] if k[-1:] == '*' else None) for k, d in tbl.items()
                if k == key or k[-1:] == '*' and key.startswith(k[:-1])]
        return [(d, rest) for _n, d, rest in sorted(hits, key=lambda h: -h[0])]

    def _coff_rows(self, name):
        """セクション name に当たる (行, `*` に当たった綴り, 組み込みか) を、強い順に。

        ソースの行、パターンファイルの行、組み込みの行の順で、その中は長い名前が先。
        """
        ln = name.translate(_ALOWER)
        e = self.state.elf
        tbls = [(e.decl_coffsec_src, False), (e.decl_coffsec, False)]
        if e.decl_coff.get('builtin') != 0:
            tbls.append((_COFF_SECS, True))
        return [(d, rest, builtin) for tbl, builtin in tbls for d, rest in self._coff_hits(tbl, ln, name)]

    @staticmethod
    def _coff_star(text, rest):
        """性質の値の `*` を、行の名前の `*` に当たった綴りに置き換える（`*` の無い名前の行ならそのまま）。"""
        return text if rest is None else text.replace('*', rest)

    def _coff_symattr(self, name, key, default=None):
        """シンボル name の `.coffsymbol` の性質（key を持つ、いちばん強い行の値）。"""
        e = self.state.elf
        for tbl in (e.decl_coffsym_src, e.decl_coffsym):
            for d, rest in self._coff_hits(tbl, name, name) if tbl else ():
                if key in d:
                    return self._coff_star(d[key], rest) if key in ('name', 'default', 'aux') else d[key]
        return default

    def _coff_outname(self, name, external):
        """シンボル name の書き出す名前。"""
        return self._coff_symattr(name, 'name') or (
            self.state.elf.decl_coff.get('prefix', '') if external else '') + name

    def _coff_secname(self, name):
        """セクション name の書き出す名前。"""
        return next((self._coff_star(d['name'], rest) for d, rest, _b in self._coff_rows(name) if 'name' in d), '') or name

    def _coff_secnum(self, name, key, default):
        """セクション name の数の性質 key（それを持つ、いちばん強い行の値）。"""
        return next((d[key] for d, _r, _b in self._coff_rows(name) if key in d), default)

    def _coff_section_flags(self, s):
        """セクションの Characteristics（整列を含む）。"""
        rows = self._coff_rows(s.name)
        # MEM_READ と、中身の種類（CNT_UNINITIALIZED_DATA / CNT_CODE / CNT_INITIALIZED_DATA）。
        fl = 0x40000000 | (0x80 if s.sh_type == 8 else 0x20 if s.flags & 0x4 else 0x40)
        if s.flags & 0x4:
            fl |= 0x20000000                        # MEM_EXECUTE
        if s.flags & 0x1:
            fl |= 0x80000000                        # MEM_WRITE
        if not s.flags & 0x2:
            fl |= 0x02000000                        # MEM_DISCARDABLE
        for d, _rest, builtin in rows:
            if d.keys() & {'flags', 'set', 'clear'}:
                fl = d.get('flags', fl)
                if not builtin or s.name.translate(_ALOWER) not in self.state.elf.decl_sec:
                    fl = fl & ~d.get('clear', 0) | d.get('set', 0)
                break
        # 整列: 宣言の行、`flags=` の中の整列の欄、`.elfsection`、組み込みの行、`.coff align=` の順。
        al = next((d['align'] for d, _r, builtin in rows if not builtin and 'align' in d), None)
        if al == 0:
            return fl & ~0x00F00000                 # `align=0` は整列の欄を書かない
        if al is None and fl & 0x00F00000:
            return fl
        if al is None:
            al = s.align
        if al is None:
            al = next((d['align'] for d, _r, _b in rows if 'align' in d), self.state.elf.decl_coff.get('align', 16))
        al = max(1, al)
        if al & (al - 1) or al > 8192:
            self._coff_err(f"section '{s.name}' has alignment {al}; it must be a power "
                           f"of two up to 8192.")
            return fl
        return fl & ~0x00F00000 | al.bit_length() << 20

    def _coff_patch(self, w, s, data, ent, first):
        """リロケーション 1 つの加数を `.cofftype` のとおりに欄へ書き、(COFF の型, 対の (型, 値) か None) を返す。

        書けなければ None。first が偽（同じ位置の 2 つ目からの項目）なら、欄には書かない。
        """
        off, sym, rtype, addend, nbytes, fmask = ent
        where = f"{s.name}+0x{off:x}"
        name = _reloc_reverse(self.state, w.mach, rtype) or str(rtype)
        nest = fmask if isinstance(fmask, _Nest) else None
        d = w.mach['coff'].get(rtype)
        if d is None or sym is None:
            self._coff_err(f"{where}: relocation type '{name}' has no COFF equivalent; declare it "
                           f"with .cofftype.")
            return None
        nb = d['width'] or (nbytes if 1 <= nbytes <= 8 else 4)      # 幅の宣言が無ければ、参照の幅
        if off < 0 or off + (nb if first and not nest else 0) > len(data):
            self._coff_err(f"{where}: relocation is outside the section.")
            return None
        v = addend + d['add']
        # 欄は対象のワード（`.bits`）の並びとして読み書きする。
        bpw, u = (w.bpw, self.state.bts) if nb % w.bpw == 0 else (1, 8)
        nw = nb // bpw
        bits = nw * u
        order = [(k, u * (k if w.is_le else nw - 1 - k)) for k in range(nw)]
        ok = not (d['noadd'] and addend)
        old = None

        def field(iv):
            nonlocal ok, old
            old = iv
            mask = d['mask'] and (nest.mask if nest else fmask or d['mask'])
            if d['encode']:
                return self._elf_call_func(f'.cofftype encode ({where})', d['encode'], [iv, v])
            if mask:
                # 値をシフトしてマスクのビットへ下から詰める（欄の外はそのまま）。
                sh = d['shift']
                n = bin(mask).count('1')
                ok = ok and not v & ((1 << sh) - 1) and -(1 << (n - 1)) <= v >> sh < 1 << n
                return (iv & ~mask) | _field_deposit(mask, v >> sh)
            ok = ok and -(1 << (bits - 1)) <= v < 1 << (bits - 1 if rtype in w.mach['pc_rel'] else bits)
            return v

        if first and nest:
            def nest_field(iv):
                r = field(iv)
                return r if ok else None
            if not self._nest_patch(w, data, off, nest, nest_field) and ok:
                if old is None:
                    self._coff_err(f"{where}: relocation is outside the section.")
                return None
        elif first:
            def word(k):
                return slice(off + k * bpw, off + (k + 1) * bpw)
            iv = field(sum((int.from_bytes(data[word(k)], w.order) & ((1 << u) - 1)) << sh for k, sh in order))
            if iv is None:
                return None
            if ok:
                for k, sh in order:
                    data[word(k)] = (iv >> sh & ((1 << u) - 1)).to_bytes(bpw, w.order)
        if not ok:
            self._coff_err(f"{where}: addend {addend} of '{name}' against '{self._coff_symname(w, sym)}' does not "
                           f"fit the field.")
            return None
        if d['pair'] is None:
            return d['type'], None
        pv = addend
        if d['pairfn']:
            pv = self._elf_call_func(f'.cofftype pair ({where})', d['pairfn'], [old or 0, addend])
            if pv is None:
                return None
        return d['type'], (d['pair'], pv & 0xffffffff)

    @staticmethod
    def _coff_symname(w, sym):
        """項目のシンボルの綴り（数はセクションの番号）。"""
        return w.secs[sym - 1].name if isinstance(sym, int) else sym

    def _coff_relocs(self, w, n, s, data):
        """セクション n（1 から）の再配置を [(位置, シンボルの名前・セクションの番号・('v', 値), 型)] にする。"""
        rels = []
        prev = None
        va = self._coff_secnum(s.name, 'vaddr', 0)

        def put(off, d, *recs):
            # 位置の欄は、`vaddr=` の番地から数え、`offset=` だけずらす。
            at = off + d['offset']
            if not 0 <= at <= len(s.data):
                self._coff_err(f"{s.name}+0x{off:x}: relocation is outside the section.")
                return
            rels.extend([(at + va & 0xffffffff, sym, typ) for sym, typ in recs])

        for ent in w.rela_entries.get(n, ()):
            off, sym, rtype, nest = ent[0], ent[1], ent[2], isinstance(ent[5], _Nest)
            if s.nobits:
                self._coff_err(f"section '{s.name}' has no contents but has relocations.")
                break
            # 同じ位置に続く項目（`diff=` の対）は、最初の項目だけが欄へ書く。
            first = nest or off != prev
            prev = off
            if w.mach['coff'].get(rtype, {}).get('index') and sym is not None:
                w.coff_index.append((n, ent, first))        # 番号が決まってから書く
                continue
            r = self._coff_patch(w, s, data, ent, first)
            if r is None:
                continue
            put(off, w.mach['coff'][rtype], (sym, r[0]), *([(('v', r[1][1]), r[1][0])] if r[1] else ()))
            for crt, csym in w.extra.get(rtype, ()):
                if crt in w.mach['coff']:
                    put(off, w.mach['coff'][crt], (sym if csym else ('v', 0), w.mach['coff'][crt]['type']))
        return rels

    def _coff_extra_sections(self, w, machine):
        """`-g` の `.debug_*` と `.cfi_*` の `.eh_frame` を w.secs に足す。"""
        st = self.state
        base = len(w.secs)

        def add(name, data, align=None):
            fl, ty, al, _es = _elf_section_attrs(st, name)
            if name.translate(_ALOWER) not in st.elf.decl_sec:
                fl, ty, al = (0x2 if align else 0), 1, align
            w.secs.append(self._CSec(name, 0, data, fl, ty, align if al is None else al, 0))
            return len(w.secs)

        dw = self._dwarf(w, machine)
        if dw:
            nums = {}
            for name, data, ents in dw.parts():
                nums[name] = k = add(name, data)
                w.rela_entries[k] = [(off, sidx, dw.rtype, a, dw.addr_size, 0) for off, sidx, a in ents]
            t = st.elf.decl_coff.get('secrel')
            t = t and _elf_decl_type(st, w.mach['named'], t)
            if t:
                # ほかのオブジェクトの表と連結されても指せるように、略号と行表の位置も再配置にする。
                w.rela_entries[nums['.debug_info']][:0] = [(6, nums['.debug_abbrev'], t, 0, 4, 0),
                                                           (dw.stmt_at, nums['.debug_line'], t, 0, 4, 0)]
        if st.elf.cfi_cur is not None:
            st.diag(" error - .cfi_startproc without .cfi_endproc.", set_error=True)
        if st.elf.cfi_fdes:
            if self._cfi_relax(w.mach):
                self._coff_err(".cfi_* is not supported on a machine with linker relaxation.")
                return
            names = sorted(set(st.labels) | set(st.export_labels))
            w.sym_name_to_idx = {n: base + 1 + k for k, n in enumerate(names)}
            eh = _EhFrame(self, w)
            data, rels = eh.build()
            k = add('.eh_frame', data, st.elf.decl_cfi and st.elf.decl_cfi[3] or eh.psize)
            w.rela_entries[k] = [(off, sym if sym <= base else names[sym - base - 1], rt, a, 0, 0)
                                 for off, sym, rt, a in rels]

    def _coff_aligncomm(self, w):
        """`.coff aligncomm=1`: `.comm` の整列を、リンカへの指示 `-aligncomm:"名前",<2 の何乗>` で `.drectve` に書く。"""
        st = self.state
        t = ''
        for name in sorted(set(st.labels) | set(st.export_labels)):
            a = _sym_attr(st, name)
            if a[_SA_COMMON] and a[_SA_ALIGN] > 1:
                t += f' -aligncomm:"{self._coff_outname(name, True)}",{a[_SA_ALIGN].bit_length() - 1}'
        if not t:
            return
        t = t.encode()
        s = next((s for s in w.secs if s.name.translate(_ALOWER) == '.drectve'), None)
        if s is None:
            s = self._CSec('.drectve', 0, b'', *_elf_section_attrs(st, '.drectve'))
            w.secs.append(s)
        s.data += t
        s.byte_size = len(s.data)

    def _coff_comdats(self, w):
        """COMDAT: セクションの番号 → (選び方, 代表のシンボルか None, 代表のセクションの番号)。"""
        st = self.state
        num = {}
        for k, s in enumerate(w.secs, 1):
            num.setdefault(s.name.translate(_ALOWER), k)
        out = {}
        # `.elfgroup` の COMDAT（flags の 1）は、署名のあるセクションを代表、ほかを道連れにする。
        for gn, sig, fl, mem in st.elf.decl_group.values():
            if not fl & 1:
                st.diag(f" warning - COFF: .elfgroup '{gn}' is not a COMDAT group; not written.", set_error=False)
                continue
            ks = []
            for m in mem:
                k = num.get(m.translate(_ALOWER))
                if k is None:
                    st.diag(f" warning - .elfgroup: member section '{m}' of group '{gn}' is not in the output; "
                            f"ignored.", set_error=False)
                elif k not in ks:
                    ks.append(k)
            if not ks:
                st.diag(f" warning - .elfgroup: group '{gn}' has no member in the output; not written.",
                        set_error=False)
                continue
            lead = self._coff_symsec(w, sig)
            lead = lead if lead in ks else ks[0]
            for k in ks:
                out[k] = (2, sig, 0) if k == lead else (5, None, lead)
        # `.coffsection` の行。`接頭辞*` の行は、`*` に当たった名前のシンボルやセクションがあるときだけ効く。
        late = []
        for k, s in enumerate(w.secs, 1):
            d, rest = next(((d, rest) for d, rest, _b in self._coff_rows(s.name) if d.keys() & {'comdat', 'assoc'}),
                           ({}, None))
            if 'comdat' in d:
                sig = self._coff_star(d['comdat'], rest)
                if rest is None or self._coff_symsec(w, sig) == k:
                    out[k] = (d.get('select', 2), sig, 0)
            elif 'assoc' in d:
                to = self._coff_star(d['assoc'], rest)
                lead = num.get(to.translate(_ALOWER))
                if rest is not None:
                    late.append((k, lead))
                elif lead is None or lead == k:
                    self._coff_err(f"section '{s.name}' is associated with '{to}', which is "
                                   f"not another section of the output.")
                else:
                    out[k] = (5, None, lead)
        out.update([(k, (5, None, lead)) for k, lead in late if lead in out and lead != k])
        seen = set()
        for k, (_sel, sig, _lead) in sorted(out.items()):
            if sig is None:
                continue
            if sig in seen or self._coff_symsec(w, sig) != k:
                self._coff_err(f"COMDAT symbol '{sig}' is not defined in section '{w.secs[k - 1].name}'.")
            seen.add(sig)
        return out

    def _coff_symsec(self, w, name):
        """ラベル name のあるセクションの番号（無ければ None）。"""
        st = self.state
        le = st.export_labels.get(name) or st.labels.get(name)
        if (le is None or name not in st.labels or st.labels[name][3] or _is_undef_derived(le[0])
                or le[2] and _lbl_rtype(st.labels[name]) is None or _sym_attr(st, name)[_SA_COMMON]):
            return None
        return self._locate(w, le[0] * w.bpw, le[1])[0]

    def _coff_symbols(self, w, secinfo):
        """シンボル表と文字列表を組む。

        w.coff_idx に名前 → 番号を残す。セクション k のシンボルは w.coff_base + 2(k-1) 番。
        """
        st = self.state
        bpw = w.bpw
        pk = w.hpk
        big = w.bigobj
        rsz = 20 if big else 18
        syms = bytearray()
        strtab = bytearray(b'\x00' * 4)
        w.coff_idx = idx = {}
        absidx = {}                                 # 値を書いた `.coffsymbol` のシンボル → 番号
        fixups = []                                 # 補助レコードの `{...}`: (位置, 中の綴り, シンボルの名前)
        used = {r[1] for rels, _fl in secinfo for r in rels} | {e[1] for _n, e, _f in w.coff_index}

        def _long(nb):
            off = len(strtab)
            strtab.extend(nb + b'\x00')
            return off

        def _add(name, value, sec, typ, cls, aux=b''):
            # aux は補助レコード（レコードの大きさの倍数まで 0 で詰める）。
            n = len(syms) // rsz
            naux = -(-len(aux) // rsz)
            if naux > 255:
                self._coff_err(f"symbol '{name}' has more than 255 auxiliary records.")
                naux = 255
            nb = name.encode()
            nf = nb.ljust(8, b'\x00') if len(nb) <= 8 else struct.pack(pk + 'II', 0, _long(nb))
            syms.extend(nf + struct.pack(pk + ('IIHBB' if big else 'IHHBB'), value & 0xffffffff,
                                         sec & (0xffffffff if big else 0xffff), typ, cls, naux))
            syms.extend(aux.ljust(naux * rsz, b'\x00')[:naux * rsz])
            return n

        def _aux(name, text):
            # 補助レコードの綴りをバイト列に。`{...}` の 4 バイトは番号が決まってから書く。
            out = bytearray()
            for t in self.directive_proc._COFF_AUX_RE.findall(text):
                if t[0] == '{':
                    fixups.append(((len(syms) // rsz + 1) * rsz + len(out), t[1:-1], name))
                out += bytes(4) if t[0] == '{' else bytes.fromhex(t)
            return bytes(out)

        def _put(name, external, value, sec, cls, aux=b''):
            # ソースのシンボル。`.coffsymbol` の性質が勝つ。
            typ = 0x20 if _sym_attr(st, name)[_SA_TYPE] == 2 and not _sym_attr(st, name)[_SA_COMMON] else 0
            at = self._coff_symattr
            idx[name] = n = _add(self._coff_outname(name, external), value, sec, at(name, 'type', typ),
                                 at(name, 'class', cls), _aux(name, at(name, 'aux', '')) or aux)
            return n

        # 長いセクション名も同じ文字列表に置く。7 桁に入らない位置は `//` と 64 進 6 桁で書く。
        w.coff_secname = []
        secnames = [self._coff_secname(s.name) for s in w.secs]
        for name in secnames:
            nb = name.encode()
            if len(nb) > 8:
                off = _long(nb)
                nb = b'/%d' % off
                if off > 9999999:
                    digits = b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'
                    nb = b'//' + bytes(digits[off >> sh & 63] for sh in range(30, -1, -6))
            w.coff_secname.append(nb.ljust(8, b'\x00'))

        # `.coff file=` の名前と、値を書いた `.coffsymbol` のシンボルが先頭。
        fn = st.elf.decl_coff.get('file')
        if fn:
            _add('.file', 0, -2, 0, 103, fn.replace('*', os.path.basename(st.elf.source)).encode())
        for name, d in {**st.elf.decl_coffsym, **st.elf.decl_coffsym_src}.items():
            if 'value' in d:
                if name in st.labels or name in st.export_labels:
                    self._coff_err(f"symbol '{name}' has a value in .coffsymbol and is also in the source.")
                absidx[name] = _add(d.get('name', name), d['value'], d.get('section', -1), d.get('type', 0),
                                    d.get('class', 3), _aux(name, d.get('aux', '')))
        w.coff_base = len(syms) // rsz

        w.coff_crcs = {}
        for k, (s, name, (rels, _fl)) in enumerate(zip(w.secs, secnames, secinfo), 1):
            sel, _sig, lead = w.comdat.get(k, (0, None, 0))
            crc = self._coff_secnum(s.name, 'checksum', None)
            n = _add(name, 0, k, 0, self._coff_secnum(s.name, 'symclass', 3),
                     struct.pack(pk + 'IHHIHBBH', s.byte_size, min(len(rels), 0xffff), 0, crc or 0,
                                 lead & 0xffff, sel, 0, lead >> 16))
            if sel and not s.nobits and crc is None:
                w.coff_crcs[k] = (n + 1) * rsz + 8          # CheckSum の位置（中身が決まってから書く）

        exports = {n: e for n, e in st.export_labels.items() if not _is_undef_derived(e[0])}
        locs = [(n, le) for n, le in sorted(st.labels.items()) if n not in st.export_labels]
        glob = [(n, exports[n]) for n in sorted(exports)]

        def _value(name, le, rt, is_global):
            # (値, セクション番号)。出せない値なら None。
            if le[2] and rt is None:
                v = (le[0] + (1 << 255)) % (1 << 256) - (1 << 255)      # caxx と同じ 256 ビットの符号つき
                if -(1 << 31) <= v < (1 << 32):
                    return v, -1
                if is_global:
                    self._coff_err(f"absolute symbol '{name}' does not fit 32 bits.")
                return None
            i, off = self._locate(w, le[0] * bpw, le[1])
            if i is None:
                self._coff_err(f"symbol '{name}' is outside every section.")
                return None
            return off // bpw * w.bpw_sym, i

        # COMDAT の代表のシンボルは、そのセクションのシンボルの次に現れるものでなければならないので先に置く。
        lead = {sig for _sel, sig, _l in w.comdat.values() if sig is not None}
        for name, le in locs + glob:
            if name in lead:
                ext = name in exports
                v = _value(name, le, _lbl_rtype(st.labels.get(name, [])), ext)
                if v is not None:
                    _put(name, ext, *v, 2 if ext else 3)
        weak = []
        for name, le in locs:
            if le[3] or name in lead:
                continue
            a = _sym_attr(st, name)
            if a[_SA_COMMON]:
                _put(name, True, a[_SA_SIZE] * w.bpw_sym, 0, 2)
                continue
            v = _value(name, le, _lbl_rtype(le), False)
            if v is None:
                continue
            if a[_SA_WEAK]:
                weak.append((name, v))
            elif name in used or not self._coff_symattr(name, 'omit'):
                _put(name, False, *v, 3)
        for nm, sec, off in st.elf.anchors:
            if sec in w.sec_name_to_idx:
                idx[nm] = _add(nm, off // bpw * w.bpw_sym, w.sec_name_to_idx[sec], 0, 3)
        for name, le in locs:
            if not le[3]:
                continue
            a = _sym_attr(st, name)
            if a[_SA_COMMON]:
                _put(name, True, a[_SA_SIZE] * w.bpw_sym, 0, 2)
            elif a[_SA_WEAK]:
                weak.append((name, None))
            else:
                _put(name, True, 0, 0, 2)
        uniq = ''
        for name, ee in glob:
            if name in lead:
                uniq = uniq or '.' + self._coff_outname(name, True)
                continue
            a = _sym_attr(st, name)
            if a[_SA_COMMON]:
                _put(name, True, a[_SA_SIZE] * w.bpw_sym, 0, 2)
                continue
            v = _value(name, ee, _lbl_rtype(st.labels.get(name, [])), True)
            if v is None:
                continue
            if a[_SA_WEAK]:
                weak.append((name, v))
                continue
            uniq = uniq or '.' + self._coff_outname(name, True)
            _put(name, True, *v, 2)
        # 弱いシンボル。本体（または値 0 の絶対シンボル）を `.weak.<名前>.default` として置き、
        # 弱い外部シンボルの補助レコードから指す（llvm-mc と同じ形）。ほかのオブジェクトの同じ
        # 名前とぶつからないよう、このファイルの大域シンボルの名前を後ろに付ける。本体が無く
        # `default=` があれば、そのシンボルを指す。
        later = []
        for name, v in weak:
            to = self._coff_symattr(name, 'default')
            if to and v is not None:
                self._coff_err(f"weak symbol '{name}' is defined here, so it cannot have default=.")
            d = 0
            if not to:
                typ = self._coff_symattr(name, 'type', 0x20 if _sym_attr(st, name)[_SA_TYPE] == 2 else 0)
                wn = st.elf.decl_coff.get('weakname', f'.weak.*.default{uniq}')
                d = _add(wn.replace('*', self._coff_outname(name, True)), *(v or (0, -1)), typ, 2)
            n = _put(name, True, 0, 0, 105,
                     struct.pack(pk + 'II10x', d, self._coff_symattr(name, 'weak', st.elf.decl_coff.get('weak', 3))))
            if to and not self._coff_symattr(name, 'aux'):
                later.append((name, to, (n + 1) * rsz))
        for name, to, at in later:
            if to not in idx:
                self._coff_err(f"the default '{to}' of weak symbol '{name}' is not in the symbol table.")
                continue
            syms[at:at + 4] = struct.pack(pk + 'I', idx[to])
        for at, ref, name in fixups:
            a, minus, b = ref.partition('-')
            if minus:
                # 同じセクションの 2 つのラベルの差（バイト）。
                ka, kb = self._coff_symsec(w, a), self._coff_symsec(w, b)
                if ka is None or ka != kb:
                    self._coff_err(f"aux of symbol '{name}': '{ref}' is not the difference of two labels of one section.")
                    continue
                va, vb = ((st.export_labels.get(x) or st.labels[x])[0] for x in (a, b))
                n = (va - vb) * bpw
            else:
                sec = next((k for k, s in enumerate(w.secs) if s.name.translate(_ALOWER) == ref.translate(_ALOWER)), None)
                n = idx.get(ref, absidx.get(ref, None if sec is None else w.coff_base + 2 * sec))
                if n is None:
                    self._coff_err(f"aux of symbol '{name}': '{ref}' is not in the symbol table.")
                    continue
            syms[at:at + 4] = struct.pack(pk + 'I', n & 0xffffffff)

        strtab[0:4] = struct.pack(pk + 'I', len(strtab))
        w.coff_syms = syms
        w.coff_strtab = bytes(strtab)

    def _coff_write(self, w, path, machine):
        """COFF オブジェクト（.obj）を書く。"""
        st = self.state
        cd = st.elf.decl_coff
        cmach = cd.get('machine')
        if cmach is None:
            self._coff_err("the pattern file does not declare a COFF machine (.coff machine=).")
            return
        w.secs = list(w.csecs)
        self._coff_extra_sections(w, machine)
        if cd.get('aligncomm'):
            self._coff_aligncomm(w)
        nsec = len(w.secs)
        w.bigobj = bool(cd.get('bigobj', nsec > 0xfeff))
        if nsec > 0xfeff and not w.bigobj:
            self._coff_err(f"{nsec} sections do not fit (at most 65279).")
            return
        opthdr = bytes.fromhex(cd.get('opthdr', ''))
        if opthdr and w.bigobj or len(opthdr) > 0xffff:
            self._coff_err("the optional header does not fit (at most 65535 bytes, and none with bigobj).")
            return
        fal = cd.get('filealign', 4)
        w.hpk = pk = '>' if cd.get('endian') == 'big' else '<'
        w.comdat = self._coff_comdats(w)
        w.coff_index = []
        secinfo = []
        for n, s in enumerate(w.secs, 1):
            fl = self._coff_section_flags(s)
            # 中身を書かないのは、中身の種類が CNT_UNINITIALIZED_DATA だけのセクション。
            s.nobits = fl & 0xe0 == 0x80
            if s.nobits and s.sh_type != 8 and any(s.data):
                self._coff_err(f"section '{s.name}' is declared uninitialized but has contents.")
            s.data = bytearray(s.data)
            secinfo.append((self._coff_relocs(w, n, s, s.data), fl | (0x1000 if n in w.comdat else 0)))   # LNK_COMDAT
        self._coff_symbols(w, secinfo)

        def symidx(sym):
            if isinstance(sym, tuple):
                return sym[1]
            return w.coff_base + 2 * (sym - 1) if isinstance(sym, int) else w.coff_idx[sym]

        for sym in [r[1] for rels, _fl in secinfo for r in rels] + [e[1] for _n, e, _f in w.coff_index]:
            if isinstance(sym, str) and sym not in w.coff_idx:
                self._coff_err(f"relocation against '{sym}', which is not in the symbol table.")
        # `index` の型の欄に、決まった番号（に参照の加数を足した値）を書く。
        if not st.had_error:
            for n, ent, first in w.coff_index:
                s = w.secs[n - 1]
                self._coff_patch(w, s, s.data, ent[:3] + (ent[3] + symidx(ent[1]),) + ent[4:], first)
        for n, at in w.coff_crcs.items():
            w.coff_syms[at:at + 4] = struct.pack(pk + 'I', ~zlib.crc32(w.secs[n - 1].data, 0xffffffff) & 0xffffffff)
        if st.had_error:
            return

        # 配置: ヘッダ、セクションヘッダ、(中身, 再配置) の並び、シンボル表、文字列表。
        pos = (56 if w.bigobj else 20) + len(opthdr) + 40 * nsec
        heads, body = [], []
        nrel = 0
        for s, nm, (rels, fl) in zip(w.secs, w.coff_secname, secinfo):
            dptr = rptr = 0
            if s.byte_size and not s.nobits:
                pos = self._align_up(pos, fal)
                dptr = pos
                body.append((pos, s.data))
                pos += len(s.data)
            nr = len(rels)
            nrel += nr
            if nr:
                recs = [(off, symidx(sym), ct) for off, sym, ct in rels]
                if nr >= 0xffff:
                    # 数が 16 ビットに入らないときは、先頭の項目に本当の数（自分を含む）を置く。
                    fl |= 0x01000000
                    recs.insert(0, (nr + 1, 0, 0))
                    nr = 0xffff
                pos = self._align_up(pos, fal)
                rptr = pos
                rb = b''.join(struct.pack(pk + 'IIH', *r) for r in recs)
                body.append((pos, rb))
                pos += len(rb)
            heads.append(nm + struct.pack(pk + 'IIIIIIHHI', self._coff_secnum(s.name, 'vsize', 0),
                                          self._coff_secnum(s.name, 'vaddr', 0), s.byte_size, dptr, rptr, 0, nr, 0, fl))
        pos = self._align_up(pos, fal)
        # 時刻は宣言が無ければ 0 にして、同じ入力から同じファイルが出るようにする。
        time = cd.get('time', 0)
        if w.bigobj:
            out = bytearray(struct.pack(pk + 'HHHHI16sIIIIIII', 0, 0xffff, 2, cmach, time, _COFF_BIGOBJ_ID,
                                        0, cd.get('flags', 0), 0, 0, nsec, pos, len(w.coff_syms) // 20))
        else:
            out = bytearray(struct.pack(pk + 'HHIIIHH', cmach, nsec, time, pos, len(w.coff_syms) // 18, len(opthdr),
                                        cd.get('flags', 0)))
        out += opthdr + b''.join(heads)
        for at, data in body + [(pos, w.coff_syms + w.coff_strtab)]:
            out += b'\x00' * (at - len(out)) + data
        try:
            with open(path, 'wb') as f:
                f.write(out)
        except OSError as _e:
            st.diag(f" error - cannot create COFF output file '{path}': {_e}", set_error=True)
            return
        print(f"coff: wrote {path} ({nsec} section(s), {nrel} relocation(s), "
              f"{len(w.coff_idx)} symbol(s))", file=sys.stderr)

    def _build_arg_parser(self):
        """コマンドライン引数の定義。"""
        ap = argparse.ArgumentParser(
            prog='axx',
            description='axx general assembler programmed and designed by Taisuke Maekawa',
            formatter_class=argparse.RawDescriptionHelpFormatter,
        )
        ap.add_argument('patternfile',
                        help='Pattern definition file (.axx)')
        ap.add_argument('sourcefile', nargs='?', default=None,
                        help='Assembly source file (.s). Omit for interactive mode.')

        ap.add_argument('--osabi', dest='elf_osabi', type=str, default='Linux',
                        help='ELF OSABI value (default: Linux; FreeBSD/Linux, case-insensitive)')
        ap.add_argument('-b', dest='outfile', default='',
                        metavar='OUTFILE',
                        help='Output binary file')
        ap.add_argument('-e', dest='expfile', default='',
                        metavar='EXPORT_TSV',
                        help='Export labels to TSV file (plain format)')
        ap.add_argument('-E', dest='expfile_elf', default='',
                        metavar='EXPORT_ELF_TSV',
                        help='Export labels to TSV file (ELF section flags format)')
        ap.add_argument('-i', dest='impfile', default='',
                        metavar='IMPORT_TSV',
                        help='Import labels from TSV file')
        ap.add_argument('-o', dest='elf_objfile', default='',
                        metavar='OBJ_FILE',
                        help='Write ELF relocatable object file (.o); class '
                             'selected by -f (default: ELF64)')
        ap.add_argument('--objfmt', dest='objfmt', default='elf',
                        choices=('elf', 'coff'),
                        help='Object file format for -o: elf (default), or coff for '
                             'a Windows .obj (the pattern file declares the types '
                             'with .coff, .cofftype, .coffsection and .coffsymbol)')
        ap.add_argument('-f', dest='elf_format', type=int, default=None,
                        choices=(32, 64), metavar='{32,64}',
                        help='ELF class for -o output: 64 for ELF64/ELFCLASS64, '
                             '32 for ELF32/ELFCLASS32. Default: the pattern '
                             'file\'s .elf class=, or the conventional class of '
                             'the -m machine (ELF64 if that is unknown too). '
                             'Independent of -m/--machine; a value that does not '
                             'match the machine\'s conventional class (e.g. '
                             '-m 62 -f 32, the real x32 ABI\'s EM_X86_64-in-'
                             'ELFCLASS32 layout) is honored, with a warning. '
                             '-g/--gen-debug DWARF output supports both 32 and 64.')
        ap.add_argument('-m', dest='elf_machine', type=int, default=None,
                        metavar='MACHINE',
                        help='ELF e_machine value (default: the pattern file\'s '
                             '.elf machine=, else 62=EM_X86_64). axx carries '
                             'built-in relocation numbering for 3=i386, 4=M68K, '
                             '20=PowerPC, 21=PowerPC64, 22=s390x, 40=ARM, '
                             '42=SuperH, 43=SPARCV9, 62=x86-64, 183=AArch64, '
                             '243=RISC-V. Any other number is accepted too, but '
                             'then the relocation types must come from the '
                             'pattern file (.elftype / .elf data= / extern=, '
                             'manual 3.7.7); references whose type is unknown '
                             'get no relocation entry rather than a guessed one.')
        ap.add_argument('-v', '--verbose', dest='verbose', action='store_true',
                        default=False,
                        help='Verbose: print assembly listing to stdout (default: silent)')
        ap.add_argument('-V', '--text-output', dest='text_output', action='store_true',
                        default=False,
                        help='Print the text built from string-template patterns '
                             'to stdout (default: silent). Under .textmode it writes '
                             'the same bytes as -b, .emit output included. '
                             'With -v the same text is shown inside the listing instead.')
        ap.add_argument('-d', '--debug', dest='debug', action='store_true',
                        default=False,
                        help='Enable debug output (forward-ref fallback, relaxation log, etc.)')
        ap.add_argument('-g', '--gen-debug', dest='gen_debug', action='store_true',
                        default=False,
                        help='Generate DWARF debug information (.debug_info/.debug_abbrev/'
                             '.debug_line) in the ELF object so that gdb/lldb can do '
                             'source-level debugging. Effective only together with -o.')
        ap.add_argument('--no-macro', dest='no_macro', action='store_true',
                        default=False,
                        help='Disable the macro preprocessor layer (!if/!while/!def/'
                             '!return/!set and !{...} interpolation), so the source is '
                             'handed to the assembler exactly as written.')
        ap.add_argument('-P', '--macro-expand', dest='macro_expand', nargs='?',
                        const='-', default=None, metavar='FILE',
                        help='Macro-expand the source file and write the resulting '
                             'assembly to FILE (or stdout if FILE is omitted or "-") '
                             'without assembling it. Useful for debugging macros.')
        ap.add_argument('--elfdesc', dest='elf_desc', action='store_true',
                        default=False,
                        help='Print the effective ELF machine description (the '
                             'built-in table of the -m machine with the pattern '
                             'file\'s .elf* declarations laid over it) as pattern-'
                             'file declarations headed by .elf builtin=0, and exit '
                             'without assembling. Pasting the output into a pattern '
                             'file reproduces the same ELF output with no built-in '
                             'table (manual 3.7.9).')
        ap.add_argument('-p', '--macro-expand-pattern', dest='macro_expand_pattern',
                        nargs='?', const='-', default=None, metavar='FILE',
                        help='The pattern-file counterpart of -P: macro-expand the '
                             'pattern file and write the resulting pattern text to '
                             'FILE (or stdout if FILE is omitted or "-") without '
                             'assembling. Useful for debugging pattern-file macros.')
        return ap

    _HOIST_SCALARS = {'bits': ('endian', 'bts'), 'padding': ('padding',), 'symbolc': ('swordchars',)}

    def _hdrsnap_take(self):
        """持ち上げたディレクティブを処理し終えた状態を写し取る（反復ごとにここへ巻き戻す）。"""
        st = self.state
        snap = {f: dict(getattr(st, f)) for f in self._DIR_DICT_FIELDS}
        for key, names in self._HOIST_SCALARS.items():
            if key in st.hoist_fields:
                snap.update((n, getattr(st, n)) for n in names)
        if 'vliw' in st.hoist_fields:
            snap['vliw'] = st.vliw.save(slotset=False)
        st.hdrsnap = snap

    def _hdrsnap_restore(self):
        """写し取った状態へ戻す。"""
        st = self.state
        snap = st.hdrsnap
        for f in self._DIR_DICT_FIELDS:
            setattr(st, f, dict(snap[f]))
        for key, names in self._HOIST_SCALARS.items():
            if key in st.hoist_fields:
                for n in names:
                    setattr(st, n, snap[n])
        if 'vliw' in st.hoist_fields:
            st.vliw.load(snap['vliw'])

    def _vliw_pre(self):
        """VLIW の宣言の行をファイルの順に処理する（照合の走査の前に。caxx.c の vliw_pre()）。

        診断が出なければ、それ以後は処理し直さない（どの写しにも宣言が入っているので消えない）。
        診断が出れば、ふつうの行と同じく組むたびに処理し直す（行ごとに同じ診断が出る）。
        """
        st = self.state
        if not st.pat_vliwpre or st.vliw_pre_ok:
            return
        if st.pat_vliwdyn:
            # 定数でない宣言: シンボルを変える宣言と一緒に処理して VLIW の状態だけを残す（毎回処理する）。
            snap = self._snap_dirstate()
            for _r, _fn in zip(st.pat_vliwpre, st.pat_vliwpre_fn):
                self._clear_vars()
                _fn(st.pat[_r])
            vs = st.vliw.save()
            self._restore_dirstate(snap)
            st.vliw.load(vs)
            return
        d0 = st.diag_count
        for _r, _fn in zip(st.pat_vliwpre, st.pat_vliwpre_fn):
            self._clear_vars()
            _fn(st.pat[_r])
        if st.diag_count == d0:
            st.vliw_pre_ok = True

    def _build_dir_dispatch(self, pat, isdir):
        """ディレクティブ行ごとに呼ぶハンドラを先に決めておく（毎行すべてを試さないため）。"""
        d = self.directive_proc
        return [getattr(d, _PAT_DIRECTIVE_HANDLERS[i[0]])
                if isdir[row] and i and i[0] else None
                for row, i in enumerate(pat)]

    def _expand_pattern_lines(self, fn, base_dir, depth, chain, out):
        """`-p` — パターンファイルを readpat() と同じ規則でたどり、マクロ展開した行を out に積む。

        `.INCLUDE` の行は、そのファイルを展開した行で置き換える。マクロの定義は読み込みと同じく
        前のファイルのものが include 先にも効くので、置き換えずに書くと（mips.axx が定義して
        mips_isa.axx が使う BE() のように）書き出したものだけでは組めなかった。注釈の中と `.func` の
        本文の中の `.INCLUDE` はたどらない。入れ子の深さと循環の検査も readpat() と同じ。
        caxx.c の pat_expand_file()、Faxx の pexp-file と同じ。
        """
        st = self.state
        if depth > 50:
            diag(f" error - pattern .INCLUDE nesting exceeds 50: '{fn}'", set_error=True)
            return
        if base_dir and not os.path.isabs(fn):
            fn = os.path.join(base_dir, fn)
        real = os.path.realpath(fn)
        if real in chain:
            diag(f" error - circular pattern .INCLUDE detected: '{fn}' "
                 f"(already in include chain). Skipped.", set_error=True)
            return
        chain = chain | {real}
        this_dir = os.path.dirname(os.path.abspath(fn))
        try:
            with open(fn, "rt", encoding="utf-8", errors="surrogateescape") as f:
                raw_lines = f.readlines()
        except OSError as e:
            st.diag(f" error - cannot open pattern file '{fn}': {e}", set_error=True, force=True)
            return
        raw_lines = _PatComments.blank_line_comments(StringUtils.join_backslash_continuations(raw_lines))
        expanded = list(self.pat_macro_proc.expand(raw_lines, fn))
        comments = _PatComments()
        nfunc = 0
        for text, _mfile, _mln in expanded:
            l = comments.strip(text)
            l = StringUtils.reduce_spaces(l.replace('\t', ' ').replace('\r', '').replace('\n', ''))
            _dk = _dot_kw(l)
            if nfunc or _dk == '.FUNC':
                if _dk == '.FUNC':
                    nfunc += 1
                elif _dk == '.ENDFUNC':
                    nfunc -= 1
                out.append(text)
                continue
            idx = StringUtils.skipspc(l, 0)
            if l[idx:idx + 8].translate(_AUPPER) == ".INCLUDE":
                name = StringUtils.get_string(l[idx + 8:])
                if name == "":
                    raw = l[idx + 8:].strip()
                    name = StringUtils.get_param_to_spc(raw, 0)[0] if raw else ''
                    if not name:
                        diag(f" error - .INCLUDE directive has no filename: {l!r}", set_error=True)
                        continue
                    diag(f" warning - .INCLUDE filename not quoted: {name!r}. "
                         "Please use double quotes.", set_error=False)
                self._expand_pattern_lines(name, this_dir, depth + 1, chain, out)
                continue
            out.append(text)

    def _expand_only(self, proc, path, dest, what):
        """`-P` / `-p` — ファイル（what は 'source' か 'pattern'）をマクロ展開して書き出し、アセンブルせずに終わる。

        `-p` は `.INCLUDE` をたどって 1 つのファイルにする（_expand_pattern_lines()）。
        """
        proc.reset_pass()
        if what == 'pattern':
            lines = []
            self._expand_pattern_lines(path, None, 0, frozenset(), lines)
            if proc.had_error or self.state.had_error:
                return False
            return self._write_expanded(''.join(t + "\n" for t in lines), dest)
        try:
            with open(path, "rt", encoding="utf-8", errors="surrogateescape") as f:
                raw = f.readlines()
        except OSError as e:
            self.state.diag(f" error - cannot open {what} file '{path}': {e}",
                            set_error=False, force=True)
            return False
        except UnicodeDecodeError as e:
            self.state.diag(f" error - {what} file '{path}' is not valid UTF-8: {e}",
                            set_error=False, force=True)
            return False
        expanded = proc.expand(raw, path)
        if proc.had_error or self.state.had_error:
            return False
        data = ''.join(text + "\n" for text, _fname, _ln in expanded)
        return self._write_expanded(data, dest)

    def _write_expanded(self, data, dest):
        """`-P` / `-p` の結果を dest（`-` か空なら標準出力）へ書く。"""
        if dest in ('-', ''):
            sys.stdout.write(data)
            return True
        try:
            with open(dest, "wt", encoding="utf-8", errors="surrogateescape") as f:
                f.write(data)
        except OSError as e:
            self.state.diag(f" error - cannot write '{dest}': {e}", set_error=False, force=True)
            return False
        return True

    @staticmethod
    def _normalise_macro_expand_argv(argv):
        """`-P` / `-p` の省略可能なファイル名を引数解析器に合う形へ整える。"""
        _with_arg = {'--osabi', '--objfmt', '-b', '-e', '-E', '-f', '-i', '-o', '-m'}
        out, positional, i = [], 0, 0
        while i < len(argv):
            a = argv[i]
            if a in _with_arg and i + 1 < len(argv):
                out += [a, argv[i + 1]]
                i += 2
                continue
            if a in ('-P', '--macro-expand', '-p', '--macro-expand-pattern'):
                need = 1 if a in ('-p', '--macro-expand-pattern') else 2
                nxt = argv[i + 1] if i + 1 < len(argv) else None
                if nxt == '-':
                    out += [a, '-']
                    i += 2
                elif (nxt is not None and not nxt.startswith('-')
                        and positional >= need):
                    out += [a, nxt]
                    i += 2
                elif nxt is not None and not nxt.startswith('-'):
                    _long = ('--macro-expand-pattern'
                             if a in ('-p', '--macro-expand-pattern')
                             else '--macro-expand')
                    _what = ('the pattern file'
                             if a in ('-p', '--macro-expand-pattern')
                             else 'the pattern/source files')
                    diag(f" error - '{a} {nxt}' is ambiguous here: {nxt!r} could be "
                         f"{a}'s output file or a positional argument. Write "
                         f"'{_long}={nxt}', or put {a} after {_what}.",
                         set_error=False, force=True)
                    sys.exit(2)
                else:
                    out += [a, '-']
                    i += 1
                continue
            if not a.startswith('-'):
                positional += 1
            out.append(a)
            i += 1
        return out

    _OSABI = {'linux': 0, 'freebsd': 9}

    def _apply_args(self, args):
        """コマンドライン引数を状態に写す（-m の範囲外は偽）。"""
        st = self.state
        st.outfile = args.outfile
        st.expfile = args.expfile
        st.expfile_elf = args.expfile_elf
        st.impfile = args.impfile
        st.elf.objfile = args.elf_objfile
        st.elf.coff = args.objfmt == 'coff'
        st.elf.source = args.sourcefile or '(stdin)'

        if args.elf_machine is not None:
            if not 0 <= args.elf_machine <= 65535:
                st.diag(f" error - -m/--machine value {args.elf_machine} is out of "
                        f"range (an ELF e_machine number is 0..65535).",
                        set_error=False, force=True)
                return False
            st.elf.machine = args.elf_machine
            st.elf.machine_from_cli = True
            if args.elf_machine not in ELF_MACHINES and args.elf_objfile:
                _known = ', '.join(f"{m} ({ELF_MACHINES[m]['name']})" for m in sorted(ELF_MACHINES))
                st.diag(f" warning - -m/--machine value {args.elf_machine} is not one of "
                        f"the machines axx has built-in relocation numbering for ({_known}); "
                        f"relocation types must come from the pattern file (.elftype / "
                        f".elf data= / extern=). References whose type is not declared get "
                        f"no relocation entry, rather than a guessed (and wrong) one.",
                        set_error=False, force=True)

        st.elf.elf_class = None if args.elf_format is None else (2 if args.elf_format == 64 else 1)

        _osabi_key = args.elf_osabi.translate(_ALOWER)
        if _osabi_key not in self._OSABI:
            print(f"warning: unknown --osabi value '{args.elf_osabi}'; "
                  f"valid choices are {list(self._OSABI.keys())} (case-insensitive). Using 'Linux'.",
                  file=sys.stderr)
        st.elf.osabi = self._OSABI.get(_osabi_key, 0)
        st.verbose = args.verbose
        st.text_output = args.text_output
        st.debug = args.debug
        st.elf.gen_debug = args.gen_debug
        self.macro_proc.enabled = not args.no_macro
        self.pat_macro_proc.enabled = not args.no_macro
        return True

    def _abort(self, where):
        """読み込み・アセンブル中のエラーを締めくくる 2 行を出す（返り値は常に偽）。"""
        self.state.diag(f" error - one or more errors were reported {where}; "
                        "output would be incomplete or wrong.", set_error=False, force=True)
        self.state.diag("         Aborting: no output file written.", set_error=False, force=True)
        return False

    def _load_pattern(self, patternfile):
        """パターンファイルを読み、索引・持ち上げ・`.unordered` の順・シンボル・ELF 宣言を整える。"""
        st = self.state
        st.pat = self.pattern_reader.readpat(patternfile)
        _clear_map_fill(st.pat)
        st.lookahead.names = _la_scan_names(f for i in st.pat if i for f in i if f)
        st.pat_isdir = [_pat_is_directive(_p) for _p in st.pat]
        st.pat_index, st.pat_always, st.pat_maxkey = _build_pat_index(st.pat, st.pat_isdir)
        st.hoist_rows, st.hoist_fields = _pat_hoist_scan(st.pat, st.pat_isdir)
        st.hoist_first_ai = sum(1 for _r in st.pat_always if _r < st.hoist_rows)
        _dirorder = _pat_unordered_plan(st.pat, st.pat_isdir)
        st.unordered = _dirorder is not None
        st.pat_dirorder = _dirorder or []
        if st.unordered:
            st.pat_always = [_r for _r in st.pat_always if not st.pat_isdir[_r]]
            st.hoist_rows = 0
            st.hoist_first_ai = 0
        st.pat_dirfn = self._build_dir_dispatch(st.pat, st.pat_isdir)
        # VLIW の宣言は、定数で書かれていれば位置によらずファイル全体に効く（_vliw_pre()）。
        st.pat_vliwpre, st.pat_vliwdyn = (([], False) if st.unordered
                                          else _vliw_pre_rows(st.pat, st.pat_isdir))
        if st.pat_vliwdyn:
            # 定数でない宣言がある: シンボルを変える宣言も一緒にファイルの順に処理する。
            _vs = set(st.pat_vliwpre)
            st.pat_vliwpre = [_r for _r, _i in enumerate(st.pat)
                              if _r in _vs or (_i is not None and st.pat_isdir[_r]
                                               and _i[0] in ('.set', '.clear set', '.clear map', '.free'))]
            _vrows = _vs
        else:
            _vrows = set(st.pat_vliwpre)
        st.pat_vliwpre_fn = [st.pat_dirfn[_r] for _r in st.pat_vliwpre]
        st.vliw_pre_ok = False
        for _r in _vrows:
            st.pat_dirfn[_r] = _pat_dir_skip
        st.sub_defs = self.pattern_reader.subs
        st.func_defs = self.pattern_reader.funcs
        self._eval_lets(self.pattern_reader.lets)
        if st.had_error:
            return self._abort('during assembly')
        if st.unordered:
            self.setpatsymbols([st.pat[_r] for _r in st.pat_dirorder])
        else:
            self.setpatsymbols(st.pat)
        self.register_elfdecls(st.pat)
        if st.had_error:
            return self._abort('while reading the pattern file')
        return True

    def _import_labels(self, path):
        """`-i` — ラベルの取り込み。セクションの行（3 欄以上）を先に、ラベルの行（2 欄）を後に読む。"""
        try:
            with open(path, 'rt', encoding="utf-8", errors="surrogateescape") as label_file:
                raw_lines = label_file.readlines()
        except OSError as e:
            self.state.diag(f" error - cannot open import file '{path}': {e}", set_error=True)
            return False
        except UnicodeDecodeError as e:
            self.state.diag(f" error - import file '{path}' is not valid UTF-8: {e}", set_error=True)
            return False
        for pick in (lambda n: n >= 3, lambda n: n == 2):
            for l in raw_lines:
                if pick(len(l.rstrip('\r\n').split('\t'))):
                    self.imp_label(l)
        return True

    def _interactive(self):
        """ソースを与えない対話モード（`?` でラベル表、EOF で終わり）。

        VLIW のパケットはファイルと同じく複数の行に分けて書ける。コードが `!!` で終わる行は
        組まずに持っておき、次の行とつなぐ。`!!` で始まる行は、直前のコードのある行（`!!!!` で
        終わらない行）とつなぎ、その行の前の番地とラベル表に戻してパケットを組み直す
        （caxx.c の対話モードと同じ）。
        """
        st = self.state
        st.pc = 0
        st.relax.pas = 0
        st.ln = 1
        st.mini_globals = _mini_gcopy(st.mini_let_init)
        st.current_file = "(stdin)"
        vpend = None    # 行末の `!!` で続く、まだ組んでいない行の頭
        vprev = None    # 行頭の `!!` がつながる直前の行の (頭, 番地, ラベル表)
        while True:
            self.printaddr(st.pc)
            try:
                line = input(">> ")
            except EOFError:
                if vpend is not None:
                    # `!!` で終わったままの最後の行は、ファイルと同じく組んでエラーにする。
                    st.ln -= 1
                    self.lineassemble0(vpend)
                break
            line = line.strip()
            if line == "":
                continue
            if line == "?":
                self.label_manager.printlabels()
                continue
            lead = StringUtils.vliw_lead(line)
            if vpend is not None:
                line = vpend + ' ' + line
                vpend = None
            elif lead == 1 and vprev is not None:
                line = vprev[0] + ' ' + line
                st.pc = vprev[1]
                st.labels = vprev[2]
                st.mini_globals = _mini_gcopy(vprev[3])
            elif lead == -1 and vprev is not None:
                # コメントだけの行は、直前の行と行頭の `!!` の間を切らない。
                self.lineassemble0(line)
                continue
            vpend = StringUtils.vliw_continued(line)
            if vpend is not None:
                st.ln += 1
                continue
            pc0, labels0, sec0 = st.pc, dict(st.labels), st.current_section
            g0 = _mini_gcopy(st.mini_globals)
            self.lineassemble0(line)
            vprev = None
            if st.current_section == sec0:
                head = StringUtils.vliw_continued(line, True)
                if head is not None:
                    vprev = (head, pc0, labels0, g0)

    def _eval_lets(self, lets):
        """`.let 名前=式` をファイルの順に評価し、グローバルの初期値にする（caxx.c の eval_lets()）。

        式はミニ言語の式。前の `.let` の名前と関数は使えるが、ラベルと `$$` は使えない。
        """
        st = self.state
        st.mini_globals = {}
        with _mini_stack():
            for text, fn, ln in lets:
                pos = (fn, ln)
                try:
                    toks = _mini_lex(text, pos)
                    if len(toks) < 3 or toks[0][0] != 'name' or toks[1] != ('op', '='):
                        raise MiniLangError(f"{fn}:{ln}: '.let' needs 'name=expression'")
                    expr = _MiniExprParser(toks[2:], pos).parse()
                    mi = MiniInterp(st, None)
                    mi.frames = [{'vars': st.mini_globals, 'nonlocal': set(), 'global': set(),
                                  'func': None}]
                    st.mini_globals[toks[0][1]] = mi._copy(mi.eval(expr, pos))
                except MiniLangError as e:
                    st.diag(f" error - {e}", set_error=True)
                except RecursionError:
                    st.diag(f" error - {fn}:{ln}: '.let': expression nesting too deep.", set_error=True)
        st.mini_let_init = _mini_gcopy(st.mini_globals)

    def _close_last_section(self):
        """ファイルの終わりで、開いたままのセクションの大きさを確定する。"""
        st = self.state
        _last_sec = st.current_section
        if _last_sec in st.sections:
            _e = st.sections[_last_sec]
            _entry_pc = _e[2]
            _block = st.pc - _entry_pc
            if _block > 0:
                _e[1] += _block
                st.section_ranges.append((_last_sec, _entry_pc, _block))

    def _begin_pass(self, pas):
        """パスの初めに、ソースの先頭から効くものを戻す。"""
        st = self.state
        st.pc = 0
        st.relax.pas = pas
        st.ln = 1
        # ソースの `.reloctype` と `.labelc` はパスごとに先頭から効く
        # （前のパスの最後の設定を持ち越さない。caxx.c と同じ）。
        st.elf.reloctype_override = {}
        st.lwordchars = DIGIT + ALPHABET + "_."
        st.sections = {}
        st.current_section = '.text'
        st.section_ranges = []
        st.vliw_pend, st.vliw_pend_at = [], None
        # ミニ言語のグローバルはパスごとに `.let` の値から（caxx.c と同じ）。
        st.mini_globals = _mini_gcopy(st.mini_let_init)
        st.lookahead.begin_pass()

    _MAX_RELAX = 16

    def _pass1(self, sourcefile):
        """パス1: 全ラベルの番地が前回と一致するまでアセンブルを繰り返す（収束で真、中断で偽）。

        最大 _MAX_RELAX (16) 回。各反復の終わりの「ラベル → (番地, セクション)」が前回と同じなら
        収束、過去の写しと同じなら振動として中断する（誤った番地のコードは出さない）。
        """
        st = self.state
        rx = st.relax
        rx.pass1_prev_label_pcs = _RELAXATION_SENTINEL
        rx.relax_prev_values = {}
        rx.relax_optimistic = False

        _seen_pcs_history = {}
        _imported_labels = dict(st.labels)
        _initial_vars = dict(st.vars)
        _initial_vars_undef = dict(st.vars_undef)
        _initial_vars_float = dict(st.vars_float)

        # 前の反復から値の変わったラベルの数が最小を更新した反復は上限に
        # 数えない。前方参照の `.equ` の連鎖は反復ごとに 1 段ずつ決まるので、
        # 16 段を超える連鎖でも動くラベルが減っている限り回す。その数は
        # 有限なので必ず止まる。振動では減らないので、従来どおり上限で止まる。
        # caxx.c の main() の relax_budget / min_moving と同じ規則である。
        _relax_budget = self._MAX_RELAX
        _min_moving = None
        relax_iter = 0
        while relax_iter < _relax_budget:
            rx.relax_optimistic = (relax_iter == 0)
            st._macro_line_pcs_cur = {}
            self._begin_pass(1)
            st.labels = dict(_imported_labels)
            st.export_labels = {}
            st.symbols = dict(st.patsymbols)
            st.vars = dict(_initial_vars)
            st.vars_undef = dict(_initial_vars_undef)
            st.vars_float = dict(_initial_vars_float)
            self.fileassemble(sourcefile)
            self._close_last_section()

            current_pcs = {k: (v[0], v[1]) for k, v in st.labels.items()}
            _prev_pcs = rx.pass1_prev_label_pcs
            if isinstance(_prev_pcs, dict):
                _n_moving = sum(
                    1 for k, (pc, _sec) in current_pcs.items()
                    if _is_undef_derived(pc) or k not in _prev_pcs
                    or _prev_pcs[k][0] != pc)
                # 0 は前の反復と同じ値（収束）なので、下の検出に任せる。
                if _n_moving and (_min_moving is None or _n_moving < _min_moving):
                    if _min_moving is not None:
                        _relax_budget += 1
                        # 振動の検出に使う履歴はここから取り直す。振動が
                        # 続くなら動く数は減らないので、次の周で見つかる。
                        # 履歴が反復の数だけ膨らむのも防ぐ。
                        _seen_pcs_history.clear()
                    _min_moving = _n_moving
            has_undef = any(
                _is_undef_derived(pc)
                for k, (pc, _sec) in current_pcs.items()
                if not st.labels[k][2]
            )

            rx.relax_prev_values = {
                k: v[0] for k, v in st.labels.items()
                if not _is_undef_derived(v[0])
            }

            st._macro_label_values = dict(rx.relax_prev_values)
            st._macro_label_names = set(st.labels)
            st._macro_line_pcs = dict(st._macro_line_pcs_cur)
            if not has_undef:
                # `#>名前` の先読みの値も落ち着くまで繰り返す。
                _pcs_key = (frozenset(current_pcs.items()), st.lookahead.key())
                _first_seen = _seen_pcs_history.get(_pcs_key)
                if _first_seen is not None:
                    _cycle_len = (relax_iter + 1) - _first_seen
                    if _cycle_len == 1:
                        if st.debug:
                            print(f"Pass1 relaxation converged after {relax_iter + 1} iteration(s)", file=sys.stderr)
                        break
                    st.diag(f" error - Pass1 relaxation is oscillating with period "
                            f"{_cycle_len} (the instruction layout at iteration "
                            f"{relax_iter + 1} is identical to iteration {_first_seen}); "
                            f"it will never converge by simple repetition.", set_error=False, force=True)
                    print("         Aborting: no output file written.", file=sys.stderr)
                    return False
                _seen_pcs_history[_pcs_key] = relax_iter + 1
            rx.pass1_prev_label_pcs = current_pcs
            relax_iter += 1
        else:
            st.diag(" error - Pass1 relaxation did not converge after {0} iterations.".format(_relax_budget), set_error=False, force=True)
            print("         Generated code would have incorrect addresses for", file=sys.stderr)
            print("         variable-length instructions with forward references.", file=sys.stderr)
            print("         Aborting: no output file written.", file=sys.stderr)
            if isinstance(rx.pass1_prev_label_pcs, dict):
                changed = [k for k in current_pcs
                           if k in rx.pass1_prev_label_pcs
                           and current_pcs[k] != rx.pass1_prev_label_pcs[k]]
                if changed:
                    print(f"         Labels still changing: {', '.join(changed[:10])}", file=sys.stderr)
            return False

        rx.relax_optimistic = False
        return True

    def _pass2(self, sourcefile, pass1_addrs):
        """パス2: 確定した番地で 1 回だけ回す。パス1の番地 pass1_addrs と食い違えばエラー（偽）。"""
        st = self.state
        self._begin_pass(2)
        st.elf.relocations = []
        st.elf.anchors = []
        st.elf.line_map = []
        self.fileassemble(sourcefile)
        self._close_last_section()

        _drift = []
        for k, p2 in ((kk, vv[0]) for kk, vv in st.labels.items() if not vv[2]):
            p1 = pass1_addrs.get(k)
            if p1 is not None and p1 != p2 and not _is_undef_derived(p2):
                _drift.append((k, p1, p2))
        if _drift:
            st.diag(" error - address mismatch between pass1 and pass2 "
                    f"({len(_drift)} label(s)); output addresses are "
                    f"UNRELIABLE.", set_error=False, force=True)
            if st.reported_label_errors:
                print("         This is a consequence of the label definition "
                      "error(s) reported above; fix those first.", file=sys.stderr)
            elif st.had_error:
                # 誤りのある行は pass2 で何も出さないので、その後ろの番地がずれる。
                # リラクゼーションのせいではない。caxx.c と同じ文面。
                print("         This is a consequence of the error(s) reported above "
                      "(a line in error emits nothing, so the addresses after it "
                      "move); fix those first.", file=sys.stderr)
            else:
                print("         This usually means pass1 relaxation did not fully "
                      "converge for variable-length forward references.", file=sys.stderr)
            for k, p1, p2 in _drift[:10]:
                try:
                    print(f"           {k}: pass1=0x{int(p1):X} pass2=0x{int(p2):X}",
                          file=sys.stderr)
                except (TypeError, ValueError):
                    print(f"           {k}: pass1={p1!r} pass2={p2!r}", file=sys.stderr)
            if len(_drift) > 10:
                print(f"           ... and {len(_drift) - 10} more.", file=sys.stderr)
            print("         Aborting: no output file written.", file=sys.stderr)
            return False

        if st.had_error:
            st.diag(" error - one or more errors were reported during assembly; "
                    "output would be incomplete or wrong.", set_error=False, force=True)
            print("         Aborting: no output file written.", file=sys.stderr)
            return False
        return True

    def _assemble(self, sourcefile):
        """ソースをパス1（リラクゼーション）とパス2で通す。中断なら偽。"""
        if not self._pass1(sourcefile):
            return False
        _pass1_final_addrs = {k: v[0] for k, v in self.state.labels.items() if not v[2]}
        return self._pass2(sourcefile, _pass1_final_addrs)

    def _write_export(self, path, elf):
        """`-e` / `-E` のラベル TSV を書く（elf が 1 なら ELF 形式: セクションのフラグと型付き）。"""
        st = self.state
        h = list(st.export_labels.items())
        key = list(st.sections.keys())
        _bpw_export = max(1, (st.bts + 7) // 8)
        with open(path, 'wt', encoding="utf-8") as label_file:
            for i in key:
                if i == '.text' and elf == 1:
                    flag = 'AX'
                elif i == '.data' and elf == 1:
                    flag = 'WA'
                else:
                    flag = ''

                ranges = [(rs, rl) for (rn, rs, rl) in st.section_ranges if rn == i]
                if not ranges:
                    ranges = [(st.sections[i][0], st.sections[i][1])]
                for (w_start, w_count) in ranges:
                    try:
                        byte_start = int(w_start) * _bpw_export
                        byte_size = int(w_count) * _bpw_export
                    except (OverflowError, ValueError, TypeError):
                        byte_start = 0
                        byte_size = 0
                    label_file.write(
                        f"{i}\t{byte_start:#x}\t{byte_size:#x}\t{flag}\n"
                    )
            for i in h:
                lbl_is_equ = i[1][2]
                lbl_addr_raw = i[1][0] if lbl_is_equ else i[1][0] * _bpw_export
                if _is_undef_derived(i[1][0]):
                    continue
                try:
                    lbl_addr = int(lbl_addr_raw)
                except (OverflowError, ValueError, TypeError):
                    lbl_addr = 0

                reloc_type_str = ''
                if elf == 1:
                    lentry = st.labels.get(i[0], [])
                    if _lbl_rtype(lentry) is not None:
                        reloc_type_str = _reloc_reverse(st, elf_machine_table(st), lentry[4])
                        if reloc_type_str:
                            reloc_type_str = f'::{reloc_type_str}'

                label_file.write(f"{i[0]}{reloc_type_str}\t{lbl_addr:#x}\n")

    def _write_outputs(self):
        """-b / -o / -e / -E の出力を書く（書けなければ偽）。"""
        st = self.state
        self.binary_writer.flush()

        if st.had_error:
            return False

        if st.elf.objfile:
            try:
                self.write_elf_obj(st.elf.objfile, st.elf.machine)
            except OSError as _we:
                st.diag(f" error - cannot write '{st.elf.objfile}': {_we}", set_error=True)
            if st.had_error:
                st.diag(" error - one or more errors were reported during assembly; "
                        "output would be incomplete or wrong.", set_error=False, force=True)
                print("         Aborting: no output file written.", file=sys.stderr)
                return False

        if st.expfile_elf and st.expfile:
            print(f"warning: both -e '{st.expfile}' and -E '{st.expfile_elf}' specified; "
                  f"exporting plain format to -e and ELF format to -E separately.",
                  file=sys.stderr)

        for _exp_path, _exp_elf in ((st.expfile, 0), (st.expfile_elf, 1)):
            if not _exp_path:
                continue
            try:
                self._write_export(_exp_path, elf=_exp_elf)
            except OSError as _we:
                st.diag(f" error - cannot write '{_exp_path}': {_we}", set_error=True)
                return False
        return True

    def run(self):
        """入口。引数を読み、パターンとソースを読み、出力を書く（成功なら真）。"""
        ap = self._build_arg_parser()
        if len(sys.argv) == 1:
            ap.print_help()
            return True
        args = ap.parse_args(self._normalise_macro_expand_argv(sys.argv[1:]))
        if not self._apply_args(args):
            return False

        if args.macro_expand_pattern is not None:
            return self._expand_only(self.pat_macro_proc, args.patternfile,
                                     args.macro_expand_pattern, 'pattern')
        if args.macro_expand is not None:
            if args.sourcefile is None:
                self.state.diag(" error - -P/--macro-expand needs a source file.", set_error=False, force=True)
                return False
            return self._expand_only(self.macro_proc, args.sourcefile, args.macro_expand, 'source')

        try:
            if not self._load_pattern(args.patternfile):
                return False
            if args.elf_desc:
                coff, self.state.elf.coff = self.state.elf.coff, False
                self.state.elf.decl_gen += 1
                sys.stdout.write(self.elf_desc_text() + (self.coff_desc_text() if coff else ''))
                return True
            if self.state.impfile and not self._import_labels(self.state.impfile):
                return False
            if args.sourcefile is None:
                self._interactive()
            elif not self._assemble(args.sourcefile):
                return False
            return self._write_outputs()
        finally:
            if self.state.stdin_tmp_path and os.path.exists(self.state.stdin_tmp_path):
                try:
                    os.remove(self.state.stdin_tmp_path)
                except OSError:
                    pass
                self.state.stdin_tmp_path = None


class _StdoutGuard:
    """標準出力の書き込みの失敗を覚え、以後の書き込みを捨てる。

    caxx.c は最後の fflush で失敗を見て「cannot write to standard output」を一度だけ出すので、
    print() の OSError をここで受け止め、main() の終わりで同じ文言を一度だけ出す。
    """

    def __init__(self, stream):
        # 標準出力が閉じたまま起動されると sys.stdout は None になる。書こうと
        # したときに caxx.c の fflush と同じく EBADF として報告する。
        self._stream = stream
        self.error = None

    def write(self, text):
        if self.error is None:
            if self._stream is None:
                if text:
                    self.error = OSError(errno.EBADF, os.strerror(errno.EBADF))
                return len(text)
            try:
                return self._stream.write(text)
            except OSError as e:
                self.error = e
        return len(text)

    def flush(self):
        if self.error is None and self._stream is not None:
            try:
                self._stream.flush()
            except OSError as e:
                self.error = e

    def __getattr__(self, name):
        return getattr(self._stream, name)


def main():
    """コマンドとしての入口。終了コードを決める。"""
    # ソースは surrogateescape で読むので、UTF-8 でないバイトは代用の文字のまま
    # 運ばれる。一覧や診断に書くときもそのバイトに戻す（caxx.c は元のバイトを
    # そのまま書く）。既定の strict では UnicodeEncodeError で落ちる。
    for _stream in (sys.stdout, sys.stderr):
        try:
            _stream.reconfigure(errors='surrogateescape')
        except (AttributeError, ValueError):
            pass
    if sys.getrecursionlimit() < _EXPR_RECLIMIT:
        sys.setrecursionlimit(_EXPR_RECLIMIT)
    # 読み手が先に閉じたパイプ（`-v | head` など）では、caxx.c と同じく
    # SIGPIPE で黙って終わる。Python の既定は無視なので BrokenPipeError になる。
    if hasattr(signal, 'SIGPIPE'):
        signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    guard = _StdoutGuard(sys.stdout)
    sys.stdout = guard
    assembler = Assembler()
    ok = assembler.run()
    guard.flush()
    if guard.error is not None:
        print(f" error - cannot write to standard output: {guard.error}", file=sys.stderr)
        # 書けなかった分がバッファに残り、終了時の flush でもう一度失敗して
        # 「Exception ignored」を出さないよう、標準出力を捨て先へ付け替える。
        try:
            _devnull = os.open(os.devnull, os.O_WRONLY)
            os.dup2(_devnull, 1)
            os.close(_devnull)
        except OSError:
            sys.stderr.flush()
            os._exit(1)
        return False
    return ok


if __name__ == '__main__':
    ok = main()
    exit(0 if ok else 1)
