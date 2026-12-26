#!/usr/bin/env python3
"""axxconv.py -- パターンファイルを旧文法から新文法（GRAMMAR.md）へ書き換える。

  axxconv.py 旧.axx > 新.axx        1 つを標準出力へ
  axxconv.py -i ファイル...          その場で書き換える
"""
import re
import sys

OLDTERM = (('!!!!', '$stop'), ('!!!', '$count'), ('!!#', '$slot'), ('!!@', '$order'))
DIRS = ('setsym clearsym check clrcheck map enum clrenum sub free as reloc clrreloc bits padding '
        'symbolc error vliw epic elf elftype elfsection elfgroup elfcfi func '
        'passthru eol textmode').split()


def quoted(l, i):
    """l[i] から始まる文字列の長さ（axx.py の StringUtils.quoted_span() と同じ）。"""
    if l[i] == '\\' and l[i + 1:i + 2] == '"':
        return 2
    if l[i] == "'" and l[i + 1:i + 3] == '"\'':
        return 3
    if l[i] != '"':
        return 0
    j = i + 1
    while j < len(l):
        if l[j] == '\\' and j + 1 < len(l):
            j += 2
        elif l[j] == '"':
            return j + 1 - i
        else:
            j += 1
    return 0


def split_fields(l):
    """`::` で割る（文字列の中では割らない）。"""
    out, st, i = [], 0, 0
    while i < len(l):
        q = quoted(l, i)
        if q:
            i += q
        elif l.startswith('::', i):
            out.append(l[st:i].strip())
            i += 2
            st = i
        else:
            i += 1
    out.append(l[st:].strip())
    return out


def tokens(t):
    """式と命令の中の綴り。"""
    for a, b in OLDTERM:
        t = t.replace(a, b)
    t = re.sub(r'(?<!\\)!!(?=[a-z])', '!P', t)
    t = re.sub(r'!S\{\{([^{}]*(?:!\{[^{}]*\})?[^{}]*)\}\}', r'!S[\1]', t)
    return re.sub(r'!Y((?:!\{[^{}]*\}|[^\[\s!])+)\[(\w+)\]', r'!Y[\1]\2', t)


def tight(s):
    """空白のある値を `"` で囲む。"""
    return '"%s"' % s if ' ' in s and s[:1] != '"' else s


def directive(nm, f):
    """`.名前::欄::欄...` を新しい綴りにする（f は名前の後ろの欄）。"""
    g = f + [''] * 6
    j = ' '.join
    if nm in ('clearsym', 'clrcheck', 'clrenum', 'clrreloc'):
        return j(['.clear', {'clearsym': 'set', 'clrcheck': 'check', 'clrenum': 'enum',
                             'clrreloc': 'reloc'}[nm]] + [x for x in f if x][:1])
    if nm in ('setsym', 'check', 'as', 'error'):
        if len(f) == 1:
            return '.%s %s =' % ({'setsym': 'set'}.get(nm, nm), f[0])
        return '.%s %s = %s' % ({'setsym': 'set'}.get(nm, nm), g[0], '::'.join(f[1:2]))
    if nm in ('map', 'enum'):
        return '.%s %s = %s' % (nm, g[0], g[1]) + (' => ' + g[2] if len(f) > 2 else '')
    if nm in ('sub', 'free', 'padding', 'passthru', 'eol', 'textmode'):
        return '.%s %s' % (nm, j(x for x in f if x))
    if nm == 'symbolc':
        return '.symbolc "%s"' % g[0].replace('\\', '\\\\').replace('"', '\\"')
    if nm == 'bits':
        o = [x for x in f if x.lower() in ('big', 'little')]
        return j(['.bits'] + [x for x in f if x and x not in o] + o)
    if nm == 'reloc':
        return '.reloc %s = %s' % (g[0], g[1]) + (' mask=' + tight(g[2]) if g[2] else '') + (
            ' also=' + tight(g[3]) if g[3] else '')
    if nm in ('vliw', 'elf'):
        return '.%s %s' % (nm, j(x for x in f if x))
    if nm == 'epic':
        if len(f) == 1:
            return '.epic ' + f[0]
        return '.epic %s%s => %s' % (g[0], ''.join(' ' + x for x in f[2:] if x), g[1])
    if nm == 'elftype':
        # 番号の無い形は、第 2 欄が性質（英字）で始まる
        if len(f) < 2 or g[1][:1].isalpha():
            return '.elftype ' + j(x for x in f if x)
        o = '.elftype %s = %s' % (g[0], g[1])
        rest = f[2:]
        if rest and not rest[0][:1].isalpha():
            o += ' width=' + rest[0] if rest[0] else ''
            rest = rest[1:]
        return j([o] + [x for x in rest if x])
    if nm == 'elfsection':
        return '.elfsection ' + j(x for x in f if x)
    if nm == 'elfgroup':
        return '.elfgroup ' + j([g[0]] + ['%s=%s' % (k, tight(v)) for k, v in
                                          zip(('sig', 'flags', 'members'), g[1:4]) if v])
    if nm == 'elfcfi':
        if g[0] in ('init', 'reg'):
            return '.elfcfi %s %s' % (g[0], g[1])
        return '.elfcfi ' + j('%s=%s' % (k, tight(v)) for k, v in zip(('ra', 'code', 'data', 'pad'), g) if v)
    if nm == 'func':
        return '.func %s(%s)' % (g[0], ', '.join(p.strip() for p in g[1].split(',') if p.strip()))
    raise ValueError(nm)


DIR_RE = re.compile(r'(\s*)\.(%s)\s*::' % '|'.join(DIRS), re.I)


def code(c, st):
    """コメントを除いた 1 行。st は読みの状態（関数・サブテーブルの中か）。"""
    body = c.rstrip(' \t')
    tail = c[len(body):]
    m = DIR_RE.match(body)
    kw = re.match(r'\s*\.(\w+)', body)
    kw = kw[1].lower() if kw else ''
    if kw == 'func':
        st['func'] += 1
        if m:
            body = m[1] + directive('func', split_fields(body)[1:])
    elif st['func']:
        if kw == 'endfunc':
            st['func'] -= 1
    elif m:
        nm = m[2].lower()
        if nm == 'sub':
            st['sub'] = True
        body = m[1] + directive(nm, split_fields(body)[1:])
        if nm not in ('sub', 'error', 'symbolc'):
            body = tokens(body)
    elif kw in ('return', 'endsub') and st['sub']:
        st['sub'] = False
        body = body.replace(body.strip(), '.endsub')
    elif kw in ('clearsym', 'clrcheck', 'clrenum', 'clrreloc') and body.strip()[1:].lower() == kw:
        body = directive(kw, [])
    else:
        body = tokens(body)
    return body + tail


def convert(text):
    """ファイル全体。コメントは `*/` で閉じる形か、行頭の `//` にそろえる。"""
    lines = text.split('\n')
    n = len(lines)
    closes = [False] * (n + 1)
    for i in range(n - 1, -1, -1):
        closes[i] = closes[i + 1] or '*/' in lines[i]
    opens = [l.lstrip(' \t').startswith('/*') for l in lines] + [False]
    out = []
    st = {'func': 0, 'sub': False}
    inside = chain = False
    for i, l in enumerate(lines):
        parts, k, s = [], 0, 0          # (コメントか, 綴り)
        com = was = inside
        while k < len(l):
            if com:
                if l.startswith('*/', k):
                    k += 2
                    parts.append((True, l[s:k]))
                    s, com = k, False
                else:
                    k += 1
                continue
            q = quoted(l, k)
            if q:
                k += q
            elif l.startswith('/*', k):
                parts.append((False, l[s:k]))
                s, com = k, True
                k += 2
            else:
                k += 1
        parts.append((com, l[s:]))
        inside = com
        if not com:
            chain = False
        elif not was:
            legacy = (chain and opens[i]) or opens[i + 1] or not closes[i + 1]
            if legacy:
                inside = False
                c, txt = parts.pop()
                if opens[i] and len(parts) == 1:
                    out.append(parts[0][1] + '//' + txt[2:])
                    chain = True
                    continue
                parts.append((True, txt.rstrip() + ' */'))
            chain = legacy and opens[i]
        if all(c or not p.strip() for c, p in parts):
            out.append(''.join(p for _c, p in parts))
            continue
        # コメントが途中にあっても、ディレクティブの欄はコード全体で決まる
        cs = [p for c, p in parts if not c and p.strip()]
        if len(cs) == 1:
            out.append(''.join(p if c or not p.strip() else code(p, st) for c, p in parts))
        else:
            out.append(code(''.join(p for c, p in parts if not c), st)
                       + ' ' + ' '.join(p for c, p in parts if c))
    return '\n'.join(out)


def main():
    args = sys.argv[1:]
    if not args or args[0] in ('-h', '--help'):
        print(__doc__.strip())
        return
    inplace = args[0] == '-i'
    for f in args[1:] if inplace else args:
        with open(f, encoding='utf-8', errors='surrogateescape', newline='') as h:
            new = convert(h.read())
        if inplace:
            with open(f, 'w', encoding='utf-8', errors='surrogateescape', newline='') as h:
                h.write(new)
        else:
            sys.stdout.buffer.write(new.encode('utf-8', 'surrogateescape'))


if __name__ == '__main__':
    main()
