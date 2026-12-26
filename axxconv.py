#!/usr/bin/env python3
"""axxconv.py -- パターンファイルを旧文法から新文法（GRAMMAR.md）へ書き換える。

ミニ言語との値の受け渡し（MINI.md）の旧記法も直す:
  .call f(x, .islabel(x), $slot)  →  .call f(x, x)   （関数の中で .islabel(引数)・$slot を読む）
  #名前（.let のグローバル）・#>(k)名前  →  .global(名前)・.global(名前, k)
引数の役割が呼び出しごとに違って機械的に直せない所は、行番号つきで標準エラーに知らせる。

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
        if not inside and l.lstrip(' \t').startswith('//'):
            out.append(l)
            chain = False
            continue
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


# ---- ミニ言語との値の受け渡し ----

CALL_RE = re.compile(r'\.call[ \t]+(\w+)[ \t]*\(', re.A | re.I)
TERM_ARG = re.compile(r'\$(?:slot|count|order|stop)(?:[ \t]*\([^()]*\))?$')
CAP_ARG = re.compile(r'\.(islabel|islinked|exp)[ \t]*\([ \t]*(\w+)[ \t]*\)$', re.A | re.I)


def close(t, i):
    """t[i] の `(` に対応する `)` の位置（無ければ -1）。"""
    d = 0
    while i < len(t):
        q = quoted(t, i)
        if q:
            i += q
            continue
        d += (t[i] in '([') - (t[i] in ')]')
        if d == 0:
            return i
        i += 1
    return -1


def split_args(t):
    """文字列と括弧の外のカンマで割る。"""
    out, b, i, d = [], 0, 0, 0
    while i < len(t):
        q = quoted(t, i)
        if q:
            i += q
            continue
        d += (t[i] in '([') - (t[i] in ')]')
        if t[i] == ',' and d == 0:
            out.append(t[b:i])
            b = i + 1
        i += 1
    if t[b:].strip() or out:
        out.append(t[b:])
    return out


def map_calls(t, fn):
    """t の中の（文字列の外の）`.call 名前(引数)` の引数の並びを fn(名前, 並び) の返す並びに替える。"""
    out, i = [], 0
    while i < len(t):
        q = quoted(t, i)
        m = CALL_RE.match(t, i) if t[i] == '.' else None
        e = close(t, m.end() - 1) if m else -1
        if e < 0:
            out.append(t[i:i + (q or 1)])
            i += q or 1
            continue
        a = [map_calls(x, fn) for x in split_args(t[m.end():e])]
        r = fn(m[1], a)
        out.append(t[i:m.end()] + ','.join(r).lstrip() + ')')
        i = e + 1
    return ''.join(out)


def globals_(t, lets):
    """`#名前`・`#>名前` を `.global(...)` にする（文字列の中は `{{ }}` の中だけ）。"""
    t = re.sub(r'#>(\w+)', r'.global(\1, 1)', t, flags=re.A)
    while True:
        m = re.search(r'#>\(', t)
        e = close(t, m.end() - 1) if m else -1
        n = re.compile(r'\w+', re.A).match(t, e + 1) if e >= 0 else None
        if not n:
            break
        t = '%s.global(%s, %s)%s' % (t[:m.start()], n[0], t[m.end():e], t[n.end():])
    if not lets:
        return t
    return re.sub(r'#(%s)(?!\w)' % '|'.join(sorted(lets, key=len, reverse=True)), r'.global(\1)', t, flags=re.A)


def passing(text, fname):
    """値の受け渡しの旧記法を直す。"""
    lines = text.split('\n')
    funcs, stack, where = {}, [], [None] * len(lines)     # 関数名 → [見出しの行, 引数の並び]
    lets, sets, nest = set(), set(), []
    for i, l in enumerate(lines):
        kw = re.match(r'\s*\.(\w+)', l)
        kw = kw[1].lower() if kw else ''
        if kw == 'func':
            m = re.match(r'\s*\.func\s+(\w+)\s*(?:\((.*)\))?', l, re.I)
            stack.append(m[1] if m else '?')
            if m:
                funcs[m[1]] = [i, [p.strip() for p in split_args(m[2] or '')]]
        elif kw == 'endfunc' and stack:
            stack.pop()
        elif stack:
            where[i] = stack[-1]
        elif kw == 'let' and re.match(r'\s*\.let\s+(\w+)\s*=', l, re.I):
            lets.add(re.match(r'\s*\.let\s+(\w+)', l, re.I)[1])
        elif kw == 'set' and re.match(r'\s*\.set\s+(\w+)', l, re.I):
            sets.add(re.match(r'\s*\.set\s+(\w+)', l, re.I)[1].upper())
        elif kw == 'vliw' and re.search(r'\bnest=', l) and re.search(r'\bfunc=(\w+)', l):
            nest.append(re.search(r'\bfunc=(\w+)', l)[1])
    lets = {n for n in lets if n.upper() not in sets}
    outside = [i for i, l in enumerate(lines) if where[i] is None and not re.match(r'\s*(//|\.func\b|\.endfunc\b)', l)]

    # 引数の役割を集める: (関数, 番号) → 呼び出しごとの役割の集合
    role = {}

    def scan(t, inside):
        def look(f, a):
            for k, x in enumerate(a):
                x = x.strip()
                c = CAP_ARG.match(x)
                r = ('term', x.replace(' ', '')) if TERM_ARG.match(x) else ('cap', c[1].lower()) if c else (
                    ('param', inside, x) if inside and x in funcs[inside][1] else ('other', ''))
                role.setdefault((f, k), set()).add(r)
            return a
        map_calls(t, look)
    for i, l in enumerate(lines):
        if where[i] or i in funcs_heads(funcs):
            continue
        scan(l, None)
    for i, l in enumerate(lines):
        if where[i] in funcs:
            scan(l, where[i])
    for f in nest:
        if f in funcs and len(funcs[f][1]) == 3:
            for k, t in ((1, '$slot'), (2, '$count')):
                role.setdefault((f, k), set()).add(('term', t))

    def assigned(f, p):
        return any(where[i] == f and re.match(r'\s*(\.(for|nonlocal|global)\b.*\b)?%s\b\s*(\[.*\]\s*)?(=(?!=)|in\b|,|$)'
                                              % re.escape(p), lines[i], re.I) for i in range(len(lines)))
    kind = {}
    for (f, k), rs in role.items():
        direct = {r for r in rs if r[0] in ('term', 'cap')}
        if len(direct) == 1 and f in funcs and k < len(funcs[f][1]) and not assigned(f, funcs[f][1][k]):
            kind[f, k] = direct.pop()
    # 関数の中の呼び出しが渡す引数も同じ役割でなければ、取り消す（役割は中の呼び出しへ伝わる）
    changed = True
    while changed:
        changed = False
        for (f, k), rs in role.items():
            if f not in funcs or k >= len(funcs[f][1]):
                continue
            got = {kind.get((r[1], funcs[r[1]][1].index(r[2])), ('other', '')) if r[0] == 'param' else r for r in rs}
            new = got.pop() if len(got) == 1 else ('other', '')
            if new[0] != 'other' and assigned(f, funcs[f][1][k]):
                new = ('other', '')
            if new[0] == 'other' and (f, k) in kind:
                del kind[f, k]
                changed = True
            elif new[0] != 'other' and kind.get((f, k)) != new:
                kind[f, k] = new
                changed = True

    # 同じ変数を、値と綴りで 2 つの引数に渡しているなら 1 つにまとめる: (関数, 番号) → 残す引数の番号
    calls, inner = {}, set()
    for i in range(len(lines)):
        if i not in funcs_heads(funcs) and not lines[i].lstrip().startswith('//'):
            def note(f, a, i=i):
                if where[i]:
                    inner.add(f)
                calls.setdefault(f, []).append([x.strip() for x in a])
                return a
            map_calls(lines[i], note)
    drop = {}

    def var(f, k, a):
        c = CAP_ARG.match(a[k]) if k < len(a) else None
        return c[2] if c and kind.get((f, k), ('',))[0] == 'cap' else a[k] if k < len(a) else None
    for (f, k), kd in kind.items():
        if kd[0] != 'cap' or f in inner:
            continue
        for j in range(len(funcs[f][1])):
            if (j != k and (f, j) not in drop and kind.get((f, j), ('',))[0] != 'term' and (j < k or (f, j) not in kind)
                    and all(var(f, k, a) == var(f, j, a) for a in calls[f]) and not assigned(f, funcs[f][1][j])):
                drop[f, k] = j
                break

    def fix(i):
        inside = where[i]

        def go(f, a):
            r = []
            for k, x in enumerate(a):
                kd = kind.get((f, k), ('other',))
                y = x.strip()
                if kd[0] == 'term' or (f, k) in drop:
                    continue
                c = CAP_ARG.match(y)
                if inside and kd[0] == 'cap' and y in funcs[inside][1]:
                    r.append(x.replace(y, '\1' + y))       # 綴りのまま次の関数へ渡す
                    continue
                if c and kd[0] == 'cap' and not inside:
                    x = x[:len(x) - len(x.lstrip())] + c[2]
                elif c and not inside:
                    print('%s:%d: .call %s: 引数 %d の %s は手で直してください' % (fname, i + 1, f, k + 1, y), file=sys.stderr)
                elif TERM_ARG.match(y) and not inside:
                    x = x[:len(x) - len(x.lstrip())] + '(' + y + ')'
                r.append(x)
            return r
        t = map_calls(lines[i], go)
        if inside in funcs:
            for k, p in enumerate(funcs[inside][1]):
                kd = kind.get((inside, k))
                if kd:
                    t = names(t, p, kd[1] if kd[0] == 'term' else '.%s(%s)' % (
                        kd[1], funcs[inside][1][drop.get((inside, k), k)]))
        return t.replace('\1', '')
    out = list(lines)
    for i in outside:
        out[i] = fix(i)
        if '#' in out[i] and not re.match(r'\s*\.let\b', out[i], re.I):
            k = 0
            fs = split_fields(out[i])
            if len(fs) > 1:
                k = out[i].find('::')           # 命令の欄は触らない
            out[i] = out[i][:k] + strmap(out[i][k:], lambda x: globals_(x, lets))
    for i in range(len(lines)):
        if where[i] in funcs:
            out[i] = fix(i)
    for f, (i, ps) in funcs.items():
        if any(g == f for g, _k in kind):
            keep = [p for k, p in enumerate(ps) if kind.get((f, k), ('',))[0] != 'term' and (f, k) not in drop]
            out[i] = re.sub(r'\(.*\)', lambda m: '(%s)' % ', '.join(keep), lines[i])
    return '\n'.join(out)


def funcs_heads(funcs):
    return {v[0] for v in funcs.values()}


def strmap(t, fn):
    """文字列の外と、文字列の中の `{{ }}` に fn を当てる。"""
    out, i, b = [], 0, 0
    while i < len(t):
        q = quoted(t, i)
        if q:
            out += [fn(t[b:i]), re.sub(r'\{\{.*?\}\}', lambda m: fn(m[0]), t[i:i + q])]
            i += q
            b = i
        else:
            i += 1
    return ''.join(out) + fn(t[b:])


def names(t, p, new):
    """文字列の外の名前 p を new に替える。"""
    out, i, b = [], 0, 0
    sub = lambda x: re.sub(r'(?<![\w.#$\1])%s(?!\w)' % re.escape(p), lambda m: new, x, flags=re.A)
    while i < len(t):
        q = quoted(t, i)
        if q or t.startswith('//', i):
            q = q or len(t) - i
            out += [sub(t[b:i]), t[i:i + q]]
            i += q
            b = i
        else:
            i += 1
    return ''.join(out) + sub(t[b:])


def main():
    args = sys.argv[1:]
    if not args or args[0] in ('-h', '--help'):
        print(__doc__.strip())
        return
    inplace = args[0] == '-i'
    for f in args[1:] if inplace else args:
        with open(f, encoding='utf-8', errors='surrogateescape', newline='') as h:
            new = passing(convert(h.read()), f)
        if inplace:
            with open(f, 'w', encoding='utf-8', errors='surrogateescape', newline='') as h:
                h.write(new)
        else:
            sys.stdout.buffer.write(new.encode('utf-8', 'surrogateescape'))


if __name__ == '__main__':
    main()
