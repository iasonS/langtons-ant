#!/usr/bin/env python3
"""Shared helpers for the encoder tests (sat/tests).

The Lean encoder is `encode` in lean/AntHighway/Encode.lean; its files come from the binary
lean/.lake/build/bin/emit. The reference is programs/core.py (class Enc, default options).

Meanings (both sides are mapped to these):
  ('e', m) ('u', m) ('T', r) ('X', m, a) ('Y', m, b) ('G', a, b, slot, k)
slot 0 = start row of the cell, slot r+1 = row after the visitable time r.
"""
import os
import re
import subprocess
import sys
from collections import Counter

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
LEAN = os.path.join(ROOT, 'lean')
EMIT = os.path.join(LEAN, '.lake', 'build', 'bin', 'emit')
KISSAT = os.environ.get('KISSAT', 'kissat')
CADICAL = os.environ.get('CADICAL', 'cadical')
sys.path.insert(0, os.path.join(ROOT, 'programs'))
import core  # noqa: E402


# ---------- the case list (mirror of Normal.lean `shifts`, Cert.lean `certCases`) ----------
def shifts(P):
    M = P // 2
    out = []
    for sx in range(M + 1):
        if (sx + M) % 2:
            continue
        for a in range(M + 1):
            if a >= 1 and (a + M) % 2 == 0:
                out.append((sx, -a))
    return out


def cert_cases():
    cases = [(P, s) for P in range(2, 103, 2) for s in shifts(P)]
    cases += [(104, s) for s in shifts(104)]
    return cases


def emit_list():
    """The case list as the binary prints it (`emit list`)."""
    out = subprocess.run([EMIT, 'list'], capture_output=True, text=True, check=True).stdout
    cases = []
    for line in out.splitlines():
        i, P, sx, sy = map(int, line.split('\t'))
        assert i == len(cases)
        cases.append((P, (sx, sy)))
    return cases


def case_file(outdir, P, s):
    return os.path.join(outdir, '%d_%d_%d.cnf' % (P, s[0], s[1]))


# ---------- the known words (parsed from Known.lean, not retyped) ----------
def known_words():
    txt = open(os.path.join(LEAN, 'AntHighway', 'Known.lean')).read()
    d = {}
    for name, body in re.findall(r'def (known[EU][12]) : List Bool :=\s*\[([^\]]*)\]', txt):
        d[name] = [x.strip() == 'true' for x in body.split(',')]
    return [(d['knownE1'], d['knownU1']), (d['knownE2'], d['knownU2'])]


def block_lits_core(enc, eb, ub):
    """core.py block() for the model whose (e, u) bits are eb, ub (same literals, same order)."""
    M = enc.P // 2
    return tuple([(-enc.e[m] if eb[m] else enc.e[m]) for m in range(M)] +
                 [(-enc.u[m] if ub[m] else enc.u[m]) for m in range(M)])


# ---------- DIMACS ----------
def read_dimacs(path):
    """Returns (header_vars, header_clauses, clauses as tuples). Checks the 0 terminators."""
    with open(path) as f:
        head = f.readline().split()
        assert head[:2] == ['p', 'cnf'], head
        nv, nc = int(head[2]), int(head[3])
        cls = []
        for line in f:
            lits = line.split()
            assert lits and lits[-1] == '0', line
            cls.append(tuple(map(int, lits[:-1])))
    return nv, nc, cls


def write_dimacs(path, clauses, nv=None):
    if nv is None:
        nv = max((abs(l) for c in clauses for l in c), default=0)
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(clauses)))
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


# ---------- meanings ----------
def decode_mine(P, n, v):
    """Inverse of the numbering of Encode.lean (independent re-implementation)."""
    M, W = P // 2, P + 1
    if 1 <= v <= M:
        return ('e', v - 1)
    if M < v <= 2 * M:
        return ('u', v - M - 1)
    if P < v <= 2 * P:
        return ('T', v - P - 1)
    w = v - (2 * P + 1)
    if 0 <= w < (M + 1) * W:
        return ('X', w // W, w % W - M)
    w -= (M + 1) * W
    if 0 <= w < (M + 1) * W:
        return ('Y', w // W, w % W - M)
    w -= (M + 1) * W
    if w >= 0:
        k = w % n
        w //= n
        slot = w % W
        c = w // W
        if c < W * W:
            return ('G', c // W - M, c % W - M, slot, k)
    return ('?', v)


def core_meanings(enc):
    """Variable -> meaning for a core.py Enc; checks that every variable has exactly one meaning."""
    mean = {}

    def put(v, m):
        assert v not in mean, (v, m, mean.get(v))
        mean[v] = m

    for m, v in enumerate(enc.e):
        put(v, ('e', m))
    for m, v in enumerate(enc.u):
        put(v, ('u', m))
    for r, v in enumerate(enc.T):
        put(v, ('T', r))
    for m, row in enumerate(enc.X):
        for a, v in row.items():
            put(v, ('X', m, a))
    for m, row in enumerate(enc.Y):
        for b, v in row.items():
            put(v, ('Y', m, b))
    for c, rows in enc.G.items():
        vis = enc.cells[c]
        for i, row in enumerate(rows):
            slot = 0 if i == 0 else vis[i - 1][0] + 1
            for k, v in enumerate(row):
                put(v, ('G', c[0], c[1], slot, k))
    assert len(mean) == enc.nv, (len(mean), enc.nv)
    assert len(set(mean.values())) == len(mean)
    return mean


def canon(clauses, meaning):
    """Multiset of clauses, each a sorted tuple of (meaning, sign)."""
    return Counter(tuple(sorted((meaning(abs(l)), l > 0) for l in c)) for c in clauses)


# ---------- the assignment a normal word induces (header of Encode.lean) ----------
def induced(rule, P, s, eb, ub):
    """Meaning -> bool for the normal word (eb, ub): e, u, T = wtau, X, Y, G (start picture wB)."""
    n, M = len(rule), P // 2
    X, Y = [0], [0]
    for m in range(M):
        X.append(X[-1] + (1 if eb[m] else -1))
        Y.append(Y[-1] + (-1 if ub[m] else 1))

    def wq(r):
        return (X[r // 2 + r % 2], Y[r // 2])

    def wtau(r):
        if r % 2 == 0:
            m = r // 2
            prev = True if m == 0 else ub[m - 1]
            return prev == eb[m]
        return eb[r // 2] != ub[r // 2]

    q = [wq(r) for r in range(P)]
    F = Counter(q)

    def wB(z):
        return sum(F.get((z[0] + j * s[0], z[1] + j * s[1]), 0) for j in range(1, P + 1))

    def val(mn):
        kind = mn[0]
        if kind == 'e':
            return eb[mn[1]]
        if kind == 'u':
            return ub[mn[1]]
        if kind == 'T':
            return wtau(mn[1])
        if kind == 'X':
            return mn[2] == X[mn[1]]
        if kind == 'Y':
            return mn[2] == Y[mn[1]]
        if kind == 'G':
            z = (mn[1], mn[2])
            slot, k = mn[3], mn[4]
            cnt = wB(z) + sum(1 for r in range(slot) if q[r] == z)
            return k == cnt % n
        return False

    return val


def run_solver(path, solver='kissat', timeout=None, extra=()):
    exe = KISSAT if solver == 'kissat' else CADICAL
    p = subprocess.run([exe, '-q'] + list(extra) + [path], capture_output=True, text=True, timeout=timeout)
    res, model = None, set()
    for line in p.stdout.splitlines():
        if line.startswith('s '):
            res = line[2:].strip()
        elif line.startswith('v '):
            for tok in line[2:].split():
                v = int(tok)
                if v > 0:
                    model.add(v)
    return res, model, p.returncode
