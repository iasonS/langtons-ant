#!/usr/bin/env python3
"""
Second, separately written decision program for: "does rule RHO have a highway of period P and shift s?"
Normal form N3 (see PROOF.md):  s=(sx,sy) with sx>=0, sy<0 (y grows DOWN), time 0 is a height record,
so heading(0)=up, the ant starts at (0,0), and y(r) > sy for 0 <= r < P.

Free bits: e[m] (move 2m goes right), u[m] (move 2m+1 goes up), m = 0..M-1, M = P/2.
"""
import os, subprocess, sys, time

KISSAT = os.environ.get('KISSAT', 'kissat')
CADICAL = os.environ.get('CADICAL', 'cadical')
DX = [0, 1, 0, -1]
DY = [-1, 0, 1, 0]


def shifts(P):
    """All shifts of the normal form for period P (P even): sx>=0, sy<0, both = M mod 2, both at most M."""
    M = P // 2
    out = []
    for sx in range(0, M + 1):
        if (sx - M) % 2:
            continue
        for a in range(1, M + 1):
            if (a - M) % 2:
                continue
            out.append((sx, -a))
    return out


def locally_consistent(rule, word):
    """True iff the finite turn word can occur on SOME picture: for every cell, the turns at its successive
    visits are rule[c0], rule[c0+1], ... for some start colour c0."""
    n = len(rule)
    h, pos, vis = 0, (0, 0), {}
    for ch in word:
        vis.setdefault(pos, []).append(ch)
        h = (h + (1 if ch == 'R' else 3)) & 3
        pos = (pos[0] + DX[h], pos[1] + DY[h])
    for turns in vis.values():
        if not any(all(rule[(c0 + j) % n] == t for j, t in enumerate(turns)) for c0 in range(n)):
            return False
    return True


_FW = {}


def forbidden_words(rule, lmax):
    """All minimal turn words of length <= lmax that are NOT locally consistent
    (every proper factor is locally consistent)."""
    key = (rule, lmax)
    if key in _FW:
        return _FW[key]
    n = len(rule)
    out = []

    def fits(turns):
        return any(all(rule[(c0 + j) % n] == t for j, t in enumerate(turns)) for c0 in range(n))

    def rec(word, pos, h, vis):
        if len(word) >= lmax:
            return
        prev = vis.setdefault(pos, [])
        for x in 'LR':
            prev.append(x)
            if not fits(prev):
                prev.pop()
                cand = word + x
                if locally_consistent(rule, cand[1:]):
                    out.append(cand)
                continue
            h2 = (h + (1 if x == 'R' else 3)) & 3
            rec(word + x, (pos[0] + DX[h2], pos[1] + DY[h2]), h2, vis)
            prev.pop()

    rec('', (0, 0), 0, {})
    _FW[key] = out
    return out


class Enc:
    def __init__(self, rule, P, s, aux=False, fmax=0, obs=False, rec=(0, -1)):
        assert P % 2 == 0 and P >= 2
        self.rule, self.P, self.s = rule, P, s
        self.aux, self.fmax, self.obs = aux, fmax, obs
        # rec = record direction u (PROOF.md section 10). Default (0,-1) = height record, strip built into YR.
        self.rec = tuple(rec)
        self.nv = 0
        self.cl = []
        self.build()

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.cl.append(lits)

    def build(self):
        rule, P = self.rule, self.P
        sx, sy = self.s
        n = len(rule)
        M = P // 2
        new, add = self.new, self.add
        e = [new() for _ in range(M)]
        u = [new() for _ in range(M)]
        T = [new() for _ in range(P)]
        self.e, self.u, self.T = e, u, T
        # heading at time P is up = the last vertical move went up
        add(u[M - 1])
        # turn bits from moves. T true = R (clockwise; y grows down: up->right->down->left)
        for m in range(M):
            t = T[2 * m]
            if m == 0:
                add(-t, e[0]); add(t, -e[0])          # heading up: R <-> go right
            else:
                a, b = u[m - 1], e[m]                 # R <-> (came up == go right)
                add(-a, -b, t); add(a, b, t); add(-a, b, -t); add(a, -b, -t)
            a, b, t = e[m], u[m], T[2 * m + 1]        # R <-> (going right xor go up)
            add(-a, -b, -t); add(a, b, -t); add(-a, b, t); add(a, -b, t)

        # implied clauses: no window of the (periodic) turn word may be a forbidden factor (PROOF.md, section 6)
        if self.fmax:
            seen = set()
            for f in forbidden_words(rule, self.fmax):
                for r in range(P):
                    lits = set()
                    for i, ch in enumerate(f):
                        t = T[(r + i) % P]
                        lits.add(-t if ch == 'R' else t)
                    if any(-l in lits for l in lits):
                        continue
                    c = tuple(sorted(lits, key=abs))
                    if c not in seen:
                        seen.add(c)
                        add(*c)

        def XR(m):
            return [a for a in range(-m, m + 1, 2) if abs(a - sx) <= M - m]

        def YR(m):
            if self.rec != (0, -1):
                return [b for b in range(-m, m + 1, 2) if abs(b - sy) <= M - m]
            return [b for b in range(-m, m + 1, 2) if abs(b - sy) <= M - m and (m == M or b > sy)]

        X = [{a: new() for a in XR(m)} for m in range(M + 1)]
        Y = [{b: new() for b in YR(m)} for m in range(M + 1)]
        self.X, self.Y = X, Y
        if 0 not in X[0] or 0 not in Y[0]:
            add()  # empty clause: impossible case
            return
        add(X[0][0]); add(Y[0][0])

        def walk(W, bit, plus):
            # plus: coordinate change when bit is true
            for m in range(M):
                for a, v in W[m].items():
                    w = W[m + 1].get(a + plus)
                    add(-v, -bit[m], w) if w else add(-v, -bit[m])
                    w = W[m + 1].get(a - plus)
                    add(-v, bit[m], w) if w else add(-v, bit[m])
                for a, v in W[m + 1].items():
                    w = W[m].get(a - plus)
                    add(-v, -bit[m], w) if w else add(-v, -bit[m])
                    w = W[m].get(a + plus)
                    add(-v, bit[m], w) if w else add(-v, bit[m])
            for m in range(M + 1):
                vs = list(W[m].values())
                if vs:
                    add(*vs)
                for i in range(len(vs)):
                    for j in range(i + 1, len(vs)):
                        add(-vs[i], -vs[j])

        walk(X, e, +1)
        walk(Y, u, -1)

        # cells and the times at which each can be visited
        cells = {}
        for r in range(P):
            m = r // 2
            Xr = X[m] if r % 2 == 0 else X[m + 1]
            Yr = Y[m]
            for a, xv in Xr.items():
                for b, yv in Yr.items():
                    if self.rec != (0, -1):
                        ux, uy = self.rec
                        if ux * a + uy * b >= ux * sx + uy * sy:
                            add(-xv, -yv)      # general strip: <q(r),u> < <s,u> for r < P
                            continue
                    cells.setdefault((a, b), []).append((r, xv, yv))
        self.cells = cells
        G = {}
        if self.obs:
            self.O = [[new() for _ in range(n)] for _ in range(P)]
            for row in self.O:
                for i in range(n):
                    for j in range(i + 1, n):
                        add(-row[i], -row[j])
        for c, vis in cells.items():
            rows = [[new() for _ in range(n)] for _ in range(len(vis) + 1)]
            G[c] = rows
            for row in rows:
                add(*row)
                for i in range(n):
                    for j in range(i + 1, n):
                        add(-row[i], -row[j])
            for i, (r, xv, yv) in enumerate(vis):
                g0, g1 = rows[i], rows[i + 1]
                tl = T[r]
                if self.aux:
                    # v <-> (xv and yv): "the ant is on this cell at time r"
                    v = new()
                    add(-v, xv); add(-v, yv); add(v, -xv, -yv)
                    for k in range(n):
                        add(-v, -g0[k], g1[(k + 1) % n])
                        add(v, -g0[k], g1[k])
                        add(-v, -g0[k], tl if rule[k] == 'R' else -tl)
                    continue
                for k in range(n):
                    add(-xv, -yv, -g0[k], g1[(k + 1) % n])
                    add(xv, -g0[k], g1[k])
                    add(yv, -g0[k], g1[k])
                    if self.obs:
                        add(-xv, -yv, -g0[k], self.O[r][k])
                    else:
                        add(-xv, -yv, -g0[k], tl if rule[k] == 'R' else -tl)
        self.G = G
        # start picture of a cell = end picture of the next cell ahead along +s; nothing ahead -> colour 0
        for c in cells:
            a, b = c
            nxt = None
            j = 1
            while (b + j * sy > sy) if self.rec == (0, -1) else (j <= 2 * M + 2):
                d = (a + j * sx, b + j * sy)
                if d in cells:
                    nxt = d
                    break
                j += 1
            g = G[c][0]
            if nxt is None:
                add(g[0])
                for k in range(1, n):
                    add(-g[k])
            else:
                f = G[nxt][-1]
                for k in range(n):
                    add(-g[k], f[k]); add(g[k], -f[k])

    def dimacs(self, extra=()):
        cl = self.cl + list(extra)
        out = ['p cnf %d %d' % (self.nv, len(cl))]
        out.extend(' '.join(map(str, c)) + ' 0' for c in cl)
        return '\n'.join(out) + '\n'

    def decode(self, model):
        """model: set of true variable numbers. Returns the turn word (string of L/R)."""
        M = self.P // 2
        ev = [self.e[m] in model for m in range(M)]
        uv = [self.u[m] in model for m in range(M)]
        w = []
        for m in range(M):
            prev = True if m == 0 else uv[m - 1]
            w.append('R' if prev == ev[m] else 'L')
            w.append('R' if ev[m] != uv[m] else 'L')
        word = ''.join(w)
        # cross-check the T variables
        for r in range(self.P):
            assert (self.T[r] in model) == (word[r] == 'R'), 'T mismatch'
        return word

    def block(self, model):
        M = self.P // 2
        vs = self.e + self.u
        return tuple((-v if v in model else v) for v in vs)


def run_solver(cnf_path, solver='kissat', proof=None, timeout=None, sopts=()):
    if solver == 'kissat':
        cmd = [KISSAT, '-q'] + list(sopts) + [cnf_path]
    else:
        cmd = [CADICAL, '-q'] + list(sopts) + [cnf_path]
    if proof:
        cmd.append(proof)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', None
    res = None
    model = set()
    for line in p.stdout.splitlines():
        if line.startswith('s '):
            res = line[2:].strip()
        elif line.startswith('v '):
            for tok in line[2:].split():
                v = int(tok)
                if v > 0:
                    model.add(v)
    if res == 'SATISFIABLE':
        assert p.returncode == 10
        return 'SAT', model
    if res == 'UNSATISFIABLE':
        assert p.returncode == 20
        return 'UNSAT', None
    return 'ERROR:%s:%s' % (p.returncode, (p.stdout + p.stderr)[-200:]), None


def solve_all(rule, P, s, tmpdir, tag=None, solver='kissat', max_sols=100000, timeout=None, aux=False, fmax=0, sopts=(), rec=(0, -1)):
    """Enumerate ALL normal-form words for (rule, P, s). Returns dict with res, sols, sizes, times."""
    t0 = time.time()
    enc = Enc(rule, P, s, aux=aux, fmax=fmax, rec=rec)
    t_enc = time.time() - t0
    tag = tag or '%s_%d_%d_%d_%d_%d_%d' % (rule, P, s[0], s[1], rec[0], rec[1], os.getpid())
    path = os.path.join(tmpdir, tag + '.cnf')
    sols, extra = [], []
    t_solve = 0.0
    status = None
    while True:
        with open(path, 'w') as f:
            f.write(enc.dimacs(extra))
        t1 = time.time()
        res, model = run_solver(path, solver, timeout=timeout, sopts=sopts)
        t_solve += time.time() - t1
        if res == 'SAT':
            sols.append(enc.decode(model))
            extra.append(enc.block(model))
            if len(sols) >= max_sols:
                status = 'SAT_TRUNCATED'
                break
            continue
        if res == 'UNSAT':
            status = 'SAT' if sols else 'UNSAT'
        else:
            status = res
        break
    try:
        os.unlink(path)
    except OSError:
        pass
    return dict(rule=rule, P=P, sx=s[0], sy=s[1], rec=list(rec), res=status, sols=sols, nv=enc.nv, nc=len(enc.cl),
                t_enc=round(t_enc, 3), t_solve=round(t_solve, 3))


# ---------- independent word checker (pure definition, no SAT, no normal form) ----------
def path_of(word, h0=0):
    h, x, y = h0, 0, 0
    pos = [(0, 0)]
    for ch in word:
        h = (h + (1 if ch == 'R' else 3)) & 3
        x += DX[h]; y += DY[h]
        pos.append((x, y))
    return pos, h


def is_highway(rule, word, h0=0):
    """Literal definition: periodic path, colour = number of earlier visits mod n over the whole past."""
    P, n = len(word), len(rule)
    pos, h = path_of(word, h0)
    if h != h0:
        return False, None
    s = pos[P]
    if s == (0, 0):
        return False, s
    for r in range(P):
        cnt = 0
        for t in range(r - (P + 1) * P, r):
            k, rr = divmod(t, P)
            if (pos[rr][0] + k * s[0], pos[rr][1] + k * s[1]) == pos[r]:
                cnt += 1
        if word[r] != rule[cnt % n]:
            return False, s
    return True, s


def canon(word):
    """Canonical form of the cyclic class of a turn word."""
    return min(word[i:] + word[:i] for i in range(len(word)))


def primitive(word):
    P = len(word)
    for d in range(1, P + 1):
        if P % d == 0 and word[:d] * (P // d) == word:
            return d


if __name__ == '__main__':
    rule, P, sx, sy = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    tmp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tmp')
    os.makedirs(tmp, exist_ok=True)
    aux = int(os.environ.get('AUX', '0')); fmax = int(os.environ.get('FMAX', '0'))
    r = solve_all(rule, P, (sx, sy), tmp, aux=bool(aux), fmax=fmax, solver=os.environ.get('SOLVER', 'kissat'), sopts=os.environ.get('SOPTS', '').split())
    print(r)
    for w in r['sols']:
        print(w, is_highway(rule, w))
