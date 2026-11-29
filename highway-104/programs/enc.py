#!/usr/bin/env python3
"""
enc.py -- SAT encoding of "rule RULE has a highway of period P and shift (sx,sy)".

Convention (lib/ant.js): heading 0 up,1 right,2 down,3 left; R: h+1, L: h-1; x right, y DOWN.
Step t: read colour c at p(t); turn rule[c]; cell becomes c+1 mod n; move forward.

Highway (definition used by solve/hwsearch.c): a turn word w[0..P) with heading return and shift
s = p(P)-p(0) != 0 such that for every phase r
    w[r] = rule[(A(p(r)) + B_r) mod n],
    B_r  = #{u in [0,r): p(u) = p(r)},  A(x) = sum_{m>=1} #{u in [0,P): p(u) = x + m*s}.

Normal form (loses nothing, proof in the thread's final answer):
  rotate the plane so that sx >= 0, sy < 0; put phase 0 at a record time (the ant has just stepped
  up into a row never visited before). Then h(0) = up, p(0) = (0,0), and y(t) >= sy+1 for 0 <= t < P.

Variables
  w[t]            t in [0,P)   1 = R
  b[t]            t in [0,P]   heading h(t) = (t mod 2) + 2*b[t]      (moves alternate horizontal/vertical)
  xp[t][x], yp[t][y]  one-hot coordinates at time t, only for values reachable by the move-count bounds
  pos[t][(x,y)] = xp & yp      t in [0,P)
  colour of each cell of the rectangle, one version per time the cell could be visited
     n = 2: one variable (colour 1);  n > 2: one-hot.
  wrap: colour of cell c at time 0 := colour of cell c+s at time P  (same literals, no new variables),
        and := 0 if c+s is outside the rectangle.
"""
import sys, json

DX = [0, 1, 0, -1]
DY = [-1, 0, 1, 0]


def encode(rule, P, sx, sy, blocks=(), amo_pos=True):
    n = len(rule)
    assert P % 2 == 0 and P >= 2
    assert sy < 0 and sx >= 0
    H = P // 2
    assert (sx - H) % 2 == 0 and (sy - H) % 2 == 0, "shift parity must equal parity of P/2"
    if abs(sx) > H or abs(sy) > H:
        return None  # impossible: only H horizontal and H vertical moves
    Lm = (H - sx) // 2  # left moves in one period
    Rm = (H + sx) // 2  # right moves
    Dm = (H + sy) // 2  # down moves (sy<0)
    nv = [1]
    clauses = [[1]]  # var 1 is TRUE
    TRUE, FALSE = 1, -1

    def new():
        nv[0] += 1
        return nv[0]

    def add(cl):
        out = []
        seen = set()
        for l in cl:
            if l == TRUE:
                return
            if l == FALSE:
                continue
            if -l in seen:
                return
            if l not in seen:
                seen.add(l)
                out.append(l)
        clauses.append(out)  # may be empty: formula UNSAT

    def xr(t):
        hm = (t + 1) // 2
        hr = H - hm
        lo = max(-hm, sx - hr)
        hi = min(hm, sx + hr)
        return [x for x in range(lo, hi + 1) if (x - hm) % 2 == 0]

    def yr(t):
        vm = t // 2
        vr = H - vm
        lo = max(-vm, sy - vr)
        hi = min(vm, sy + vr)
        if t < P:
            lo = max(lo, sy + 1)
        return [y for y in range(lo, hi + 1) if (y - vm) % 2 == 0]

    w = [new() for _ in range(P)]
    b = [FALSE] + [new() for _ in range(P - 1)] + [FALSE]

    def xor_eq(o, a, c):  # o = a xor c  (constants handled by add)
        add([-o, a, c]); add([-o, -a, -c]); add([o, -a, c]); add([o, a, -c])

    for t in range(P):
        if t % 2 == 0:
            xor_eq(b[t + 1], b[t], -w[t])
        else:
            xor_eq(b[t + 1], b[t], w[t])

    def onehot(vals):
        d = {v: new() for v in vals}
        vs = list(d.values())
        add(vs)
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                add([-vs[i], -vs[j]])
        return d

    xp = [None] * (P + 1)
    yp = [None] * (P + 1)
    xp[0] = onehot(xr(0))
    yp[0] = onehot(yr(0))
    for t in range(P):
        bb = b[t + 1]
        if t % 2 == 0:  # move t is horizontal: b=0 right, b=1 left; y unchanged
            assert yr(t + 1) == yr(t) or t + 1 == P
            if t + 1 == P:
                yp[t + 1] = onehot(yr(t + 1))  # cannot happen (P even), kept for safety
            else:
                yp[t + 1] = yp[t]
            xp[t + 1] = onehot(xr(t + 1))
            src, dst, dplus = xp[t], xp[t + 1], +1
        else:  # vertical: b=0 up (y-1), b=1 down (y+1); x unchanged
            assert xr(t + 1) == xr(t)
            xp[t + 1] = xp[t]
            yp[t + 1] = onehot(yr(t + 1))
            src, dst, dplus = yp[t], yp[t + 1], -1
        # b=0 -> coordinate + dplus ; b=1 -> coordinate - dplus
        for v, lit in src.items():
            add([-lit, bb, dst.get(v + dplus, FALSE)])
            add([-lit, -bb, dst.get(v - dplus, FALSE)])
        for v, lit in dst.items():
            add([-lit, bb, src.get(v - dplus, FALSE)])
            add([-lit, -bb, src.get(v + dplus, FALSE)])

    # rectangle of cells that can be read during [0,P)
    X0, X1, Y0, Y1 = -Lm, Rm, sy + 1, Dm
    visits = {}
    for t in range(P):
        for x in xr(t):
            assert X0 <= x <= X1
            for y in yr(t):
                assert Y0 <= y <= Y1
                visits.setdefault((x, y), []).append(t)

    pos = {}
    npos = 0
    for c, ts in visits.items():
        for t in ts:
            pv = new()
            npos += 1
            a, bq = xp[t][c[0]], yp[t][c[1]]
            add([-pv, a]); add([-pv, bq]); add([pv, -a, -bq])
            pos[(t, c)] = pv

    final = {}
    zero = [TRUE] + [FALSE] * (n - 1)
    ncolv = 0
    for y in range(Y0, Y1 + 1):  # c+s has a smaller y, so it is already done
        for x in range(X0, X1 + 1):
            c = (x, y)
            cs = (x + sx, y + sy)
            col = final[cs] if cs in final else zero
            for t in visits.get(c, ()):
                pv = pos[(t, c)]
                # read
                for j in range(n):
                    add([-pv, -col[j], w[t] if rule[j] == 'R' else -w[t]])
                # recolour
                if n == 2:
                    g = new(); ncolv += 1
                    nc = [-g, g]
                else:
                    nc = [new() for _ in range(n)]
                    ncolv += n
                    add(nc)
                    for i in range(n):
                        for j in range(i + 1, n):
                            add([-nc[i], -nc[j]])
                for j in range(n):
                    j1 = (j + 1) % n
                    add([-pv, -col[j], nc[j1]])
                    add([pv, -col[j], nc[j]])
                    add([-pv, -nc[j1], col[j]])
                    add([pv, -nc[j], col[j]])
                col = nc
            final[c] = col

    for W in blocks:
        assert len(W) == P
        add([(-w[t] if W[t] == 'R' else w[t]) for t in range(P)])

    info = dict(rule=rule, P=P, sx=sx, sy=sy, nvars=nv[0], nclauses=len(clauses), w=w,
                rect=[X0, X1, Y0, Y1], npos=npos, ncolv=ncolv)
    return clauses, nv[0], info


def write_dimacs(path, clauses, nvars):
    with open(path, 'w') as f:
        f.write("p cnf %d %d\n" % (nvars, len(clauses)))
        f.write("".join(" ".join(map(str, cl)) + " 0\n" for cl in clauses))


def follow(word):
    """path of a turn word (string of R/L), start (0,0) heading up. Returns cells p(0..P), final heading."""
    h = 0; x = 0; y = 0
    path = [(0, 0)]
    for ch in word:
        h = (h + (1 if ch == 'R' else 3)) & 3
        x += DX[h]; y += DY[h]
        path.append((x, y))
    return path, h


def check_definition(rule, word):
    """Independent check of the highway definition on a turn word. Returns (ok, shift, reason)."""
    n = len(rule); P = len(word)
    path, h = follow(word)
    if h != 0:
        return False, None, "heading does not return"
    s = path[P]
    if s == (0, 0):
        return False, s, "zero shift"
    cnt = {}
    for c in path[:P]:
        cnt[c] = cnt.get(c, 0) + 1
    B = {}
    for t in range(P):
        c = path[t]
        A = 0
        for m in range(1, P + 1):
            A += cnt.get((c[0] + m * s[0], c[1] + m * s[1]), 0)
        col = (A + B.get(c, 0)) % n
        if rule[col] != word[t]:
            return False, s, "phase %d: word %s, rule dictates %s" % (t, word[t], rule[col])
        B[c] = B.get(c, 0) + 1
    return True, s, "ok"


def seed_of(rule, word):
    """Finite starting picture: colour A(x) mod n on the cells of the forward path."""
    n = len(rule); P = len(word)
    path, h = follow(word)
    s = path[P]
    cnt = {}
    for c in path[:P]:
        cnt[c] = cnt.get(c, 0) + 1
    cells = set(cnt)
    seed = {}
    for k in range(0, P + 1):
        for c in cells:
            x = (c[0] + k * s[0], c[1] + k * s[1])
            if x in seed:
                continue
            A = 0
            for m in range(1, P + 1):
                A += cnt.get((x[0] + m * s[0], x[1] + m * s[1]), 0)
            if A % n:
                seed[x] = A % n
    return [[x, y, c] for (x, y), c in sorted(seed.items())]


if __name__ == '__main__':
    # enc.py RULE P sx sy OUT.cnf [--blocks W1,W2,...] [--exec SOLVER ARGS...]
    # With --exec the process REPLACES itself by the solver (one process per job), CNF path appended.
    rule, P, sx, sy, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rest = sys.argv[6:]
    blocks = []
    if rest and rest[0] == '--blocks':
        blocks = [b for b in rest[1].split(',') if b]
        rest = rest[2:]
    r = encode(rule, P, sx, sy, blocks=blocks)
    if r is None:
        print("s UNSATISFIABLE"); print("c trivially impossible shift"); sys.exit(20)
    clauses, nvars, info = r
    assert info['w'] == list(range(2, P + 2))
    write_dimacs(out, clauses, nvars)
    if rest and rest[0] == '--exec':
        import os
        print("c nvars %d nclauses %d" % (nvars, len(clauses)), flush=True)
        os.execv(rest[1], rest[1:] + [out])
    json.dump(info, open(out + ".json", "w"))
    print({k: v for k, v in info.items() if k != 'w'})
