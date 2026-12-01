#!/usr/bin/env python3
"""Test (b): all models of the Lean CNF for (RL, 104, (2,-2)) without blocking clauses.

Writes `emit one 104 2 -2 FILE --noblock`, then repeatedly: kissat -> model -> block its (e, u)
bits with the clause of Cnf.lean `blockClause` -> again, until UNSAT. Expects exactly the two
knownWords of Known.lean. For every model also checks:
  * the model equals, on every variable of the CNF, the assignment the normal word induces
    (header of Encode.lean; Theorem B: each normal word extends in exactly one way);
  * the turn word is a highway by the literal definition (core.is_highway).
And, independently of the solver, that the induced assignment of each known word satisfies
every clause.

usage: enum_models.py WORKDIR [P SX SY]
"""
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
from common import core  # noqa: E402


def block_clause(P, eb, ub):
    """Cnf.lean blockClause P eb ub (varE P m = m+1, varU P m = M+m+1)."""
    M = P // 2
    return tuple([(-(m + 1) if eb[m] else (m + 1)) for m in range(M)] +
                 [(-(M + m + 1) if ub[m] else (M + m + 1)) for m in range(M)])


def word_of(eb, ub):
    w = []
    for m in range(len(eb)):
        prev = True if m == 0 else ub[m - 1]
        w.append('R' if prev == eb[m] else 'L')
        w.append('R' if eb[m] != ub[m] else 'L')
    return ''.join(w)


def main():
    work = sys.argv[1]
    P, sx, sy = (int(x) for x in sys.argv[2:5]) if len(sys.argv) >= 5 else (104, 2, -2)
    s = (sx, sy)
    M = P // 2
    os.makedirs(work, exist_ok=True)
    base = os.path.join(work, '%d_%d_%d_noblock.cnf' % (P, sx, sy))
    subprocess.run([common.EMIT, 'one', str(P), str(sx), str(sy), base, '--noblock'], check=True)
    nv, nc, cls = common.read_dimacs(base)
    used = sorted({abs(l) for c in cls for l in c})
    meaning = {v: common.decode_mine(P, 2, v) for v in used}
    report = dict(P=P, sx=sx, sy=sy, nvars=nv, nclauses=nc, vars_used=len(used), models=[])

    # solver-free check: the induced assignment of each known word satisfies every clause
    known = common.known_words()
    for eb, ub in known:
        val = common.induced('RL', P, s, eb, ub)
        vv = {v: val(meaning[v]) for v in used}
        bad = [c for c in cls if not any((vv[abs(l)] if l > 0 else not vv[abs(l)]) for l in c)]
        report.setdefault('known_induced_violations', []).append(len(bad))

    blocks = []
    path = os.path.join(work, 'enum.cnf')
    t_total = 0.0
    while True:
        common.write_dimacs(path, cls + blocks, nv)
        t0 = time.time()
        res, model, rc = common.run_solver(path, 'kissat')
        dt = time.time() - t0
        t_total += dt
        if res != 'SATISFIABLE':
            report['last'] = dict(res=res, rc=rc, secs=round(dt, 2))
            break
        eb = [(m + 1) in model for m in range(M)]
        ub = [(M + m + 1) in model for m in range(M)]
        val = common.induced('RL', P, s, eb, ub)
        mism = [v for v in used if (v in model) != val(meaning[v])]
        word = word_of(eb, ub)
        hw, shift = core.is_highway('RL', word)
        report['models'].append(dict(e=''.join('1' if b else '0' for b in eb),
                                     u=''.join('1' if b else '0' for b in ub),
                                     word=word, model_vs_induced_mismatches=len(mism),
                                     is_highway=hw, shift=shift, known=(eb, ub) in known,
                                     secs=round(dt, 2)))
        print('model %d: known=%s mismatches=%d highway=%s (%.1fs)' %
              (len(report['models']), (eb, ub) in known, len(mism), hw, dt), flush=True)
        blocks.append(block_clause(P, eb, ub))
        if len(blocks) > 50:
            report['last'] = 'too many models'
            break
    found = [(m['e'], m['u']) for m in report['models']]
    want = [(''.join('1' if b else '0' for b in eb), ''.join('1' if b else '0' for b in ub)) for eb, ub in known]
    report['n_models'] = len(found)
    report['equal_to_knownWords'] = sorted(found) == sorted(want)
    report['kissat_total_secs'] = round(t_total, 1)
    print(json.dumps(report, indent=1))
    os.unlink(path)


if __name__ == '__main__':
    main()
