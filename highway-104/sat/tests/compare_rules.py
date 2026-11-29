#!/usr/bin/env python3
"""Extra test: other rules (n = 1..4 colours), small periods.

For every rule of 1..MAXLEN letters, every even P <= PMAX and every s in shifts(P):
  1. `emit rule RULE P SX SY` = core.py Enc(RULE, P, s) up to renaming (as in compare_core.py);
  2. kissat enumerates all models of the Lean CNF (blocking (e, u)); every model must equal the
     assignment its normal word induces (header of Encode.lean) on every variable, and its turn
     word must be a highway by the literal definition (core.is_highway).
  3. the words found must be the words core.py's own enumeration finds (core.solve_all).

usage: compare_rules.py WORKDIR RESULTS [--maxlen 4] [--pmax 16] [--jobs 12] [--pairs RULE:P,RULE:P,...]
(--pairs: only these rules and periods, all shifts of each period)
"""
import argparse
import itertools
import json
import multiprocessing as mp
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
from common import core  # noqa: E402


def check(args):
    rule, P, s, work = args
    n, M = len(rule), P // 2
    fd, path = tempfile.mkstemp(suffix='.cnf', dir=work)
    os.close(fd)
    try:
        subprocess.run([common.EMIT, 'rule', rule, str(P), str(s[0]), str(s[1]), path], check=True,
                       capture_output=True)
        nv, nc, mine = common.read_dimacs(path)
        enc = core.Enc(rule, P, s)
        cm = common.core_meanings(enc)
        A = common.canon(mine, lambda v: common.decode_mine(P, n, v))
        B = common.canon([tuple(c) for c in enc.cl], lambda v: cm[v])
        same = (A == B)
        used = sorted({abs(l) for c in mine for l in c})
        meaning = {v: common.decode_mine(P, n, v) for v in used}
        words, bad_models, blocks = [], 0, []
        while True:
            common.write_dimacs(path, mine + blocks, nv)
            res, model, rc = common.run_solver(path, 'kissat')
            if res != 'SATISFIABLE':
                break
            eb = [(m + 1) in model for m in range(M)]
            ub = [(M + m + 1) in model for m in range(M)]
            val = common.induced(rule, P, s, eb, ub)
            mism = sum(1 for v in used if (v in model) != val(meaning[v]))
            w = ''.join(('R' if ((True if m == 0 else ub[m - 1]) == eb[m]) else 'L') +
                        ('R' if eb[m] != ub[m] else 'L') for m in range(M))
            hw, _ = core.is_highway(rule, w)
            if mism or not hw:
                bad_models += 1
            words.append(w)
            blocks.append(tuple([(-(m + 1) if eb[m] else (m + 1)) for m in range(M)] +
                                [(-(M + m + 1) if ub[m] else (M + m + 1)) for m in range(M)]))
            if len(words) > 200:
                break
        ref = core.solve_all(rule, P, s, work, tag='ref_%s_%d_%d_%d_%d' % (rule, P, s[0], s[1], os.getpid()))
        same_words = sorted(words) == sorted(ref['sols'])
        ok = same and bad_models == 0 and same_words and res == 'UNSATISFIABLE'
        return dict(rule=rule, P=P, sx=s[0], sy=s[1], ok=ok, same_cnf=same, models=len(words),
                    bad_models=bad_models, same_words=same_words, last=res)
    except Exception as ex:
        return dict(rule=rule, P=P, sx=s[0], sy=s[1], ok=False, error=repr(ex))
    finally:
        if os.path.exists(path):
            os.unlink(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('workdir')
    ap.add_argument('results')
    ap.add_argument('--maxlen', type=int, default=4)
    ap.add_argument('--pmax', type=int, default=16)
    ap.add_argument('--jobs', type=int, default=12)
    ap.add_argument('--pairs', default=None)
    a = ap.parse_args()
    os.makedirs(a.workdir, exist_ok=True)
    rules = [''.join(t) for k in range(1, a.maxlen + 1) for t in itertools.product('LR', repeat=k)]
    todo = [(r, P, s, a.workdir) for r in rules for P in range(2, a.pmax + 1, 2) for s in common.shifts(P)]
    if a.pairs:
        todo = []
        for item in a.pairs.split(','):
            r, P = item.split(':')
            todo += [(r, int(P), s, a.workdir) for s in common.shifts(int(P))]
    print('cases', len(todo), flush=True)
    with mp.Pool(a.jobs) as pool, open(a.results, 'w') as out:
        for r in pool.imap_unordered(check, todo):
            out.write(json.dumps(r) + '\n')
            if not r.get('ok'):
                print('FAIL', json.dumps(r), flush=True)
    rows = [json.loads(line) for line in open(a.results)]
    print('SUMMARY: %d cases, %d ok, %d with models (%d models in all)' % (
        len(rows), sum(r.get('ok', False) for r in rows), sum(1 for r in rows if r.get('models')),
        sum(r.get('models', 0) for r in rows)))


if __name__ == '__main__':
    main()
