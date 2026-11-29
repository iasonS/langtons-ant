#!/usr/bin/env python3
"""Test (c): CaDiCaL time on the hardest cases, Lean CNF against core.py's CNF.

The 10 cases with the largest t_solve in sweep_RL.jsonl. Lean side: the emitted file
OUTDIR/<P>_<sx>_<sy>.cnf (= toDimacs (certCNF P s), so (104, 2, -2) has the two blocking clauses).
core.py side: Enc('RL', P, s).dimacs(extra) with extra = block() of the two knownWords at
(104, 2, -2), else nothing. Both sides of a case run at the same time (same load), `cadical -q`.

Resumable: one JSON line per finished (case, side) in RESULTS.

usage: timing_hard.py OUTDIR WORKDIR RESULTS [--pairs 5] [--n 10]
"""
import argparse
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
from common import core  # noqa: E402

SWEEP = os.environ.get('SWEEP_RL', os.path.join(common.ROOT, 'evidence', 'history', 'research', 'sat2', 'results', 'sweep_RL.jsonl'))


def hardest(n):
    rows = [json.loads(line) for line in open(SWEEP)]
    rows.sort(key=lambda r: -r['t_solve'])
    return [(r['P'], (r['sx'], r['sy']), r['t_solve']) for r in rows[:n]]


def run_cadical(path):
    t0 = time.time()
    p = subprocess.run(['nice', '-n', '5', common.CADICAL, '-q', path], capture_output=True, text=True)
    dt = time.time() - t0
    res = None
    for line in p.stdout.splitlines():
        if line.startswith('s '):
            res = line[2:].strip()
    return res, p.returncode, dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('outdir')
    ap.add_argument('workdir')
    ap.add_argument('results')
    ap.add_argument('--pairs', type=int, default=5)
    ap.add_argument('--n', type=int, default=10)
    a = ap.parse_args()
    os.makedirs(a.workdir, exist_ok=True)
    known = common.known_words()
    done = set()
    if os.path.exists(a.results):
        for line in open(a.results):
            r = json.loads(line)
            done.add((r['P'], r['sx'], r['sy'], r['side']))
    jobs = []
    for P, s, t_sweep in hardest(a.n):
        mine = common.case_file(a.outdir, P, s)
        assert os.path.exists(mine), mine
        ref = os.path.join(a.workdir, 'core_%d_%d_%d.cnf' % (P, s[0], s[1]))
        if not os.path.exists(ref):
            enc = core.Enc('RL', P, s)
            extra = [common.block_lits_core(enc, eb, ub) for eb, ub in known] if (P, s) == (104, (2, -2)) else []
            with open(ref, 'w') as f:
                f.write(enc.dimacs(extra))
        for side, path in (('lean', mine), ('core', ref)):
            if (P, s[0], s[1], side) not in done:
                jobs.append((P, s, t_sweep, side, path))

    def one(job):
        P, s, t_sweep, side, path = job
        res, rc, dt = run_cadical(path)
        return dict(P=P, sx=s[0], sy=s[1], side=side, res=res, rc=rc, secs=round(dt, 2),
                    sweep_kissat_t_solve=t_sweep)

    with ThreadPoolExecutor(max_workers=2 * a.pairs) as ex, open(a.results, 'a') as out:
        for r in ex.map(one, jobs):
            out.write(json.dumps(r) + '\n')
            out.flush()
            print(json.dumps(r), flush=True)
    rows = [json.loads(line) for line in open(a.results)]
    by = {}
    for r in rows:
        by.setdefault((r['P'], r['sx'], r['sy']), {})[r['side']] = r
    print('%4s %3s %3s  %10s %10s  %s' % ('P', 'sx', 'sy', 'lean_s', 'core_s', 'results'))
    for k, v in sorted(by.items(), key=lambda kv: -kv[1].get('core', {}).get('secs', 0)):
        print('%4d %3d %3d  %10s %10s  %s' % (k[0], k[1], k[2], v.get('lean', {}).get('secs'),
                                             v.get('core', {}).get('secs'),
                                             (v.get('lean', {}).get('res'), v.get('core', {}).get('res'))))


if __name__ == '__main__':
    main()
