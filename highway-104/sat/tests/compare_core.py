#!/usr/bin/env python3
"""Test (a): the Lean CNF = core.py's CNF up to renaming, for every case of certCases.

For each case: read the file the emitter wrote (OUTDIR/<P>_<sx>_<sy>.cnf, = toDimacs (certCNF P s)),
build core.py's Enc('RL', P, s) (+ its block() clauses for the two knownWords at (104, 2, -2)),
map every variable of both to its meaning, and compare the multisets of clauses as sorted tuples of
(meaning, sign). Also checks the DIMACS header (variable count = largest literal, clause count).

Resumable: one JSON line per finished case in RESULTS; finished cases are skipped.

usage: compare_core.py OUTDIR RESULTS [--jobs 12] [--first I --last J] [--emit-missing]
"""
import argparse
import json
import multiprocessing as mp
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402
from common import core  # noqa: E402

KNOWN = common.known_words()


def check_case(args):
    idx, P, s, path, emit_missing = args
    t0 = time.time()
    tmp = None
    try:
        if not os.path.exists(path):
            if not emit_missing:
                return dict(i=idx, P=P, sx=s[0], sy=s[1], equal=False, error='missing file')
            fd, tmp = tempfile.mkstemp(suffix='.cnf')
            os.close(fd)
            subprocess.run([common.EMIT, 'one', str(P), str(s[0]), str(s[1]), tmp], check=True,
                           capture_output=True)
            path = tmp
        nv, nc, mine = common.read_dimacs(path)
        hdr_ok = (nc == len(mine) and nv == max(abs(l) for c in mine for l in c)
                  and all(l != 0 for c in mine for l in c))
        enc = core.Enc('RL', P, s)
        ref = [tuple(c) for c in enc.cl]
        if (P, s) == (104, (2, -2)):
            ref += [common.block_lits_core(enc, eb, ub) for eb, ub in KNOWN]
        cm = common.core_meanings(enc)
        A = common.canon(mine, lambda v: common.decode_mine(P, 2, v))
        B = common.canon(ref, lambda v: cm[v])
        unknown = sum(1 for c in A for (mn, _) in c if mn[0] == '?')
        eq = (A == B)
        res = dict(i=idx, P=P, sx=s[0], sy=s[1], equal=eq and hdr_ok, same_multiset=eq, header_ok=hdr_ok,
                   my_nv=nv, my_nc=nc, my_vars_used=len({abs(l) for c in mine for l in c}),
                   core_nv=enc.nv, core_nc=len(ref), unknown_meanings=unknown,
                   secs=round(time.time() - t0, 2))
        if not eq:
            only_mine = A - B
            only_core = B - A
            res['only_mine'] = [repr(c) for c in list(only_mine)[:5]]
            res['only_core'] = [repr(c) for c in list(only_core)[:5]]
            res['n_only_mine'] = sum(only_mine.values())
            res['n_only_core'] = sum(only_core.values())
        return res
    except Exception as ex:  # report, do not stop the pool
        return dict(i=idx, P=P, sx=s[0], sy=s[1], equal=False, error=repr(ex))
    finally:
        if tmp:
            os.unlink(tmp)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('outdir')
    ap.add_argument('results')
    ap.add_argument('--jobs', type=int, default=12)
    ap.add_argument('--first', type=int, default=0)
    ap.add_argument('--last', type=int, default=None)
    ap.add_argument('--emit-missing', action='store_true')
    a = ap.parse_args()
    cases = common.emit_list()
    assert cases == common.cert_cases(), 'emit list differs from the Python mirror of certCases'
    done = set()
    if os.path.exists(a.results):
        for line in open(a.results):
            try:
                done.add(json.loads(line)['i'])
            except Exception:
                pass
    last = len(cases) if a.last is None else a.last
    todo = [(i, P, s, common.case_file(a.outdir, P, s), a.emit_missing)
            for i, (P, s) in enumerate(cases) if a.first <= i < last and i not in done]
    # big cases first, so the pool ends evenly
    todo.sort(key=lambda t: -t[1])
    print('cases %d, already done %d, to do %d' % (len(cases), len(done), len(todo)), flush=True)
    with mp.Pool(a.jobs) as pool, open(a.results, 'a') as out:
        for k, r in enumerate(pool.imap_unordered(check_case, todo, chunksize=1)):
            out.write(json.dumps(r) + '\n')
            out.flush()
            if not r.get('equal'):
                print('DIFF', json.dumps(r), flush=True)
            if k % 500 == 0:
                print('%d/%d' % (k, len(todo)), flush=True)
    rows = [json.loads(line) for line in open(a.results)]
    eq = sum(1 for r in rows if r.get('equal'))
    print('SUMMARY: %d results, %d equal, %d not equal' % (len(rows), eq, len(rows) - eq))


if __name__ == '__main__':
    main()
