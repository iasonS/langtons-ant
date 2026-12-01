# SAT certification summary (2026-11-29)

- Cases: 12,753 (12,051 with P < 104, 702 with P = 104); cert.tsv list equals `emit list` exactly, no duplicates.
- All 12,753: solver_status UNSAT (cadical exit 20) and cake_lpr output `s VERIFIED UNSAT`. Failures: 0 (no failures.tsv).
- Case (104, 2, -2) includes its two blocking clauses; it is UNSAT and verified.
- Solve time: total 4130.5 s (sum over cases), max 80.6 s. Check time (cake_lpr): total 1426.3 s, max 19.5 s. Run wall time about 15 min with 14 workers.
- Proofs (binary LRAT): total 12.20 GB uncompressed, largest 333.7 MB. Compressed with zstd -19: 5.49 GB (5.52 GB on disk).
- Kept: every proof, as evidence/proofs/<P>_<sx>_<sy>.lrat.zst (12,753 files, 5.5 GB; not in git). CNFs not kept (sha256 and size are in cert.tsv). Per-case sizes: proof_sizes.tsv.
- cert.tsv sha256: 1f2c276efb7de7aa02cf8ad9493c50eececb1d35a7ff3f1a673d6249261df107
- Re-check: 20 cases (19 random + 104 2 -2) re-emitted: CNF sha256 equal, cadical exit 20, proof sha256 equal, cake_lpr `s VERIFIED UNSAT`.
- Negative controls: (a) cake_lpr on CNF(104,0,-4) with proof of (104,4,-4): rejected ("clause not empty or singleton after reduction"). (b) CNF of (104,2,-2) without blocking clauses (`emit one 104 2 -2 F --noblock`, 155,471 clauses) with the blocked proof: rejected ("clause index unavailable: 155472"); cadical says SATISFIABLE on it.

## Re-run
Tools on PATH, or named by environment variables: CADICAL (CaDiCaL), CAKE_LPR (cake_lpr). Build the emitter first (lean/: lake build emit).

    python3 -I sat/cert_driver.py -j 14        # resumable: skips cases already in sat/results/cert.tsv
    # one case by hand:
    lean/.lake/build/bin/emit one P SX SY c.cnf
    cadical -q --lrat c.cnf c.lrat             # expect "s UNSATISFIABLE", exit 20
    cake_lpr c.cnf c.lrat                      # accept only stdout "s VERIFIED UNSAT" (cake_lpr exits 0 even on failure)
    # a kept proof:
    zstd -d -f evidence/proofs/P_SX_SY.lrat.zst -o c.lrat   # -f replaces an older c.lrat

Per child: nice -n 10, prlimit --as 8 GiB (emit, cadical) / 16 GiB (cake_lpr; 8 GiB fails on every case, 9 GiB worked on every case tried), timeout 1 h (emit) / 2 h (cadical, cake_lpr).

## Tools
cake_lpr source commit 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2 (Sun Nov 1 2026); cadical 3.1.0; kissat 4.0.4.
