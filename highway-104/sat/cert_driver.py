#!/usr/bin/env python3
"""Resumable SAT certification driver. Usage: cert_driver.py [-j N] [--retry]
For each case (decreasing P): emit CNF, cadical --lrat, cake_lpr, append TSV line."""
import os, sys, subprocess, hashlib, time, threading, shutil
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # the highway-104 folder
EMIT = ROOT + "/lean/.lake/build/bin/emit"
CAD = os.environ.get("CADICAL", "cadical")
CAKE = os.environ.get("CAKE_LPR", "cake_lpr")
RES = ROOT + "/sat/results"
CERT = RES + "/cert.tsv"; FAIL = RES + "/failures.tsv"; SIZES = RES + "/proof_sizes.tsv"
EVID = ROOT + "/evidence/proofs"
WORK = os.environ.get("CERT_WORK", ROOT + "/sat/work")  # scratch: one CNF and proof per running case
KEEPFLAG = WORK + "/KEEP_MODE"   # "all" (default) or "sha"
HDR = "P sx sy nvars nclauses cnf_sha256 cnf_bytes solver_status solve_s proof_bytes proof_sha256 cake_output check_s".split()
lock = threading.Lock()

def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22): h.update(b)
    return h.hexdigest()

def cases():
    out = subprocess.run([EMIT, "list"], capture_output=True, text=True, check=True).stdout
    cs = [tuple(map(int, l.split()[1:])) for l in out.splitlines() if l.strip()]
    return sorted(cs, key=lambda c: (-c[0], c[1], c[2]))

def done_set():
    if not os.path.exists(CERT): return set()
    with open(CERT) as f:
        next(f, None)
        return {tuple(map(int, l.split("\t")[:3])) for l in f if l.strip()}

def append(path, hdr, row):
    with lock:
        new = not os.path.exists(path) or os.path.getsize(path) == 0
        with open(path, "a") as f:
            if new and hdr: f.write("\t".join(hdr) + "\n")
            f.write("\t".join(str(x) for x in row) + "\n"); f.flush(); os.fsync(f.fileno())

def run(cmd, lim_gb, timeout):
    t = time.time()
    p = subprocess.run(["nice", "-n", "10", "prlimit", f"--as={lim_gb << 30}"] + cmd,
                       capture_output=True, text=True, timeout=timeout)
    return p, time.time() - t

def do_case(c):
    P, sx, sy = c
    tag = f"{P}_{sx}_{sy}"
    cnf = f"{WORK}/{tag}.cnf"; prf = f"{WORK}/{tag}.lrat"
    try:
        p, _ = run([EMIT, "one", str(P), str(sx), str(sy), cnf], 8, 3600)
        if p.returncode: raise RuntimeError("emit rc=%d %s" % (p.returncode, p.stderr[-200:]))
        with open(cnf) as f: nv, nc = f.readline().split()[2:4]
        cs = sha(cnf); cb = os.path.getsize(cnf)
        p, ts = run([CAD, "-q", "--lrat", cnf, prf], 8, 7200)
        status = "UNSAT" if p.returncode == 20 and "s UNSATISFIABLE" in p.stdout else f"BAD(rc={p.returncode})"
        if status != "UNSAT": raise RuntimeError("solver " + status + p.stdout[-200:])
        pb = os.path.getsize(prf); ps = sha(prf)
        p, tc = run([CAKE, cnf, prf], 16, 7200)
        line = [l for l in p.stdout.splitlines() if l.startswith("s ")]
        out = line[-1] if line else "NONE"
        if out != "s VERIFIED UNSAT": raise RuntimeError("cake: " + out + p.stderr[-200:])
        mode = open(KEEPFLAG).read().strip() if os.path.exists(KEEPFLAG) else "all"
        zsize = ""
        if mode == "all" or (P, sx, sy) in KEEP_LARGE:
            p2 = subprocess.run(["nice", "-n", "10", "zstd", "-19", "-q", "-f", "-T1", prf, "-o", f"{EVID}/{tag}.lrat.zst"])
            if p2.returncode == 0: zsize = os.path.getsize(f"{EVID}/{tag}.lrat.zst")
        append(SIZES, ["P sx sy proof_bytes zst_bytes".replace(" ", "\t")][0].split("\t"), [P, sx, sy, pb, zsize])
        append(CERT, HDR, [P, sx, sy, nv, nc, cs, cb, status, f"{ts:.2f}", pb, ps, out, f"{tc:.2f}"])
        return True
    except Exception as e:
        append(FAIL, ["P", "sx", "sy", "error"], [P, sx, sy, str(e).replace("\t", " ").replace("\n", " ")[:400]])
        return False
    finally:
        for f in (cnf, prf):
            try: os.remove(f)
            except FileNotFoundError: pass

KEEP_LARGE = set()
def main():
    j = 14
    if "-j" in sys.argv: j = int(sys.argv[sys.argv.index("-j") + 1])
    os.makedirs(WORK, exist_ok=True); os.makedirs(EVID, exist_ok=True); os.makedirs(RES, exist_ok=True)
    allc = cases()
    for rnd in (1, 2):
        todo = [c for c in allc if c not in done_set()]
        print(f"round {rnd}: {len(todo)} to do", flush=True)
        if not todo: break
        n = [0]
        def w(c):
            ok = do_case(c); n[0] += 1
            if n[0] % 50 == 0: print(n[0], "processed", time.strftime("%H:%M:%S"), flush=True)
        with ThreadPoolExecutor(j) as ex: list(ex.map(w, todo))
    print("finished; done", len(done_set()), "of", len(allc), flush=True)
main()
