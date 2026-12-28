"""Runs the checks of the paper (3 at a time) and adds up the numbers printed in it.  Usage: python3 check_all.py
Exit code 0 only if every check passes and the output is the same as in expected/. Standard library only."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "output"); os.makedirs(OUT, exist_ok=True)
def run(seed):
    t = time.time(); q = subprocess.run([sys.executable, "check_L.py", str(seed), "100"], cwd=os.path.join(HERE, "checks"), capture_output=True, text=True)
    name = "check_L_seed%d.txt" % seed; open(os.path.join(OUT, name), "w").write(q.stdout)
    p = os.path.join(HERE, "expected", name); same = os.path.exists(p) and open(p).read() == q.stdout
    return seed, q.returncode, q.stdout, q.stderr[-600:], same, time.time() - t
bad = 0; rows = []
with ThreadPoolExecutor(3) as ex:
    for seed, code, out, err, same, dt in ex.map(run, (1, 2, 3)):
        bad += code != 0 or not same; rows.append([int(x) for x in re.findall(r"\d+", re.sub(r"[34]-cycles|alpha\^N|size 4", "", out))])
        print("seed %d  %s  output %s  %.0f s" % (seed, "PASS" if code == 0 else "FAIL", "as expected" if same else "DIFFERS from expected/", dt), flush=True)
        if code: print(out + err)
if not bad:
    names = ["hypergraphs", "with Berge triangles", "with Berge 4-cycles", "targets, Lemma 2", "choices of marked set, target, process", "charges, equation (2)", "expectations above alpha^N", "hypergraphs with edge size 4"]
    for name, x in zip(names, map(sum, zip(*rows))): print("%7d  %s" % (x, name))
print("ALL CHECKS PASS" if not bad else "%d RUN(S) FAILED" % bad); sys.exit(1 if bad else 0)
