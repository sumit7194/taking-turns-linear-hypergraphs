"""Compiles all files of files/ from source into a new folder and prints the axioms of the main theorem.
usage: python3 build.py MATHLIB_DIR OUT_DIR [JOBS]      (OUT_DIR must not exist; JOBS: files at a time, default 4)
MATHLIB_DIR: a compiled copy of Mathlib at commit c55e6e786f49471c72fbddbec5415808896aec1e (see README.md).
The environment variable LEAN can name the program lean of version 4.35.0-rc3 (default: the one that elan installed)."""
import glob, os, re, subprocess, sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
if len(sys.argv) not in (3, 4) or os.path.exists(sys.argv[2]): sys.exit(__doc__)
SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "files"); LIB = os.path.abspath(sys.argv[1]); OUT = os.path.abspath(sys.argv[2])
JOBS = int(sys.argv[3]) if len(sys.argv) == 4 else 4; os.makedirs(OUT)
LEAN = os.environ.get("LEAN", os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean")); B = ".lake/build/lib/lean"
PATHS = [OUT, os.path.join(LIB, B)] + glob.glob(os.path.join(LIB, ".lake/packages/*", B)) + glob.glob(os.path.join(os.path.dirname(LIB), "*", B))
ENV = dict(os.environ, LEAN_PATH=":".join(PATHS))
files = [f[:-5] for f in sorted(os.listdir(SRC)) if f.endswith(".lean")]
need = {m: [x for x in re.findall(r"^import\s+(\S+)", open(os.path.join(SRC, m + ".lean"), encoding="utf8").read(), re.M) if x in files] for m in files}
def lean(*args): q = subprocess.run([LEAN, "-j1", *args], env=ENV, capture_output=True, text=True); return q.returncode, q.stdout + q.stderr
print(re.sub(r"(version [^,)]*).*", r"\1)", lean("--version")[1].strip())); done, bad, running, log = set(), [], {}, ""
with ThreadPoolExecutor(JOBS) as ex:
    while True:
        for m in files:
            if m not in done and m not in bad and m not in running.values() and all(d in done for d in need[m]) and len(running) < JOBS and not bad:
                running[ex.submit(lean, "-o", os.path.join(OUT, m + ".olean"), os.path.join(SRC, m + ".lean"))] = m
        if not running: break
        for f in wait(running, return_when=FIRST_COMPLETED)[0]:
            m = running.pop(f); code, text = f.result(); log += text
            if code: bad.append(m); print("STOP: error in", m); print(text[:3000])
            else: done.add(m)
if bad or len(done) < len(files): sys.exit(1)
print(len(done), "files compiled from source; declarations that use sorry:", len(re.findall(r"declaration uses .sorry", log)))
t = os.path.join(OUT, "PrintAxioms.lean"); names = ["PaperB.L20.theorem_L", "bridge_theorem1", "Sanity.inLinear_E₂", "Sanity.not_linear", "Sanity.fracChrom_gt_one"]
open(t, "w", encoding="utf8").write("import Skeleton\nimport Restatement\nimport Sanity\n" + "".join("#print axioms %s\n" % n for n in names)); code, text = lean(t); print(text.strip()); sys.exit(code)
