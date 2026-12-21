"""One-call RH ladder state: every RM fire log -> CLEAN/ERRORS + std-axioms check."""
import glob, os, re
D = "oracle/evidence/rh-core/fabric"
rows = []
for f in sorted(glob.glob(f"{D}/RM*.fire.log")):
    t = open(f, encoding="utf-8", errors="ignore").read()
    ax = re.findall(r"depends on axioms: \[([^\]]*)\]", t)
    ok = bool(ax) and all("sorryAx" not in a for a in ax)
    rows.append((os.path.basename(f)[:-9], "CLEAN" if ok else "OPEN"))
c = sum(r[1] == "CLEAN" for r in rows)
print(f"RM shots: {len(rows)}  CLEAN {c}  OPEN {len(rows)-c}")
for n, v in rows:
    if v == "OPEN" or n >= "RM36":
        print(f"  {v:5} {n}")
