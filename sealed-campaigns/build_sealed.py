"""Rebuild kernel-sealed campaign theorems from Sequitur machinegun result files.

A row counts as sealed only when its verdict is CLEAN and its kernel tail prints exactly the standard axioms
`[propext, Classical.choice, Quot.sound]`. For each sealed (theorem, tactic) pair this writes
`<campaign>/<thm>.<hash8>.lean` (the statement plus the tactic that fired; where `exact?` fired and the kernel
printed `Try this:`, the suggested term is used) and `<campaign>/<thm>.<hash8>.receipt.json` (verdict, axioms,
kernel tail, tactic, source results file). Then it rewrites SEALED.tsv over every campaign folder present.

usage: python sealed-campaigns/build_sealed.py <path/to/oracle/sequitur/campaigns> <campaign> [<campaign> ...]
       python sealed-campaigns/build_sealed.py --index-only
The .lean files are rebuilt, not the original fired files: the evidence is the kernel tail in each receipt.
"""
import glob
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STD = "depends on axioms: [propext, Classical.choice, Quot.sound]"
TRY = re.compile(r"Try this:\s*(?:\[apply\]\s*)?(exact [^\n]+)")


def sealed_rows(campaign_dir):
    for f in sorted(glob.glob(os.path.join(campaign_dir, "machinegun-*.results.jsonl"))):
        for line in open(f, encoding="utf-8", errors="replace"):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            tail = r.get("tail") or ""
            if r.get("verdict") == "CLEAN" and STD in tail and "sorryAx" not in tail:
                yield r, f


def build(campaigns_root, name):
    out = os.path.join(HERE, name)
    os.makedirs(out, exist_ok=True)
    n = 0
    for r, src in sealed_rows(os.path.join(campaigns_root, name)):
        tac = r.get("tactic") or ""
        m = TRY.search(r.get("tail") or "")
        if "exact?" in tac and m:
            tac = m.group(1).strip()
        stmt = "theorem %s %s : %s := by\n  %s\n" % (r["thm"], r.get("hyps") or "", r["concl"], tac)
        h8 = hashlib.sha256(stmt.encode("utf-8")).hexdigest()[:8]
        base = os.path.join(out, "%s.%s" % (r["thm"], h8))
        open(base + ".lean", "w", encoding="utf-8", newline="\n").write("import Mathlib\n\n" + stmt)
        rec = {"verdict": {"status": "SEALED", "axioms": ["propext", "Classical.choice", "Quot.sound"]},
               "kernel_tail": r.get("tail"), "tactic_fired": r.get("tactic"),
               "found_in": "oracle/sequitur/campaigns/%s/%s" % (name, os.path.basename(src))}
        open(base + ".receipt.json", "w", encoding="utf-8", newline="\n").write(json.dumps(rec, indent=1, ensure_ascii=False))
        n += 1
    return n


def index():
    rows = []
    for rec in sorted(glob.glob(os.path.join(HERE, "*", "*.receipt.json"))):
        camp = os.path.basename(os.path.dirname(rec))
        lean = rec[: -len(".receipt.json")] + ".lean"
        if not os.path.exists(lean):
            continue
        src = open(lean, encoding="utf-8").read()
        m = re.search(r"theorem (\S+)(.*?):=", src, re.S)
        if not m:
            continue
        j = json.load(open(rec, encoding="utf-8"))
        axl = (j.get("verdict") or {}).get("axioms")
        if isinstance(axl, list):
            ax = "std-axioms" if sorted(axl) == sorted(["propext", "Classical.choice", "Quot.sound"]) else ",".join(axl)
        else:
            tail = j.get("kernel_tail") or ""
            ax = "std-axioms" if STD in tail else (re.findall(r"depends on axioms: (\[[^\]]*\])", tail) or ["?"])[-1]
        stmt = re.sub(r"\s+", " ", m.group(2)).strip()
        rows.append((camp, m.group(1), ax, stmt[:300], os.path.relpath(lean, HERE).replace("\\", "/")))
    with open(os.path.join(HERE, "SEALED.tsv"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("campaign\ttheorem\taxioms\tstatement\tfile\n")
        fh.write("".join("\t".join(r) + "\n" for r in rows))
    thms = {(r[0], r[1]) for r in rows}
    print("SEALED.tsv:", len(rows), "files,", len(thms), "distinct (campaign, theorem),",
          sum(1 for r in rows if r[2] == "std-axioms"), "std-axioms files")


if __name__ == "__main__":
    if sys.argv[1:2] != ["--index-only"]:
        root = sys.argv[1]
        for c in sys.argv[2:]:
            print(c, build(root, c), "sealed files")
    index()
