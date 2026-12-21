"""kcheck.py FILE.lean [--cowboy|--cowboy2|--cowboy3] -> kernel verdict + every error WITH its full block + axioms lines.
AUTO PRELUDE CACHE (10-26): the marker `-- @@PRELUDE_END` is inserted before the first theorem/lemma/def NOT already
declared in a fabric *.CLEAN.lean file, so the copied base is compiled once per kernel and only new work per check."""
import glob, os, re, sys
sys.path.insert(0, "C:/Users/jared/Local Sites/woocommerce-enterprise")
from oracle.sequitur.check import verdict
from oracle.sequitur.lean_daemon import ask, POOL_URL
MARK = "-- @@PRELUDE_END"
DECL = re.compile(r"^(?:noncomputable\s+|private\s+|protected\s+)*(?:theorem|lemma|def|abbrev)\s+(\S+)", re.M)
LANES = {"--cowboy": 8769, "--cowboy2": 8771, "--cowboy3": 8773}   # three Kernel Cowboy priority lanes
lane = next((p for a, p in LANES.items() if a in sys.argv), None)
if os.environ.get("KCHECK_PORT"):   # 10-28: a private daemon port no estate tool knows (shared lanes starved a volley overnight)
    lane = int(os.environ["KCHECK_PORT"])
path = [a for a in sys.argv[1:] if not a.startswith("--")][0]
src = open(path, encoding="utf-8").read()
if MARK not in src and "--no-cache" not in sys.argv:
    here = os.path.dirname(os.path.abspath(path))
    known = set()
    for f in glob.glob(os.path.join(here, "*.CLEAN.lean")):
        if os.path.abspath(f) != os.path.abspath(path):
            known.update(DECL.findall(open(f, encoding="utf-8").read()))
    for m in DECL.finditer(src):
        if m.group(1) not in known:
            if m.start() > 0 and src[:m.start()].count("\n") > 20:   # only worth caching a real base
                line_start = src.rfind("\n", 0, m.start()) + 1
                # back up over a doc comment / attribute directly above the declaration
                before = src[:line_start].rstrip("\n").split("\n")
                while before and (before[-1].strip().startswith(("/--", "@[", "open ", "set_option", "-/")) or
                                  before[-1].strip().endswith("-/")):
                    before.pop()
                cut = len("\n".join(before)) + 1 if before else 0
                src = src[:cut] + MARK + "\n" + src[cut:].lstrip("\n") if False else src[:cut] + MARK + src[cut - 1:cut] + src[cut:]
            break
r = ask(src, 580 if lane else 200, "http://127.0.0.1:%d" % lane if lane else POOL_URL, priority="cowboy" if lane else False)   # 10-27: cowboy shots hit "queue full" behind the tile flood
if r and r.get("too_big") and not lane:
    # 10-26 23:55: the main lane caps bodies at 96 KB; big folds go to the least-waiting cowboy lane (4 MB cap)
    from oracle.sequitur.lean_daemon import health
    waits = [((health("http://127.0.0.1:%d" % p) or {"waiting": 10 ** 6}).get("waiting", 0), p) for p in LANES.values()]
    lane = min(waits)[1]
    print("main lane refused size -> cowboy lane %d" % lane)
    r = ask(src, 580, "http://127.0.0.1:%d" % lane, priority="cowboy")
if r is None or r.get("busy") or r.get("blocked"):
    print("BUSY/NO ANSWER - retry in 15 s", (r or {}).get("reason", "")); sys.exit(3)
out = r.get("out") or ""
v = verdict(out)[0] if out.strip() else "NO-VERDICT"    # an empty reply is never a verdict (10-27 cache bug)
print(v)
# THE CREATIVE LOOP CLOSES ITSELF (10-27 r11: round-2 shots got real kernel answers but VERDICTS.jsonl stayed at
# round 1 - feedback depended on the agent remembering to write it): a folder that keeps VERDICTS.jsonl gets every
# verdict appended by the checker itself, so the next round always climbs on what the kernel said
_vf = os.path.join(os.path.dirname(os.path.abspath(path)), "VERDICTS.jsonl")
if os.path.exists(_vf):
    import json as _json
    _err = next((ln for ln in out.splitlines() if ": error" in ln), "")
    open(_vf, "a", encoding="utf-8").write(_json.dumps({"shot": os.path.basename(path), "verdict": v,
                                                         "first_error": _err[:300], "by": "kcheck"}) + "\n")
# THE CHECKER ISSUES THE RECEIPT (10-28 r13 /kbk rapid: 442 .CLEAN.lean twins existed but every one was copied by
# an agent's hand, and only 37 were committed): on a CLEAN verdict kcheck itself writes the twin and appends a
# receipt row (source sha256 + the kernel's axioms line) to RECEIPTS.jsonl - a twin with no receipt row was hand-made
if v == "CLEAN" and "sorry" not in open(path, encoding="utf-8").read():
    import hashlib as _h, json as _json, time as _t
    _orig = open(path, encoding="utf-8").read()
    _twin = path if path.endswith(".CLEAN.lean") else path[:-5] + ".CLEAN.lean"
    if _twin != path:
        open(_twin, "w", encoding="utf-8", newline="").write(_orig)
    _ax = next((ln.strip() for ln in out.splitlines() if "axioms" in ln), "")
    open(os.path.join(os.path.dirname(os.path.abspath(path)), "RECEIPTS.jsonl"), "a", encoding="utf-8").write(
        _json.dumps({"file": os.path.basename(_twin), "sha256": _h.sha256(_orig.encode("utf-8")).hexdigest(),
                     "axioms": _ax[:400], "lane": lane, "utc": _t.strftime("%Y-%m-%dT%H:%M:%SZ", _t.gmtime()),
                     "by": "kcheck"}) + "\n")
keep = False
for ln in out.splitlines():
    if ln.startswith("f.lean:"):
        keep = ": error" in ln or "axioms" in ln
    if keep:
        print(ln[:600])
