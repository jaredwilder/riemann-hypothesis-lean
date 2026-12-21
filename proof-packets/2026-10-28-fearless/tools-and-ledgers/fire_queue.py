"""Fire every queued fearless shot at the kernel, one after another, and print one verdict line per shot.

usage: python fire_queue.py [--lane --cowboy2] [FILE.lean ...]      (no files = the QUEUE below)
Refuses to start while no lane answers health (10-28: the box stopped and 11 shots each died as BUSY one by one).
Each shot's full kernel output goes to <shot>.fire.log; CLEAN twins + RECEIPTS rows are written by kcheck itself.
"""
import os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..", "..")))
from oracle.sequitur.lean_daemon import health  # noqa: E402

QUEUE = ["RHWhole.lean", "LagCtlBand.lean", "LagariasBandThree.lean", "LagariasBandFour.lean"] + ["dm2_G3s_c%d.lean" % i for i in range(9)]
LANES = {"--cowboy": 8769, "--cowboy2": 8771, "--cowboy3": 8773}

args = sys.argv[1:]
# --port N: a PRIVATE lane (10-28: the laptop daemon on shared 8771 was flooded by estate tools, 258 checks / 204 'bank',
# and one 4,000-wide Lagarias band starved all night). kcheck takes lanes by flag, so a private port is aliased as --cowboy3.
PORT = None
if "--port" in args:
    PORT = int(args[args.index("--port") + 1])
    os.environ["KCHECK_PORT"] = str(PORT)          # kcheck reads it and ignores the shared lane flags
lane = next((a for a in args if a in LANES), "--cowboy2")
if PORT:
    LANES[lane] = PORT
shots = [a for a in args if a.endswith(".lean")] or QUEUE
if not health("http://127.0.0.1:%d" % LANES[lane]):
    print("NO LANE: http://127.0.0.1:%d does not answer health - box down or tunnel closed; nothing fired" % LANES[lane])
    sys.exit(2)
for s in shots:
    p = os.path.join(HERE, s)
    if os.path.exists(p[:-5] + ".CLEAN.lean"):
        print("%-28s ALREADY CLEAN" % s)
        continue
    log = p[:-5] + ".fire.log"
    for attempt in range(6):   # 10-28 local volley: 9/13 shots died as BUSY on a single laptop kernel - rc 3 retries
        with open(log, "w", encoding="utf-8") as fh:
            rc = subprocess.run([sys.executable, "-u", os.path.join(HERE, "kcheck.py"), p, lane], stdout=fh, stderr=subprocess.STDOUT,
                                cwd=HERE, env=dict(os.environ, PYTHONUTF8="1", PYTHONUNBUFFERED="1"), timeout=1500).returncode
        if rc != 3 or "over 96 KB" in open(log, encoding="utf-8").read():
            break
        time.sleep(30 * (attempt + 1))
    first = (open(log, encoding="utf-8").readline() or "NO OUTPUT").strip()
    print("%-28s %s (rc %d)" % (s, first[:120], rc), flush=True)
