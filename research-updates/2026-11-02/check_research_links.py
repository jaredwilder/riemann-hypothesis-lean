#!/usr/bin/env python3
"""Fail-closed relative link check for human-contact RH review packets.

Validates only this new curated 2026-11-02 review pack's relative Markdown
links against the local Git checkout; external URLs are not checked.
"""
from pathlib import Path
from urllib.parse import unquote, urlparse
import re

ROOT=Path(__file__).resolve().parents[2]
DOCS=[
"README.md",
"manuscripts/2026-10-27/README.md",
"research-updates/2026-11-02/README.md",
"research-updates/2026-11-02/CROSS-EPOCH-THEOREM-MAP.md",
"research-updates/2026-11-02/NICOLAS-ABEL-TAIL.md",
"research-updates/2026-11-02/HANKEL-SCHUR-OBLIGATION.md",
"research-updates/2026-11-02/SPECIALIST-OUTREACH.md",
"research-updates/2026-11-02/CONTACT-COVERAGE-AUDIT.md",
"research-updates/2026-11-02/PRE-HUMAN-ESTATE-FREEZE.md",
"research-updates/2026-11-02/REFEREE-TECHNICAL-ABSTRACT.md",
]
def check():
    broken=[];checked=0
    for rel in DOCS:
        f=ROOT/rel
        if not f.is_file():
            broken.append({"document":rel,"missing_document":True})
            continue
        s=f.read_text(encoding="utf-8")
        # Markdown inline links only. Ignore images/links in code; the matched
        # relative paths are real source references, not arbitrary text.
        for url in re.findall(r"(?<!!)\]\(([^)]*)\)",s):
            # TeX formula fragments are not Markdown source links.
            if "\\" in url:
                continue
            url=unquote(url.split("#",1)[0])
            if not url or url.startswith(("#","mailto:","tel:","data:")):
                continue
            if urlparse(url).scheme or url.startswith("//"):
                continue
            checked+=1
            target=(f.parent/url).resolve()
            if not target.is_relative_to(ROOT.resolve()) or not target.exists():
                broken.append({"document":rel,"link":url})
    if broken:
        raise SystemExit(f"BAD internal links ({len(broken)}): {broken}")
    print(f"PASS: {checked} internal source links verified in {len(DOCS)} research documents")
if __name__=="__main__":
    check()
