# RH-147 — checker record and exact provenance

**Claim:** `zeta_zero_free_region` in `ZetaZeroFreeRegion_DVP.CLEAN.lean`  
**Source SHA-256:** `b81402676c325481826aabe513594ae9d751759e12c99b4001829de131766343`  
**GitHub source SHA-256 (line-ending normalized):** `af62c54b2c1b4ec6e392afa337ab1e2d1ddf74e4e73f6115903251bc504b2435`  
**Parent export SHA-256:** `073fda98ead03494325710d3390d7b337b6c59ed1fe1e968d59a2e7c6cabe568`  
**Source in original ZIP:** `workspace/scratchpad/fabric/ZetaZeroFreeRegion_DVP.CLEAN.lean`  
**Transcript in original ZIP:** `rendered/subagents/agent-aca8959daa01e4e3a.md`, around lines 2059–2065  
**Check type:** Recorded remote Lean checker response, *not* a fresh local build.

## Verbatim successful checker excerpt

```text
CLEAN
f.lean:1507:0: info: 'landau_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1508:0: info: 'zetaHyp1_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1509:0: info: 'zetaHyp3b_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1510:0: info: 'zetaHyp3_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1511:0: info: 'zeta_zero_free_region' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The transcript records the check of `zf/DVP.lean`, subsequent copying to `ZetaZeroFreeRegion_DVP.CLEAN.lean`, and a later byte comparison with output `same`. It records **further separate retries** of the composite source that returned `BUSY/NO ANSWER`. Their output overwrote the composite file's later `.out.txt`. Accordingly, the **original successful session transcript** is the relevant receipt, not the overwritten `.out.txt`.

The export's original source uses mixed/Windows-style line endings. GitHub's text upload normalized its line endings; the code and declaration order are unchanged. The **first** hash above authenticates the original export bytes, while the **second** authenticates the repository's compilable text. The normalized SHA was computed independently with `sed 's/\r$//' original.lean | sha256sum` and checked against the frozen repository text.

For separately issued module checks, the archived files `LandauEntire.out.txt`, `LandauFactored.out.txt`, `LandauZeroFree.out.txt`, `WeierstrassDisk.out.txt`, and `ZetaQuantLower.CLEAN.out.txt` each report `CLEAN` and Lean's standard axioms.

## Reproduction protocol

1. Pin the Lean and Mathlib commit used by the original remote verifier (not recorded in the frozen composite artifact).
2. Compile the *unchanged* source linked in this folder with `lake env lean ZetaZeroFreeRegion_DVP.CLEAN.lean` under that environment (allow sufficient resources for this 1,511-line cumulative file).
3. Require process exit `0`, **no** sorry-like errors, and standard-only axiom lists for the final five theorems.
4. Capture stdout/stderr and `sha256sum` together in a new dated receipt. Only then mark this packet `freshly reproduced`.

**Status:** Source and original positive checker response preserved; fresh independently reproduced run **not yet performed**. The mathematical claim is the classical de la Vallée-Poussin region for `|Im(s)|≥2`, not RH.

## RH-L07 provenance upgrade — 27 October 2026

The **later** supplied archive `session-export-28ead096-20261026-204232.zip` (SHA-256 `bcf448cc62e59587bca5cd7d2914fad3381d664e5021673ea88c262f6398761b`) now preserves a **standalone positive output file** `DVP.cowboy.out`, saved beside this note. It starts `CLEAN` and prints the same standard-axiom reports for all five declarations, ending at `f.lean:1511:0` for `zeta_zero_free_region`. The original Lean source has the *same* raw-byte SHA-256 `b81402676c325481826aabe513594ae9d751759e12c99b4001829de131766343` as the preceding export. The new output SHA-256 is `f5b30326c4d108ad3439300432dfc7e4df8bcbd24a19d94b7f2201ace5f4058d`.

**Updated classification: `K-S` (source + archived standalone positive checker output).** The earlier paragraphs remain as a historical explanation of why the *old* export required a transcript reconstruction. This later source+receipt pair closes the earlier preservation gap. It does **not** constitute an independently rebuilt Lean/Mathlib proof from this investigator's machine, and it does **not** change the classical priority of the theorem.
