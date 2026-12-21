# RH-L07 proof packet — exact mathematical sources and saved kernel reports

**Jared Wilder · 27 October 2026 · PRIVATE**

This packet preserves the exact source and checker output from `session-export-28ead096-20261026-204232.zip`, SHA-256 `bcf448cc62e59587bca5cd7d2914fad3381d664e5021673ea88c262f6398761b`.

## What to inspect first

| Source file | Corresponding preserved checker result | Theorem |
|---|---|---|
| `ZetaLowStrip2.CLEAN.lean` | `ZetaLowStrip2.out.txt` | `EM.zeta_ne_zero_low2`: `1/2≤σ<1`, `abs(t)≤27/50` ⇒ no zeta zero |
| `ZetaLowStrip.CLEAN.lean` | `ZetaLowStrip.out.txt` | `EM.zeta_ne_zero_low`: same real range, `abs(t)≤1/2` |
| `Certs.CLEAN.lean` | `CertsMin.cowboy.out` | `rh_iff_finite_certificates`: RH ↔ individual finite arithmetic witness at each core point |
| `kk_rhcarves5.CLEAN.lean` | `kk_r4.lean.out`, `kk_r6.lean.out`, `kk_r7.lean.out`, `kk_r8.lean.out` | Generic disc bounds, explicit staircase, and `rh_iff_core_outside_carves5` |

All saved checker outputs begin `CLEAN`; the final printed axiom lists for the designated theorems are precisely `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, user-declared `axiom`, or `native_decide` occurs in these inspected Lean source files.

The four source files are **composite snapshots** that independently begin with `import Mathlib`, not four importable modules in one namespace without refactoring. They share and repeat declarations, so **do not compile all of them by importing each other**. The `kk` filename reflects the *final composite*; the three intermediate `kk_r*.lean.out` receipts correspond to shorter incremental source snapshots, not byte-identical check sessions on the later 2,067-line composite. The final `kk_r8.lean.out` reports the top-level iff declaration on the final composite. For an exact per-stage replay, recover intermediate frozen stage files from the same export (`kk_disc35.CLEAN.lean`, `kk_disc3.CLEAN.lean`, `kk_disc34b.CLEAN.lean`, etc.) and compare declaration signatures before asserting exact source/receipt identity.

**Important status distinction:** the archive also contains `ZetaLowStrip2.recheck.out` with `BUSY` from a *later retry*. The positive recorded receipt is the different file `ZetaLowStrip2.out.txt`. There was no independent local Lean executable available for the present audit. Neither a `BUSY` retry nor a file labeled `.CLEAN.lean` alone is a success record. Preserve both the actual positive output and the exact statement.

## Source byte integrity

| Raw extracted artifact | SHA-256 |
|---|---|
| `ZetaLowStrip.CLEAN.lean` | `61f41a86a8badf8618033c2be60ddcad2ffcfa0ba9f12daf233eaafb29d074af` |
| `ZetaLowStrip.out.txt` | `9aaca5fd6247fd3c02ba81de1072f77b3ab5d1972d5ea11d41ccedf2d6f00e7d` |
| `ZetaLowStrip2.CLEAN.lean` | `bc86dad23386bd60facf4c44b28419b5ad6f2456eda692a05200599f6285f6ec` |
| `ZetaLowStrip2.out.txt` | `eb894d5aa3cf09920442476dca218073052d897d28b4c69dd8eeea05bec9a804` |
| `Certs.CLEAN.lean` | `da05b92aecd9a0cc732fe89eb9a429ad305b4a86c263498c5e312342c8018f47` |
| `CertsMin.cowboy.out` | `42ae71d34b3fc0e091137ae56527ce2f97b8df3679b40e2740227b8ed34e9cb9` |
| `kk_rhcarves5.CLEAN.lean` | `7854b2dac683eba6becebc3de781fa6f629d8348ed7b020bd33a71ea294cd0c8` |
| `kk_r4.lean.out` | `f7b40009543f71a3e8dc9db6509e0f192b40e0400fc521092b4ee6d6c108e6e3` |
| `kk_r6.lean.out` | `87d8ecee78190dd744f02306d0515effbc96ff4da7fd40128725b47bf4dedc73` |
| `kk_r7.lean.out` | `ff695db198953fcf5afa0b55e9aedee752116022e6a38b5dcfccb0470ad40ca2` |
| `kk_r8.lean.out` | `61a97833cbe1656dd326ee2afb60bc364f7b3a3e62d148d549b2a7fa8e0f5035` |

GitHub UTF-8 text storage may normalize Windows CRLF to LF; hashes above authenticate the *original extracted files*, not the line-ending-transformed GitHub blobs. Preserve the raw ZIP SHA and compare normalized text equivalence if git blob hashes differ.

## Reproduce cold

1. Identify the original Lean and Mathlib versions (`lake-manifest.json` and `lean-toolchain`, if recoverable from the original working tree; **not** established by this packet).
2. Compile each cumulative Lean source in its own isolated directory as `lake env lean <source>.lean`, with sufficient RAM/time; use nonzero exit as failure.
3. Append an explicit `#print axioms` for each headline theorem if not already present; require only standard axioms.
4. Run a false-counterclaim as a separate negative control (should not pass). Keep process exit, stdout/stderr, source SHA, toolchain hashes, wall time and compiler version.
5. Preserve the resulting fresh receipts alongside, rather than overwriting, these historical ones.

**External status:** No distribution, publication or submission authorized.
