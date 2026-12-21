# The proof locker · de la Vallée-Poussin in Lean

**Jared Wilder · RH-L05 · private research freeze · 27 October 2026**

The full 1,511-line proof and the verified building blocks are preserved here. Each `CLEAN` item below is **a proof artifact**, not a claim that the classical underlying result was invented in 2026.

| Layer | Frozen Lean source | Original checker receipt | Key result |
|---|---|---|---|
| 1 · Zero-free disk | [LandauZeroFree.CLEAN.lean](LandauZeroFree.CLEAN.lean) | [LandauZeroFree.out.txt](LandauZeroFree.out.txt) | `landau_zero_free_0` |
| 2 · Factored disk | [LandauFactored.CLEAN.lean](LandauFactored.CLEAN.lean) | [LandauFactored.out.txt](LandauFactored.out.txt) | `landau_factored` |
| 3 · Finite zero factorization | [WeierstrassDisk.CLEAN.lean](WeierstrassDisk.CLEAN.lean) | [WeierstrassDisk.out.txt](WeierstrassDisk.out.txt) | `factor_exists` |
| 4 · Generic entire Landau | [LandauEntire.CLEAN.lean](LandauEntire.CLEAN.lean) | [LandauEntire.out.txt](LandauEntire.out.txt) | `landau_entire` |
| 5 · Explicit zeta lower bound | [ZetaQuantLower.CLEAN.lean](ZetaQuantLower.CLEAN.lean) | [ZetaQuantLower.CLEAN.out.txt](ZetaQuantLower.CLEAN.out.txt) | `zeta_quant_lower` |
| 6 · Complete zeta region | [ZetaZeroFreeRegion_DVP.CLEAN.lean](ZetaZeroFreeRegion_DVP.CLEAN.lean) | **[Transcript-based receipt](CHECKER-RECEIPT-AND-PROVENANCE.md)** | `zeta_zero_free_region` |

The first five rows have directly exported `CLEAN` output files listing only standard Lean axioms. **Row six has a successful `CLEAN` transcript in the exported session, but its standalone `.out.txt` was overwritten by subsequent `BUSY` retries.** That discrepancy is openly recorded and does not get hidden behind a fabricated certificate.

The [public-facing research brief (kept private pending release authorization)](../../RH-ZERO-FREE-REGION-RESEARCH-BRIEF-2026-10-27.md) explains the mathematics and compares known formalizations. The [full RH novelty ledger](../../RH-NOVELTY-LEDGER-2026-10-27.md#i-rh-l05--a-deep-proof-level-re-excavation-changes-the-main-result) preserves exact status for 150 indexed RH workstreams.

**Rebuild before release:** pin Lean/Mathlib, compile the same frozen source, capture exit code and all axiom lists, and verify hashes. This packet records the source and historical checks; it does not claim that a fresh independent build happened in this audit.
