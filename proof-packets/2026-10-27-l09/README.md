# RH-L09 | Exact proof packet

**Owner:** Jared Wilder · **Evidence freeze:** 2026-10-27 05:57:33 UTC  
**Session archive:** `session-export-28ead096-20261027-055733.zip`  
**SHA-256:** `a302ba1e577278941f39c2db04c8cae698f3c1ec52debc286c53ecbb533b46cc`  
**Visibility:** PRIVATE. Do not distribute absent owner's explicit permission.

[Complete SHA-256 census of all **412 CLEAN-labelled Lean files** in the source freeze](ALL-ARCHIVED-CLEAN-SOURCES.sha256). They are **file variants, not 412 independent theorems**. The core work directory contains 1,745 files, including raw attempts, generated shards, logs and proof variants.

This packet preserves **seven exact source/receipt pairs** from the latest RH drop, with direct Lean theorem names. Each source was fetched from the uploaded export and round-trip compared with GitHub for a sample of three full sources. CLEAN means the **archived checker says CLEAN**; no independent fresh Lean/Mathlib build was performed during this review. Every main verdict below records exactly `[propext, Classical.choice, Quot.sound]`. Source text is self-contained (`import Mathlib` and a local proof body) rather than only a prose claim.

| Claim | Original source | Original checker receipt | Scope |
|---|---|---|---|
| Hardy's theorem | [`hy_Hardy.CLEAN.lean`](hy_Hardy.CLEAN.lean) | [`hy_Hardy.CLEAN.out`](hy_Hardy.CLEAN.out) | `hy_full_shot_5`: infinitely many critical-line zeros of Mathlib `riemannZeta`; unconditional. |
| Xi/theta Fourier inversion | [`hy_Inversion.CLEAN.lean`](hy_Inversion.CLEAN.lean) | [`hy_Inversion.CLEAN.out`](hy_Inversion.CLEAN.out) | `hy_inversion`: Fourier-Laplace bridge used by Hardy's moment proof. |
| Inclusive low rectangle | [`kk_low277.CLEAN.lean`](kk_low277.CLEAN.lean) | [`kk_r18.lean.out`](kk_r18.lean.out) | `zeta_ne_zero_low_277`: `1/2 ≤ Re s < 1, |Im s| ≤ 277/100`. |
| Explicit DVP | [`kk_dvpexplicit.CLEAN.lean`](kk_dvpexplicit.CLEAN.lean) | [`kk_r16.lean.out`](kk_r16.lean.out) | `dvp_explicit_simple`: `c = 1/30000000, |t|≥2`. |
| Every nontrivial Dirichlet character | [`nt_gen_1_all.CLEAN.lean`](nt_gen_1_all.CLEAN.lean) | [`nt_gen_1_all.CLEAN.out.txt`](nt_gen_1_all.CLEAN.out.txt) | `nt_gen_1_all`: DVP-style existence of `c>0` for every `χ ≠ 1`, including quadratic characters. |
| Dirichlet distinct-zero counts | [`nt_gen_3_full.CLEAN.lean`](nt_gen_3_full.CLEAN.lean) | [`nt_gen_3_full.CLEAN.out.txt`](nt_gen_3_full.CLEAN.out.txt) | `nt_gen_3_unif` (right-half, 750); `nt_gen_3_full` (primitive full strip, 1500). |
| Height-14 *conditional* gluer | [`rc_glue14.CLEAN.lean`](rc_glue14.CLEAN.lean) | [`rc_glue14.lean.out`](rc_glue14.lean.out) | `rc_glue_14`: **assumes all 36 band theorems**. Its CLEAN status does NOT establish zero-freeness through 14. |

The archived `hy_Hardy.CLEAN.out`, `kk_r18.lean.out`, `kk_r16.lean.out`, `nt_gen_1_all.CLEAN.out.txt`, and `nt_gen_3_full.CLEAN.out.txt` explicitly enumerate the permitted standard Lean axioms. No statement here treats an unclosed box, a numeral-only computation, or a logical restatement as RH.

**Source SHA-256 anchors**
- Hardy source: `16d98574ed53162bd7bed3555b433aaea9d425c2814d54dbfc2c9ec6c12b6a4f`
- Low 2.77 source: `ae8d3e8aa6aa8db5694f1b215827aed1fe0888348464998457296a6fd64d01dc`
- Explicit DVP source: `3c6732c066f9b35aeb385715764b8a9be273ef4741bf517e2c2cdea23ff71364`
- Every-character DVP source: `c87a0aae538f46f562b0fb305bccdcc911d5e1916df3cf2d950f30618011af9c`
- Dirichlet count source: `76bc2c6ce0d6d96c012c2586ee5bfb0866a5044de87c6dcb546b7b18f9a60357`

**Recheck recipe:** pin the matching Lean/Mathlib environment; compile each exact copied `.CLEAN.lean` file as a standalone file; confirm the associated theorem's type and `#print axioms`; repeat with fresh kernel process. For the archival shards in `v1/`, do not infer checker success solely from a filename. See [the detailed audit](../../RH-L09-DEEP-MATH-AUDIT-2026-10-27.md).
