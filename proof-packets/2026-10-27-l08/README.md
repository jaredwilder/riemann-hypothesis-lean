# RH-L08 — preserved theorem sources and original checker receipts

**Research:** Jared Wilder · **Evidence date:** 2026-10-27 UTC · **PRIVATE**  
**Archive:** `session-export-28ead096-20261027-023526.zip`  
**ZIP SHA-256:** `13220a69585a96d90973fedf1d5264b5ef5139b146d33794551f49455173e917`  
**Companion mathematical audit:** [RH-L08 deep-math audit](../../RH-L08-DEEP-MATH-AUDIT-2026-10-27.md)  
**Ledger:** [RH-L08, section L](../../RH-NOVELTY-LEDGER-2026-10-27.md#l-rh-l08--fourth-order-analytic-frontier-formal-zero-counting-and-dirichlet-l-transfer-october-27-third-drop)

This packet **stores 11 original source+checker pairs**, not just theorem headlines. All 22 files were copied from the fabric inside the supplied session export without editing proof terms; file contents were spot-compared against the source for the fourth-order and Dirichlet-infinitude files. Original archive **SHA-256** values follow, enabling byte-level verification. The archived daemon reports **CLEAN**, with `#print axioms` displaying exactly `[propext, Classical.choice, Quot.sound]` for the stated headline theorems.

| Source / checker output | Theorem or mathematical content | Original source SHA-256 | Original receipt SHA-256 |
|---|---|---|---|
| [`rc_em4.CLEAN.lean`](rc_em4.CLEAN.lean) / [`rc_em4.lean.out`](rc_em4.lean.out) | `EM.zeta_ne_zero_EM4`; positive fourth-order Euler–Maclaurin kernel | `93a639865c410f1c6076321dccd55b607119629856fae3d037f16bc9478ce410` | `d940b84da60916ee556d6b00b36267526b8c285d763bfb48427d832b3e9a09f0` |
| [`rc_shotE2_T2.CLEAN.lean`](rc_shotE2_T2.CLEAN.lean) / [`rc_shotE2.lean.out`](rc_shotE2.lean.out) | `EM.rc_full_shot_2`: full open upper-right half-strip to \(t=2\) | `765724ccf3ed538372c7a17d3b06f8c869fb93028bbcda5bcaeb42811909832b` | `7630480da9fc2b0990caf68870f1fbe53aef8d222122de9ec7a427480ec98720` |
| [`rc_gn.CLEAN.lean`](rc_gn.CLEAN.lean) / [`rc_gn.lean.out`](rc_gn.lean.out) | `EM.zeta_ne_zero_projN`: arbitrary-\(N\) rational projection | `a86f67593f0fb0ea7de2ed9de3864c761e32ba3bb184696c30dd40c69050b2a4` | `f0b60a954a800e682d0ebc2dc6f0c76c70b4840e43b9c2d0e095eac77d4d7396` |
| [`rc_bg_7.CLEAN.lean`](rc_bg_7.CLEAN.lean) / [`rc_bg_7.lean.out`](rc_bg_7.lean.out) | `EM.zeta_ne_zero_projN4`; `EM.rcband_7` **conditional on H0 : CERT4** | `0d65727f203465cf8c7c210cc7e154a5a61946ec49d5bceb2366fd86010bfe26` | `58a3ad47e02ecad9c8a2bd7d0afac3717d3e2469f07baad4e32cf8b54b149da4` |
| [`nt_full_shot.CLEAN.lean`](nt_full_shot.CLEAN.lean) / [`nt_full_shot.CLEAN.out.txt`](nt_full_shot.CLEAN.out.txt) | `NT.nt_full_shot_1`: distinct zeta zero count \(O(T\log T)\) | `ab04ae88c183b586bc17751c9abe74b5075d53ea90e55c48edeb07f14ccf9b33` | `739f89372628218fe12581afe594785b5579da83807307589f807a1ce2c601e9` |
| [`nt_full_shot_2.CLEAN.lean`](nt_full_shot_2.CLEAN.lean) / [`nt_full_shot_2.CLEAN.out.txt`](nt_full_shot_2.CLEAN.out.txt) | `NT.nt_full_shot_2`: infinitely many zeta zeros in critical strip | `b11628c98b573e80fb8a8d7a62f782e7c1daac59ea7c2e9ffce6c546b8da5655` | `5efb5b36049f46ed2b7153cf3a3f5b96930f1ce6ad0929b80dfb8e9202b86826` |
| [`nt_gen_1.CLEAN.lean`](nt_gen_1.CLEAN.lean) / [`nt_gen_1.CLEAN.out.txt`](nt_gen_1.CLEAN.out.txt) | `NT.nt_gen_1`: Dirichlet-\(L\) DVP for \(\chi^2\ne1\) | `80c8e74216d575b77284fce1c0fd5d85e48f502aa575421c1732ce725b02f818` | `4a8606ffa1301424396e0c2d296990751de64de96a5439525d5fec3e32ca3a7c` |
| [`nt_gen_2.CLEAN.lean`](nt_gen_2.CLEAN.lean) / [`nt_gen_2.CLEAN.out.txt`](nt_gen_2.CLEAN.out.txt) | `NT.nt_gen_2`: infinitely many strip zeros for primitive non-principal \(\chi\) | `c2a153054650838a4dffed10cd9939278f41a95ece1cb701e4c2cd3b3ec1677c` | `67fb11aa7e11d973c0c6b924999ccf7a3364ba77b78f16ff27efe2ac001839e2` |
| [`nt_gen_3.CLEAN.lean`](nt_gen_3.CLEAN.lean) / [`nt_gen_3.CLEAN.out.txt`](nt_gen_3.CLEAN.out.txt) | `NT.nt_gen_3`: distinct right-half Dirichlet-\(L\) zero count \(O(T\log T)\) | `dcbffa2833458f1e49ecfc6dddfa4122f4cd8f3f7cecb8aefc9796baf3b787f7` | `1bb2b6714fe28451d8f73c47eff40861b88ad8270452cab10ebe086c596b6ee1` |
| [`kk_box910cover.CLEAN.lean`](kk_box910cover.CLEAN.lean) / [`kk_r11.lean.out`](kk_r11.lean.out) | `KK.core_zero_free_910_75`: \(\sigma\ge0.9,\ 0\le t\le1.4\) | `0a91e951cebb7d7ec1a23d51f426ab7026288706ae1e20f9753ce16aa3666ccc` | `253ed80ff0eed73e80def8cf4447c13d1053ee4bd3d44cc91f7a3f3dfa21a4b4` |
| [`kk_hyp1explicit.CLEAN.lean`](kk_hyp1explicit.CLEAN.lean) / [`kk_r15.lean.out`](kk_r15.lean.out) | `KK.zetaHyp1_explicit`: explicit log-derivative bound | `f46d3c915b533b7ca7ec5c450aa28fbb3c8bd662861e9cfb9651748e03113532` | `9c726da2ed8a87308662f7d5a85e2d8e7ef461208655fd528998919a2c7e73f7` |

### Source distinctions reviewers should not miss

- `rc_shotE2_T2.CLEAN.lean:1338` proves an **open** \(\sigma>1/2\) strip, not the critical-line boundary itself.
- `rc_em4.CLEAN.lean:966` is a reusable universal criterion; **not** the separately assembled \(t\le17/5\) claim. See the full exact rational derivation in the audit.
- `rc_bg_7.CLEAN.lean:1324` accepts the *hypothesis* `H0 : CERT4 ...`; checking that theorem is **not** checking `H0`.
- `nt_gen_1` excludes characters with \(\chi^2=1\). `nt_gen_2` requires primitivity; `nt_gen_3` counts only the right half and distinct zeros.
- The archived checker result is a **reported** kernel output, not an independent cold build performed by this audit.

### Further checked sources inventoried in the archive, not copied in this packet

`rc_shot1_T096.CLEAN.lean`, `rc_em2.CLEAN.lean`, `rc_e2.CLEAN.lean`, `rc_fold2.CLEAN.lean`, `rc_fold1.CLEAN.lean`, `rc_trig.CLEAN.lean`, `rc_log.CLEAN.lean`, `rc_log57.CLEAN.lean`, `rc_glue.CLEAN.lean`, `rc_glue14.CLEAN.lean`, `kk_fold12.CLEAN.lean`, `kk_fold13.CLEAN.lean`, `nt_Lgrowth.CLEAN.lean`, `nt_l341.CLEAN.lean`, `nt_gamma.CLEAN.lean`, `nt_exp_linear.CLEAN.lean`. They remain traceable through the frozen ZIP SHA and theorem names, with evidence grades in the RH-L08 audit/ledger.

**No RH proof is claimed. No private repository visibility was changed.**
