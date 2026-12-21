# RH-L09 — Deep mathematical mine of the 05:57:33 UTC drop

**Jared Wilder · 27 October 2026 · PRIVATE research manuscript and source audit**  
**New archive:** `session-export-28ead096-20261027-055733.zip`, SHA-256 `a302ba1e577278941f39c2db04c8cae698f3c1ec52debc286c53ecbb533b46cc`.  
**Prior archive (RH-L08):** `session-export-28ead096-20261027-023526.zip`, SHA-256 `13220a69585a96d90973fedf1d5264b5ef5139b146d33794551f49455173e917`.  
**Proof packet:** [seven archived source/receipt pairs](proof-packets/2026-10-27-l09/README.md).

**The release headline is not “RH proved.” It is more concrete:** a recorded standard-axiom Lean proof of Hardy's infinitely-many-critical-line-zeros theorem, a stronger fully compiled rectangle including the critical line, an explicit effective classical zero-free constant, and two broader Dirichlet-L-function theorems. A 14-high arithmetic certificate is under active construction but **is not a closed theorem**.

## Entire-source census (not merely cherry-picked headline proofs)

The new export's `fabric/` scratchpad contains **1,745 indexed files** (recursive filename scan), including **412 `*.CLEAN.lean` files**: **360** at the root and **52** in archived `v1/`. Every one of those 412 source variants has a frozen SHA-256 entry in [the complete source manifest](proof-packets/2026-10-27-l09/ALL-ARCHIVED-CLEAN-SOURCES.sha256). These are source artifacts, often incorporating prior lemmas or proving small generated boxes; 412 is **not** a count of distinct new mathematical theorems or independently verified proof builds. The seven most significant claims have exact source-plus-checker-report pairs preserved [here](proof-packets/2026-10-27-l09/README.md).

## Evidence rules

- **K-R:** exact Lean source accompanied by a CLEAN output with `#print axioms` and only `propext`, `Classical.choice`, `Quot.sound`; source/receipt independently preserved in this private repo.
- **K-L:** `.CLEAN.lean` source present in the new ZIP, but a corresponding fresh full output receipt not yet established in this audit. Treat source-name status as an assertion until replayed.
- **D:** transparent mathematical consequence from K-graded ingredients, not itself compiled as a composite Lean theorem.
- **U:** attempted source, numerical scan, logical conditional, BUSY result, or missing final proof.
- **M0 / F?:** historical mathematics is already known / the particular *formal proof development* may be novel pending priority research. A formal proof of an old theorem can still be a meaningful achievement.

Original checker receipts reviewed here; **a separate cold Lean build has not been run** in this environment. Authorship credit: Jared Wilder; no public release.

## Pass I — the earlier drop still yields new mathematics

### A tighter exact low-strip boundary: 3.412 rather than 3.400

L08 obtained the fourth-order, all-\(N\), kernel-checked Euler–Maclaurin certificate and deduced the rational criterion
\[
\left|s(s+1)(s-1)\right|<\frac{60(\sigma+3)}{\sigma+4}
\]
for \(N=1\), \(\sigma=\Re(s)>0\), \(s\ne1\). L08 proved the criterion on \(\frac12\le\sigma<1,\ |t|\le17/5=3.4\).

**New calculation:** for \(u=t^2\), define
\[
Q(\sigma,u)=\frac{(\sigma+4)}{60(\sigma+3)}
  \sqrt{(\sigma^2+u)((\sigma+1)^2+u)((\sigma-1)^2+u)}.
\]
Its logarithmic \(\sigma\)-derivative is
\[
\frac{\sigma}{\sigma^2+u}
+\frac{\sigma+1}{(\sigma+1)^2+u}
+\frac{\sigma-1}{(\sigma-1)^2+u}
-\frac{1}{(\sigma+3)(\sigma+4)}.
\]
For \(1/2\le\sigma\le1\) and \((17/5)^2\le u\le(853/250)^2<12\), this is at least
\[
\frac1{26}+\frac3{32}-\frac{25}{578}-\frac4{63}>0.
\]
Therefore \(Q(\sigma,u)\le Q(1,u)\). All three squared factors also increase in \(u\). At \(u=(853/250)^2=727609/62500\), the endpoint test reduces to
\[
2304-u(u+1)(u+4)=
\frac{481951999359971}{244140625000000}>0.
\]
Thus \(Q(\sigma,u)<1\) on the added band \(3.4\le |t|\le 853/250\). Together with L08's exact two-slab lower band:
\[
\boxed{\tfrac12\le\Re(s)<1,\quad |\Im(s)|\le\tfrac{853}{250}
\implies\zeta(s)\ne0.}
\]
This proof is mathematically explicit and needs **no trigonometric-box computation**. **Grade D**: composite Lean compilation is outstanding. The near-limiting value for this specific \(N=1\) criterion at \(\sigma=1\) solves \(u(u+1)(u+4)=2304\); do not confuse optimization of one sufficient condition with an actual zeta zero.

## Pass II — genuine new unconditional Lean receipts

### 1. Hardy's 1914 theorem: infinitely many zeros exactly on the critical line

`hy_Hardy.CLEAN.lean:2489` proves:
```lean
theorem hy_full_shot_5 :
  Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_limitC hy_hardy_limit_input
```
The exact [source](proof-packets/2026-10-27-l09/hy_Hardy.CLEAN.lean) and [checker report](proof-packets/2026-10-27-l09/hy_Hardy.CLEAN.out) say **CLEAN** with exactly three standard Lean axioms. This is the much stronger critical-line statement compared with L08's infinitely-many-zeros-*somewhere-in-the-strip* result. It is **Hardy's established classical theorem**, not an RH proof; proof formalization priority **F?**, not “first in Lean” asserted.

This is not one opaque last-line invocation. The source proves the analytic bridge: a Mellin representation for a theta strip kernel (`hyH_mellin`); Fourier inversion of the completed xi function (`hy_inversion`, separately [archived](proof-packets/2026-10-27-l09/hy_Inversion.CLEAN.lean)); analytic continuation to a vertical strip (`hyR_eq_K`); differentiation under the integral and conversion of moments to derivatives (`hy_moment_eq`); boundary derivative estimates near \(\alpha\uparrow\pi/4\) (`hyT_lim`); and **explicit alternating nonzero limits**:
\[
\lim_{\alpha\uparrow\pi/4}\int_0^\infty t^{2n}\cosh(\alpha t)\,\Xi(t)\,dt
=(-1)^{n+1}\frac{2\pi\cos(\pi/8)}{4^n}.
\]
The alternating limit supplies Hardy's sign-change/infinite-zero contradiction.

**Critical scientific correction recorded in `hy_LOG.md`:** the initial version used \((t^2+1/4)\cosh(\alpha t)\Xi(t)\), with moments numerically tending to **zero**, not alternating nonzero constants. The team diagnosed the bad weighting and rebuilt the *plain-\(\cosh\)* moment route before its unconditional final CLEAN receipt. The earlier false `HardyLimitInput` must not be promoted as true.

### 2. A full inclusive \(|t|\le277/100\) rectangle

`kk_low277.CLEAN.lean:1295` proves the literal:
\[
\boxed{\frac12\le\Re(s)<1,\quad |\Im(s)|\le\frac{277}{100}
\Longrightarrow \zeta(s)\ne0.}
\]
The standalone `zeta_ne_zero_low_277` has recorded CLEAN standard-axiom evidence in [`kk_r18.lean.out`](proof-packets/2026-10-27-l09/kk_r18.lean.out). Unlike L08's 3.412 **derived** rectangle, this is a **direct kernel-accepted theorem**, including the critical-line edge and both signs of \(t\).

Its core is a second-order Euler–Maclaurin identity, valid for \(\sigma>0\), whose error obeys
\[
\left|\zeta(s)-\left(\frac12+\frac1{s-1}+\frac{s}{12}\right)\right|
\le\frac{|s(s+1)|}{12(\sigma+1)}.
\]
The main term factors exactly as \((s+2)(s+3)/(12(s-1))\). A fully checked degree-5 polynomial inequality `P277` on \(x=\sigma-\tfrac12\in[0,\tfrac12]\) and \(u=t^2\in[0,76729/10000]\) establishes the strict separation. The source and receipt show actual proof steps, not finite sample evaluation.

### 3. An explicit de la Vallée-Poussin constant, all large heights

`kk_dvpexplicit.CLEAN.lean:2754`, with [`kk_r16.lean.out`](proof-packets/2026-10-27-l09/kk_r16.lean.out), proves:
\[
\forall\sigma,t\in\mathbb R,\quad |t|\ge2,\quad
\sigma>1-\frac{1}{30{,}000{,}000\log|t|}
\Longrightarrow\zeta(\sigma+it)\ne0.
\]
The `zetaHyp1_explicit`, `zetaHyp3_explicit`, `zeta_zero_free_region_explicit` chain tracks constants through the classical 3–4–1/logarithmic-derivative argument. This **upgrades the earlier merely existential \(c>0\)**. It is effective and auditable, but the constant is tiny and **not a best-known zero-free numerical record**.

### 4. Dirichlet-\(L\) transfer becomes all-character

`nt_gen_1_all.CLEAN.lean:2794` proves the existence of a de la Vallée-Poussin \(c_\chi>0\) for **every nontrivial Dirichlet character \(\chi\ne1\)**, with \(|t|\ge2\), including the previously missing \(\chi^2=1\) case. `nt_gen_1_real` handles the quadratic branch; `nt_gen_1` handles the other. Standard-axiom [receipt](proof-packets/2026-10-27-l09/nt_gen_1_all.CLEAN.out.txt). **No uniform \(c\) across all moduli is asserted by this theorem.**

### 5. A uniform \(L\)-function distinct-zero count

`nt_gen_3_full.CLEAN.lean` contains two different claims, with a joint CLEAN [receipt](proof-packets/2026-10-27-l09/nt_gen_3_full.CLEAN.out.txt).

1. `nt_gen_3_unif`: for **every** \(\chi\ne1\) mod \(N\), \(T\ge2\), at most \(750T\log(NT)\) **distinct** zeros in \(1/2\le\Re(s)<1,\ 0<\Im(s)\le T\).
2. `nt_gen_3_full`: for **primitive** \(\chi\ne1\), at most \(1500T\log(NT)\) distinct zeros in \(0<\Re(s)<1,\ 0<\Im(s)\le T\).

Do not repeat the stale source **docstring** “700”; the actual kernel theorem statement says **750**. The results bound `Set.ncard`, **not zeros counted with analytic multiplicity**. They are explicit, fully quantified formalizations of classical zero-counting phenomena, with formal originality pending comparison.

## Pass III — the 14-high proof graph, audited rather than promoted

The archived `rc_glue14.CLEAN.lean` has a legitimate CLEAN checker report, but its top theorem `rc_glue_14` requires **36 hypotheses `H0` through `H35`**, each asserting an entire sub-band is zero-free. It proves `H0 ∧ ... ∧ H35 ⇒` global height 14. It does **not** prove those `H` premises.

A source-level census of `fabric/v1/` in the new export gives:

| Layer | Exact state at this evidence freeze |
|---|---|
| Proposed sub-bands | 36, tiling heights 0 through 14 (half-unit bands, finer subdivisions near 13–14). |
| Saved CLEAN-labelled band-glue source files | **34**: `rc_bg_0` through `rc_bg_33`. None for indices **34,35**. Each saved band theorem takes `CERT4` premises as *hypotheses*. |
| `CERT4` premises counted in these 34 bands | **73** |
| Saved CLEAN-labelled individual `rcbox_i_j` source theorems | **53** (includes one `35_3` box outside the first 34 bands) |
| Antecedents missing from the 34-band plan | **21**: band4 boxes1–5; band5 box0; bands27–30 box0 each; band31 boxes0–1; band32 boxes0–2; band33 boxes0–5. |
| Highest contiguous set of box-labelled proofs above the old analytic floor | **25** `rcbox` declarations for bands **6–26** (heights 3 through 13.1), with corresponding **21** conditional `rcband` lemmas. Source filenames carry CLEAN, but not every original independent checker receipt was preserved beside `v1/`. |
| Missing height-14 close | All undischarged `CERT4` premises, missing band glues34/35, and a final **unconditional** Lean composition; the name `rc_glue_14` alone changes none of this. |

**New structurally promising consequence (D/U):** L08's analytically proved rectangle, strengthened above to \(|t|\le3.412\), overlaps band6, which begins at height3. If all 25 `v1` box sources for bands6–26 replay against the pinned checker environment, the recorded conditional band proofs supply a route to a continuous zero-free rectangle through **height 13.1**, using reflection to cover negative heights. *No single checker-accepted height-13.1 theorem appears in this freeze.* This is a precise join target, not a sealed headline.

A second sharding lane `dm_kk_a90_T6_c0..c101` contains **101/102** saved CLEAN files on the right-edge region \(\sigma\ge0.9\), \(|t|\le6\). **Cell46** is missing: it covers \(123/32\le|t|\le63/16\). The route remains unglued and cannot be presented as a global right-edge theorem. Earlier `dm_T110` and `dm_T120` are also partially checked, not complete rectangular unions.

The numerical `rc_scan5.py` suggests \(N=3\) through ~13.18 and larger \(N\) toward ~14.13; these floating-point scans are **route-finding**, not proofs. Height 14 is below the known first nontrivial zero, so it is not mathematically a new zero-free record; **the fully formal arithmetic method is the valuable deliverable**.

## Pass IV — historical novelty with active 2026 comparators

| Claim | Historical math | Candidate contribution of this archive | Appropriate public/private language |
|---|---|---|---|
| Infinitely many critical-line zeros | Hardy, 1914 | An extensive direct Lean4/Mathlib construction of the analytic Fourier/theta-moment proof and explicit standard-axiom checker receipt | **Recorded formalization of Hardy's theorem**; not “new critical-line math” or “first formalization” without priority confirmation. |
| Zero-free heights 2.77 and analytically 3.412 | Elementary consequence of stronger established zero-free information / known first-zero theory | Exact reproducible all-real-rectangle certificate construction and formal error accounting | **Formal-method advance**, not the largest known zero-free height. |
| Explicit DVP \(1/30{,}000{,}000\) | Classical 1896 theorem, vastly better bounds known | An unconditional self-contained **explicit** Lean constant with checked constants trail | **Newly completed explicit formal proof in this archive**, not a new best constant. |
| All-character DVP and \(L\)-zero counts | Classical \(L\)-function theory | Formal transfer, closing quadratic-character gap, explicit distinct-count inequalities | **Formalization candidate**; check against Mathlib, OpenAI and other formal archives for priority. |
| Height-14 boxes and glue | Classical finite zero-free window | Modular certificates and automatic proof graph, partly closed | **Ongoing** until all antecedents and top composition are accepted. |

**Important present-day comparator:** OpenAI's October 2026 Lean project states the much stronger, global zero-free half-plane \(\Re(s)>7/8\) for zeta and all Dirichlet \(L\)-functions: https://github.com/openai/math/blob/main/lean/docs/003.md and https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/DirichletL/Nonvanishing. Separately Alpöge–Furman's 2026 critical-line proportions result reports Lean formalization: https://arxiv.org/abs/2608.13637. These establish historical/formal competition but do not duplicate the *same* derivation or certificate interface by identity. The first-Lean priority of this archive's Hardy route remains **unsettled** after targeted searches.

## Pass V — the next exact mathematical gates

1. **Replay the five headline source/receipt pairs independently** with pinned Lean and Mathlib; preserve source hashes and CLI output. Count a fresh independent build separately from the archived `CLEAN` report.
2. **Seal the grade-D height \(853/250\) claim in Lean** using the explicit monotonicity lemma and exact positive integer margin above.
3. **Build `rcband_i` as unconditional declarations for all \(i=6,\ldots,26\)** from the archived `rcbox_i_j` proofs, identifying missing receipts. Compose with the \(853/250\) rectangle to get a **single exact \(13.1\)-height theorem** before expanding to14.
4. **Repair 21 missing individual `CERT4` proofs**, then develop bands34/35, only then apply `rc_glue_14`.
5. Close the **`dm_kk_a90_T6_c46` shard** before claiming the right-edge 6-cover.
6. For the Hardy campaign, assemble a minimal standalone pinned project and seek an **external independent mathematical/formal review** specifically of the Fourier identity, theta-boundary estimates and final theorem type.

**Bottom line:** There is a genuine leap between RH-L08 and RH-L09: Hardy on the critical line is now recorded CLEAN; the inclusive low rectangle rises to2.77 directly in Lean; the effective DVP constant and all-character \(L\)-transfer are explicit/fully formal; and an auditable unfinished certificate tree approaches the first nontrivial zero. **RH itself remains unproved in the supplied evidence.**