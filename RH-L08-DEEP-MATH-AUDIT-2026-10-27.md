# RH-L08 — The fourth-order bridge and the zero-counting frontier

**Research owner:** Jared Wilder  
**Evidence freeze:** 2026-10-27 UTC · `session-export-28ead096-20261027-023526.zip`  
**Archive SHA-256:** `13220a69585a96d90973fedf1d5264b5ef5139b146d33794551f49455173e917`  
**Scope:** The new RH session export only, compared against RH-L07. **PRIVATE research; not a public release.**  
**Compiler status:** The archive's recorded CLEAN receipts were inspected with their original sources. This audit did **not** rerun Lean in an independent pinned toolchain. Recorded checker axioms are `[propext, Classical.choice, Quot.sound]` for the key theorems below; the new height-\(17/5\) consequence is an exact pen derivation and still awaits its *own* Lean assembly.

> **The mathematical story:** a recorded Lean proof now covers the entire *open* upper-right half-strip through imaginary height 2; the newly certified fourth-order remainder provides a short, box-free analytic argument through height \(17/5\), this time **including** the critical-line boundary. Independently, the export establishes a classical zero-counting upper bound, infinitely many strip zeros, and three significant Dirichlet-\(L\) transfers. The height-14 numerical plan is not yet a theorem.

## 1. Three genuinely different frontier levels

| Frontier | Exact theorem/domain | Evidence | What it says |
|---|---|---|---|
| **Recorded Lean proof** | \(1/2<\sigma<1,\ 0<t\le2\Rightarrow\zeta(\sigma+it)\ne0\) | `EM.rc_full_shot_2`; `rc_shotE2_T2.CLEAN.lean` + `rc_shotE2.lean.out` | Nine exact rational boxes and seven certified trig chains. The hypothesis is **strict** at \(\sigma=1/2\). Conjugation gives \(t<0\) analytically, not as the literal theorem statement. |
| **New analytic corollary, Lean composition pending** | \(1/2\le\sigma<1,\ |t|\le17/5\Rightarrow\zeta(\sigma+it)\ne0\) | `EM.zeta_ne_zero_EM4` (recorded CLEAN) plus the rational proof below | No trig boxes; includes \(\sigma=1/2\). Do **not** label this assembled corollary CLEAN until compiled. |
| **Numerical certificate target, not sealed** | Fourth-order scans suggest heights \(13.18\) (N=3), \(13.87\) (N=4), \(14.09\) (N=6), \(14.13\) (N=10) | `rc_scan5.py`, `rc_LOG.md`; generated box/shot files | A *plan for certifying* 14, **not** a proven zero-free rectangle. Timeouts, queue saturation, and undischarged `CERT4` premises remain. |

The older RH-L07 height \(27/50=0.54\) is still independently Lean-checked and includes \(\sigma=1/2\). The new height-2 theorem has the strictly open \(\sigma\)-boundary; do not silently replace one theorem's hypotheses with another's.

## 2. The key source theorem: a nonnegative fourth-order kernel

Let \(s=\sigma+it\), \(\sigma>0\), \(s\ne1\), and \(N\ge1\). The archive's theorem `EM.zeta_ne_zero_EM4` establishes the exact sufficient test
\[
\left|\sum_{n=1}^N n^{-s}-\frac{N^{-s}}2+\frac{N^{1-s}}{s-1}
 +\frac{sN^{-s-1}}{12}\right|
>
\frac{|s(s+1)(s+2)(s+3)|}{720}
\left(N^{-\sigma-4}+\frac{N^{-\sigma-3}}{\sigma+3}\right)
\Longrightarrow\zeta(s)\ne0.
\]
Source: `rc_em4.CLEAN.lean:966–985`; receipt `rc_em4.lean.out` is **CLEAN**, with only standard axioms. The underlying `emF_integral` and `emF_tail_bound` are *proved lemmas*, not assumed bounds. The cell-integral bump kernel is \(v^2(1-v)^2/24\ge0\), with integral \(1/720\). That is why the fourth-order estimate has a clean constant and a rapidly decaying, absolutely summable tail.

**Origin/novelty boundary:** Euler–Maclaurin is classical (see [NIST DLMF 25.2(iii)](https://dlmf.nist.gov/25.2.iii)). The candidate contribution is the explicit formally checked implementation with a computational certificate interface, not invention of Euler–Maclaurin theory.

### A new analytic rectangle via \(N=1\): height \(10/3\)

For \(N=1\), the corrected main term factors:
\[
M_1(s)=1-\frac12+\frac1{s-1}+\frac{s}{12}
      =\frac{(s+2)(s+3)}{12(s-1)}.
\]
The theorem's error bound becomes
\[
E_1(s)=\frac{|s(s+1)(s+2)(s+3)|}{720}
       \left(1+\frac1{\sigma+3}\right).
\]
Since \(\sigma\ge1/2\) implies \(s\ne1\), \(s+2\ne0\), \(s+3\ne0\), cancellation of positive norms shows that \(E_1<|M_1|\) is **equivalent** to
\[
\boxed{|s(s+1)(s-1)|<\frac{60(\sigma+3)}{\sigma+4}}. \tag{*}
\]
For \(1/2\le\sigma<1\) and \(|t|\le10/3\), compare **squares**, using only rational endpoints:
\[
\begin{aligned}
|s|^2&=\sigma^2+t^2\le1+100/9=109/9,\\
|s+1|^2&=(\sigma+1)^2+t^2\le4+100/9=136/9,\\
|s-1|^2&=(\sigma-1)^2+t^2\le1/4+100/9=409/36.
\end{aligned}
\]
Consequently,
\[
|s(s+1)(s-1)|^2
\le\frac{109\cdot136\cdot409}{2916}
=\frac{6\,063\,016}{2916}
<\frac{6\,350\,400}{2916}
=\left(\frac{140}{3}\right)^2.
\]
Meanwhile \((\sigma+3)/(\sigma+4)\) increases in \(\sigma\), hence
\[
\frac{60(\sigma+3)}{\sigma+4}
\ge\frac{60\cdot(7/2)}{9/2}=\frac{140}{3}.
\]
This establishes the **strict** test (*) over the whole rectangle. The recorded `zeta_ne_zero_EM4 1` then gives:
\[
\boxed{\tfrac12\le\Re(s)<1,\quad|\Im(s)|\le\tfrac{10}{3}
\quad\Longrightarrow\quad \zeta(s)\ne0.}
\]
**Grade D, not K:** The arithmetic and implication have been worked through explicitly and are mathematical consequences of a K-graded premise. The *single composed Lean theorem* has **not** been compiled in this pass. This is a high-value, short next target for the Kernel Cowboy.


### A sharper two-slab refinement: height \(17/5=3.4\)

The preceding \(10/3\) bound is a one-piece proof. An even stronger **exact** bound needs only two rational slabs in \(\sigma\), not trigonometry:

\[
\boxed{\tfrac12\le\sigma<1,\quad |t|\le\tfrac{17}{5}
\quad\Longrightarrow\quad\zeta(\sigma+it)\ne0.}
\]

Continue using (*), with its right-hand side increasing in \(\sigma\). Write \(u=t^2\le289/25\).

- **Slab A:** \(\tfrac12\le\sigma\le\tfrac{17}{20}\). Bounding the three squares with their interval endpoints yields
  \[
  |s|^2\le4913/400,\quad |s+1|^2\le5993/400,\quad |s-1|^2\le4724/400.
  \]
  Hence \(|s(s+1)(s-1)|^2\le139091608916/64000000 <(140/3)^2\).
  The final strict comparison reduces to the positive integer
  \[
  19600\cdot64000000-9\cdot139091608916=\boxed{2575519756}>0.
  \]
  Meanwhile \(\tfrac{60(\sigma+3)}{\sigma+4}\ge140/3\).

- **Slab B:** \(\tfrac{17}{20}\le\sigma<1\). Here \((\sigma-1)^2\le(3/20)^2\), yielding
  \[
  |s|^2\le5024/400,\quad |s+1|^2\le6224/400,\quad |s-1|^2\le4633/400.
  \]
  Thus \(|s(s+1)(s-1)|^2\le144871019008/64000000 <(4620/97)^2\),
  and the latter strict comparison reduces to
  \[
  4620^2\cdot64000000-97^2\cdot144871019008
  =\boxed{2950182153728}>0.
  \]
  The right-hand side of (*) is at least \(60(77/20)/(97/20)=4620/97\).

Both finite calculations are **integer inequalities**. The \(N=1\) instance of the archived K-graded `EM.zeta_ne_zero_EM4` therefore applies at every point of both closed real slabs (except the excluded \(s=1\)). **Grade D:** this refinement is a rigorous analytic result, not a newly CLEAN compiled Lean theorem. It **supersedes the 10/3 one-piece bound** while leaving the latter as an elementary alternative. Next Lean target: exactly **two rational `nlinarith` slabs**.

### Optional symmetry consequence, also not separately assembled in Lean

Given the previously archived functional equation and conjugation symmetries, the sharpened height-\(17/5\) analytically derived half-strip rectangle implies **all** \(0<\sigma<1\) are zero-free for \(|t|\le17/5\). Reflection maps a hypothetical left-half zero \(\sigma<1/2\) to a right-half zero \(1-\sigma>1/2\). This is a deduction from the height-\(17/5\) analytic claim, **not** a recorded newly compiled all-strip theorem.

## 3. The new unconditional *recorded Lean* theorems

| File/receipt pair | Exact mathematical conclusion | Status and honest significance |
|---|---|---|
| `rc_shot1_T096.CLEAN.lean` / `rc_shot1.lean.out` | \(1/2<\sigma<1,\ 0<t\le24/25\), no zeta zeros | CLEAN, 39 boxes, intermediate height later subsumed by height 2. |
| `rc_em2.CLEAN.lean` / `rc_em2.lean.out` | General-\(N\) second-order corrected finite-sum criterion, error \(\frac{|s(s+1)|}{12}(N^{-\sigma-2}+N^{-\sigma-1}/(\sigma+1))\) | CLEAN; reusable theorem, not itself a fixed rectangle. |
| `rc_e2.CLEAN.lean` / `rc_e2.lean.out` | Computable N=2 cosine/sine square criterion `CE2` implies zeta nonvanishing | CLEAN; powers the nine-box proof. |
| `rc_shotE2_T2.CLEAN.lean` / `rc_shotE2.lean.out` | Full open half-strip \(0<t\le2\) | CLEAN; the strongest *directly compiled* full-width rectangle in this export. |
| `rc_gn.CLEAN.lean` / `rc_gn.lean.out` | General-\(N\) projection lower bounds, rational-box criterion and log enclosures | CLEAN; transfers interval verification beyond N=2. |
| `rc_em4.CLEAN.lean` / `rc_em4.lean.out` | Fourth-order finite-sum criterion using positive bump kernel | CLEAN; strongest foundational certificate in this drop. |
| `rc_bg_7.CLEAN.lean` / `rc_bg_7.lean.out` | Generic `zeta_ne_zero_projN4` projection test and `rcband_7` **provided a `CERT4` premise** | CLEAN **conditional interface**. **No certified 7/2-to-4 band** follows until the `CERT4` premise is discharged. |
| `rc_fold2.CLEAN.lean` / `rc_fold2.lean.out` | RH iff all \(1/2<\sigma<1,\ t>2\) are zero-free | CLEAN equivalence, **not RH**. |
| `kk_fold13.CLEAN.lean` / `kk_r13.lean.out` | RH iff the remaining core lies \(t>2\) and **left** of a classical DVP boundary \(\sigma\le1-c/\log t\), for some \(c>0\) | CLEAN equivalence and formal reduction; the interior remains open. |
| `kk_box910cover.CLEAN.lean` / `kk_r11.lean.out` | \(9/10\le\sigma<1,\ 0\le t\le7/5\), zeta nonzero | CLEAN; right-edge carve improved from 1.10 to **1.40** (positive t; symmetry supplies negative t). |
| `kk_hyp1explicit.CLEAN.lean` / `kk_r15.lean.out` | Explicit upper bound on \(-\zeta'(\sigma)/\zeta(\sigma)\) for \(1<\sigma\le2\) using constant \(1760(\log40+1)\) | CLEAN; a quantitative input, **not** the explicit DVP constant \(c=1/30000000\), whose `kk_r16.lean.out` was queue-busy. |

The archive also contains recorded CLEAN **trigonometric chain bounds** (`rc_trig`), high-precision **logarithm intervals** for 3/5/7 (`rc_log`, `rc_log57`), and the interval **glue lemmas** (`rc_glue`, `rc_glue14`). Their significance is that they make rigorous exact-interval proofs composable; a glue theorem does not validate the premises it is given.

## 4. A separate major formal mathematics gain: zeros *exist*, and can be counted

The `nt_` campaign extends beyond excluding zeros:

1. **Count bound for distinct zeta zeros.** `NT.nt_full_shot_1` proves the existence of \(C\) with \(N_z(T)\le CT\log T\) for every \(T\ge2\). Here `Nz T` is `Set.ncard` of zeros with \(0<\sigma<1,\ 0<t\le T\). Its source separately proves finiteness of those sets. **Do not read this as a multiplicity-count theorem** or an asymptotic formula. Banked: `nt_full_shot.CLEAN.lean`, `nt_full_shot.CLEAN.out.txt`.
2. **Infinitely many nontrivial zeta zeros.** `NT.nt_full_shot_2` proves `Set.Infinite {s | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}`. The proof uses a completed-\(\xi\) growth-versus-factorial argument. It does **not** show infinitely many zeros *on the critical line*. Banked: `nt_full_shot_2.CLEAN.lean`, `nt_full_shot_2.CLEAN.out.txt`.

This is substantial proof infrastructure: a constructive analytic count bound plus a global infinitude theorem, with recorded standard-axiom Lean checks. The classical statements themselves are not new discoveries. The relevant [Mathlib ZetaZeros documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/ZetaZeros.html) lists discreteness and compact-set finiteness, so the additional compiled theorems are potentially distinctive **formalizations**; comprehensive priority checking remains necessary.

## 5. Domain transfer to Dirichlet \(L\)-functions

| Lean theorem | Exact conditions and conclusion | Evidence |
|---|---|---|
| `NT.nt_gen_1` | If \(\chi^2\ne1\), there exists \(c>0\) such that \(|t|\ge2,\ \sigma>1-c/\log|t|\Rightarrow L(\chi,\sigma+it)\ne0\). **The exclusion of quadratic characters matters.** | `nt_gen_1.CLEAN.lean` + `nt_gen_1.CLEAN.out.txt`: CLEAN. |
| `NT.nt_gen_2` | For \(\chi\ne1\) **primitive**, infinitely many \(L(\chi,s)=0\) occur with \(0<\Re(s)<1\). | `nt_gen_2.CLEAN.lean` + `nt_gen_2.CLEAN.out.txt`: CLEAN. |
| `NT.nt_gen_3` | For \(\chi\ne1\), distinct \(L\)-zeros in **right half** \(1/2\le\sigma<1,\ 0<t\le T\) have \(O(T\log T)\) cardinality. Finiteness is proved inside the generic counting machinery. | `nt_gen_3.CLEAN.lean` + `nt_gen_3.CLEAN.out.txt`: CLEAN. |

The supporting `nt_Lgrowth.CLEAN.lean` gives a Hurwitz-zeta Euler–Maclaurin growth estimate for Dirichlet \(L\); `nt_l341.CLEAN.lean` develops a \(3\text{–}4\text{–}1\) logarithmic-derivative positivity argument. This is actual **theorem transfer** beyond the Riemann zeta function, not a rename. Dirichlet \(L\)-functions and their basic formal API were already developed in Mathlib; compare [Loeffler et al., *Formalizing zeta and L-functions in Lean*](https://afm.episciences.org/15328). Novelty, if established, lies in the specific larger theorems and their proof-carrying composition.

## 6. Exact boundaries of the apparent height-14 campaign

- `rc_shotB7.lean` (height 10), `rc_shotC9.lean` (height 14), generated `rc_band_*.lean` / `rc_bx_*.lean`, and the \(N=3/N=6\) box generators are **source candidates**, not evidence that these ranges have compiled.
- `rc_shotB7.lean.out` and `rc_shotE4.lean.out` are empty in the freeze; `rc_shotB8.lean.out` says **source over 96 KB**; `rc_shotE3.lean.out` says queue full; `rc_g4b.lean.out` contains proof errors. These are *not* CLEAN.
- `rc_bg_7.CLEAN.lean` proves `rcband_7 (H0 : CERT4 …)`, **conditional on H0**. The recorded axioms are standard because assumptions appear as theorem **arguments**, not because the certificate premise was discharged.
- Logarithm and trigonometry enclosures can be reused; the main remaining bottleneck is an unconditional full-domain proof of the fourth-order rational projection inequalities, with source-size/time-budget engineering.

**Next highest-value Lean task:** compile the \(N=1\) height-\(17/5\) two-slab corollary directly from `EM.zeta_ne_zero_EM4` with a tiny rational `nlinarith` proof, then `#print axioms`. **Next scaling task:** prove the `CERT4` premises in bounded shards and glue them with clean receipts. Recheck the exact source/receipt hashes rather than relying on transient work-status prose.

## 7. Novelty and scientific credit

| Result family | Historical mathematics | Plausible distinctive result of this campaign |
|---|---|---|
| Euler–Maclaurin \(N=1\) and \(N\)-term formulas | **Classical**; [DLMF 25.2](https://dlmf.nist.gov/25.2) | Source-auditable **Lean exact-error theorem**, fourth-order positivity kernel and composable rational decision test. |
| Zero-free rectangle to 2 (Lean) / \(17/5\) (derived) | Classical zero-freeness at very small heights, far below rigorous numerical verification records | Elegant **proof-compression demonstration**: continuum exclusion with small exact certificates and an even shorter analytic alternative. |
| \(N_z(T)=O(T\log T)\) and infinite zeros | Classical analytic number theory | Potential **formalized theorems** extending Mathlib's available zero-set API, subject to prior-art/code search. |
| Dirichlet \(L\) zero-free/count/infinitude | Classical | **Cross-domain formal proof transfer** with exact character hypotheses and reusable analytic framework. |
| RH reduction to \(t>2\) | Logical reformulation following the checked low rectangle | Useful **frontier localization**, **not** the remaining RH proof. |

**Bottom line:** The central achievement in this drop is **not** a numerical record or RH solved. It is a growing collection of exact, proof-carrying analytic machinery, with a genuinely interesting new two-slab rational consequence. Preserve the source, checker verdict, exact domain, and novelty grade together.

**Credit: Jared Wilder. Private archive. No external publication or disclosure.**
