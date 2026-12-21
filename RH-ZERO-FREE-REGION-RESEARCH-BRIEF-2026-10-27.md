# A classical zero-free region, independently rebuilt in Lean

**Research program:** Riemann Hypothesis and analytic number theory  
**Research author/credit:** Jared Wilder  
**Research state:** Private working draft · 27 October 2026  
**Proof state:** Accepted by the recorded Lean checker with standard axioms; isolated rerun/pinned manifest pending  
**Distinction:** An independent formal proof of *classical* mathematics—not a proof of RH or a claim to invent de la Vallée-Poussin's theorem.

---

## The result

The Riemann zeta function has no zeros in a logarithmically narrowing region to the right of the line `Re(s)=1`, at **every height above 2**. More precisely, the archived Lean program establishes

\[
\boxed{\displaystyle
\exists\,c>0\quad\forall\,t,\sigma\in\mathbb R:\quad
|t|\ge2\ \land\ \sigma>1-\frac{c}{\log|t|}
\ \Longrightarrow\ \zeta(\sigma+it)\ne0.}
\]

This is the classical de la Vallée-Poussin zero-free region in its high-height form. The theorem is **unconditional**: the positive constant exists within the proof, and no unproved `LandauLemma`, `ZetaHyp3`, or `ZetaHyp3b` is carried into its signature.

> **Why this matters:** The result is not a numerical plot or a finite computation. It is a full symbolic proof over an **unbounded continuum** of complex inputs, built from general complex analysis and verified against Lean's kernel in the recorded run. The mathematical statement itself has been known since the nineteenth century; the research achievement here is the self-contained formal derivation and its reusable machinery.

### The Lean statement

```lean
theorem zeta_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ,
      2 ≤ |t| →
      1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 zetaHyp3_proof zetaHyp3b_proof
```

The complete source and evidence have been frozen in the [private proof packet](proof-packets/2026-10-27-dvp/).

## How it was assembled

| Mathematical blade | Exact work completed | Why it exists |
|---|---|---|
| **Analytic continuation** | Pole-corrected entire function `gz(s)=(s−1)ζ(s)`, extended at `s=1`, with proved derivative and logarithmic-derivative identities | Moves the argument from a meromorphic function to one amenable to whole-disk bounds |
| **Quantitative Euler-product positivity** | `((σ−1)/σ)³ ≤ |ζ(σ+it)|⁴|ζ(σ+2it)|` for every `σ>1` | Converts 3–4–1 trigonometric positivity into an explicit zeta-product bound |
| **Weierstrass disk factorization** | Every zero in an inner closed disk can be divided out into a finite list, leaving an entire factor that has no zeros there | Makes the influence of zeros on a logarithmic derivative explicit |
| **Landau–Borel–Carathéodory bound** | `landau_entire` estimates `−Re(f'/f)` in terms of disk growth, with the negative contribution `−Re(1/(z−ρ))` from each chosen zero | Supplies the hard local analytic inequality used in the classical 3–4–1 contradiction |
| **Zeta disk specialization** | `|ζ(3/2+iγ)|≥1/(81|γ|)` and `|gz(w)|≤3200|γ|²|gz(3/2+iγ)|` on a radius-`6/5` disk, `|γ|≥2` | Converts the general complex-analysis inequality into a controlled zeta estimate |
| **Final zero exclusion** | Unconditional proofs of `ZetaHyp3` and `ZetaHyp3b`, then the theorem above | Closes precisely the two assumptions previously left unresolved in the team's conditional proof |

The generic `landau_entire` theorem is especially reusable: unlike a zeta-specific workaround, it applies to a broad class of entire functions satisfying a disk growth bound and a geometric condition on nearby zeros.

## Evidence locker

The decisive original response in the session export is:

```text
CLEAN
f.lean:1507:0: info: 'landau_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1508:0: info: 'zetaHyp1_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1509:0: info: 'zetaHyp3b_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1510:0: info: 'zetaHyp3_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
f.lean:1511:0: info: 'zeta_zero_free_region' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's standard classical foundations, not an assumed RH or an assumed zero-free region. The scan of the frozen source found no explicit `sorry`, `admit`, `native_decide`, or user-defined `axiom`.

There is one **important reproducibility caveat**: the archived `ZetaZeroFreeRegion_DVP.out.txt` was overwritten by later busy-server retries. The successful response above survives **in the exported original session transcript**. This packet preserves that exact response and the complete source; a clean, newly generated, pinned-toolchain receipt remains the next verification job. It is not honest to label the overwritten `.out.txt` as successful.

- Source: [`ZetaZeroFreeRegion_DVP.CLEAN.lean`](proof-packets/2026-10-27-dvp/ZetaZeroFreeRegion_DVP.CLEAN.lean)
- Evidence/provenance: [`CHECKER-RECEIPT-AND-PROVENANCE.md`](proof-packets/2026-10-27-dvp/CHECKER-RECEIPT-AND-PROVENANCE.md)
- Full scope and novelty ledger: [`RH-NOVELTY-LEDGER-2026-10-27.md`](RH-NOVELTY-LEDGER-2026-10-27.md#i-rh-l05--a-deep-proof-level-re-excavation-changes-the-main-result)

## What is novel—and what is already known

The de la Vallée-Poussin zero-free theorem dates to the 1890s. There is also a [Prove2Me theorem marked **Proved** in September 2026](https://prove2.me/theorems/8b4403df-a14e-498e-b159-82438056499f) for the large-height region, with a differently parameterized statement (`∃c,T>0`). Its public page displays a `sorry` challenge template, so the underlying accepted solution would be needed to compare proof dependencies in detail.

The distinctive achievements here are the **independent Lean derivation**, the generic factorization/log-derivative lemmas and the quantitative zeta-disk bridge. A first-formalization or stronger-record-bound claim is **not** being made. Other contemporary formal work, including OpenAI's reported `Re(s)>7/8` result, reaches a mathematically stronger fixed half-plane via different arguments; that does not diminish the value of an independent, inspectable formal derivation.

## Three questions for an external mathematician or formalizer

1. **Does the entire source rerun clean on a pinned Lean/Mathlib revision?** Run it unchanged; record exit status, all five `#print axioms` outputs and the source SHA-256.
2. **Which generic lemmas belong upstream?** Compare `factor_exists`, `landau_factored`, and `landau_entire` to existing Mathlib and Prove2Me interfaces, then extract reusable, namespaced modules.
3. **Can the remaining bounded-height interval be joined?** The theorem currently assumes `|t|≥2`; a separate compactness/low-height argument could yield an all-height version. That bridge is a new task, not contained in this theorem.

---

**Research status:** The Riemann Hypothesis remains open. This proof concerns a classical **zero-free region near the line `Re(s)=1`**; it does not exclude every possible off-critical-line zero in `1/2<Re(s)<1`. This repository remains private. No publication or distribution is authorized by this brief.
