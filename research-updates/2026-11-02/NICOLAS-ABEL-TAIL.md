# Nicolas margin as an Abel-tail problem — exact identity, quadratic correction, and unsealed selection

**Author / programme:** Jared Wilder RH research; new cross-route calculation and formalization target recorded 2026-11-02.  
**Status:** mathematical derivation and elementary proof; **not Lean-checked in this new module**; not a claim of RH.  
**Existing formal inputs:** [RM55c Lean](../../proof-packets/2026-10-29-night/rh-reductions/RM55c_mertens_excess.CLEAN.lean), [29 October RH proof packet](../../proof-packets/2026-10-29-night/README.md).

## Notation and domain

For real x≥3, set
\[
\theta(x)=\sum_{p\le x}\log p,\quad E(x)=\theta(x)-x,\quad
P(x)=\prod_{p\le x}\frac{p}{p-1}.
\]
Let
\[
Q(x)=\sum_{p>x}\sum_{k\ge2}\frac1{k p^k}\ge0,\qquad
w(t)=\frac{\log t+1}{t^2(\log t)^2}.
\]
The sum over p>x is over primes; integrals below start above 2 and use the natural right-continuous Chebyshev theta function. Absolute convergence of ∫_x^∞ E(t)w(t)dt follows from the standard quantitative PNT bound for E(t); a Lean formalization must explicitly import this estimate or prove convergence by another valid route. PNT *alone in the form E=o(x)* is not enough to justify that improper integral's absolute convergence.

## Lemma 1 — exact Mertens/Abel identity (analytic, with standard constant)

For x≥3,
\[
\boxed{\log P(x)-\gamma-\log\log x
=\frac{E(x)}{x\log x}-\int_x^\infty E(t)w(t)\,dt-Q(x).}
\tag{A}
\]

**Derivation.** Put \(f(t)=1/(t\log t)\). Stieltjes integration by parts (equivalently partial summation of the prime log weights) gives, at each real x≥2,
\[
\sum_{p\le x}\frac1p=\theta(x)f(x)+\int_2^x \theta(t)w(t)\,dt.
\]
Since \(\theta(t)=t+E(t)\), the contribution of t is
\[
\frac1{\log x}+\int_2^x\frac{\log t+1}{t(\log t)^2}\,dt
=\log\log x-\log\log2+\frac1{\log2}.
\]
Therefore for a constant C independent of x,
\[
\sum_{p\le x}\frac1p-\log\log x
=C-\int_x^\infty E(t)w(t)\,dt+\frac{E(x)}{x\log x}.
\]
Classical Mertens constant normalization gives
\[
\gamma=C+\sum_p\sum_{k\ge2}\frac1{kp^k}.
\]
Finally \(\log P(x)=\sum_{p\le x}\frac1p+
\sum_{p\le x,k\ge2}\frac1{kp^k}\), yielding (A). The constant identity is a necessary mathematical input, not something obtained from the bare \(O(1)\) form of Mertens 3.

## Lemma 2 — exact Nicolas gap

The Nicolas inequality \(P(x)>e^\gamma\log\theta(x)\) (where θ(x)>1) holds exactly when
\[
N(x):=\log P(x)-\gamma-\log\log\theta(x)>0.
\]
For any x≥3 with θ(x)>1, define
\[
D(x)=\frac{E(x)}{x\log x}
-\log\!\left(\frac{\log\theta(x)}{\log x}\right).
\]
Subtracting the logarithmic theta correction from (A) yields
\[
\boxed{N(x)=-\int_x^\infty E(t)w(t)\,dt-Q(x)+D(x).}
\tag{B}
\]
The leading pointwise term E(x)/(x log x) is **partly cancelled** by the log θ correction. Its residue is D(x), which is quadratic on positive excursions.

## Lemma 3 — unconditional quadratic bound (elementary proof)

Let L≥1 and δ≥0. Define
\[
d(\delta,L)=\frac{\delta}{L}-\log\left(1+\frac{\log(1+\delta)}L\right).
\]
Then
\[
\boxed{0\le d(\delta,L)\le\frac{\delta^2}{L}.}
\tag{C}
\]
**Proof of lower bound.** For δ≥0, \(\log(1+\delta)\le\delta\). For u≥0, \(\log(1+u)\le u\). Combining gives \(d\ge0\).

**Proof of upper bound.** For u≥0, \(\log(1+u)\ge u-u^2/2\). For δ≥0, \(0\le\delta-\log(1+\delta)\le\delta^2/2\). Apply the first inequality with \(u=\log(1+\delta)/L\) and bound \((\log(1+\delta))^2\le\delta^2\):
\[
d\le\frac{\delta-\log(1+\delta)}{L}
+\frac{\log^2(1+\delta)}{2L^2}
\le \frac{\delta^2}{2L}+\frac{\delta^2}{2L^2}
\le\frac{\delta^2}{L}.
\]
For x≥e and E(x)≥0, let δ=E(x)/x, L=log x; since θ(x)=x(1+δ), equation (C) gives
\[
\boxed{0\le D(x)\le\frac{E(x)^2}{x^2\log x}.}
\tag{D}
\]

## Sharpened Lemma 3b — globally valid and second-order sharp envelope

The coarse (C) can be replaced by the **stronger** inequality
\[
\boxed{0\le d(\delta,L)\le \frac{L+1}{2L^2}\,\delta^2
=\frac{\delta^2}{2L}\left(1+\frac1L\right),
\quad L\ge1,\;\delta\ge0.}
\tag{C+}
\]

**Proof, without any asymptotic hypothesis.** Write \(h=\log(1+\delta)\) and use
\(\log(1+u)\ge u-u^2/2\) for \(u\ge0\),
\(\delta-\log(1+\delta)\le\delta^2/2\), and
\(\log(1+\delta)\le\delta\). Then
\[
d(\delta,L)
\le \frac{\delta-h}{L}+\frac{h^2}{2L^2}
\le \frac{\delta^2}{2L}+\frac{\delta^2}{2L^2}.
\]
The lower bound is (C). The coefficient cannot be uniformly decreased:
\(d(0,L)=\partial_\delta d(0,L)=0\) and
\[
\partial_\delta^2d(\delta,L)
=\frac{L+\log(1+\delta)+1}
{(1+\delta)^2[L+\log(1+\delta)]^2},\quad
\partial_\delta^2 d(0,L)=\frac{L+1}{L^2}.
\]
Thus the upper coefficient is **sharp to quadratic order as \(\delta\to0^+\)** for every fixed L≥1.

At positive theta excess, this gives the improved globally valid arithmetic bound
\[
\boxed{0\le D(x)\le
\frac{E(x)^2}{2x^2\log x}
\left(1+\frac1{\log x}\right),
\quad x\ge e,\; E(x)\ge0.}
\tag{D+}
\]
For x>e and nonzero E this is **strictly stronger** than (D); at x=e the two upper constants coincide. A correspondingly *weaker* sufficient selected-tail hypothesis (hence a better attack target) is
\[
\boxed{\int_x^\infty E(t)w(t)\,dt >
\frac{E(x)^2}{2x^2\log x}
\left(1+\frac1{\log x}\right).}
\tag{E+}
\]
Together with (B) and Q(x)≥0 it still rigorously forces \(N(x)<0\).
The infinite-height selection of an x satisfying (E+) from ¬RH remains **open**.

**Lean target:** a lemma on real \(L\ge1\) and \(\delta\ge0\) proving (C+), using only real logarithm inequalities; then rewrite (D+) and the conditional implication (E+) with explicit positivity/endpoint hypotheses. This is stronger than the first-pass \(\delta^2/L\) certificate and fully independent of RH.

## Corollary — an exact sufficient conditional Nicolas failure test

At x≥e with E(x)≥0 and θ(x)>1, if
\[
\boxed{\int_x^\infty E(t)w(t)\,dt
>\frac{E(x)^2}{x^2\log x},}
\tag{E}
\]
then \(N(x)<0\), hence Nicolas' inequality fails at x (since Q(x)≥0). The sharper necessary-and-sufficient sign is the comparison of the integral against D(x)−Q(x) in (B).

**Not closed:** neither (E) nor a statement selecting such x has been deduced from ¬RH. The [archived RM55c](../../proof-packets/2026-10-29-night/rh-reductions/RM55c_mertens_excess.CLEAN.lean) establishes that ¬RH produces arbitrarily large positive theta excursions of size C x^{1/2+ε} for a suitable ε>0. But this is a **pointwise** assertion and does not control the sign of the **future** weighted tail. Replacing this missing selection by pointwise excess would be a logical gap. The existing \`MertensExcessSign\` condition is a stronger, distinct sign requirement; the new formula exposes a weaker and more intrinsic condition to investigate.

## Discrete companion — exact prime jump, not an RH proof

For consecutive theta values immediately before and at a prime p≥5, let \(\theta_-=\theta(p^-)\) and \(\theta_+=\theta_-+\log p\). On the interval between primes, P and θ are constant (so N is constant). At p,
\[
\boxed{N(p)-N(p^-)
=\log\frac{p}{p-1}
-\log\left(\frac{\log\theta_+}{\log\theta_-}\right).}
\tag{F}
\]
This follows directly from the Euler product and prime jump of θ. It is an independent exact discrete formulation of the Nicolas sign trajectory, but does not determine its global sign by itself.

## Kernel work to request

1. Seal elementary inequality (C), universally over real L≥1, δ≥0; use only standard Lean axioms.
2. Verify the prime endpoint and strict inequalities of (F).
3. Seal the Stieltjes/Abel identity with a named convergence and Mertens-constant lemma (do **not** silently infer the exact constant from Mertens 3 up-to-O(1)).
4. Seal the conditional implication (E) ⇒ ¬NicolasHolds x.
5. Treat **selection from ¬RH** as an open analytic task needing new information, not a tactic-selection failure.

**Evidence key:** (A),(B),(C),(D),(F) derived in manuscript; (E) a proved conditional algebraic implication assuming (A); the all-height selection is OPEN. No new Lean receipt is claimed.
