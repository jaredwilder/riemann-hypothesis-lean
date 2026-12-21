# Prior-art and novelty boundary — horizontal tomography / Jensen–Littlewood bridge

**Date searched:** 2026-09-12  
**Status:** targeted search, not a certified exhaustive literature review.

## 1. Classical ingredients that are not claimed as new

### Littlewood's lemma

The rectangular identity

\[
\sum_\rho m_\rho(\beta_\rho-a)
=\frac{1}{2\pi}\{\text{boundary log/argument integrals}\}
\]

for zeros in a rectangle is classical. Modern lecture notes explicitly describe it as the rectangular analogue of Jensen's formula. Other standard formulations write the same quantity as

\[
\int_a^b N(\sigma,T)\,d\sigma.
\]

No novelty is claimed for this identity or for its usual use in zero-density estimates.

### Jensen's formula

The disc identity expressing circle-average log modulus as an integral / weighted sum of enclosed zeros is classical. The equivalent radial form

\[
J(r)=\int_0^r\frac{n(t)}t\,dt
\]

and the consequence `r J'(r)=n(r)` away from zero radii are also classical.

### Hinge / stop-loss inversion

The map

\[
H(a)=\int(x-a)_+\,d\mu(x)
\]

is the classical stop-loss / integrated-survival transform in probability and actuarial mathematics. Its derivative recovers tail probabilities, and higher integrated forms recover moments. No novelty is claimed for that transform in isolation.

## 2. What is being claimed as the research contribution of this packet

The contribution is the **recognition and exact composition inside the RH estate**:

1. the full moving-edge Littlewood functional in a finite zeta window is exactly a scaled stop-loss transform of the horizontal zero divisor;
2. therefore the boundary reader is injective in the horizontal divisor, not merely a first-moment or squared-displacement reader;
3. the Epoch-31 squared-displacement identity is one member (`p=2`) of a complete horizontal absolute-moment hierarchy;
4. the exported Lean secant/count inequalities are a formal finite-difference inverse for that transform;
5. vertically integrating the Jensen logarithmic-disc detector yields the explicit compact kernel
   \[
   K_r(x)=2(\sqrt{r^2-x^2}-|x|\arccos(|x|/r))_+;
   \]
6. the distributional identity for that kernel gives the exact bridge
   \[
   V_r(x)=2\pi(\mathcal A_rH(x)-H(x)),
   \]
   identifying the vertically integrated Jensen detector with an arcsine convexity defect of the Littlewood potential;
7. center-integration gives a clean erosion/dilation count sandwich with universal mass `pi r^2/2` per fully covered zero.

## 3. Targeted search outcome

Searches were run for combinations of:

- Littlewood lemma + arcsine + Jensen;
- Jensen formula + arcsine + convexity;
- logarithmic disc kernel + vertical integral + arccos;
- Littlewood lemma + stop-loss transform;
- squared displacement of Riemann zeros + Littlewood lemma.

The searches readily recovered the classical Littlewood and Jensen formulas and unrelated literature on stop-loss transforms and arcsine/logarithmic kernels. They did **not** surface a direct prior statement of the exact Jensen–Littlewood arcsine bridge or this RH-specific horizontal-tomography packaging.

That absence is only **plausible novelty evidence**, not proof of priority. The correct publication language is:

> “The component identities are classical; the exact synthesis and bridge were not located in a targeted search and require specialist prior-art review before any priority claim.”

## 4. Important magnitude boundary

Even if the synthesis is novel, it is a representation / detector theorem. It does not provide the new global inequality required to prove RH. Its value is that several previously separate routes now collapse to one horizontal zero-divisor geometry, making the remaining mathematical obstruction sharper and reducing duplicated work.
