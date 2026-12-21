# Prime-side pointwise barrier for the tuned Weil stripper

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact sign/magnitude no-go for coefficient positivity and identification of the remaining arithmetic input. **RH remains open.**

## 1. The actual prime-side object

Let `psi` be a real compactly supported zero-side probe on `[-L,L]`, and let

\[
G(t)=\int_{\mathbb R}\psi(u+t)\psi(u)\,du
\]
be its autocorrelation. Then `G` is real, even, supported in `[-2L,2L]`, and

\[
|G(t)|\le G(0)=\|\psi\|_2^2
\tag{1}
\]
by Cauchy--Schwarz.

Tuning the probe to vertical height `Y` multiplies the correlation by `e^{-iYt}`. In the Guinand--Weil explicit formula the finite prime-power contribution therefore has the shape

\[
\boxed{
P_L(Y)
=2\sum_{n\le e^{2L}}
\frac{\Lambda(n)}{\sqrt n}
G(\log n)\cos(Y\log n).
}
\tag{2}
\]

Up to the separately explicit pole and archimedean terms, the Weil value is `arch+poles-P_L(Y)` in the normalization used in Epoch 32.

Equation (2), not merely `Lambda(n)>=0`, is the arithmetic quantity that must be controlled.

## 2. Positivity of Lambda cannot give a uniform sign

Write

\[
c_n=2\frac{\Lambda(n)}{\sqrt n}G(\log n).
\]

For fixed `L`, (2) is a finite trigonometric polynomial

\[
P_L(Y)=\sum c_n\cos(Y\log n)
\]
over prime powers `n<=e^(2L)`.

Every frequency `log n` is nonzero, so the Bohr/long-time mean is

\[
\lim_{T\to\infty}\frac1T\int_0^TP_L(Y)\,dY=0.
\tag{3}
\]

If `P_L(Y)>=0` for every real `Y`, continuity and (3) force `P_L` to vanish identically. The same holds if `P_L(Y)<=0` for every `Y`.

Distinct exponentials `e^(iY log n)` are linearly independent, hence identity of the finite trigonometric polynomial forces

\[
c_n=0
\]
for every prime power appearing in the sum. Since `Lambda(n)>0` on prime powers,

\[
\boxed{
\text{a phase-uniform sign from coefficient positivity alone is possible only if }
G(\log n)=0
\text{ for every prime power }n\le e^{2L}.
}
\tag{4}

Thus the positive von Mangoldt coefficients do **not** supply the desired sign of the tuned prime side. The oscillating phases are load-bearing.

## 3. The unconditional magnitude bound has the wrong exponent

The elementary Chebyshev estimate `psi_0(x)=sum_(n<=x)Lambda(n)<<x` and partial summation give

\[
\sum_{n\le X}\frac{\Lambda(n)}{\sqrt n}
\ll\sqrt X.
\tag{5}
\]

With `X=e^(2L)`, (1)--(2) therefore imply

\[
\boxed{
|P_L(Y)|\ll G(0)e^L.
}
\tag{6}

For the tuned `sinh` defect at horizontal displacement `a in (0,1/2)`,

\[
G(0)=\|\psi\|_2^2\asymp_a e^{2aL}
\]
(up to polynomial or fixed taper losses), while the isolated negative quartet signal is of order

\[
G(0)^2\asymp_a e^{4aL}.
\tag{7}
\]

The ratio between the trivial prime bound and the target defect is therefore

\[
\boxed{
\frac{G(0)e^L}{G(0)^2}
\asymp_a e^{(1-2a)L}.
}
\tag{8}

Because every nontrivial off-line displacement satisfies `a<1/2`, (8) grows with `L`.

So simply increasing support cannot make the triangle-inequality prime bound subordinate to the defect. This is the precise exponent obstruction that the raw Epoch-32 K35 calculation was seeing.

## 4. Exact cancellation target

To beat the quartet scale one needs a pointwise estimate of schematic form

\[
\boxed{
|P_L(Y)|
\ll
G(0)e^{(2a-\epsilon)L}
}
\tag{9}

for some positive margin, or another inequality of comparable strength adapted to the complete explicit formula.

Relative to the L1 scale `G(0)e^L`, this demands a saving

\[
\boxed{e^{-(1-2a+\epsilon)L}.}
\tag{10}

At the repaired isolated support

\[
L=\frac{1}{2a}\log\log Y+O_a(\log\log\log Y),
\]
the prime length is

\[
X=e^{2L}=(\log Y)^{1/a+o(1)}.
\]

The L1 scale in (6) contains a factor

\[
e^L=(\log Y)^{1/(2a)+o(1)},
\]
whereas the natural target scale after dividing out `G(0)` is only about

\[
e^{2aL}=\log Y\,(\log\log Y)^{O_a(1)}.
\]

Thus for small horizontal displacement `a`, the required theorem is a substantial **pointwise short-Dirichlet-polynomial cancellation bound**.

## 5. Why mean-square and large-value estimates do not close RH

Modern large-value theory gives deep bounds on **how often** a Dirichlet polynomial can be unusually large. In 2026, Guth--Maynard's Annals paper substantially improved such estimates and consequently improved zero-density bounds.

That is exactly the logical shape already encountered in the tomography adjudication:

\[
\text{large-value frequency bound}
\longrightarrow
\text{zero-density theorem},
\]
not

\[
\text{no exceptional height exists}.
\]

A single hypothetical RH counterexample may lie in an exceptional large-value set of measure or cardinality tending to zero. Density control is therefore insufficient unless supplemented by a rigidity theorem that removes the final exceptional heights.

Reference:

- L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, Annals of Mathematics 203 (2026), 623--675.

## 6. Fixed-support Kronecker versus self-consistent support

The raw Epoch-32 K49 no-go correctly observed that for a **fixed finite prime set**, Kronecker recurrence eventually produces heights at which the phases nearly align. That kills any cancellation claim uniform in height while the support is frozen.

But the repaired stripper does not freeze the prime set: at height `Y`, its length grows like

\[
X=(\log Y)^{1/a+o(1)}.
\]

Quantitative localized Kronecker theory shows that simultaneously prescribing `N` independent phases generally costs an interval length exponential in `N` (up to arithmetic linear-form factors). For `N=pi(X)`, the recurrence scale may therefore be vastly larger than `Y` once `X` is a sufficiently large power of `log Y`.

This means K49 is **not** by itself a no-go for self-consistent short-prime cancellation. It merely says that no fixed-support theorem can work forever.

However, quantitative Kronecker is an alignment/existence theory; it does not give the pointwise upper bound (9) at every possible zeta-zero height.

Reference context:

- localized quantitative forms of Kronecker's theorem applied to Dirichlet-polynomial suprema require intervals growing exponentially with the number of independent frequencies.

## 7. The exact remaining arithmetic question

After the local geometric work, the unresolved prime-side statement can now be written without euphemism:

> **Can the Euler-product / multiplicative structure of the von Mangoldt coefficients force enough pointwise cancellation in the tuned polynomial (2), at every candidate exceptional zero height, to beat the defect scale (7)?**

Coefficient nonnegativity alone cannot do it by Section 2. Triangle inequality cannot do it by Section 3. Mean-square or large-values estimates alone cannot do it by Section 5. Fixed-support recurrence does not decide the self-consistent growing-support problem by Section 6.

So the live arithmetic seam is specifically

\[
\boxed{
\text{zero-correlated pointwise cancellation for a self-consistently growing short prime polynomial.}
}
\]

A theorem of this type strong enough for every `a>0` would be RH-level. The purpose of the present note is to isolate that statement precisely, not to rename it as a solved problem.

## 8. Research consequence

Further progress should now attack one of two genuinely new inputs:

1. a **zeta-zero-correlated** pointwise bound for (2), stronger than general large-value theory; or
2. a different prime-side functional whose multiplicative structure supplies a coercive lower/upper bound without requiring pointwise cancellation of (2).

Anything that merely reuses `Lambda>=0`, mean-square estimates, or fixed-support Kronecker recurrence cannot close the remaining gap.