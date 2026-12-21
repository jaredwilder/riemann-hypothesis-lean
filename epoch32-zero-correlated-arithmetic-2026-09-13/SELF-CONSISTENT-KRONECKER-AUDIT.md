# Self-consistent Kronecker audit for the growing prime set

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** scope correction and quantitative comparison with local Kronecker theory. **RH remains open.**

## 1. Why K49 must be scoped carefully

Epoch 32 proved a valid fixed-support statement: for a **fixed finite** prime sum, Kronecker recurrence prevents any nontrivial height-uniform cancellation constant. Eventually the prime phases recur near any prescribed phase pattern allowed by rational independence.

That does **not** automatically settle the self-consistent stripper, because its prime set grows with the candidate height.

The relevant question is therefore:

> how does the recurrence time grow with the number `r` of independent prime logarithms, and how does that compare with the height `Y` when `r=r(Y)`?

## 2. Gonek--Montgomery local Kronecker scale

A quantitative local Kronecker theorem quoted by Korolev--Rezvyakova has the following shape. For linearly independent real numbers `lambda_1,...,lambda_r`, target phases `alpha_s`, and accuracies `epsilon_s`, define

\[
\delta
=
\min
\left|\sum_{s=1}^r x_s\lambda_s\right|>0
\]

over nonzero integer vectors with

\[
|x_s|\le X_s,
\qquad
X_s\asymp \epsilon_s^{-1}\log(r/\epsilon_s).
\]

Then every interval of length

\[
h=4\delta^{-1}
\]
contains a simultaneous approximation to the target phases.

Take

\[
\lambda_s=\frac{\log p_s}{2\pi}
\]
for the first `r` primes and equal accuracy `epsilon`.

For every admissible nonzero integer vector,

\[
\sum_s x_s\log p_s
=\log(M/N)
\]
with distinct positive integers `M,N` formed from those primes and

\[
M,N\le\prod_{s\le r}p_s^{X_s}.
\]

Since for distinct positive integers

\[
|\log(M/N)|\ge \frac1{\max(M,N)},
\]
we obtain

\[
\delta
\ge
\frac1{2\pi}
\exp\!\left(-\sum_{s\le r}X_s\log p_s\right).
\]

Therefore one explicit universal recurrence bound is

\[
\boxed{
\log h
\ll
\epsilon^{-1}r(\log r)^2
}
\tag{1}
\]

for fixed `epsilon`, using `theta(p_r)=sum_(p<=p_r) log p ~ p_r ~ r log r`.

This is an **upper bound on the interval length sufficient to hit every target**, not a lower bound on the first hit of one special target.

## 3. Exponential dimension cost is intrinsic for universal coverage

There is also a soft geometric lower bound. The orbit segment

\[
t\mapsto(t\lambda_1,\ldots,t\lambda_r)\pmod1,
\qquad0\le t\le H,
\]

is a one-dimensional curve in the `r`-torus. Its `epsilon`-neighborhood has volume at most a constant times

\[
H\|\lambda\|\epsilon^{r-1}.
\]

If the orbit segment is to come within `epsilon` of **every** target phase vector, that neighborhood must cover the torus. Hence necessarily

\[
\boxed{
H\gtrsim_r
\frac{\epsilon^{1-r}}{\|\lambda\|}.
}
\tag{2}
\]

Thus exponential-in-dimension universal recurrence is not merely an artifact of the quantitative theorem.

Again, (2) concerns universal coverage of all target phases. It does not rule out an accidental early hit of one special target.

## 4. Compare with the self-consistent stripper

At the efficient isolated-stripper scale for a zero of displacement `a>0`, the compact explicit formula uses prime powers up to

\[
X=(\log Y)^{1/a+o(1)}.
\]

The number of prime frequencies is therefore

\[
\boxed{
r(Y)
\asymp
\frac{(\log Y)^{1/a}}{\log\log Y}.
}
\tag{3}
\]

For every RH-relevant

\[
0<a<\frac12,
\]
we have

\[
r(Y)\gg\log Y.
\]

Hence the fixed-dimensional statement

> "Kronecker recurrence eventually aligns the prime phases"

cannot be inserted unchanged into the self-consistent problem. The dimension is growing much faster than the logarithm of the available height.

At fixed phase accuracy, the universal recurrence scales from (1)--(2) are far beyond `Y` once the full self-consistent prime set is used.

## 5. What is and is not proved

### Proved / corrected

- K49 is valid for each **fixed finite** prime polynomial.
- Quantitative local Kronecker theory pays an exponential dimension cost.
- The self-consistent number of prime frequencies grows too rapidly for fixed-dimensional recurrence intuition to settle the problem.
- Therefore K49 is **not** a theorem that the tuned prime polynomial must attain its near-extremal bad values below the candidate height `Y`.

### Not proved

We have **not** shown that the particular bad phase configuration required by the Weil certificate is absent at `t=Y`.

Universal noncoverage does not exclude a special accidental hit. A pointwise theorem would require a discrepancy, large-deviation, Diophantine, or zeta-zero-correlated argument adapted to the actual weighted phase target.

## 6. The live route

The remaining quantitative problem is now sharply stated:

\[
\boxed{
\text{control a weighted prime-phase large deviation when both the dimension and the phase target grow with }Y.
}
\]

The route is genuinely different from K49's fixed-support recurrence and remains live until such a theorem is proved or falsified.

## 7. Prior-art boundary

Local quantitative Kronecker theory is classical. The comparison here uses the Gonek--Montgomery theorem as presented by Korolev--Rezvyakova and a standard torus-volume argument. No novelty is claimed for those ingredients.

Reference:

- M. A. Korolev and I. S. Rezvyakova, *On simultaneous approximations to the logarithms of primes*, Chebyshevskii Sbornik 23:5 (2022), 87--100.
