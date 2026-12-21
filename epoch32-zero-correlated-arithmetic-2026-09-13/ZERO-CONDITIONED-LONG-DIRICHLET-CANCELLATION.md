# Zero-conditioned macroscopic Dirichlet cancellation

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** classical approximate-functional-equation consequence, extracted here as the pointwise arithmetic condition specific to a zeta-zero height. **RH remains open.**

## 1. Statement

Let

\[
\rho=\beta+i\gamma,
\qquad
0<\beta<1,
\qquad
\zeta(\rho)=0,
\]

with `gamma>0` large. Fix once and for all a constant `y_0>1` in the admissible range of the Hardy--Littlewood approximate functional equation, and put

\[
x=\frac{\gamma}{2\pi y_0}.
\]

The classical approximate functional equation has the form

\[
\zeta(s)
=
\sum_{n\le x}n^{-s}
+
\chi(s)\sum_{n\le y_0}n^{s-1}
+
O(x^{-\sigma})
+
O(\gamma^{1/2-\sigma}y_0^{\sigma-1}),
\tag{1}
\]

uniformly for `s=sigma+i gamma` in fixed compact sub-strips of `0<sigma<1`, with `2 pi x y_0=gamma`.

At the zero `s=rho`, (1) gives

\[
\sum_{n\le x}n^{-\rho}
=
-\chi(\rho)\sum_{n\le y_0}n^{\rho-1}
+O(x^{-\beta})
+O(\gamma^{1/2-\beta}y_0^{\beta-1}).
\tag{2}
\]

Stirling gives

\[
|\chi(\beta+i\gamma)|
=
\left(\frac{\gamma}{2\pi}\right)^{1/2-\beta}
(1+O(1/\gamma)).
\]

Since the second Dirichlet sum in (2) has fixed length, we obtain

\[
\boxed{
\sum_{n\le \gamma/(2\pi y_0)}n^{-\rho}
=O_{y_0}(\gamma^{1/2-\beta}).
}
\tag{3}
\]

In the RH-displacement coordinate

\[
\beta=\frac12+a,
\qquad a>0,
\]
this becomes

\[
\boxed{
\sum_{n\le c\gamma}n^{-1/2-a-i\gamma}
=O_c(\gamma^{-a})
}
\tag{4}
\]

for every fixed admissible `c=1/(2 pi y_0)>0`.

## 2. Why this matters for Epoch 32

The prime-side obstruction isolated in the noise-stripper work asked for an arithmetic statement that knows the candidate height is **actually a zeta zero**, rather than an arbitrary height where a short Dirichlet polynomial happens to be large.

Equation (4) is exactly such a statement.

A hypothetical off-critical zero forces a Dirichlet polynomial containing `asymp gamma` terms — including the constant term `1` — to cancel to a quantity tending to zero like `gamma^-a`.

So zero-correlated pointwise rigidity is not absent. It already exists at the macroscopic scale.

The unresolved problem is **compression of scale**:

\[
\boxed{
\text{length }\gamma\text{ zero-conditioned cancellation}
\quad\Longrightarrow?\quad
\text{polylogarithmic prime-scale rigidity}.
}
\tag{5}
\]

Our tuned Weil stripper at its efficient support reads primes only to roughly

\[
X=(\log\gamma)^{1/a+o(1)},
\]
which is incomparably shorter than `gamma`.

## 3. What this does not prove

Equation (4) does not imply RH. Cancellation of the full integer Dirichlet sum can be supplied by integers containing primes far beyond the short detector range.

Nor does it directly bound the short von-Mangoldt polynomial

\[
\sum_{n\le X}\Lambda(n)b_n n^{-i\gamma}.
\]

A new multiplicative compression theorem would be needed to transfer (4) to that scale.

## 4. Research interpretation

This changes the live arithmetic question from

> find *some* property special to zero heights

into the more concrete question

> **can the exact macroscopic cancellation forced by `zeta(rho)=0` be compressed through multiplicativity into a short prime-side constraint strong enough for the local Weil defect certificate?**

That is now the zero-correlated arithmetic seam.

## 5. Prior-art boundary

The Hardy--Littlewood approximate functional equation and the deduction (3) are classical. No novelty is claimed for the analytic identity. The contribution of this note is its role in the adjudicated Epoch-32 architecture: it identifies the exact pointwise zero-height information that the generic large-value arguments were missing.

Reference background:

- Hardy--Littlewood approximate functional equation for `zeta(s)` in the critical strip; see standard zeta-function texts such as Titchmarsh.
