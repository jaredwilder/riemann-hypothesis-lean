# Theta / Lee--Yang / self-weighted Hamburger bridge

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** cross-estate synthesis with explicit attribution to external August-2026 work. **RH remains open.**

## 1. The theta kernel is a Lee--Yang formulation of RH

Let `Phi` be the classical positive even Riemann theta kernel and normalize it to a symmetric probability measure

\[
d\mu(u)=\frac{\Phi(u)}{\int_{\mathbb R}\Phi(v)dv}\,du.
\]

Its bilateral Laplace transform is, up to the harmless normalization/scaling convention for `Xi`,

\[
M(z)=\mathbb E_\mu e^{zU}=\frac{\Xi(-iz)}{\Xi(0)}.
\]

Thus RH is exactly the statement that every zero of `M` lies on the imaginary axis: `mu` is a Lee--Yang measure.

For a real tilt `a`,

\[
d\mu_a(u)=\frac{e^{au}}{M(a)}d\mu(u),
\]
we have

\[
\widehat\mu_a(Y)
=\frac{M(a+iY)}{M(a)}.
\]

Hence a hypothetical off-line zero `a+iY` is exactly a zero of the characteristic function of the exponentially tilted theta law.

Positive density alone does not prevent such a zero. The missing property is the full Lee--Yang/Laguerre--Polya structure.

## 2. Cumulants are reciprocal-zero power sums

Because `M` is even entire of order one, its paired Hadamard product has the form

\[
M(z)=\prod_j\left(1+x_jz^2\right),
\qquad
x_j=-\zeta_j^{-2},
\]
where `+-zeta_j` are paired nonzero zeros of `M`, counted with multiplicity. The convergence follows from the order-one zero counting.

Writing

\[
\log M(z)
=\sum_{n\ge1}\frac{\kappa_{2n}}{(2n)!}z^{2n}
\]
in terms of the even cumulants of `mu`, comparison with

\[
\sum_j\log(1+x_jz^2)
=
\sum_{n\ge1}
\frac{(-1)^{n+1}}n
\left(\sum_jx_j^n\right)z^{2n}
\]
gives the exact identity

\[
\boxed{
q_n:=\sum_jx_j^n
=
(-1)^{n+1}\frac{n\,\kappa_{2n}}{(2n)!}.
}
\tag{1}
\]

Under RH, every `zeta_j` is purely imaginary, hence every `x_j>0`.

So the Lee--Yang problem is encoded directly by the cumulants of the **positive theta probability law**.

## 3. External 2026 rigidity theorem

A recent preprint by Blaize Rouyea and Corey Bourgeois, submitted 2026-08-25, proves a self-weighted Hamburger rigidity theorem and specializes it to the Riemann xi function.

In their notation

\[
v_\rho=-(\rho-1/2)^{-2},
\qquad
\tau_r=\sum_\rho v_\rho^r.
\]

They prove

\[
\boxed{
RH
\iff
[\tau_{i+j+1}]_{i,j=0}^{N}\succeq0
\quad\text{for every }N\ge0.
}
\tag{2}
\]

No simplicity assumption is needed. Their key mechanism is **self-weighting**: in the Cauchy transform the reciprocal-square node determines both the pole location and, up to multiplicity, its residue. Positivity of the full Hamburger tower therefore forces all nodes onto the positive real axis.

This is extremely close to the cumulant derivation (1). The broad criterion is therefore **external prior art**, not an Epoch-32 novelty claim.

Reference:

- B. Rouyea and C. Bourgeois, *Self-Weighted Hamburger Rigidity for the Riemann Xi Function*, submitted 2026-08-25; public preprint indexed by alphaXiv.

## 4. Reinterpretation of an existing estate certificate

The old file `theta-kernel-certificates/certify_full_kernel.py` rigorously proves

\[
\boxed{3I_2^2-I_0I_4>0,}
\tag{3}
\]
where

\[
I_j=\int_0^\infty u^j\Phi(u)\,du.
\]

For the normalized symmetric theta law,

\[
\mu_2=I_2/I_0,
\qquad
\mu_4=I_4/I_0,
\]
and

\[
\kappa_4
=\mu_4-3\mu_2^2
=\frac{I_0I_4-3I_2^2}{I_0^2}.
\]

Therefore the certified inequality (3) is exactly

\[
\boxed{\kappa_4<0.}
\]

By (1),

\[
q_2=-\frac{\kappa_4}{12}>0.
\]

So a certificate developed in the earlier theta campaign is not merely an isolated moment inequality: it is an initial **Lee--Yang / reciprocal-square power-sum sign certificate**.

This does not prove the first nontrivial Hamburger determinant, much less the full tower. It does identify the correct exception-sensitive hierarchy in which that old receipt belongs.

## 5. Why this is better than the refuted Toeplitz route

The earlier campaign tried finite Toeplitz/log-concavity rows built directly from Taylor/moment coefficients. Those rows were shown not sufficient for real-rootedness.

The Hamburger tower (2) is different:

- it is built from **logarithmic/cumulant reciprocal-zero power sums**;
- the infinite tower is genuinely RH-equivalent by the external rigidity theorem;
- any off-line zero must eventually create a negative finite section.

Thus this is an exception-sensitive hierarchy rather than a merely necessary moment-shape condition.

The unresolved issue is **compression**: the order at which a very high isolated off-line zero becomes visible may itself be enormous. The prime-Stieltjes/reciprocal-spectrum work already warns that such detection scales can grow at least linearly with zero height after peeling.

## 6. New concrete estate task

The theta certificates should now be redirected from the refuted Toeplitz target toward the Hamburger hierarchy:

1. compute/certify higher even theta cumulants;
2. convert them by (1) into `q_n` / `tau_n`;
3. certify leading Hamburger minors and their shifted/peeled variants;
4. compare their conditioning with the verified-zero frontier;
5. stop immediately if the finite hierarchy merely reproduces the known linear-height detection barrier.

This is a reuse of existing exact-rational theta infrastructure inside the **correct exception-sensitive hierarchy**, with external priority of the criterion fully acknowledged.

## 7. Magnitude

The bridge does not close RH. Its value is architectural:

\[
\boxed{
\text{old certified theta moments}
\longrightarrow
\text{theta cumulants}
\longrightarrow
\text{reciprocal-square Hamburger hierarchy}
\longrightarrow
\text{exception-sensitive RH criterion}.
}
\]

It prevents further effort on the wrong determinant family and exposes exactly which existing certificates can be upgraded rather than discarded.
