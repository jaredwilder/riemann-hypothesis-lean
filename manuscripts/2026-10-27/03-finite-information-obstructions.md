# Finite-information obstructions in spectral positivity: masking, reconstruction, and simultaneous collisions

**Jared Wilder**  
**Research manuscript — 27 October 2026**  
*Unpublished; mathematical priority unverified.*

## Abstract

We distinguish positivity tests that are necessary for the Riemann hypothesis from tests that are informationally complete. An exact finite-difference formula gives a derivative-free Stieltjes falsifier evaluable at points in the absolutely convergent Euler half-plane. A real pole can nevertheless mask a farther nonreal conjugate pair at every derivative order of a generic fixed-base resolvent. Finite Schur and Hausdorff sign prefixes do not decide the global spectral cone, whereas the first $m$ exact boundary-moment *values* recover a known $m$-atom spectrum. We quantify rectangular-Schur sensitivity through a top-$k$ bound and illustrate a separate obstruction with an explicit smooth, strictly positive Gaussian-mixture kernel whose backward-heat flow has infinitely many simultaneous threshold collisions. These results specify what additional infinite-tail or arithmetic input an RH argument needs; none claims to prove or disprove RH.

## 1. Folded zeros and finite-difference tests

For a nontrivial zero $\rho$ of the Riemann xi-function define its folded spectral coordinate

$$
\tau_\rho=\rho(1-\rho).
$$

The xi symmetry permits a product indexed by one representative of each functional-equation pair, with multiplicities. In the Riemann setting the corresponding resolvent

$$
h(x)=\sum_\tau\frac1{x+\tau} \tag{1.1}
$$

converges normally away from its poles (the transformed poles grow quadratically with zero height). A local identity expresses $h(x)$ using logarithmic derivatives of the completed xi-function. For positive $x$, the associated real spectral parameter

$$
\sigma=\frac{1+\sqrt{1+4x}}{2}>1
$$

places the zeta component of that derivative in the absolutely convergent Euler half-plane. Explicit gamma and elementary terms must be included as well.

For a step $\eta>0$ define $\Delta_\eta h(x)=h(x+\eta)-h(x)$.

**Theorem 1 (finite-difference resolvent identity).** For every $n\ge0$ at points where the terms are defined,

$$
\boxed{
Q_{n,\eta}(x):=\frac{(-1)^n}{n!\eta^n}\Delta_\eta^n h(x)
=\sum_\tau\frac1{\prod_{j=0}^n(x+\tau+j\eta)}.
} \tag{1.2}
$$

If RH holds, then $Q_{n,\eta}(x)>0$ for all $x>0$, $\eta>0$, $n\ge0$. Consequently a rigorously certified negative value of any such $Q$ would disprove RH.

*Proof.* For a single pole,

$$
\Delta_\eta^n\frac1{x+\tau}
=(-1)^n\frac{n!\eta^n}{\prod_{j=0}^n(x+\tau+j\eta)},
$$

as follows by induction. Normal convergence permits termwise finite differences. On RH each $\tau=\tfrac14+\gamma^2$ is positive real, so every summand in (1.2) is positive. $\square$

A rigorously verified low-zero set $K$ can be removed exactly by replacing $h$ with $h_K(x)=h(x)-\sum_{\tau\in K}(x+\tau)^{-1}$. Formula (1.2) then holds for the residual divisor. This is a **subtraction identity**, not an assumption that an unknown tail is sign-controlled.

## 2. A complete fixed-base sign test can be masked

The tempting inference “all derivative signs at one $x$ are positive, therefore all poles are positive real” is false for a general resolvent.

**Theorem 2 (permanent masking).** Fix $x>0$ and two positive numbers $0<s<r$. Construct a real shifted pole $x+\tau_0=s$ with integer multiplicity $M\ge1$, and a nonreal conjugate shifted pair

$$
x+\tau_\pm=r e^{\pm i\theta},\qquad 0<|\theta|<\pi.
$$

For the associated three-pole resolvent let $q_n=(-1)^n h^{(n)}(x)/n!$. Then

$$
q_n=\frac{M}{s^{n+1}}+
\frac{2\cos((n+1)\theta)}{r^{n+1}}. \tag{2.1}
$$

If $M\ge 2s/r$, then $q_n\ge0$ for **every** $n\ge0$, despite the nonreal pair. In particular, if $r\ge2s$ a single nearer simple real pole suffices.

*Proof.* Bound the cosine below by $-1$:

$$
q_n\ge\frac{M}{s^{n+1}}-\frac2{r^{n+1}}.
$$

This is nonnegative when $M\ge2(s/r)^{n+1}$. Since $s/r<1$, it suffices to impose the inequality at $n=0$. $\square$

The model proves a logical limitation of a *generic* single-base resolvent test. It is not a construction of zeta zeros, and it does not imply that the Riemann resolvent actually exhibits this masking.

## 3. Finite sign data versus finite value reconstruction

Consider a finite polynomial

$$
G(z)=a_0\prod_{j=1}^m(1+\alpha_j z),\qquad
y_j=\frac{\alpha_j}{1+\alpha_j},
$$

with $\alpha_j\ne-1$ and $a_0\ne0$. The finite Hausdorff/Beta lattice in this coordinate is

$$
\mathcal H_{n,q}=4\sum_{j=1}^m y_j^{n+1}(1-y_j)^q. \tag{3.1}
$$

The entire $q$-axis is a finite-difference reweighting of the boundary row:

$$
\mathcal H_{n,q}
=\sum_{\ell=0}^{q}(-1)^\ell\binom q\ell\mathcal H_{n+\ell,0}. \tag{3.2}
$$

**Theorem 3 (exact finite reconstruction from values).** If the number $m$ of atoms is known, then the values $\mathcal H_{0,0},\ldots,\mathcal H_{m-1,0}$ and $a_0$ determine the polynomial $G$, and hence all its coefficient Toeplitz minors.

*Proof.* The given data determine the power sums

$$
p_s=\sum_j y_j^s=\frac14\mathcal H_{s-1,0},
\qquad 1\le s\le m.
$$

Newton's identities,

$$
k e_k=\sum_{s=1}^k(-1)^{s-1}e_{k-s}p_s,\quad e_0=1,
$$

recover the elementary symmetric functions and the monic factor polynomial $Q(t)=\prod_j(1-y_jt)$. Since $Q(t)=G(1-t)/G(1)$, we have $G(z)/G(1)=Q(1-z)$. Finally $Q(1)=G(0)/G(1)=a_0/G(1)$, so the supplied $a_0$ fixes the overall scale. $\square$

Thus finite **values** are reconstructive when the atom count is known. Finite **signs** do not enjoy that property.

**Proposition 4 (no universal finite sign battery).** Fix any finite set of strict sign tests formed from Hausdorff quantities $\mathcal H_{n,q}$ and rectangular-Schur coefficient minors $D_{r,k}$. Suppose all tests are strictly positive at a positive-real finite spectrum with at least two positive variables. Then all these signs remain positive after a sufficiently small perturbation of two equal positive variables into a nonreal conjugate pair.

*Proof.* Choose a base point with two equal positive parameters and all other parameters positive. Every tested Schur value is strictly positive by its positive tableau expansion; every tested Hausdorff value is strictly positive by (3.1). Each of the finitely many tested expressions is continuous in the variables near this point. Replacing the equal pair $b,b$ with $be^{\pm i\theta}$ for sufficiently small nonzero real $\theta$ preserves all prescribed strict signs, while the spectrum is no longer positive real. $\square$

The proposition applies to tests positive at the stated interior configuration. It does not preclude an RH proof using further zeta-specific information, and it does not assert that finite signs reconstruct the unknown infinite divisor.

## 4. Quantitative rectangular-Schur distortion

Let $x=(x_1,\ldots,x_N)$ and $y=(y_1,\ldots,y_N)$ be strictly positive vectors, with $N\ge k$. Set $\delta_i=\log(x_i/y_i)$, and let $\delta_1^*\ge\cdots\ge\delta_N^*$ be the decreasing rearrangement of $|\delta_i|$.

**Theorem 5 (top-$k$ logarithmic distortion).** For the rectangle $\lambda=(r^k)$,

$$
\boxed{
\left|\log\frac{s_\lambda(x)}{s_\lambda(y)}\right|
\le r\sum_{j=1}^k\delta_j^*.
} \tag{4.1}
$$

If only $J$ fixed coordinates are changed, with bounded total logarithmic perturbation, the difference between the normalized log-Schur values, divided by $rk$, tends to zero as $k\to\infty$, provided $N\ge k$.

*Proof.* In the positive tableau expansion, a variable occurs at most $r$ times, and each monomial has total degree $rk$. For each tableau monomial,

$$
\left|\sum_i e_i\delta_i\right|
\le r\sum_{j=1}^k\delta_j^*.
$$

Multiplying each old monomial by a factor in the corresponding interval between $e^{-B}$ and $e^B$ and summing gives (4.1). With only $J$ modified coordinates, $B/(rk)\le k^{-1}\sum_{i=1}^J|\delta_i|\to0$. $\square$

The bound explains why normalized bulk free energy is insensitive to a fixed number of bounded spectral defects, even when the **un-normalized sign** might eventually detect them. In particular, a limiting free-energy calculation alone is not an RH test for isolated exceptional zeros.

### A finite error-propagation bound

There is also a constructive counterpart to this obstruction. Suppose $0<y_1<\cdots<y_m<1$ are separated, with $\eta\le y_j\le1-\eta$ and $|y_i-y_j|\ge\Delta>0$. Write $p_s=\sum_j y_j^s$ for $1\le s\le m$ and $\alpha_j=y_j/(1-y_j)$.

**Proposition 6 (pathwise moment-to-Schur conditioning).** Along any differentiable path of such separated spectra,

$$
\max_j|\dot y_j|
\le
\frac{(2-\eta)^{m-1}}{\Delta^{m-1}}
\max_{1\le s\le m}|\dot p_s|, \tag{4.2}
$$

and

$$
\left|\frac{d}{dt}\log s_{(r^k)}(\alpha)\right|
\le
\frac{rk(2-\eta)^{m-1}}{\eta(1-\eta)\Delta^{m-1}}
\max_{1\le s\le m}|\dot p_s|. \tag{4.3}
$$

*Proof.* The Jacobian of the power-sum map is $J_{s,j}=s y_j^{s-1}$, which factors as a positive diagonal matrix and a Vandermonde matrix. Rows of the inverse Vandermonde matrix are coefficient vectors of Lagrange interpolation polynomials. The sum of absolute coefficients of the $j$th such polynomial is at most $\prod_{\ell\ne j}(1+y_\ell)/\prod_{\ell\ne j}|y_j-y_\ell|\le(2-\eta)^{m-1}/\Delta^{m-1}$. This proves (4.2). Further,

$$
\left|\frac d{dt}\log\alpha_j\right|
=\frac{|\dot y_j|}{y_j(1-y_j)}
\le\frac{|\dot y_j|}{\eta(1-\eta)}.
$$

The Schur logarithmic occupancies $q_j=\alpha_j\partial_{\alpha_j}\log s_{(r^k)}$ satisfy $q_j\ge0$ and $\sum_jq_j=rk$ by homogeneity and positive tableaux. The chain rule yields (4.3). $\square$

This finite result does not control an infinite zeta zero cloud: the cost $\Delta^{-(m-1)}$ grows rapidly as atoms crowd, echoing classical Prony-map instability.

## 5. A smooth positive Fourier kernel with simultaneous threshold collisions

The following explicit construction puts a sharp boundary on arguments based only on smoothness, strict positivity and the heat equation.

Let $\varphi(u)=(2\pi)^{-1/2}e^{-u^2/2}$ and define the smooth, strictly positive, even probability density

$$
W(u)=\frac12\varphi(u)
+\frac14\varphi(u-2)+\frac14\varphi(u+2).
$$

For $t<1/2$ define

$$
H_t(z)=\int_{\mathbb R}e^{tu^2}W(u)e^{izu}\,du. \tag{5.1}
$$

**Theorem 7 (infinite simultaneous double-collision control).** Put $d=1-2t>0$. Then

$$
\boxed{
H_t(z)=\frac{e^{-z^2/(2d)}}{2\sqrt d}
\left[1+e^{4t/d}\cos\left(\frac{2z}{d}\right)\right].
} \tag{5.2}
$$

The family satisfies $\partial_tH_t=-\partial_z^2H_t$. At $t=0$ it is

$$
H_0(z)=e^{-z^2/2}\cos^2z,
$$

with double real zeros at *every* $z_k=\pi/2+k\pi$, $k\in\mathbb Z$. For $0<t<1/2$, all zeros are simple and real. For $t<0$, none is real. Thus its exact real-rootedness threshold within its defining time domain is zero, attained at infinitely many simultaneous double collisions.

*Proof.* Complete the square in the three Gaussian integrals to obtain (5.2), or check its value at zero time and the backward heat PDE. Its exponential prefactor is zero-free. The zeros obey

$$
\cos(2z/d)=-e^{-4t/d}. \tag{5.3}
$$

At $t=0$ the right-hand side is $-1$ and the cosine has double intersections at odd multiples of $\pi$. If $0<t<1/2$ it belongs to $(-1,0)$. Every complex solution to $\cos w=c$ for real $|c|<1$ is real: writing $w=x+iy$, the imaginary part forces $\sin x\,\sinh y=0$, and $y\ne0$ would give $|\Re\cos w|=\cosh|y|>1$. Since $c$ lies strictly inside $(-1,1)$, the real roots are simple. If $t<0$, the right side of (5.3) is less than $-1$, so no root is real. $\square$

The Gaussian mixture does **not** have the super-exponential tail or arithmetic structure of the Riemann theta kernel. It proves only that smoothness, strict positivity, Fourier representation and the same backward heat PDE **cannot by themselves** imply a unique threshold collision site.

## 6. Exact logical boundary

| Statement | Status |
|---|---|
| Negative finite difference (1.2) falsifies RH | Rigorous RH-necessary criterion, assuming correct evaluation |
| All derivatives positive at a generic fixed base imply real poles | False: Theorem 2 |
| Finite sign tests determine an arbitrary positive-real spectral cone | False: Proposition 4 |
| First $m$ boundary moment values plus $a_0$ reconstruct known $m$-atom polynomial | True: Theorem 3 |
| Finite moment inversion remains well conditioned as $\Delta\to0$ | False in general: bound (4.3) deteriorates |
| Smooth positive heat kernels must have one threshold collision | False: Theorem 7 |
| These generic obstructions settle actual Riemann zero geometry | Not claimed |

The central methodological distinction is between **proof objects** (exact identities and theorems above), **conditional extensions** (specialized to a hypothetical zeta off-line zero or Newman threshold), and **missing arithmetic control** (infinite zero tails and competing zero modes).

## References

1. R. Zhang, “An Application of Hausdorff Moment Problem,” [arXiv:2303.09396](https://arxiv.org/abs/2303.09396) (2023). The general moment formulation of RH is prior art.
2. D. Batenkov and Y. Yomdin, “Geometry and Singularities of the Prony Mapping,” *Journal of Singularities* **10** (2014), 1–25. [doi:10.5427/jsing.2014.10a](https://doi.org/10.5427/jsing.2014.10a).
3. D. H. J. Polymath, “Effective approximation of heat flow evolution of the Riemann $\xi$ function,” *Research in the Mathematical Sciences* **6** (2019), article 31. [doi:10.1007/s40687-019-0193-1](https://doi.org/10.1007/s40687-019-0193-1).
4. Classical semistandard tableau and Newton-identity formulas; see standard references in algebraic combinatorics. No novelty is asserted for these ingredients.

## Source provenance

The source-level versions of the results are retained in this same private RH vault:

- prime-stieltjes-peeling-2026-09-13/FINITE-DIFFERENCE-ARITHMETIC-FALSIFIER.md
- prime-stieltjes-peeling-2026-09-13/FIXED-BASE-MASKING-NOGO.md
- method-obstructions/finite-prefix-reconstruction-boundary-2026-09-14.md
- top-k-schur-distortion-2026-09-12/README.md
- finite-hausdorff-schur-conditioning-2026-09-12/README.md
- smooth-positive-kernel-simultaneous-collision-no-go-2026-09-12/README.md

The manuscript is a fresh textual consolidation, not a full Lean-kernel formalization of these proofs.


