# Heat-flow collisions and the conditioning of Schur and Hausdorff positivity tests

**Jared Wilder**  
**Research manuscript — 27 October 2026**  
*Unpublished; mathematical priority unverified.*

## Abstract

A finite-multiplicity collision in a backward-heat entire function has a universal Hermite profile. We transport that profile to coefficient Toeplitz minors and to the two-index Hausdorff finite-difference lattice. In the presence of finitely many collision sites, any negative rectangular-Schur minor must have order at least proportional to $(\Lambda-t)^{-1/2}$. A Hausdorff filter centered on a unique collision site cancels the first-order angular defect, giving a cubic phase delay. At a double collision the cubic constant is the logarithmic derivative of the remaining zero product in explicit form; its vanishing gives a fifth-order delay. With several collision sites, the best common filter slope is a weighted Chebyshev center with a strictly positive residual. These are *sufficient positivity regions*, not predictions that negative witnesses exist at their boundaries. The Riemann specialization is conditional on a positive de Bruijn–Newman threshold.

## 1. Analytic setting

Let $H_t(z)$ be a real entire, even family, jointly analytic locally in $(t,z)$ and satisfying the backward heat equation

$$
\partial_t H_t(z)=-\partial_z^2 H_t(z). \tag{1.1}
$$

Write $s=\sqrt{\delta}$ with $\delta=\Lambda-t>0$. For the Riemann family,

$$
H_t(z)=\int_0^\infty e^{t u^2}\Phi(u)\cos(zu)\,du,
$$

the de Bruijn–Newman constant $\Lambda$ is the real-rootedness threshold. The known high-zero theorems of Ki–Kim–Lee and D. H. J. Polymath will be used only when explicitly invoked. Since the Riemann theta kernel satisfies $\Phi(u)>0$ for $u\ge0$, one has $H_t(0)>0$; no Riemann collision occurs at zero.

**Lemma 1 (Hermite unfolding).** Suppose $a>0$ is a zero of $H_\Lambda$ of finite multiplicity $m\ge2$. The $m$ local zeros of $H_{\Lambda-\delta}$ are

$$
z_\xi=a+2i\xi\sqrt{\delta}+O(\delta), \tag{1.2}
$$

where $\xi$ ranges over the distinct real zeros of the physicists' Hermite polynomial $H_m$. If $m$ is odd, the branch corresponding to $\xi=0$ remains real. All other branches are nonreal for sufficiently small $\delta>0$.

*Proof.* Write $H_\Lambda(a+w)=Aw^m+O(w^{m+1})$, where $A\neq0$. The backward heat equation implies $H_{\Lambda-\delta}=e^{\delta\partial_z^2}H_\Lambda$ locally. Rescale $w=sv$ and divide by $As^m$. Uniformly on compact sets, the result tends to

$$
Q_m(v)=\sum_{j=0}^{\lfloor m/2\rfloor}\frac{m!}{j!(m-2j)!}v^{m-2j}
=i^m H_m\!\left(\frac{v}{2i}\right).
$$

Its roots $2i\xi$ are simple. Rouché's theorem and simple-root perturbation establish (1.2). The central root in the odd case is real by conjugation symmetry and local uniqueness. $\square$

This Hermite scaling is classical. The next steps concern its transport into two different test hierarchies.

## 2. The coefficient-Schur positivity budget

For a finite conjugation-invariant nonzero multiset $A=(\alpha_1,\ldots,\alpha_N)$, let

$$
F(z)=a_0\prod_{j=1}^N(1+\alpha_j z), \qquad a_0>0.
$$

In the standard consecutive coefficient Toeplitz convention,

$$
D_{r,k}=a_0^r s_{(r^k)}(A),\qquad 1\le k\le N, \tag{2.1}
$$

where $s_{(r^k)}$ is the rectangular Schur polynomial.

**Lemma 2 (paired angular positivity).** Suppose the nonreal variables form conjugate pairs $\alpha_j^\pm=b_j e^{\pm i\theta_j}$ and all other variables are positive real. If

$$
r\sum_j|\theta_j|<\frac{\pi}{2}, \tag{2.2}
$$

then $s_{(r^k)}(A)>0$ for every admissible $k$.

*Proof.* The semistandard Young-tableau expansion has strictly positive integer coefficients. Each tableau of shape $(r^k)$ contains $r$ columns, each strictly increasing, so any variable's exponent belongs to $[0,r]$. The total phase contributed by a conjugate pair is $(e_j^+-e_j^-)\theta_j$, whose absolute value is bounded by $r|\theta_j|$. Thus under (2.2) **every tableau monomial has strictly positive real part**. Conjugation invariance makes the Schur sum real, hence positive. $\square$

This pairwise argument is sharper in sparse-pair situations than summing both members of each pair separately.

The even pairing $z\leftrightarrow-z$ means that the spectral variable $\alpha=z^{-2}$ counts the neighborhoods of $a$ and $-a$ **only once**. For each positive Hermite root $\xi$, Lemma 1 gives

$$
|\arg\alpha_\xi|=\frac{4\xi}{a}s+O(s^2). \tag{2.3}
$$

Suppose there are finitely many positive collision sites $a_j>0$, with multiplicities $m_j$, and every other spectral atom remains positive real. Define

$$
S_m:=\sum_{\xi>0:H_m(\xi)=0}\xi,\quad
\mathcal S:=\sum_j \frac{S_{m_j}}{a_j}>0.
$$

The complete conjugate-pair budget is then

$$
\Theta(\delta)=4\mathcal S\sqrt{\delta}+O(\delta). \tag{2.4}
$$

**Theorem 3 (determinant-order lower bound).** Under these finite-collision hypotheses, every negative rectangular-Schur coefficient minor at $t=\Lambda-\delta$, if one exists, must have order

$$
r\ge\frac{\pi}{8\mathcal S\sqrt{\delta}}
\bigl(1+O(\sqrt{\delta})\bigr). \tag{2.5}
$$

In particular, for every fixed finite $r$, all admissible shifts $k$ give positive minors sufficiently near the threshold from below.

*Proof.* Lemma 2 implies positivity whenever $r\Theta(\delta)<\pi/2$. Take the contrapositive and insert (2.4). For an infinite canonical product, pass from finite truncations only after verifying absolute convergence of each fixed-degree Schur series; strict positivity follows from a positive real-atom subsum. $\square$

**Scope of the Riemann specialization.** If $\Lambda>0$, positive-time high-zero theory and de Bruijn strip bounds confine all nonreal zeros near the threshold to finitely many collision neighborhoods, with the remaining zeros simple and real. This is the external analytic hypothesis needed to apply Theorem 3 to the Riemann family. The theorem does not establish $\Lambda>0$.

## 3. A stationary Hausdorff direction

Write $M=n+1$. A Hausdorff finite-difference atom associated with a nonzero spectral zero $z$ is

$$
K_{M-1,q}(z)
=4\frac{z^{2q}}{(1+z^2)^{M+q}},
\qquad q\in\mathbb Z_{\ge0}. \tag{3.1}
$$

The formula uses a local analytic branch of the logarithm. Every nonzero real zero produces a positive atom; a conjugate pair produces $2|K|\cos(\arg K)$. Absolute convergence is assumed before summing over infinitely many zeros.

For a branch $z=a+2i\xi s+O(s^2)$, direct logarithmic differentiation gives

$$
\arg K_{M-1,q}(z)
=\frac{4\xi}{a(1+a^2)}(q-a^2M)s
+O((M+q)s^2). \tag{3.2}
$$

Hence the *characteristic slope* $q/M=a^2$ is stationary at the collision location. Choosing an integer $q_M$ nearest to $a^2M$ cancels the growing first-order phase. Analyticity and conjugation symmetry refine the estimate on this ridge to $O(Ms^3+s)$, so

$$
M\delta^{3/2}\longrightarrow0
\quad\Longrightarrow\quad
\text{all local pair contributions on the ridge are positive}. \tag{3.3}
$$

For a unique site, all other contributions are positive, so (3.3) is a sufficient *full Hausdorff positivity* regime. It does not assert a first negative moment of size $\delta^{-3/2}$.

**Theorem 4 (double-collision cubic coefficient).** Suppose

$$
H_\Lambda(z)=(z-a)^2 G_a(z),\qquad
G_a(a)\ne0,\qquad
\beta_a=\frac{G_a'(a)}{G_a(a)}.
$$

The two nearby branches satisfy

$$
z_\pm=a\pm i\sqrt2\,s-2\beta_a s^2+O(s^3). \tag{3.4}
$$

For $q_M$ nearest to $a^2M$,

$$
\arg K_{M-1,q_M}(z_+)
=C_aMs^3+O(Ms^5)+O(s), \tag{3.5}
$$

with the exact coefficient

$$
\boxed{C_a=\frac{4\sqrt2}{3}
\left[
\frac{6\beta_a}{1+a^2}
-\frac{5a^2+1}{a(1+a^2)^2}
\right].} \tag{3.6}
$$

The conjugate branch has the opposite phase. If $C_a=0$, then $M\delta^{5/2}\to0$ is a sufficient Hausdorff-positivity regime along this characteristic ridge, assuming the double site is the unique nonreal collision site.

*Proof.* Expand

$$
H_{\Lambda-\delta}=H_\Lambda+\delta H_\Lambda''+O(\delta^2)
$$

at the double root. Comparison of coefficients through $s^3$ yields (3.4). On the exact characteristic slope, put

$$
F_a(z)=2a^2\log z-(1+a^2)\log(1+z^2).
$$

A direct differentiation gives

$$
F_a'(a)=0,\qquad
F_a''(a)=-\frac4{1+a^2},\qquad
F_a'''(a)=\frac{4(5a^2+1)}{a(1+a^2)^2}.
$$

Substitute (3.4) into $M F_a(z_+)$ and take the cubic imaginary part. The $s^3$ term is precisely $C_a M s^3$ as in (3.6). The analytic branch relation $z_+(-s)=\overline{z_+(s)}$ forces the phase to be odd in $s$; the next term is $O(Ms^5)$. Integer rounding adds $O(s)$, independent of $M$. At $C_a=0$ the phase is $o(1)$ whenever $Ms^5\to0$. $\square$

**Corollary 5 (a canonical-product resonance identity).** Suppose the even product converges in the usual sense,

$$
H_\Lambda(z)=H_\Lambda(0)
\prod_{\gamma>0}\left(1-\frac{z^2}{\gamma^2}\right)^{m_\gamma},
\qquad m_a=2.
$$

Then

$$
\beta_a=
\frac1a-2a\sum_{\substack{\gamma>0\\\gamma\neq a}}
\frac{m_\gamma}{\gamma^2-a^2}. \tag{3.7}
$$

Thus $C_a=0$ exactly when

$$
\boxed{
\sum_{\substack{\gamma>0\\\gamma\neq a}}
\frac{m_\gamma}{\gamma^2-a^2}
=\frac{a^2+5}{12a^2(1+a^2)}.
} \tag{3.8}
$$

*Proof.* Factor $(z-a)^2$ from the product. The partner $(z+a)^2$ contributes $1/a$ to $G'_a(a)/G_a(a)$; each remaining positive zero contributes $-2a m_\gamma/(\gamma^2-a^2)$. Substitute into (3.6). $\square$

The resonance formula is **conditional**, not a claim that the actual Riemann zero lattice satisfies it.

## 4. Several collision sites

Let $a_1,\ldots,a_J>0$ be distinct collision sites. Let $\xi_j$ be the largest positive Hermite root associated with site $j$, and define

$$
c_j=a_j^2,\qquad
w_j=\frac{\xi_j}{a_j(1+a_j^2)}.
$$

For the common slope $\rho=q/M$, the largest first-order phase coefficient, divided by $4Ms$, is

$$
\Psi(\rho)=\max_{1\le j\le J}w_j|\rho-c_j|.
$$

**Theorem 6 (weighted Chebyshev center).** For $J\ge2$,

$$
\boxed{
\kappa:=\min_{\rho\ge0}\Psi(\rho)
=\max_{i<j}\frac{w_iw_j}{w_i+w_j}|c_i-c_j|>0.
} \tag{4.1}
$$

For a minimizer $\rho_*$ and $q_M$ an integer nearest $\rho_* M$, every conjugate Hausdorff block is positive, uniformly for small $\delta$, if

$$
M=O(\delta^{-1/2}),\qquad
4\kappa M\sqrt{\delta}<\frac{\pi}{2}-o(1). \tag{4.2}
$$

*Proof.* The inequality $\Psi(\rho)\le K$ holds exactly when the intervals

$$
I_j(K)=[c_j-K/w_j,\ c_j+K/w_j]
$$

have a common point. Intervals on the line have the common-intersection property if and only if they intersect pairwise. The pairwise inequalities are $K\ge w_iw_j|c_i-c_j|/(w_i+w_j)$. All centers are positive, so the half-line restriction does not change the minimum. Equation (3.2), with $M=O(s^{-1})$, has remainder $O(Ms^2)=o(1)$; integer rounding contributes $O(s)$. $\square$

Thus one positive collision site admits a phase-neutral characteristic ray; several distinct sites cannot share one. The theorem does **not** identify the number of actual Riemann threshold sites.

## 5. What has and has not been established

- Equations (2.5), (3.3), (3.5), (3.8), and (4.1) connect physical collision geometry to the *minimum complexity needed for a possible negative positivity test*.
- No theorem above proves that any negative witness exists at the predicted complexity scale.
- No theorem above proves a positive Newman constant, RH, or its negation.
- Hermite scaling, Schur tableau combinatorics, the de Bruijn–Newman heat flow and the general Hausdorff-moment approach are prior art. The exact cross-coordinate synthesis has not been adjudicated for historical priority.

## References

1. H. Ki, Y.-O. Kim, J. Lee, “On the de Bruijn–Newman constant,” *Advances in Mathematics* **222** (2009), 281–306. [doi:10.1016/j.aim.2009.04.003](https://doi.org/10.1016/j.aim.2009.04.003).
2. D. H. J. Polymath, “Effective approximation of heat flow evolution of the Riemann $\xi$ function, and a new upper bound for the de Bruijn–Newman constant,” *Research in the Mathematical Sciences* **6** (2019), article 31. [doi:10.1007/s40687-019-0193-1](https://doi.org/10.1007/s40687-019-0193-1).
3. B. Rodgers and T. Tao, “The de Bruijn–Newman constant is non-negative,” *Forum of Mathematics, Pi* **8** (2020), e6.
4. R. Zhang, “An Application of Hausdorff Moment Problem,” [arXiv:2303.09396](https://arxiv.org/abs/2303.09396) (2023).

## Source provenance

The formulas have been consolidated from the following versioned records in this same private RH vault:

- multiple-newman-collision-hermite-order-barrier-2026-09-12/README.md
- positive-newman-threshold-global-order-escape-2026-09-12/README.md
- newman-hausdorff-characteristic-ray-cubic-delay-2026-09-12/README.md
- newman-hausdorff-backpressure-cubic-constant-2026-09-12/README.md
- newman-hausdorff-multisite-minimax-2026-09-12/README.md
- auxiliary-theorems/top-k-angular-schur-positivity.md

The cited results are described at their mathematical strength; this manuscript is not an independent Lean-kernel verification of the whole chain.


