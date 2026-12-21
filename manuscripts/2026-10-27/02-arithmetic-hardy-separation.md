# Arithmetic singular-inner filters, finite-prime separation, and the archimedean obstruction

**Jared Wilder**  
**Research manuscript — 27 October 2026**  
*Unpublished; mathematical priority unverified.*

## Abstract

Generalized-Laguerre coefficients arising from a Cayley-centered logarithmic-derivative trace admit an exact Hardy-space realization by singular inner functions. Their arithmetic multiplicativity becomes an inner-function semigroup, and the full Hardy Gram matrix is explicit. We derive a quantitative bound for the orthogonal projection of a normalized evaluation kernel onto the finite or polylogarithmically growing prime-power span. The projection tends to zero at an adaptively centered hypothetical off-critical point of fixed horizontal displacement. We then record an exact finite-dimensional nullspace cancelling both active prime rows and the deterministic archimedean row, and translate the Hardy filters to right shifts in the Paley–Wiener time variable. This is a separation theorem for particular noise directions. It does not control the complete zero-side spectral sum or yield RH.

## 1. Singular inner model of generalized-Laguerre prime coefficients

Fix $c>0$, an integer $m>1$, and put $t_m=c\log m$. The generalized Laguerre generating identity is

$$
\sum_{n=0}^\infty (-1)^n L_n^{(-1)}(x)z^n
=\exp\left(\frac{xz}{1+z}\right),\qquad |z|<1.
$$

Define

$$
S_{m,c}(z):=m^{-c}\sum_{n=0}^\infty
(-1)^n L_n^{(-1)}(2c\log m)z^n.
$$

**Theorem 1 (arithmetic singular-inner semigroup).** For $|z|<1$,

$$
\boxed{
S_{m,c}(z)=\exp\left[-c\log m\,\frac{1-z}{1+z}\right].
} \tag{1.1}
$$

Each $S_{m,c}$ is a singular inner function with Hardy norm one. Moreover,

$$
S_{m,c}S_{n,c}=S_{mn,c}, \tag{1.2}
$$

and for every $m,n>1$,

$$
\boxed{
\langle S_{m,c},S_{n,c}\rangle_{H^2(\mathbb D)}
=e^{-c|\log m-\log n|}
=\left(\frac{\min(m,n)}{\max(m,n)}\right)^c.
} \tag{1.3}
$$

*Proof.* Equation (1.1) follows from the generating identity. The Cayley function $(1-z)/(1+z)$ has strictly positive real part inside the disk, and purely imaginary boundary values except at $z=-1$. Thus (1.1) has boundary modulus one almost everywhere, proving innerness and norm one. Multiplying exponents proves (1.2). For $t_m\ge t_n$, use boundary innerness to write $S_{m,c}\overline{S_{n,c}}=S_{m/n,c}$ almost everywhere (with the same exponential formula for any positive real argument); the Hardy inner product is its zeroth Fourier coefficient, $S_{m/n,c}(0)=e^{-c(\log m-\log n)}$. The other case follows by symmetry. $\square$

The formula is an exact instance of the classical singular-inner semigroup, not a claim to have invented singular inner functions.

## 2. Evaluation at an off-critical Cayley point

Let $u=a+i\gamma$ with $a>0$, and define

$$
r_c(u)=\frac{c-u}{c+u}\in\mathbb D.
$$

This is the Cayley image of a hypothetical zeta zero $\rho=\tfrac12+u$ when $0<a<1/2$. The inverse identity $(1-r_c)/(1+r_c)=u/c$ immediately yields

$$
\boxed{S_{m,c}(r_c(u))=m^{-u}.} \tag{2.1}
$$

Let $\widehat k_r(z)=\sqrt{1-|r|^2}/(1-\overline r z)$ be the normalized Hardy reproducing kernel. Then

$$
|\langle S_{m,c},\widehat k_{r_c(u)}\rangle|^2
=(1-|r_c(u)|^2)m^{-2a}. \tag{2.2}
$$

The Green escape from the disk boundary is

$$
g(c;a,\gamma)=-\log|r_c(u)|
=\frac12\log\frac{(c+a)^2+\gamma^2}{(c-a)^2+\gamma^2}. \tag{2.3}
$$

**Proposition 2 (optimal real center).** The unique maximizer of $g$ over $c>0$ is

$$
\boxed{c_*=|u|=\sqrt{a^2+\gamma^2}.} \tag{2.4}
$$

At this center,

$$
g_{\max}=\operatorname{artanh}(a/c_*),\qquad
1-|r_{c_*}(u)|^2=\frac{2a}{c_*+a}. \tag{2.5}
$$

For fixed $a>0$ and $|\gamma|\to\infty$, $g_{\max}\sim a/|\gamma|$. If $c$ stays fixed instead, $g(c;a,\gamma)\sim2ac/\gamma^2$.

*Proof.* Differentiate (2.3); the numerator of the derivative after bringing terms to a common positive denominator is $2a(|u|^2-c^2)$. Its sign changes once, at (2.4). Substitution gives (2.5); Taylor expansion gives the asymptotics. $\square$

A larger center corresponds to evaluation at $\Re(s)=\tfrac12+c$—deeper into the absolutely convergent Euler half-plane. The difficulty is the *high coefficient order* required to exploit that center, not pointwise convergence of the Euler series.

## 3. Finite-prime projection theorem

For $X\ge2$ let

$$
\mathcal P_X=\{m\le X:\Lambda(m)>0\},\qquad
M_X=|\mathcal P_X|,\qquad
\mathcal V_{X,c}=\operatorname{span}\{S_{m,c}:m\in\mathcal P_X\}.
$$

Here $\Lambda(m)$ is the von Mangoldt function, so $\mathcal P_X$ comprises prime powers. Set

$$
\mu_{X,c}=\exp[-c\log(1+1/X)].
$$

For two distinct positive integers $m,n\le X$ the logarithmic gap is at least $\log(1+1/X)$, and therefore the off-diagonal Gram entries have modulus at most $\mu_{X,c}$.

**Theorem 3 (quantitative projection separation).** Let $u=a+i\gamma$, $a>0$, choose $c=|u|$, and suppose $(M_X-1)\mu_{X,c}<1$. Then

$$
\boxed{
\left\|P_{\mathcal V_{X,c}}\widehat k_{r_c(u)}\right\|_{H^2}^2
\le
\frac{\displaystyle\frac{2a}{c+a}
\sum_{m\in\mathcal P_X}m^{-2a}}
{\displaystyle1-(M_X-1)e^{-c\log(1+1/X)}}.
} \tag{3.1}
$$

In particular, fix $0<a<1/2$ and $B>0$. For any hypothetical sequence of points $u_c=a+i\gamma_c$ with $c=|u_c|\to\infty$, choosing $X(c)=(\log c)^B$ yields

$$
\left\|P_{\mathcal V_{X(c),c}}\widehat k_{r_c(u_c)}\right\|_{H^2}\to0,
\quad
\operatorname{dist}_{H^2}(\widehat k_{r_c(u_c)},\mathcal V_{X(c),c})\to1.
\tag{3.2}
$$

*Proof.* Let $G$ be the Gram matrix of the $M_X$ singular inner functions and let $b$ be the vector of their inner products with $\widehat k_r$. Equation (1.3) and Gershgorin's bound give $\lambda_{\min}(G)\ge1-(M_X-1)\mu_{X,c}>0$. Thus

$$
\|P_{\mathcal V_{X,c}}\widehat k_r\|^2
=b^*G^{-1}b\le\frac{\|b\|^2}{1-(M_X-1)\mu_{X,c}}.
$$

Equations (2.2) and (2.5) prove (3.1). For $X=(\log c)^B$ the denominator tends to one and the numerator is at most

$$
\frac{2a}{c+a}\sum_{n\le X}n^{-2a}
=O_a\left(c^{-1}X^{1-2a}\right)=o(1).
$$

Since $\widehat k_r$ has norm one, (3.2) follows. $\square$

**Corollary 4 (dual separator).** Under the asymptotic regime (3.2) there exist unit vectors $D_c\in H^2$ such that

$$
\langle D_c,S_{m,c}\rangle=0\quad(m\in\mathcal P_{X(c)}),
$$

while

$$
|D_c(r_c(u_c))|
=\frac{\|P_{\mathcal V_{X(c),c}^{\perp}}\widehat k_{r_c(u_c)}\|}
{\sqrt{1-|r_c(u_c)|^2}}
\sim\sqrt{\frac{c}{2a}}. \tag{3.3}
$$

*Proof.* Normalize the nonzero projection of $\widehat k_r$ onto $\mathcal V^\perp$ and apply the reproducing property. $\square$

This is a Hilbert-space separation of selected finite/polylogarithmic prime-filter directions from one point evaluation. It does **not** imply the full completed explicit-formula functional is separated.

## 4. Exact finite-dimensional prime and archimedean null channel

The adaptive coefficient trace has the form

$$
C_n(c)=C_n^{\mathrm{arch}}(c)+C_n^{\mathrm{prime}}(c),
$$

where its absolutely convergent prime expansion for $c>\tfrac12$ is

$$
C_n^{\mathrm{prime}}(c)
=-\frac c2(-1)^n\sum_{m\ge2}
\frac{\Lambda(m)}{m^{c+1/2}}L_n^{(-1)}(2c\log m),\qquad n\ge1. \tag{4.1}
$$

Fix a block $n,\ldots,n+J$, where $n\ge1$. Define the complex matrix with $M_X+1$ rows and $J+1$ columns,

$$
W_{m,j}=(-1)^{n+j}L_{n+j}^{(-1)}(2c\log m)
\quad(m\in\mathcal P_X),
\qquad
W_{\mathrm{arch},j}=C_{n+j}^{\mathrm{arch}}(c).
$$

**Proposition 5 (exact null channel).** If $J\ge M_X+1$, then $\ker W$ contains a nonzero vector $d=(d_0,\ldots,d_J)$. Every such vector satisfies

$$
\sum_{j=0}^{J}d_j C_{n+j}(c)
=-\frac c2\sum_{m>X}\frac{\Lambda(m)}{m^{c+1/2}}
\sum_{j=0}^{J}d_j(-1)^{n+j}
L_{n+j}^{(-1)}(2c\log m). \tag{4.2}
$$

*Proof.* The number of columns exceeds the number of rows, so rank-nullity gives $\dim\ker W\ge J-M_X\ge1$. Multiply the trace decomposition by $d_j$, sum over $j$, and use the vanishing of each active prime row and of the archimedean row. Absolute convergence at the given $c$ justifies the interchange. $\square$

The equality cancels active arithmetic and archimedean coordinates **exactly**. Exponential bounds on the residual require an additional, order-uniform exterior-Laguerre estimate. In particular one must choose $\log X$ strictly beyond the turning boundary $2(n+J)/c$, and control the normalization of $d$. Rank-nullity alone provides **no** lower bound on response to a hypothetical zero.

## 5. Paley–Wiener realization: prime filters as right shifts

There is a second, equally exact description. Let $L_n$ denote the ordinary Laguerre polynomial and set

$$
\phi_n(t)=\sqrt2\,e^{-t}L_n(2t),\qquad t\ge0.
$$

These form an orthonormal basis of $L^2(0,\infty)$. For a Hardy polynomial $D(z)=\sum_{n=0}^N d_n z^n$, define $f(t)=\sum_{n=0}^N(-1)^n d_n\phi_n(t)$ and its Laplace transform $F(s)=\int_0^\infty e^{-st}f(t)\,dt$. Then

$$
\boxed{
F(s)=\frac{\sqrt2}{1+s}\,
D\!\left(\frac{1-s}{1+s}\right).
} \tag{5.1}
$$

**Proposition 6 (arithmetic time-shift identity).** Under (5.1), multiplication by the singular inner filter $S_{m,c}$ corresponds to the unilateral right-shift operator

$$
(R_{t_m}f)(t)=\mathbf 1_{t\ge t_m}f(t-t_m),\qquad t_m=c\log m.
$$

In particular,

$$
\boxed{
\Re\langle R_{t_m}f,f\rangle
=\Re\int_0^\infty f(t)\overline{f(t+t_m)}\,dt.
} \tag{5.2}
$$

*Proof.* The Laplace multiplier of $R_{t_m}$ is $e^{-t_m s}$. Equation (1.1) becomes exactly that multiplier under $z=(1-s)/(1+s)$. The inner product is the standard shift autocorrelation after a change of variables. $\square$

A compactly supported $f$ with essential support $E$ satisfies

$$
(E-E)\cap\{c\log m:\Lambda(m)>0\}=\varnothing
\quad\Longrightarrow\quad
\langle R_{c\log m}f,f\rangle=0
$$

for every prime power $m$. For example, two sufficiently short support intervals, separated by a gap between adjacent integer logarithmic samples, accomplish exact simultaneous prime-shift annihilation at the level of *ideal time functions*. This support geometry does not automatically survive finite-Laguerre truncation, and annihilating every prime shift does not eliminate the completed archimedean contribution.

## 6. Relation to RH and to the existing literature

Three logical levels must remain separate:

1. **Exact identities:** singular-inner semigroup (1.1)–(1.3), Cayley evaluations (2.1), Gram bound (3.1), nullspace identity (4.2), and right shifts (5.2).
2. **Conditional evaluation geometry:** the point $u=a+i\gamma$ may be designated as a hypothetical off-critical zeta zero, but the Hardy identities hold for any point in the right half-plane.
3. **Missing RH bridge:** the completed trace contains archimedean cancellation, infinitely many prime powers and an entire zero-side sum; none is controlled merely by separating one Hardy evaluation kernel from one prime span.

The classical objects involved—Hardy spaces, inner functions, Laguerre bases, reproducing kernels, Gershgorin bounds and Paley–Wiener right shifts—are prior art. The arithmetic packaging and exact growing-prime projection are offered as separate propositions for review; mathematical priority is **not** asserted.

## References

1. NIST Digital Library of Mathematical Functions, [§18.12 (generating functions)](https://dlmf.nist.gov/18.12) and [§18.15 (Laguerre asymptotics)](https://dlmf.nist.gov/18.15).
2. H. Ki, Y.-O. Kim, J. Lee, “On the de Bruijn–Newman constant,” *Advances in Mathematics* **222** (2009), 281–306. [doi:10.1016/j.aim.2009.04.003](https://doi.org/10.1016/j.aim.2009.04.003).
3. A. Beurling, “A closure problem related to the Riemann zeta-function,” *Proceedings of the National Academy of Sciences* **41** (1955), 312–314. Classic approximation context; not a source for the singular-inner identities.
4. D. H. J. Polymath, “Effective approximation of heat flow evolution of the Riemann $\xi$ function,” *Research in the Mathematical Sciences* **6** (2019), article 31. [doi:10.1007/s40687-019-0193-1](https://doi.org/10.1007/s40687-019-0193-1).

## Source provenance

Consolidated and independently proof-expanded from these private RH vault notes:

- epoch33-euler-domain-positivity-2026-09-13/PRIME-SINGULAR-INNER-HARDY-GEOMETRY.md
- epoch33-euler-domain-positivity-2026-09-13/CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md
- epoch33-euler-domain-positivity-2026-09-13/ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md
- epoch33-euler-domain-positivity-2026-09-13/AUGMENTED-ARITHMETIC-NULL-CHANNEL.md
- epoch39-paley-wiener-prime-shift-2026-09-14/README.md

No fresh Lean-kernel compilation was performed for this paper.


