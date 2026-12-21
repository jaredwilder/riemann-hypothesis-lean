# Zero Geometry, Spectral Observability, and Exact Certification in a Riemann Research Programme

**Jared Wilder**  
*Private technical synthesis, 27 October 2026*  
*Status: research exposition and theorem inventory; not a proof of the Riemann hypothesis. Mathematical priority has not been independently settled.*

## Abstract

Several methods for investigating the Riemann zeta function observe the same hypothetical off-critical zero through different data: Jensen and Littlewood potentials, signed Weil or Toeplitz forms, Hardy-space evaluations of prime-power filters, Hausdorff and Schur positivity tests, and certified analytic bounds. The common issue is not merely whether an obstruction is visible, but how its signal changes under finite resolution, clustering, and arithmetic cancellation. This note collects exact representation theorems, finite-dimensional spectral laws, conditional heat-flow asymptotics, and separately verified formal results from a versioned research archive. It gives proofs or proof reductions for the main interfaces, identifies what is classical, and records the assumptions at which a proposed RH implication stops. The principal organizational conclusion is a distinction between *injective observations*, *quantitatively well-conditioned observations*, and *arithmetically admissible positivity witnesses*. These properties must not be conflated.

## 1. Mathematical scope and evidence

Write a nontrivial zero as \(\rho=\tfrac12+u\), where \(u=a+i\gamma\). The Riemann hypothesis (RH) asserts that every such zero has \(a=0\). The constructions below do not assume the existence of a zero with \(a\ne0\): statements concerning such zeros are implications under an explicit hypothetical configuration.

Three logically different claims recur:

1. **Representation:** a statistic determines a divisor or a finite spectral configuration. Such a theorem can be exact without giving a new inequality for zeta.
2. **Sensitivity:** a finite test detects a designated off-line mode unless specified competitors or collisions mask it. A sensitivity theorem is not necessarily a legal prime-side positivity argument.
3. **Certification:** a finite collection of analytic inequalities has machine-checked witnesses. An exact external rational certificate is not automatically a Lean-kernel proof of every composed zeta statement.

The evidence designations in this manuscript are: **D**, a mathematical derivation in the cited source; **C**, a conditional theorem whose hypotheses are part of its statement; **I**, an independently calculated exact-arithmetic certificate; **K-R**, Lean source with an archived successful checker and axiom receipt; and **CI**, an independently retrieved successful GitHub Actions run. The levels are not interchangeable. Historical priority is a separate question in every case.

This note draws especially on [the mathematical atlas](../../RH-GOLD-UNIFIED-MATHEMATICS-2026-10-27.md), the [proof/novelty ledger](../../RH-NOVELTY-LEDGER-2026-10-27.md), and the three focused manuscripts in this directory. It adds the early-epoch Jensen-to-Weil bridge, the confluent spectral hierarchy, and the determinant Fisher-source formulation as central links rather than peripheral anecdotes.

## 2. A zero divisor seen through Jensen and Littlewood data

### Proposition 2.1 (one fixed Jensen radius retains a finite planar divisor; D)

Fix \(r>0\). On \(\mathbb R^2\cong\mathbb C\), let

\[
k_r(z)=\log\frac r{|z|}\,\mathbf1_{0<|z|<r},
\qquad J_r=k_r*D,
\]

where \(D\) is a finite signed Borel measure (a positive divisor when counting zeros). The map \(D\mapsto J_r\) is injective. With the Fourier convention \(\widehat f(\xi)=\int f(x)e^{-i\xi\cdot x}\,dx\),

\[
\widehat{k_r}(\xi)=
\begin{cases}
\displaystyle \frac{2\pi[1-J_0(r|\xi|)]}{|\xi|^2},&\xi\ne0,\\[4pt]
\displaystyle\frac{\pi r^2}{2},&\xi=0.
\end{cases}
\tag{2.1}
\]

**Proof.** The radial Fourier transform, followed by integration by parts, yields (2.1). The Bessel integral representation
\(J_0(t)=\pi^{-1}\int_0^\pi\cos(t\sin\theta)\,d\theta\)
gives \(J_0(t)<1\) for \(t>0\). Thus the multiplier is positive at every real frequency. Equality of two fields implies equality of the two Fourier transforms of their divisors, hence equality of the finite measures. \(\square\)

For the divisor of an analytic function, Jensen's formula identifies \(J_r(c)\) with the circle-average logarithmic excess at centers at which the expression is defined. The inverse multiplier costs two derivatives at large frequency: uniqueness is not the same as numerical stability. Its positivity set is the union of radius-\(r\) discs about the zeros; consequently confinement of the entire fixed-radius field to the critical-line tube is *equivalent* to RH for the xi divisor, but it is not a proof of that confinement.

Source: [fixed-radius planar tomography](../../epoch31-horizontal-zero-tomography-2026-09-12/PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md); [support criterion](../../epoch31-horizontal-zero-tomography-2026-09-12/FIXED-RADIUS-RH-SUPPORT-CRITERION.md).

### Proposition 2.2 (the horizontal potential evaluates even convex penalties; D)

For a finite reflection-symmetric horizontal divisor \(\mu\), define its moving-edge potential

\[
H(t)=\int_{\mathbb R}(x-t)_+\,d\mu(x).
\]

Distributionally, \(H''=\mu\). In particular, for \(L>0\),

\[
\boxed{\int_{\mathbb R}[\cosh(2Lx)-1]\,d\mu(x)
=8L^2\int_0^\infty H(t)\cosh(2Lt)\,dt.}
\tag{2.2}
\]

**Proof.** Pair atoms at \(x\) and \(-x\); for \(x>0\), interchange the integrals in
\(\int_0^\infty H(t)\cosh(2Lt)\,dt\). The inner integral is
\(\int_0^x(x-t)\cosh(2Lt)\,dt=[\cosh(2Lx)-1]/(4L^2)\).
The reflected atom doubles the left side, giving (2.2). \(\square\)

The vertically integrated Jensen kernel also obeys the exact arcsine relation
\(V_r=2\pi(\mathcal A_rH-H)\). This identifies the Jensen and Littlewood measurements as related transforms of the **same** horizontal divisor, not two unrelated tests. The parent ingredients—Jensen's formula, Littlewood's lemma, the stop-loss transform and Fourier/Bessel inversion—are classical. The specific zeta-oriented composition is the narrowly stated candidate for a separate representation note.

Sources: [horizontal tomography](../../epoch31-horizontal-zero-tomography-2026-09-12/HORIZONTAL-TOMOGRAPHY-THEOREM.md); [arcsine bridge](../../epoch31-horizontal-zero-tomography-2026-09-12/JENSEN-LITTLEWOOD-ARCSINE-BRIDGE.md).

### Proposition 2.3 (zero-density concentration of the horizontal divisor; D)

Let (D_T) count nontrivial zeros with (0<\Im\rho\le T), weighted by multiplicity, and let (N(\sigma,T)) count those to the right of (\sigma). The horizontal potential and displacement moments satisfy the exact layer-cake identities

\[
H_T(a)=\int_a^1N(\sigma,T)\,d\sigma,\qquad
\sum_{0<\Im\rho\le T}|\Re\rho-\tfrac12|^p
=2p\int_0^{1/2}t^{p-1}N(\tfrac12+t,T)\,dt.
\tag{2.3}
\]

If one imports a uniform Selberg-type zero-density estimate, for a fixed (c>0),

\[
N(\sigma,T)\le A_cT\log T\,T^{-c(\sigma-1/2)},
\quad\tfrac12\le\sigma\le1,
\tag{2.4}
\]

then direct integration gives

\[
H_T(\tfrac12+\delta)\ll_c Te^{-c\delta\log T},\qquad
\sum_{0<\Im\rho\le T}|\Re\rho-\tfrac12|^p
\ll_{c,p}T(\log T)^{1-p}.
\tag{2.5}
\]

Consequently the empirical measure (\nu_T=D_T/D_T(\mathbb R)) obeys (W_p(\nu_T,\delta_{1/2})\ll_{c,p}1/\log T) for fixed (p\ge1); the rescaled transverse coordinate ((\log T)(\Re\rho-1/2)) has uniformly bounded exponential tails. This is a **deduction from classical density estimates**, not an independently improved density theorem. Average concentration at scale (1/\log T) is not support confinement, and a global bound does not give the local height-window control required in Proposition 3.2.

Sources: [arithmetic concentration calculation](../../arithmetic-tomography-concentration-2026-09-13/ARITHMETIC-CONCENTRATION-THEOREM.md); [Tao's account of unconditional Selberg-type zero density](https://terrytao.wordpress.com/2019/05/03/local-trigonometric-polynomial-approximations-to-the-riemann-zeta-function/).

## 3. An off-line quartet as a spectral packet

### Proposition 3.1 (rank-four Cayley packet and collision scales; D/C)

At a real center \(c>\tfrac12\), an off-critical quartet representative \(u=a+i\gamma\) induces Cayley nodes
\(q=(c+u)/(c-u)\) and their reciprocal/conjugate partners. Its finite Toeplitz contribution factors

\[
K=U J_w U^*,\qquad
\operatorname{inertia}(J_w)=(2+,2-),
\tag{3.1}
\]

where \(U\) has four geometric columns. For distinct nondegenerate nodes and \(N\ge3\), the packet has rank four and inertia \((2+,2-)\). For \(m\) distinct quartets with \(N+1\ge4m\), the stacked feature matrix has full rank under the stated Vandermonde assumptions and the cluster has inertia \((2m+,2m-)\).

If two quartets coalesce with separation \(\varepsilon\), the new four small eigenvalues have the expansion

\[
\lambda_j^{\rm new}(\varepsilon)
=\frac{\varepsilon^2}{2}\nu_j+O(\varepsilon^3),
\tag{3.2}
\]

where \(\nu_j\) are the nonzero eigenvalues of the signed confluent compression
\(P_ZU'(0)J(0)U'(0)^*P_Z\). The factor \(1/2\) arises from the Schur complement coupling to the original four-dimensional range; simply restricting the second derivative to the kernel gives an incorrect coefficient.

For \(m\) coalescing quartets with distinct fixed offsets and full confluent derivative rank, the nonzero singular values group into four-mode layers with scales

\[
\boxed{1,\ \varepsilon^2,\ \varepsilon^4,\ \ldots,\ \varepsilon^{2(m-1)}}.
\tag{3.3}
\]

The proof uses an exact divided-difference change of basis followed by a scalar Vandermonde factorization. These are **finite-cluster algebraic results**; using them on the complete zeta zero set additionally requires convergence and arithmetic positivity control. Confluent Vandermonde and Hermitian perturbation theory are classical, while the exact zeta/Cayley feature specialization is the research object.

Sources: [quartet factorization](../../epoch35-rank4-jgram-finsler-bridge-2026-09-13/README.md); [quadratic birth](../../epoch36-confluent-quartet-crowding-2026-09-13/README.md); [multi-quartet hierarchy](../../epoch36-confluent-quartet-crowding-2026-09-13/MULTI-QUARTET-CONFLUENT-HIERARCHY.md).

### Proposition 3.2 (local masking is a horizontal exponential moment; C)

Let the isolated target quartet have horizontal displacement \(a>0\), and let \(m\) partners have displacements \(0\le b_j<a\). The local Weil packet model has an exact Rayleigh bound

\[
\lambda_{\min}(Q_L)\le-2S_a(L)[1-\Theta_L],\qquad
S_a(L)=\frac{\sinh(2aL)}{2a}-L,
\tag{3.4}
\]

where

\[
\Theta_L=\sum_{j=1}^m
\left(\frac{P_{a,b_j}(L)}{S_a(L)}\right)^2,
\quad
P_{a,b}(L)=\frac{\cosh((a+b)L)-1}{a+b}
+\frac{\cosh((a-b)L)-1}{a-b}.
\tag{3.5}
\]

The second quotient in (3.5) has its continuous value at \(a=b\). At a fixed positive horizontal gap \(b_j\le a-\eta\),

\[
\Theta_L\le(4+o(1))m e^{-2\eta L}
\quad(L\to\infty).
\tag{3.6}
\]

If \(\mu=\sum_j(\delta_{b_j}+\delta_{-b_j})\), then for a fixed finite cluster away from the co-maximal boundary,

\[
\Theta_L\le(4+o(1))e^{-2aL}
\int_{\mathbb R}\cosh(2Lx)\,d\mu(x).
\tag{3.7}
\]

Combining (3.7) with the *exact* identity (2.2) gives a direct expression of the masking budget in terms of a Littlewood horizontal potential. This is a substantive cross-representation bridge: a local spectral test requires control of a particular exponentially tilted horizontal statistic. A global density bound need not control an adversarial local height window; the required arithmetic input is **local**.

Neither (3.4) nor (3.7) proves that the complete prime/archimedean Weil form contains a legal negative test. Bombieri's spectral Weil theory and contemporary operator realizations supply essential prior art, including negative finite spectra under off-line-zero hypotheses.

Sources: [Rayleigh masking bound](../../epoch32-noise-stripper-adjudication-2026-09-13/pass3/SOFTMAX-MASKING-BOUND.md); [tomography-to-masking bridge](../../epoch32-noise-stripper-adjudication-2026-09-13/pass3/TOMOGRAPHY-TO-MASKING-BRIDGE.md).

### Proposition 3.3 (bounded cluster cancellation has finite algebraic depth; D/C)

The endpoint model of a bounded positive detuning distribution \(\nu\) is controlled by its characteristic function \(\widehat\nu(t)\) at the distinguished frequency \(t=2\). If \(\widehat\nu\) has a zero of exact order \(r\) there, the normalized endpoint defect decays at algebraic order \(A^{-r}\), with a coefficient involving \(\widehat\nu^{(r)}(2)\), under the model's nondegeneracy hypotheses. If \(\nu\) has \(m\) distinct support locations, the Vandermonde matrix gives \(r\le m-1\). Its support-width argument independently gives \(d\ge(r!)^{1/r}\ge r/e\) in the normalization of the cited model. Thus

\[
\boxed{r\le\min\{m-1,\,ed\}.}
\tag{3.8}
\]

This says that a *fixed finite, bounded* packet cannot hide a negative direction beyond every algebraic order. It says nothing uniform about a family in which packet count, width or coefficients grow with the height. The latter regime is precisely where a global RH argument would need stronger arithmetic input.

Source: [exact endpoint asymptotic hierarchy](../../epoch32-cluster-renormalization-2026-09-13/EXACT-ENDPOINT-ASYMPTOTIC-HIERARCHY.md).

## 4. Arithmetic Hardy filters and the missing positivity cone

For \(c>0\) and an integer \(m>1\), define

\[
S_{m,c}(z)=\exp\!\left[-c\log m\frac{1-z}{1+z}\right],
\qquad |z|<1.
\tag{4.1}
\]

### Proposition 4.1 (exact arithmetic singular-inner model; D)

The functions (4.1) are norm-one singular-inner functions in \(H^2(\mathbb D)\) and satisfy

\[
S_{m,c}S_{n,c}=S_{mn,c},\qquad
\langle S_{m,c},S_{n,c}\rangle
=\left(\frac{\min(m,n)}{\max(m,n)}\right)^c.
\tag{4.2}
\]

At the Cayley point \(r_c(u)=(c-u)/(c+u)\), \(\Re u>0\),

\[
S_{m,c}(r_c(u))=m^{-u}.
\tag{4.3}
\]

**Proof.** The generating function for generalized Laguerre polynomials gives (4.1); the Cayley factor \((1-z)/(1+z)\) has positive real part in the disk and purely imaginary boundary values away from one singular boundary point. Multiplicativity follows by addition of exponents. Taking the zeroth Fourier coefficient of the boundary ratio of two inner functions gives the Gram law. Substitution of \(r_c(u)\) gives (4.3). \(\square\)

The optimal real center for amplifying an off-line point \(u=a+i\gamma\) is \(c=|u|\). Then the projected normalized evaluation kernel becomes asymptotically orthogonal, in the specified growing-sector regime, to the span of prime-power filters \(m\le(\log c)^B\). Exact finite-dimensional nullspace arguments can also cancel active prime rows and one archimedean row simultaneously.

**The gap:** a finite Hardy-space null vector is not necessarily an admissible positive Weil/Carathéodory test. Nor does annihilation of a truncated prime sector certify control of the full prime tail and all other zero contributions. This missing **cone-preserving, tail-controlled transfer** is where the arithmetic programme presently stops.

Source: [arithmetic Hardy manuscript](02-arithmetic-hardy-separation.md); [prime singular-inner derivation](../../epoch33-euler-domain-positivity-2026-09-13/PRIME-SINGULAR-INNER-HARDY-GEOMETRY.md).

### Proposition 4.2 (RH as all-order Löwner positivity on an Euler-product interval; D)

Let (\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)), and on (\lambda\in(-1,0)) put

\[
u=(-\lambda)^{-1/2}>1,\qquad
F(\lambda)=u\,\frac{\xi'}{\xi}(\tfrac12+u).
\tag{4.4}
\]

Then the classical Löwner/Pick theorem and the xi functional equation give the equivalence

\[
\boxed{\mathrm{RH}\iff F\text{ is operator-monotone increasing on }(-1,0)
\iff L(\lambda_1,\ldots,\lambda_n)\succeq0
\text{ for all }n\text{ and all distinct }\lambda_i\in(-1,0),}
\tag{4.5}
\]

where (L_{ij}=(F(\lambda_i)-F(\lambda_j))/(\lambda_i-\lambda_j)), with diagonal entries (F'(\lambda_i)). **This is an equivalent reformulation, not an unconditional positivity theorem.** Under RH, the paired-zero product yields (F(\lambda)=\sum_{\rho}v_\rho/(v_\rho-\lambda)), with (v_\rho=-(\rho-1/2)^{-2}>0) and the symmetric convergence convention, so each Löwner matrix is a sum of positive rank-one Cauchy matrices. Conversely, operator monotonicity gives a holomorphic Pick continuation of the germ from this interval; an off-critical quartet would induce an upper-half-plane pole of that same continued germ, a contradiction.

The chosen interval matters arithmetically. There (s=\tfrac12+u>\tfrac32) and

\[
\frac{\xi'}{\xi}(s)=\frac1s+\frac1{s-1}-\frac12\log\pi
+\frac12\psi(s/2)-\sum_{n\ge2}\frac{\Lambda(n)}{n^s},
\tag{4.6}
\]

an absolutely convergent real prime series plus elementary archimedean terms. Thus a global zero-location statement has a criterion expressed *entirely in values of a function on the Euler-product side*. The obstacle is proving **all sizes** of positive semidefinite Löwner matrices from (4.6); termwise prime contributions are not positive. Pick/Nevanlinna criteria for xi and Löwner's theorem have extensive prior art; the real-Euler-interval specialization is a useful coordinate bridge, not a new solution or a claimed first discovery.

Sources: [Euler-domain Löwner bridge](../../epoch32-zero-correlated-arithmetic-2026-09-13/EULER-DOMAIN-LOEWNER-BRIDGE.md); [Lagarias's xi-positivity analysis](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8932.pdf).

## 5. Heat-flow collisions and positivity-test conditioning

Let \(H_t\) be a real entire backward-heat family, \(\partial_tH_t=-\partial_x^2H_t\). For a hypothetical positive de Bruijn–Newman threshold \(\Lambda>0\), put \(\delta=\Lambda-t\). At a finite multiplicity-\(m\) collision site \(a>0\), the local zero branches are

\[
x_\xi=a+2i\xi\sqrt\delta+O(\delta),
\tag{5.1}
\]

where \(\xi\) ranges over the real zeros of the physicists' Hermite polynomial. This leading Hermite law is classical; the subsequent **detector-coordinate sensitivity laws** are the specific research conclusions.

### Proposition 5.1 (Hausdorff characteristic slope and collision barriers; C)

For a spectral atom at \(x\), define the two-index Hausdorff factor

\[
K_{n,q}(x)=4\frac{x^{2q}}{(1+x^2)^{n+q+1}},
\qquad n,q\in\mathbb Z_{\ge0}.
\tag{5.2}
\]

Let \(M=n+1\). Its logarithmic derivative at a real collision site is

\[
\left.\partial_x\log K_{M-1,q}(x)\right|_{x=a}
=\frac{2(q-a^2M)}{a(1+a^2)}.
\tag{5.3}
\]

Thus the characteristic slope \(q\simeq a^2M\) cancels the first-order phase. On the boundary row \(q=0\), the phase-safe index scale is \(M=o(\delta^{-1/2})\). Along the nearest-integer characteristic ridge at a **unique** nonreal collision site, it extends to \(M=o(\delta^{-3/2})\). At a double site, the cubic coefficient is an explicit expression in \(a\) and the logarithmic derivative of the rest of the threshold zero product. If that coefficient vanishes, the same model gives a fifth-order phase-safe regime \(M=o(\delta^{-5/2})\).

For distinct simultaneous collision sites \(a_j\), put \(c_j=a_j^2\) and \(w_j=\xi_j/[a_j(1+a_j^2)]>0\), with \(\xi_j\) the largest positive Hermite root. The optimal common slope is governed by the exact minimax identity

\[
\boxed{
\min_{\rho\ge0}\max_j w_j|\rho-c_j|
=\max_{i<j}\frac{w_iw_j}{w_i+w_j}|c_i-c_j|.}
\tag{5.4}
\]

**Proof of (5.4).** The inequalities \(w_j|\rho-c_j|\le K\) define intervals \([c_j-K/w_j,c_j+K/w_j]\). Intervals on the real line share a point exactly when every pair intersects, giving the displayed maximum. Since all centers \(c_j\) are positive, restricting to \(\rho\ge0\) does not alter the optimum. \(\square\)

These are **sufficient regions of positivity** along specified moment-lattice directions. They do not prove that a negative witness appears at the boundary scale. Applying the finite-site statements to the full Riemann heat family requires the separately cited high-zero theorems and justified infinite spectral sums.

Source: [Newman conditioning manuscript](01-newman-collision-conditioning.md).

### Proposition 5.2 (an exact determinant Fisher-source law; D)

Let \(D_{r,k}(t)>0\) be a twice-differentiable family of positive consecutive Toeplitz minors satisfying the normalized Desnanot identity

\[
R+A=1,\quad
R=\frac{D_{r,k-1}D_{r,k+1}}{D_{r,k}^2},\quad
A=\frac{D_{r-1,k}D_{r+1,k}}{D_{r,k}^2}.
\tag{5.5}
\]

Fix a positive comparison array \(B\) obeying the same identity, and write \(U=\log(D/B)\), \(V=\partial_tU\), \(W=\partial_t^2U\). For the weighted second-difference operator \(L_D=R\Delta_k^2+A\Delta_r^2\),

\[
L_DV=0,\qquad
\boxed{L_DW=-RA(\partial_t\log(A/R))^2
=-\frac{\dot R^2}{R(1-R)}\le0.}
\tag{5.6}
\]

**Proof.** Divide the Desnanot identity for \(D\) by that for \(B\) to obtain
\(R^B e^{\Delta_k^2U}+A^B e^{\Delta_r^2U}=1\).
Differentiation gives the first equality; differentiation again gives the negative weighted sum of the squares of the two second differences of \(V\). Their weighted sum is zero, so writing \(\ell=\log(A/R)\) yields
\(\Delta_k^2V=-A\dot\ell\), \(\Delta_r^2V=R\dot\ell\); the sum of squares is \(RA\dot\ell^2\). Since \(\dot R=-RA\dot\ell\), the second form follows. \(\square\)

The source equals the negative Bernoulli Fisher-metric density of the evolving Desnanot odds. The result does **not** require the heat equation. It applies only while all required minors remain strictly positive; it does not establish that positivity persists or supply an at-infinity boundary estimate.

Source: [dynamic Desnanot identity](../../dynamic-desnanot-harmonicity-2026-09-12/README.md); [odds/Fisher reduction](../../desnanot-odds-fisher-source-2026-09-12/README.md).

### Proposition 5.3 (top-\(k\) angular budget for rectangular Schur minors; D/C)

Suppose a Toeplitz minor is (D_{r,k}=a_0^r s_{(r^k)}(\alpha)), with (a_0>0) and a finite or absolutely meaningful Schur expansion. Order the absolute arguments of the parameters as (\vartheta_1\ge\vartheta_2\ge\cdots). In a semistandard tableau of rectangular shape ((r^k)), every variable exponent is at most (r) and the total degree is (rk). Rearrangement therefore bounds each monomial's argument by

\[
|\arg M|\le r\sum_{j=1}^k\vartheta_j.
\tag{5.7}
\]

Consequently (r\sum_{j=1}^k\vartheta_j<\pi/2) implies (\Re s_{(r^k)}(\alpha)>0). If, additionally, the parameters are conjugation-invariant so the determinant is real, **then** (D_{r,k}>0). The reality hypothesis is essential to that final ordered inequality. This top-\(k\), rather than all-parameters, phase budget is a finite-dimensional refinement of the simple sum-of-angles criterion. It explains why simultaneous increases in both minor indices can defeat tests that control only finitely many fixed parameters.

Source: [recovered top-\(k\) angular budget theorem](../../encirclement-ii-v-recovered/TOP-K-ANGULAR-BUDGET-THEOREM.md).

### Proposition 5.4 (critical value normalized by squared zero gap; C, corrected strictness)

Let (H_t) satisfy backward heat flow, with adjacent real simple zeros (x_j<x_{j+1}), an intervening critical point (c_j), and convergent standard zero-motion and logarithmic-derivative sums as specified in the source. Write (g=x_{j+1}-x_j), (a=c_j-x_j), (b=x_{j+1}-c_j), and (R_j=|H_t(c_j)|/g^2). The exact logarithmic derivative is

\[
\begin{aligned}
\frac{R_j'}{R_j}={}&
\frac{(a-b)^2(a^2+4ab+b^2)}{a^2b^2(a+b)^2}\\
&+\sum_{k\ne j,j+1}\left(\frac1{(c_j-x_k)^2}
+\frac4{(x_j-x_k)(x_{j+1}-x_k)}\right)\ge0.
\end{aligned}
\tag{5.8}
\]

All outer-zero terms are positive because no zero lies in the open gap. Hence (R_j) is nondecreasing, and strictly increasing if there is at least one other zero contributing to the justified sum. The earlier archived headline saying **always strictly increasing** needs this qualification: for the quadratic heat family (H_t(x)=x^2-1-2t), the midpoint is a critical point and (R_j(t)\equiv1/4). This repair does not affect strictness for a real-zero family with additional zeros and valid sums. The theorem concerns the already-real-rooted phase; it supplies no automatic backward extension beyond a collision.

Source: [zero-gap critical-value calculation](../../ZERO-GAP-CRITICAL-VALUE-MONOTONICITY.md).

## 6. Exact analytic certificates and kernel-checked zeta theorems

The constructive analytic front uses an Euler–Maclaurin approximation \(F_M(s)\) to \((s-1)\zeta(s)\). On each rectangle a real projection \(P(s)=\Re((\alpha-i\beta)F_M(s))\) has an explicit lower bound and the remainder has an independent upper bound. A second-order Taylor estimate at the box center \(c\), with width \(w\), height \(h\), center directional derivative bounds \(G_\sigma,G_t\), and whole-box curvature envelope \(H_2\), gives

\[
\boxed{
P(s)\ge P(c)-\frac w2G_\sigma-\frac h2G_t
-\frac{H_2}{8}(w^2+h^2)\quad\text{for every }s\text{ in the rectangle}.}
\tag{6.1}
\]

The archived RH-L11 exact-rational audit reports 136 strict projection passes and 136 separate fourth-order remainder passes over 36 height bands covering \([\tfrac12,1]\times[0,14]\), with no geometric gaps. Its one-center method reduces point evaluations from 16,456 to 136 and records a rational margin above \(2/5\) in every box. **These are custom exact-arithmetic continuum certificates (I), not a new cold-compiled Lean height-14 theorem.** The 36 unconditional band premises and final composite gluing still need kernel closure.

Separately, the repository preserves substantial Lean files with archived `CLEAN` and standard-axiom receipts (K-R), including:

- `hy_full_shot_5`: infinitely many critical-line zeta zeros (Hardy's *classical* 1914 theorem);
- `dvp_explicit_simple`: an explicit high-height de la Vallée Poussin zero-free region;
- nontrivial Dirichlet-character zero-free and distinct-zero-counting transfers;
- `zeta_ne_zero_low_277`: a critical-line-inclusive low-height zero-free rectangle.

A retrieved GitHub Actions run, [34742116729](https://github.com/jaredwilder/riemann-hypothesis/actions/runs/34742116729), completed successfully on pinned Mathlib for five *specified* quantitative zeta/Jensen/tomography steps (CI). **That run is not represented here as a cold rerun of the Hardy file or the full 136-box system.** Classic zero-free and Hardy statements are not asserted as new analytic-number-theory discoveries; their formalizations are distinct work products.

Sources: [RH-L11 exact certificate](../../RH-L11-ONE-POINT-PER-BOX-2026-10-27.md); [source/receipt packets](../../proof-packets/2026-10-27-l09/).

## 7. What the connections establish—and what they do not

The mathematical links are best expressed as three separate chains:

\[
\text{Littlewood/Jensen field}
\xrightarrow{\text{exact inversion}}
\text{horizontal divisor}
\xrightarrow{\text{exponential moment}}
\text{local spectral masking budget},
\tag{7.1}
\]

\[
\text{off-line quartet}
\xrightarrow{\text{Cayley/J-Gram}}
\text{signed finite spectrum}
\xrightarrow{\text{confluence}}
\text{resolution and cancellation hierarchy},
\tag{7.2}
\]

\[
\text{heat-flow collision}
\xrightarrow{\text{Hermite law}}
\text{small complex phases}
\xrightarrow{\text{Schur/Hausdorff coordinates}}
\text{necessary witness-order barriers}.
\tag{7.3}
\]

These chains are not three independent RH proofs. They show *what the observable carries* and *where the observable loses conditioning*. A fourth, arithmetically distinct formulation is (4.5): **all-order Löwner positivity on a real Euler-product interval is equivalent to RH**. Its missing closure is not the equivalence but proving the matrix inequalities. More generally, the missing closure is zeta-specific: turn exact geometric data into a uniform and **arithmetically admissible** positivity or exclusion principle, with the global zero tail accounted for. A generic finite frame or matrix statement does not supply that principle by itself.

The broader programme also contains important negative controls: an all-consecutive-minor-positive function with a multiple zero; a fixed-base Stieltjes pole-masker; finite-sign-prefix examples that miss later violations; and positive smooth heat kernels admitting simultaneous collisions. Such controls are restrictions on particular arguments—not counterexamples to RH or claims about the actual zeta kernel. See [finite-information manuscript](03-finite-information-obstructions.md).

## 8. Research products and decisive verification gates

| Target | Strongest defensible statement now | Necessary next check |
|---|---|---|
| Jensen–Littlewood/Weil bridge | Exact finite-divisor tomography; quantitative local masking comparison | Specialist prior-art review and a precisely formulated local arithmetic moment estimate |
| Zero density to horizontal tomography | Explicit moment and Wasserstein concentration deduced from classical density estimates | Turn a global average into the needed local height-window estimate, or prove an alternative support exclusion |
| Cayley quartet spectroscopy | Exact finite rank/inertia; quadratic birth and higher confluent scales | Full-zero normal-convergence proof and legal arithmetic-cone transfer |
| Euler-domain Löwner criterion | RH-equivalent all-order PSD hierarchy sampled entirely in the convergent Euler-product region | Prove all-order matrix positivity, including prime–archimedean compensation |
| Newman conditioning | Conditional Schur/Hausdorff phase-safe regions, cubic/fifth-order resonance, multi-site minimax | Uniform infinite-product and heat-threshold hypotheses checked theorem by theorem |
| Schur angular budget and normalized gap | Finite top-\(k\) sufficient positivity criterion; conditional gap-normalized monotonicity with equality case | Control growing indices; extend only where zero dynamics are justified |
| Arithmetic Hardy filters | Exact semigroup/Gram/evaluation; quantitative finite-prime separation | Positive-cone witness, archimedean main term and entire prime/zero tail |
| Positive Desnanot homotopies | Exact adaptive harmonicity and negative Fisher source | Boundary and no-escape estimates; positivity cannot be assumed beyond its proven region |
| Formal analytic campaign | Source+historical kernel receipts; 136/136 exact-rational continuum tests | Clean pinned compilation for each chosen theorem, then final Lean band assembly |

**Priority statement.** The classical ingredients are neither new nor claimed to be. The narrower cross-coordinate theorems, quantitative constants, exact specializations and verification artifacts are the units for historical novelty review. The archive presently supports serious specialist questions and several prospective self-contained papers; it does not support asserting a new unconditional all-height zero-free theorem or RH itself.

## References and selected antecedents

1. G. H. Hardy, “Sur les zéros de la fonction ζ(s) de Riemann,” *C. R. Acad. Sci.* **158** (1914), 1012–1014.
2. E. Bombieri, “Remarks on Weil's quadratic functional in the theory of prime numbers, I,” *Rend. Lincei Mat. Appl.* **11** (2000), 183–233. [Published record](https://eudml.org/doc/252338).
3. B. Rodgers and T. Tao, “The de Bruijn–Newman constant is non-negative,” *Forum of Mathematics, Pi* **8** (2020), e6. [Article](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/de-bruijnnewman-constant-is-nonnegative/D4B85BA067E2D5A71D87E4FFB0D21E46).
4. H. Ki, Y.-O. Kim and J. Lee, “On the de Bruijn–Newman constant,” *Advances in Mathematics* **222** (2009), 281–306. [DOI](https://doi.org/10.1016/j.aim.2009.04.003).
5. R. Zhang, “An Application of Hausdorff Moment Problem,” 2023. [arXiv:2303.09396](https://arxiv.org/abs/2303.09396).
6. M. Suzuki, “Weil's quadratic form via the screw function,” 2026. [arXiv:2606.09096](https://arxiv.org/abs/2606.09096).
7. D. Loeffler and M. Stoll, “Formalizing zeta and L-functions in Lean,” 2025. [arXiv:2503.00959](https://arxiv.org/abs/2503.00959).
8. The source-vault derivations linked beside each proposition. These are the authoritative locations for conventions, hypothesis lists, verifier code and any later corrections.
9. J. C. Lagarias, “On a positivity property of the Riemann ξ-function,” *Acta Arithmetica* **89** (1999), 217–234. [Paper](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8932.pdf).
10. A. Simonič, “Explicit zero density estimate for the Riemann zeta-function near the critical line,” arXiv:1910.08274 (2019). [Preprint](https://arxiv.org/abs/1910.08274).

---

*This document is an archival mathematical synthesis, not a release statement. The repository remains private. Revisions should identify an exact proposition, its source change, and its evidence upgrade, preserving the distinction between derivation, arithmetic certificate, historical Lean receipt, and current CI verification.*
