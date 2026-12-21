# Epoch 34 — Cone-preserving arithmetic stripper

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact cone/Toeplitz reformulation + exact quartet micro-certificate + exact dynamic Toeplitz prime-tail theorem + deterministic cone-null survivor. **RH remains open.**

## Executive result

Epoch 33 moved the adaptive Euler trace into an exact Laguerre--Hardy geometry and proved that the growing polylogarithmic active-prime span does not asymptotically swallow an optimally centered hypothetical off-line pole. The remaining conceptual defect was that an arbitrary **linear** null vector does not preserve the RH-positive zero-side cone.

Epoch 34 replaces that linear separator by a **positive-semidefinite Toeplitz test**. Under RH every critical-line mode then contributes nonnegatively by construction.

Four pieces are now bankable:

1. the adaptive Euler trace is a Carathéodory function under RH, equivalently all of its finite Toeplitz sections are PSD;
2. at the exact optimal Cayley center, an isolated off-line quartet already produces a `3 x 3` Toeplitz negative certificate with determinant
   \[
   -8\eta^2(1+\eta^2),\qquad \eta=a/\gamma;
   \]
3. the complete finite arithmetic block is an explicit Hermitian Toeplitz matrix built from the known archimedean coefficients and absolutely convergent Laguerre-filtered prime sums;
4. the **entire omitted prime Toeplitz tail** has an explicit operator-norm bound which is super-polynomially small at the self-consistent polylogarithmic arithmetic scale.

The fourth point closes the inactive-prime-tail obligation that was still open in the first Epoch-34 release.

A deterministic finite experiment additionally shows that the target-quartet negative direction survives a cone-preserving arithmetic-null constraint through and beyond the nominal Laguerre turning point in a representative synthetic case. That experiment is evidence, not an RH proof.

The live theorem is now narrower: prove uniform retention/localization of a cone-preserving arithmetic-null test against the legal zero background and zeta-compatible competing off-line clusters.

---

## 1. Exact positive-real / Toeplitz coordinate

For `c>1/2`, put

\[
s_c(z)=\frac12+c\frac{1-z}{1+z}
\]

and define

\[
\boxed{
H_c(z):=c\,\frac{\xi'}{\xi}(s_c(z)).
}
\tag{1}
\]

If `C_n(c)` is the adaptive Chebyshev trace from Epoch 33, then

\[
\boxed{
H_c(z)=C_0(c)+2\sum_{n\ge1}C_n(c)z^n.
}
\tag{2}
\]

Under RH,

\[
C_n(c)=\int_{-1}^{1}T_n(x)\,d\nu_c(x)
\]

for a finite positive measure `nu_c`. Writing `x=cos theta`,

\[
1+2\sum_{n\ge1}T_n(x)z^n
\]

is the average of the two standard Herglotz kernels at `e^{i theta}` and `e^{-i theta}`. Hence

\[
\boxed{\Re H_c(z)>0\qquad(|z|<1)}
\tag{3}
\]

under RH.

Conversely, if `H_c` is Carathéodory in the disk for one `c>1/2`, it is holomorphic there. A zero with `Re rho>1/2` would produce a pole of `xi'/xi` at

\[
r_\rho(c)=\frac{c-(\rho-1/2)}{c+(\rho-1/2)}\in\mathbb D,
\]

which is impossible. The functional equation then excludes the reflected half. Therefore

\[
\boxed{
RH
\iff
T_N(c):=[C_{|j-k|}(c)]_{j,k=0}^{N}\succeq0
\quad\text{for every }N
}
\tag{4}
\]

for one, equivalently every, `c>1/2`.

This is a Carathéodory--Toeplitz repackaging of the already-published adaptive criterion. No broad novelty claim is made for positive-real or Toeplitz theory.

---

## 2. Cone preservation

Let `Q\succeq0` be any Hermitian `(N+1) x (N+1)` matrix. Under RH,

\[
\operatorname{Tr}(QT_N(c))\ge0.
\tag{5}
\]

For a rank-one test `Q=dd^*`, define

\[
D(e^{i\theta})=\sum_{j=0}^{N}d_j e^{ij\theta}.
\]

Every legal critical-line atom is then weighted by

\[
\boxed{|D(e^{i\theta})|^2\ge0.}
\tag{6}
\]

So an RH-legal collection of unit-circle modes cannot manufacture a negative value by phase cancellation. This is the positivity property the Epoch-33 linear null channel lacked.

---

## 3. Exact finite arithmetic matrix

Epoch 33 proved that the normalized prime filter is

\[
S_{m,c}(z)
=
\exp\!\left[-c\log m\frac{1-z}{1+z}\right]
=
\sum_{n\ge0}s_{m,n}(c)z^n,
\]

with

\[
\boxed{
s_{m,n}(c)=m^{-c}(-1)^nL_n^{(-1)}(2c\log m).}
\tag{7}
\]

Coefficientwise,

\[
H_c^{\rm prime}(z)
=-c\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}S_{m,c}(z).
\tag{8}
\]

For every finite degree `N`, these coefficient sums converge absolutely.

Define

\[
R_{m,N}(c)_{jk}
=
\begin{cases}
 s_{m,0}(c), & j=k,\\[2mm]
 \frac12s_{m,|j-k|}(c), & j\ne k.
\end{cases}
\tag{9}
\]

Then

\[
\boxed{
T_N^{\rm prime}(c)
=-c\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}R_{m,N}(c).
}
\tag{10}
\]

Let `T_N^arch(c)` be the exact deterministic archimedean Toeplitz matrix from the published archimedean coefficient expansion. For a finite cutoff `X`, define

\[
\boxed{
A_{N,X}(c)
:=T_N^{\rm arch}(c)
-c\sum_{\substack{m\le X\\\Lambda(m)>0}}
\frac{\Lambda(m)}{\sqrt m}R_{m,N}(c).
}
\tag{11}
\]

The rank-one cone-preserving arithmetic-null problem is

\[
\boxed{
\min_{\|d\|=1}d^*K_{\rho,N}d
\quad\text{subject to}\quad
d^*A_{N,X}(c)d=0.
}
\tag{12}
\]

The convex relaxation replaces `dd^*` by `Q\succeq0`, `Tr Q=1`.

A useful simplification is that the **actual weighted active arithmetic sector is one known Hermitian matrix**. It is unnecessary to annihilate every prime-power row separately unless one wants a stronger robust constraint.

---

## 4. Exact optimal-center quartet micro-certificate

Let

\[
u_\rho=a+i\gamma,
\qquad a>0,
\qquad c=|u_\rho|=\sqrt{a^2+\gamma^2},
\]

and put

\[
\eta=\frac a\gamma.
\]

In the Euler-point Hausdorff/Chebyshev coordinate, the conjugate quartet collapses exactly to

\[
\boxed{
\chi=i\eta,
\qquad
w=1+i\eta.
}
\tag{13}
\]

Its real Chebyshev moments are

\[
C_n^{(\rho)}
=2\Re\left[(1+i\eta)T_n(i\eta)\right].
\tag{14}
\]

Hence

\[
\boxed{
C_0^{(\rho)}=2,
\qquad
C_1^{(\rho)}=-2\eta^2,
\qquad
C_2^{(\rho)}=-2-4\eta^2.
}
\tag{15}
\]

For the `3 x 3` Toeplitz block `K_(rho,2)=[C_|j-k|]`, the symmetric subspace spanned by

\[
e_+=(1,0,1)/\sqrt2,
\qquad e_2=(0,1,0)
\]

has matrix

\[
\begin{pmatrix}
-4\eta^2 & -2\sqrt2\eta^2\\
-2\sqrt2\eta^2 & 2
\end{pmatrix}.
\]

Therefore

\[
\boxed{
\det=-8\eta^2(1+\eta^2)<0
\qquad(\eta>0).
}
\tag{16}
\]

Every isolated off-line quartet is thus cone-detectable in three moments at its exact optimal center.

This is a local micro-certificate, not a global RH theorem: the complete zero spectrum contributes additional positive legal mass and, under RH failure, potentially additional off-line packets.

---

## 5. Deterministic cone-null survivor

`verify_cone_stripper.py` uses the representative synthetic target

\[
c=20,
\qquad a=0.49,
\qquad N=60.
\]

The nominal Laguerre turning cutoff for the largest Toeplitz lag is

\[
X_{\rm turn}\approx e^{2N/c}=e^6\approx403.
\]

At `X=403` there are 98 prime powers. The verifier builds (11), imposes the arithmetic-null constraint in (12), and minimizes the exact target-quartet form. It finds

\[
\boxed{d^*K_{\rho,60}d\approx-6.68277}
\]

with arithmetic-null residual about `1.5e-12`.

The cutoff sweep is:

| cutoff `X` | prime powers | min eig of `A_(60,X)` | target at arithmetic null |
|---:|---:|---:|---:|
| 403 | 98 | -9.50135 | -6.68277 |
| 600 | 130 | -0.999376 | -2.91796 |
| 800 | 162 | -0.104421 | -2.26545 |
| 1000 | 193 | -0.0130783 | -2.08410 |
| 1500 | 267 | -0.000220186 | -1.92101 |

The numerical target survives while the negative part of the truncated arithmetic matrix collapses toward zero. This motivates the asymptotic question but does not answer it.

---

## 6. Uniform dynamic Toeplitz prime-tail theorem

The omitted prime tail can in fact be controlled uniformly over the **entire degree-`N` Toeplitz cone**.

Define the normalized Laguerre coefficient

\[
P_{n,c}(q)
:=e^{-cq}(-1)^nL_n^{(-1)}(2cq).
\tag{17}
\]

Let

\[
\tau=\frac Nc,
\qquad Q>2\tau.
\]

Choose `eta>0` by

\[
\boxed{Q=\tau(1+\cosh\eta)}
\tag{18}
\]

and put

\[
\boxed{
\alpha=\tanh(\eta/2),
\qquad
\kappa=\tau(\sinh\eta-\eta).
}
\tag{19}
\]

### Theorem — common-radius Laguerre bound

For every

\[
0\le n\le N,
\qquad q\ge Q,
\]

one has

\[
\boxed{
|P_{n,c}(q)|
\le
\exp[-c\kappa]\,
\exp[-c\alpha(q-Q)].
}
\tag{20}
\]

### Proof

Use the exact Epoch-33 Cauchy coefficient estimate on the circle

\[
r=e^{-\eta}.
\]

Since

\[
\frac{1-r}{1+r}=\alpha,
\qquad
-\log r=\eta,
\]

for the `n`th coefficient,

\[
|P_{n,c}(q)|
\le
\exp\left(c\left[-\alpha q+\frac nc\eta\right]\right).
\]

Because `n/c<=tau`,

\[
|P_{n,c}(q)|
\le
\exp(c[-\alpha q+\tau\eta]).
\]

Equation (18) gives the exact identity

\[
Q\alpha=\tau\sinh\eta.
\]

Therefore

\[
-\alpha Q+\tau\eta
=-\tau(\sinh\eta-\eta)
=-\kappa,
\]

which yields (20). No Plancherel--Rotach asymptotics are needed.

### Theorem — aggregate Toeplitz operator tail

Let

\[
M=\lceil e^Q\rceil,
\qquad
p=c\alpha+\frac12>1,
\qquad
r_*=2^{-(p-1)}.
\]

Then the omitted prime-power Toeplitz matrix satisfies

\[
\boxed{
\begin{aligned}
\|T_{N,>e^Q}^{\rm prime}(c)\|_{\rm op}
\le{}&c(N+1)e^{-c\kappa}M^{1/2}\\
&\times\left[
\frac{\log M}{1-r_*}
+\frac{\log2}{(1-r_*)^2}
\right].
\end{aligned}
}
\tag{21}
\]

### Proof

Using `Lambda(m)<=log m`, (20), and `m=e^q`, the common coefficient tail is bounded by

\[
e^{-c\kappa}e^{c\alpha Q}
\sum_{m\ge M}(\log m)m^{-p}.
\]

Split the integers into dyadic blocks

\[
[2^kM,2^{k+1}M).
\]

The `k`th block contributes at most

\[
M^{1-p}2^{-k(p-1)}
\left(\log M+(k+1)\log2\right).
\]

Summing the two geometric series gives

\[
\sum_{m\ge M}(\log m)m^{-p}
\le
M^{1-p}
\left[
\frac{\log M}{1-r_*}
+\frac{\log2}{(1-r_*)^2}
\right].
\]

Since `e^(c alpha Q)<=M^(c alpha)`, the common coefficient tail is bounded by `e^(-c kappa) M^(1/2)` times the bracket. Finally,

\[
|C_0^{\rm tail}|\le cS,
\qquad
|C_n^{\rm tail}|\le\frac c2S\quad(n\ge1),
\]

so the maximum Toeplitz row sum is at most `c(N+1)S`, proving (21).

The bound is uniform over every unit vector `d` and therefore over every rank-one PSD cone test:

\[
\boxed{
|d^*T_{N,>e^Q}^{\rm prime}(c)d|
\le
\|T_{N,>e^Q}^{\rm prime}(c)\|_{\rm op}.
}
\tag{22}
\]

---

## 7. Self-consistent polylogarithmic corollary

Take fixed constants

\[
B>0,
\qquad \Delta>0,
\]

and set

\[
\boxed{
Q=B\log\log c,
\qquad
N=\left\lfloor\frac c2(Q-\Delta)\right\rfloor.
}
\tag{23}
\]

Then

\[
X=e^Q=(\log c)^B
\]

and `Q-2N/c>=Delta+o(1)`.

Near the Laguerre turning boundary,

\[
\eta\sim\sqrt{\frac{2\Delta}{\tau}},
\qquad
\alpha\sim\sqrt{\frac{\Delta}{2\tau}},
\]

and

\[
\boxed{
\kappa
\sim
\frac{\sqrt2}{3}
\frac{\Delta^{3/2}}{\sqrt\tau}
\sim
\frac{2}{3}
\frac{\Delta^{3/2}}{\sqrt Q}.
}
\tag{24}
\]

All prefactors in (21) are subexponential relative to `c kappa`. Hence

\[
\boxed{
\|T_{N,>(\log c)^B}^{\rm prime}(c)\|_{\rm op}
\le
\exp\left[
-\left(
\frac{2\Delta^{3/2}}{3\sqrt B}+o(1)
\right)
\frac{c}{\sqrt{\log\log c}}
\right].
}
\tag{25}
\]

In particular the omitted prime Toeplitz tail is smaller than every negative power of `c`.

At the exact optimal Cayley center for a hypothetical zero of horizontal displacement `a`, the Green escape is

\[
g_c=\operatorname{artanh}(a/c).
\]

With (23), the **quadratic** target amplification obeys

\[
\boxed{
\exp(2Ng_c)
=e^{-a\Delta+o(1)}(\log c)^{aB}.
}
\tag{26}
\]

Thus the constant turning-point margin `Delta` kills the entire inactive arithmetic tail while preserving the Epoch-33 uncertainty threshold. In particular the earlier condition

\[
\boxed{B>1/a}
\]

for beating a logarithmic-scale background is unchanged.

This closes the inactive-prime-tail piece at the self-consistent polylogarithmic scale.

---

## 8. Negative controls

### 8.1 Naive shift defect dies exactly

The tempting identity

\[
|zD(z)|^2-|D(z)|^2=(|z|^2-1)|D(z)|^2
\]

vanishes on the unit circle and has a sign off it. But the actual Toeplitz pairing is Laurent: shifting the polynomial multiplies one factor by `z` and the reciprocal/conjugate factor by `z^{-1}`. They cancel. The Toeplitz quadratic form is shift-invariant. This is not a detector.

### 8.2 Infinite model-space all-prime annihilation is illegal

Because

\[
S_{m,c}S_{n,c}=S_{mn,c},
\]

the singular-inner model spaces are nested, and an infinite Hardy vector can be made formally orthogonal to all prime filters at once. However the boundary prime series is weighted by `Lambda(m)/sqrt(m)` and is not absolutely summable. Termwise Hardy orthogonality cannot be exchanged with that divergent boundary sum.

Finite coefficient tests restore absolute convergence. The legitimate replacement is the finite Toeplitz theorem (21), not the infinite boundary interchange.

---

## 9. What is still open

With the inactive arithmetic tail closed, the schematic contradiction target becomes

\[
\boxed{
E_{\rm legal}(d;\gamma)
+
E_{\rm competing\ off-line}(d;\gamma)
+
O\!\left(e^{-\Omega(c/\sqrt{\log\log c})}\right)
<
|d^*K_{\rho,N}d|.
}
\tag{27}
\]

The remaining load-bearing tasks are now:

1. **cone-null retention/localization:** prove that the explicit finite arithmetic constraint admits a PSD/rank-one test retaining a quantitative fraction of the target-quartet negative direction at the self-consistent scale;
2. **legal-zero background:** bound the positive critical-line contribution for that same localized test;
3. **competing off-line clusters:** import the Epoch-32 horizontal-gap / endpoint-phase machinery to control near-co-maximal masking;
4. **global quantifier:** turn the local contradiction into an all-height theorem rather than a window-by-window detector.

The first three are now genuinely in the same quadratic cone.

---

## 10. Prior-art boundary

No broad priority claim is made for:

- Carathéodory/Herglotz functions;
- Carathéodory--Fejér Toeplitz positivity;
- Weil positivity criteria;
- generalized-Laguerre asymptotics or Cauchy coefficient bounds;
- Chebyshev/Laguerre trace criteria;
- Hardy/model-space methods.

Those are established areas. Rouyea--Bourgeois (August 2026) already develop an exact Chebyshev/Laguerre--Hardy prime-filter program and leave the pole-exclusion obstruction explicit. Spectral RH programs using Carathéodory--Fejér Toeplitz machinery also predate this packet.

A targeted search on 2026-09-13 did not locate the exact combined package recorded here: the optimal-center quartet collapse `(chi,w)=(i eta,1+i eta)`, the three-moment determinant defect (16), the finite weighted arithmetic-null cone (12), and the common-radius dynamic Toeplitz prime-tail theorem (21)--(25). **Historical priority remains unverified.**

---

## 11. Verifier

`verify_cone_stripper.py` now checks both the numerical cone-null survivor and the dynamic-tail formulas. The frozen output records:

- determinant formula error `2.741e-16`;
- arithmetic-null residuals around `1e-12` to `1e-15`;
- the exact saddle identity to `6.661e-16` in the representative finite check;
- common-radius domination of the exact endpoint Laguerre coefficient;
- rapidly negative logarithmic operator-tail bounds at fixed and self-consistent scales.

For `B=3`, `Delta=1`, the recorded self-consistent log-bounds are approximately

\[
-46.9,\ -268.6,\ -2642.1,\ -243879.4
\]

at `c=200, 1000, 10000, 10^6`, respectively.

These numbers illustrate the exact theorem; they are not substitutes for it.

---

## 12. Status

\[
\boxed{\textbf{RH remains open.}}
\]

But the frontier moved again.

At the beginning of Epoch 34 the missing arithmetic statement was:

> prove that the omitted prime tail cannot restore the finite arithmetic-null cancellation.

That statement is now closed by (21)--(25).

The next hard object is no longer the inactive prime sector. It is the **cone-localized zero-side masking problem**:

\[
\boxed{
\text{finite arithmetic-null cone}
+
\text{quantitative target retention}
+
\text{legal/cluster masking control}.
}

That is the current attack surface.
