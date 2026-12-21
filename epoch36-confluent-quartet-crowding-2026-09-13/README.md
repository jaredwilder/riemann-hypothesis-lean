# Epoch 36 — Confluent quartet crowding and the quadratic birth law

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact two-quartet confluent perturbation theorem + exact quadratic eigenvalue birth law + adaptive resolution-scale synthesis. **RH remains open.**

## Executive result

Epoch 35 proved that one off-line quartet is an exact four-mode Toeplitz packet with inertia `(2+,2-)`, and that `m` distinct quartets give a `4m`-mode J-Gram packet with inertia `(2m+,2m-)` once the degree resolves the nodes.

That theorem leaves one obvious hard regime: **near-coalescing quartets**. When two quartets merge, the rank drops from eight to four. Therefore four nonzero eigenvalues must collapse to zero. Epoch 36 determines their first nonvanishing scale exactly.

Let a real parameter `t` move a symmetric quartet through a smooth path

\[
u(t)=u_0+t h,
\]

and write its Toeplitz packet as

\[
K(t)=U(t)J(t)U(t)^*.
\]

For the two-quartet cluster

\[
H(\varepsilon)=K(0)+K(\varepsilon),
\]

the first-order splitting of the collapsed modes vanishes identically. The four new eigenvalues are born **quadratically**:

\[
\boxed{
\lambda_j^{\rm new}(\varepsilon)
=
\frac{\varepsilon^2}{2}\,\nu_j
+O(\varepsilon^3),
}
\]

where `nu_j` are the four nonzero eigenvalues of the confluent packet

\[
\boxed{
P_ZU'(0)J(0)U'(0)^*P_Z,
}
\]

and `P_Z` projects onto `ker K(0)`.

Generically this confluent packet again has inertia `(2+,2-)`.

So the generic no-uniform-cluster-floor phenomenon seen in Epoch 32 has acquired an exact discrete mechanism: **near-coalescing quartet modes lose their extra spectral strength at quadratic order in separation.**

---

## 1. One quartet as a smooth rank-four packet

Fix an Euler center

\[
c>\frac12.
\]

For a right-half off-line zero representative `u(t)`, define

\[
q(t)=\frac{c+u(t)}{c-u(t)},
\qquad
w(t)=\frac{c^2}{c^2-u(t)^2}.
\]

For `0<=j<=N`, let

\[
U_j(t)=
\left(
q(t)^j,
q(t)^{-j},
\overline{q(t)}^j,
\overline{q(t)}^{-j}
\right),
\]

and let `J(t)=J_(w(t))` be the `(2,2)` sign matrix from Epoch 35. Then exactly

\[
\boxed{K(t)=U(t)J(t)U(t)^*.}
\tag{1}
\]

Assume `N>=3`, so `U(0)` has full column rank four. Set

\[
\mathcal R=\operatorname{ran}U(0),
\qquad
\mathcal Z=\ker U(0)^*=\ker K(0),
\]

and let `P_R,P_Z` be the corresponding orthogonal projections.

---

## 2. First-order splitting vanishes identically

Differentiate (1):

\[
K'
=U'JU^*+UJ'U^*+UJU'^*.
\]

Every term contains an undifferentiated `U` on the left or on the right. Since

\[
P_ZU=0,
\qquad
U^*P_Z=0,
\]

we obtain the exact identity

\[
\boxed{P_ZK'(0)P_Z=0.}
\tag{2}
\]

Thus the collapsed kernel modes have **no first-order internal splitting**.

This is stronger than a numerical observation: it follows directly from the low-rank factorization.

---

## 3. Fixed-kernel second derivative

Differentiate a second time. After sandwiching by `P_Z`, every term still containing an undifferentiated `U` dies. The only surviving term is the one with derivatives on both feature factors:

\[
\boxed{
\frac12P_ZK''(0)P_Z
=P_ZU'(0)J(0)U'(0)^*P_Z.
}
\tag{3}
\]

The derivatives of the weight matrix `J(t)` do **not** enter the fixed-kernel leading coefficient.

Equation (3) is the raw confluent J-Gram packet.

---

## 4. The actual small-eigenvalue coefficient: the exact factor one-half

The fixed-kernel compression is not yet the actual eigenvalue coefficient, because the first derivative couples `Z` back to the original four-dimensional range `R`.

For

\[
H(\varepsilon)=K(0)+K(\varepsilon),
\]

write the block expansion on `R direct-sum Z`:

\[
H(\varepsilon)
=
\begin{pmatrix}
2K_R+O(\varepsilon) & \varepsilon B_1+O(\varepsilon^2)\\
\varepsilon B_1^*+O(\varepsilon^2) & \varepsilon^2 C_2+O(\varepsilon^3)
\end{pmatrix},
\]

where

\[
C_2=P_ZU'JU'^*P_Z
\]

and

\[
B_1=UJU'^*P_Z.
\]

The Schur complement controlling eigenvalues near zero is therefore

\[
\varepsilon^2
\left[
C_2-B_1^*(2K_R)^{-1}B_1
\right]
+O(\varepsilon^3).
\tag{4}
\]

Because `K_R=UJU^*` is invertible on `R`, the full-column-rank factorization gives

\[
\boxed{
U^*K_R^{-1}U=J^{-1}.
}
\tag{5}
\]

Hence

\[
B_1^*(2K_R)^{-1}B_1
=
\frac12P_ZU'JU'^*P_Z
=
\frac12C_2.
\]

Substituting into (4),

\[
\boxed{
E_{\rm eff}
=\frac12P_ZU'JU'^*P_Z.
}
\tag{6}
\]

This factor `1/2` is load-bearing. A naive fixed-kernel compression overstates the actual emerging eigenvalues by exactly a factor of two.

---

## 5. Quadratic eigenvalue birth theorem

Assume now `N>=7` and that the confluent feature matrix

\[
[U(0)\ \ U'(0)]
\]

has full column rank eight. Equivalently, the derivative features add four genuinely new directions modulo `R`.

Then

\[
P_ZU'(0)
\]

has rank four. Since `J(0)` has inertia `(2+,2-)`, Sylvester inertia gives

\[
\operatorname{inertia}
\left(P_ZU'JU'^*P_Z\right)
=(2+,2-,N-7\,0).
\]

Let its four nonzero eigenvalues be

\[
\nu_1\le\nu_2<0<\nu_3\le\nu_4.
\]

Standard Hermitian perturbation / Schur-complement reduction then yields four cluster eigenvalues emerging from zero:

\[
\boxed{
\lambda_j^{\rm new}(\varepsilon)
=
\frac{\varepsilon^2}{2}\nu_j
+O(\varepsilon^3),
\qquad j=1,\ldots,4.
}
\tag{7}
\]

Thus two new positive and two new negative eigenvalues are born quadratically.

The original four nonzero eigenvalues converge to those of `2K(0)`. For every sufficiently small nonzero generic separation, the complete two-quartet cluster therefore has inertia

\[
\boxed{(4+,4-,N-7\,0),}
\]

in agreement with the exact distinct-quartet theorem of Epoch 35.

---

## 6. Exact derivative scale of the Cayley modes

The geometric node obeys

\[
q(u)=\frac{c+u}{c-u}.
\]

Along the path `u(t)=u_0+t h`,

\[
\boxed{
\frac{d}{dt}\log q
=
\frac{2ch}{c^2-u^2}.
}
\tag{8}
\]

Therefore

\[
\frac{d}{dt}q^j
=j q^j\frac{2ch}{c^2-u^2}.
\tag{9}
\]

At the exact optimal center

\[
c=|u|,
\qquad u=a+i\gamma,
\]

one has

\[
|c^2-u^2|=2c|\gamma|.
\]

For a unit-speed perturbation `|h|=1`,

\[
\boxed{
\left|\frac{d}{dt}\log q\right|
=\frac1{|\gamma|}
\sim\frac1c.
}
\tag{10}
\]

Across a degree-`N` block, the natural dimensionless separation is therefore

\[
\boxed{
|\Delta u|\frac{N}{c}.
}
\tag{11}
\]

For pure vertical detuning this is

\[
\boxed{
|\Delta\gamma|\frac{N}{c}.
}
\tag{12}
\]

So the adaptive Toeplitz resolution scale in zero ordinate is

\[
\boxed{
\Delta\gamma_{\rm res}\asymp\frac{c}{N}.
}
\tag{13}
\]

---

## 7. Collision with the Epoch-32 support scale

Epoch 34's self-consistent arithmetic choice is

\[
N
=\frac c2
\left(B\log\log c-\Delta+o(1)\right).
\]

Consequently

\[
\boxed{
\frac{c}{N}
=\frac{2+o(1)}{B\log\log c}.
}
\tag{14}
\]

Thus the adaptive Euler/Toeplitz coordinate resolves vertical zero structure only at the order

\[
\boxed{
\Delta\gamma\asymp\frac1{\log\log c}.
}
\]

Epoch 32 independently reached the same `1/log log` vertical-crowding scale from compact-support Weil windows with support `L asymp log log Y`.

This is another cross-coordinate consistency check: the crowding obstruction is not an artifact of either representation.

The classical mean zero spacing near height `c` is of order `1/log c`, much smaller than `1/log log c`. Therefore a typical adaptive-resolution cell contains many critical-line zeros at high height. This observation is heuristic/local-average context, not a deterministic zero-spacing theorem. It reinforces why the cluster formulation is unavoidable rather than optional.

---

## 8. Deterministic verifier

`verify_confluent_quartet.py` uses

\[
c=20,
\qquad u_0=0.3+10i,
\qquad h=1,
\qquad N=20.
\]

For the exact confluent packet it finds

\[
\nu
\approx
(-2.92093\times10^{-4},
-1.33562\times10^{-4},
9.83773\times10^{-2},
1.55816\times10^{-1}).
\]

Hence the predicted emerging-eigenvalue coefficients are `nu/2`.

For separations `eps=0.02, 0.01, 0.005, 0.003`, the four small cluster eigenvalues divided by `eps^2` converge toward those coefficients. At `eps=0.003` the worst relative deviation is about `2.0%`.

The verifier also checks:

- `P_Z K'(0) P_Z = 0` numerically;
- the second-derivative compression identity;
- rank four and `(2,2)` inertia of the confluent packet;
- full rank eight of `[U,U']`.

---

## 9. Prior-art boundary

Confluent Vandermonde matrices, divided differences, Hermite interpolation, Schur-complement perturbation, and degenerate Hermitian eigenvalue perturbation are classical subjects. No broad novelty claim is made for those tools.

Relevant parent literature includes the classical theory of confluent Vandermonde matrices and divided differences; for example Vladimir Bolotnikov's 2015/2017 treatments of confluent Vandermonde matrices and divided differences, building on earlier general Vandermonde theory.

The narrower object recorded here is the exact adaptive-zeta specialization:

\[
\boxed{
\text{coalescing off-line quartet packets}
\longrightarrow
\text{zero first-order kernel splitting}
\longrightarrow
\frac12 P_ZU'JU'^*P_Z
\longrightarrow
\varepsilon^2\text{ birth of }(2+,2-)\text{ modes}.
}
\]

A targeted search on 2026-09-13 did not locate this exact RH/Toeplitz quartet specialization. **Historical priority remains unverified.**

---

## 10. New frontier

The near-coalescence mechanism is now explicit rather than qualitative.

For two quartets, the extra negative strength decays quadratically in the dimensionless separation. For larger clusters, the natural next object is the full confluent derivative tower

\[
U,\ U',\ U'',\ldots
\]

and its induced hierarchy of spectral scales.

The next mountain is therefore:

\[
\boxed{
\text{derive the multi-quartet confluent hierarchy and combine it with zeta-compatible local zero-count / phase-moment constraints.}
}
\]

That is the direct discrete continuation of the Epoch-32 divided-difference program.

\[
\boxed{\textbf{RH remains open.}}
\]
