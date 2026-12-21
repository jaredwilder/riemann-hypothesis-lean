# Epoch 39 — Paley–Wiener prime-shift coordinate and the prime-gap/main-term barrier

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact Hardy/Laplace coordinate + exact quartet identity + exact ideal support-separation theorem + deterministic finite-Laguerre audit. **RH remains open.**

## Executive result

Epochs 37–38 reduced the zero-side obstruction to one generic-center dominant off-line quartet and identified the endpoint/confluent coordinates exactly. This packet asks whether the Euler side can be defeated geometrically in the time domain.

The answer splits cleanly.

First, the adaptive singular-inner prime filters are literally right-shift operators under the Paley–Wiener/Laplace model. For a rank-one PSD Toeplitz test, every prime-power contribution is exactly one autocorrelation sample at the arithmetic time

\[
\boxed{t_m=c\log m.}
\]

Second, the complete symmetric off-line quartet has an unexpectedly simple exact time-domain quadratic form. If `F` is the Laplace transform of the time function, then

\[
\boxed{
Q_u(f)=2\Re\bigl(F(u/c)F(-u/c)\bigr).
}
\]

The Cayley quartet weight cancels completely.

This makes an ideal two-lobe construction possible: if the support-difference set of `f` avoids every `c log m` with `Lambda(m)>0`, then **all prime-power rank-one contributions vanish exactly**, while two separated lobes can still give a negative quartet response.

However, this does **not** close RH. The adaptive arithmetic split also contains the artificial archimedean pole at `s=1`. Its Cayley escape is larger than that of every nontrivial zeta zero. The prime sector is part of the exact mechanism canceling that pole in the completed trace. Therefore a strategy that annihilates all prime shifts must additionally control the archimedean block; prime-gap annihilation by itself is not a contradiction.

The correct surviving time-domain problem is therefore narrower:

\[
\boxed{
\text{engineer the prime autocorrelation to cancel the }s=1\text{ mode while retaining the unique quartet.}
}
\]

---

## 1. Exact disk-to-time unitary coordinate

Let

\[
D(z)=\sum_{n=0}^N d_nz^n
\]

be a finite Hardy polynomial. Put

\[
z=\frac{1-s}{1+s},
\qquad
s=\frac{1-z}{1+z}.
\]

Use the normalized Laguerre functions

\[
\phi_n(t)=\sqrt2\,e^{-t}L_n(2t),
\qquad t\ge0.
\]

They form an orthonormal basis of `L^2(0,infinity)` and satisfy

\[
\int_0^\infty e^{-st}\phi_n(t)\,dt
=\frac{\sqrt2}{1+s}
\left(\frac{s-1}{s+1}\right)^n
=\frac{\sqrt2}{1+s}(-z)^n.
\]

Therefore the time function corresponding to `D` is

\[
\boxed{
f(t)=\sum_{n=0}^N(-1)^nd_n\phi_n(t),
}
\tag{1}
\]

with Laplace transform

\[
\boxed{
F(s)=\frac{\sqrt2}{1+s}D\!\left(\frac{1-s}{1+s}\right).
}
\tag{2}
\]

This is the standard disk/right-half-plane Hardy equivalence written in the exact normalization used by the adaptive Laguerre coefficients.

---

## 2. Prime filters are exact right shifts

Epoch 33 proved

\[
S_{m,c}(z)
=\exp\left[-c\log m\,\frac{1-z}{1+z}\right].
\]

Under the coordinate above,

\[
\boxed{
S_{m,c}(z)=e^{-t_ms},
\qquad t_m=c\log m.
}
\tag{3}
\]

Multiplication of a Laplace transform by `e^{-t_ms}` is the right-shift semigroup:

\[
(R_{t_m}f)(x)
=\mathbf1_{x\ge t_m}f(x-t_m).
\]

Hence the rank-one Toeplitz quadratic form associated with the real part of the normalized prime filter is exactly

\[
\boxed{
d^*R_md
=\Re\langle R_{t_m}f,f\rangle
=\Re\int_0^\infty
f(x)\overline{f(x+t_m)}\,dx.
}
\tag{4}
\]

Thus the active-prime geometry is literally an autocorrelation problem sampled at the logarithmic arithmetic times `c log m`.

This is an exact identity, not a semiclassical approximation.

---

## 3. Exact quartet identity in time coordinates

Let

\[
u=a+i\gamma,
\qquad a>0,
\]

and

\[
q=\frac{c+u}{c-u},
\qquad
w=\frac{c^2}{c^2-u^2}.
\]

For real coefficients `d_n`, the Epoch-35 rank-four factorization gives

\[
d^*K_ud
=4\Re\bigl[wD(q)D(q^{-1})\bigr].
\tag{5}
\]

Now `q` corresponds to `s=-u/c`, while `q^{-1}` corresponds to `s=u/c`. From (2),

\[
D(q)=\frac{1-u/c}{\sqrt2}F(-u/c),
\qquad
D(q^{-1})=\frac{1+u/c}{\sqrt2}F(u/c).
\]

Since

\[
w\frac{(1-u/c)(1+u/c)}2=\frac12,
\]

(5) collapses to

\[
\boxed{
d^*K_ud
=2\Re\bigl(F(u/c)F(-u/c)\bigr).
}
\tag{6}
\]

This exact cancellation is the main structural theorem of the packet.

### Translation invariance of a one-lobe target

If

\[
f_T(x)=f_0(x-T),
\]

with the usual zero extension, then

\[
F_T(s)=e^{-sT}F_0(s),
\]

and therefore

\[
F_T(s)F_T(-s)=F_0(s)F_0(-s).
\]

So merely translating one compact pulse farther out in time **does not amplify the quartet quadratic form**. This explains why the dominant negative direction needs at least two separated time components.

---

## 4. Exact ideal support-separation theorem

Let `E` be the essential support of a compactly supported time function `f`.

From (4), if

\[
(E-E)\cap\{c\log m:\Lambda(m)>0\}=\varnothing,
\tag{7}
\]

then

\[
\boxed{
d^*R_md=0
\quad\text{for every prime power }m.
}
\tag{8}
\]

A useful realization is

\[
E=I_0\cup I_1
\]

with two short intervals. If each interval has width below the first arithmetic shift `c log 2`, and the cross-difference interval `I_1-I_0` lies strictly between two consecutive logarithmic samples, then every prime-power contribution vanishes exactly.

For example, pick an integer `M>=2` and choose the lobe separation near

\[
T=\frac c2\bigl(\log M+\log(M+1)\bigr),
\]

with widths small compared with

\[
\Delta_M=c\log\left(1+\frac1M\right).
\]

The ideal support-difference set then misses even **all integer** logarithmic shifts, hence certainly all prime-power shifts.

At the same time, the two-lobe Laplace transform contains cross terms proportional to

\[
e^{\pm uT/c},
\]

so suitable relative sign/phase can make (6) negative.

Therefore the obstruction to a finite Toeplitz separator is not the abstract continuous-time prime geometry: in `L^2(0,infinity)` exact all-prime support avoidance is possible.

---

## 5. Finite Laguerre localization does not immediately kill the construction

A compactly supported time function is not a finite Toeplitz polynomial. The relevant finite-dimensional question is concentration of the first `N+1` Laguerre functions inside one or two short intervals.

The deterministic verifier forms the concentration matrix

\[
C_I=[\langle \phi_j,\mathbf1_I\phi_k\rangle]_{j,k=0}^N.
\]

For the one-interval calibration

\[
N=3c,
\qquad
I=[0.4N,\,0.4N+0.6c],
\]

the subspace with concentration eigenvalue above `0.99` already has dimensions

\[
4,11,24
\]

for `c=20,40,80`, respectively. Restricted to those highly concentrated subspaces, the optimal-center quartet form still has a negative direction:

\[
-0.0276,\quad -0.1802,\quad -0.3302.
\]

For two intervals centered at logarithmic gaps the same phenomenon survives. At `c=80,N=240`, using gaps between `M` and `M+1` for `M=2,3,4,5`, the top concentration eigenvalues are approximately

\[
0.99999994,\quad0.99998713,\quad0.99976354,\quad0.99845288,
\]

and the concentrated subspaces contain target-negative directions for all four cases.

These are numerical calibration facts, not asymptotic theorems. They show that finite Laguerre localization is a genuine quantitative problem, not an immediate route kill.

---

## 6. The archimedean main-term barrier

The naive conclusion "put the test between all prime shifts and the arithmetic side disappears" is false.

The completed adaptive trace contains the separate archimedean block. Its `s=1` pole has centered displacement

\[
b=\frac12
\]

and Cayley escape

\[
q_+(c)=\frac{c+1/2}{c-1/2}>1.
\]

For a nontrivial zeta zero `u=a+i gamma` with `0<a<1/2`, the exact escape identity is

\[
\tanh g_c(u)
=\frac{2ac}{c^2+a^2+\gamma^2}.
\]

For the archimedean `s=1` pole,

\[
\tanh g_+(c)
=\frac{c}{c^2+1/4}.
\]

Their difference has the sign of

\[
(1-2a)c^2+a^2-\frac a2+\gamma^2
=(\tfrac12-a)(2c^2-a)+\gamma^2>0.
\]

Hence

\[
\boxed{g_+(c)>g_c(u)}
\tag{9}
\]

for every nontrivial off-line zero and every `c>1/2`.

So the artificial `s=1` mode is more exterior in the Cayley coordinate than any RH-relevant zero.

The full completed trace is well behaved because the Euler prime sector and the archimedean split compensate each other. A test that annihilates the prime sector indiscriminately destroys that compensation and leaves an even more exterior deterministic mode to control.

Therefore:

\[
\boxed{
\text{prime-gap annihilation alone cannot close the argument.}
}
\]

This is a route audit, not a theorem that every possible time-domain construction fails. A successful construction must either

1. cancel/control the archimedean block simultaneously; or
2. retain a carefully designed portion of the prime autocorrelation that cancels the `s=1` main term while exposing the off-line residual.

The second option is the live one.

---

## 7. Why "sit on a prime window" recreates the explicit formula

Suppose two narrow lobes are separated by

\[
T=c\log M.
\]

Then only arithmetic shifts with `m` near `M` contribute materially to the cross-lobe prime term. The weighted prime coefficient is

\[
-c\frac{\Lambda(m)}{\sqrt m}.
\]

A multiplicative window of logarithmic width `Delta t/c` contains total von-Mangoldt mass of leading size proportional to its ordinary length in `m`. After the `m^{-1/2}` weight, the local prime main term has scale

\[
\boxed{\sqrt M,}
\]

which is precisely the scale of the `s=1` / `b=1/2` Cayley mode.

An off-line zero at horizontal displacement `a` produces the smaller secondary scale

\[
\boxed{M^a e^{i\gamma\log M}.}
\]

Thus, once the prime window is restored strongly enough to cancel the archimedean main term, the remaining discrimination problem is exactly a smoothed prime-remainder / zero problem again.

This is the correct interpretation of the two-lobe construction: it gives a transparent local form of the explicit formula, not a loophole around it.

---

## 8. Prior-art boundary

The Paley–Wiener theorem for `H^2` of the right half-plane, the Cayley equivalence of disk and half-plane Hardy spaces, the Laguerre basis for `L^2(0,infinity)`, and the shift-semigroup model for multiplication by `e^{-ts}` are classical.

No novelty is claimed for those ingredients.

The estate-specific content recorded here is the exact normalization tying them to the adaptive zeta singular-inner filters, the exact quartet cancellation (6), and the resulting prime-shift/support-difference audit of the proposed RH separator.

Historical priority for that narrower synthesis is unverified.

---

## 9. Status and next target

\[
\boxed{\textbf{RH remains open.}}
\]

The naive gap-only route is killed. The time-domain coordinate survives and sharpens the live arithmetic problem to:

\[
\boxed{
\text{construct a finite Laguerre autocorrelation whose prime window cancels the }s=1\text{ mode,}
\\
\text{but whose residual cannot reproduce the generic-center unique off-line quartet.}
}
\]

That is the next KBK mountain.