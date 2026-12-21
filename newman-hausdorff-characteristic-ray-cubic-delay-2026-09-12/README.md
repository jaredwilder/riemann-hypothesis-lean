# Newman–Hausdorff characteristic rays and cubic witness delay

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** conditional zeta-specific theorem; **not an RH proof**  
**Novelty boundary:** the de Bruijn–Newman heat flow, Hermite collision scaling, and Hausdorff moment criteria are classical. A targeted search on 2026-09-12 did not locate the full-lattice characteristic-ray law or the cubic-delay consequence below. Historical priority remains **unverified**.

## 1. Executive statement

The previously released Hausdorff collision theorem treated only the boundary row

\[
H_{n,0}=4\sum_j y_j^{n+1}.
\]

The full Hausdorff lattice is

\[
H_{n,q}=4\sum_j y_j^{n+1}(1-y_j)^q,
\qquad
 y=\frac1{1+x^2}.
\]

For one heat-flow zero `x`, its Hausdorff atom is exactly

\[
\boxed{
K_{n,q}(x)
=4\frac{x^{2q}}{(1+x^2)^{n+q+1}}.
}
\tag{1}
\]

Near a hypothetical positive de Bruijn–Newman threshold, a finite collision at `x=a>0` therefore has a distinguished Hausdorff characteristic ray

\[
\boxed{q=a^2(n+1).}
\tag{2}
\]

Along this ray the entire logarithmic derivative of the atom vanishes at the collision site. The usual `sqrt(Lambda-t)` phase sensitivity disappears to first order. For a unique collision site, nearest-integer lattice points along this ray can remain termwise positive until the much deeper scale

\[
\boxed{n\asymp (\Lambda-t)^{-3/2}}
\]

at the level of the phase barrier, rather than the boundary-row scale `(Lambda-t)^(-1/2)`.

This is a conditioning theorem: it identifies a direction in the full Hausdorff lattice that is substantially more blind to the finite Newman collision than the boundary row.

---

## 2. Setup

Let `H_t(x)` be the de Bruijn–Newman heat family in the convention

\[
\partial_t H_t=-\partial_x^2 H_t.
\]

Assume hypothetically that

\[
\Lambda>0.
\]

Let `a>0` be a finite-multiplicity zero of `H_Lambda`. Put

\[
\delta=\Lambda-t,
\qquad
s=\sqrt\delta.
\]

For a Hermite branch with Hermite zero `xi`, the standard local collision law is

\[
\boxed{
x_\xi(\Lambda-\delta)
=a+2i\xi s+O(s^2).
}
\tag{3}
\]

The Hausdorff/PF Möbius coordinate is

\[
y=\frac1{1+x^2}.
\]

Hence

\[
y^{n+1}(1-y)^q
=
\frac{x^{2q}}{(1+x^2)^{n+q+1}},
\]

which gives (1).

---

## 3. Exact characteristic-ray identity

Write

\[
L_{n,q}(x)
:=
\log K_{n,q}(x)-\log 4
=
2q\log x-(n+q+1)\log(1+x^2).
\]

Direct differentiation gives

\[
\boxed{
L'_{n,q}(x)
=
\frac{2\left[q-(n+1)x^2\right]}
{x(1+x^2)}.
}
\tag{4}
\]

Therefore at the real collision site `x=a`,

\[
\boxed{
L'_{n,q}(a)=0
\iff
q=a^2(n+1).
}
\tag{5}
\]

So the characteristic ray is not merely an angular cancellation. At (2), the **full complex logarithmic derivative** vanishes: first-order radial and angular sensitivity disappear simultaneously.

This is the Newman-flow realization of the exact Hausdorff/Beta saddle identity already isolated elsewhere in this repository.

---

## 4. Full-lattice first-order phase law

Let

\[
M=n+1,
\qquad
\Delta=q-a^2M.
\]

Using (3) in (4), the local phase of the atom satisfies

\[
\boxed{
\arg K_{n,q}(x_\xi)
=
\frac{4\xi}{a(1+a^2)}
\left[q-a^2(n+1)\right]s
+O\!\left((n+q+1)s^2\right).
}
\tag{6}
\]

In particular, the boundary row `q=0` gives

\[
\arg K_{n,0}(x_\xi)
=
-\frac{4a\xi}{1+a^2}(n+1)s
+O((n+1)s^2),
\]

recovering the earlier Hausdorff boundary-row phase constant.

Equation (6) upgrades that boundary theorem to the entire `(n,q)` lattice.

---

## 5. Why the characteristic ray is cubic

Substitute

\[
q=a^2M+\Delta.
\]

Then the logarithm splits exactly as

\[
L_{n,q}(x)
=
M F_a(x)+\Delta G(x),
\tag{7}
\]

where

\[
F_a(x)=2a^2\log x-(1+a^2)\log(1+x^2),
\]

and

\[
G(x)=2\log x-\log(1+x^2).
\]

The key point is

\[
\boxed{F_a'(a)=0.}
\tag{8}
\]

Now put

\[
h=x_\xi-a=2i\xi s+O(s^2).
\]

Because `F_a` has real Taylor coefficients at the real point `a` and its linear term vanishes,

\[
\operatorname{Im}F_a(a+h)=O(s^3).
\]

Meanwhile

\[
\operatorname{Im}G(a+h)=O(s).
\]

Therefore

\[
\boxed{
\arg K_{n,q}(x_\xi)
=O\!\left(Ms^3+|\Delta|s\right).
}
\tag{9}
\]

This is the cubic-blindness law.

If `|Delta|` stays bounded, the first term capable of growing with the Hausdorff index is of size

\[
M\delta^{3/2},
\]

not `M sqrt(delta)`.

---

## 6. Integer characteristic ridge

For every integer `M>=1`, choose

\[
\boxed{
q_M=\operatorname{round}(a^2M).
}
\tag{10}
\]

Then

\[
|q_M-a^2M|\le\frac12.
\]

Thus exact rationality of `a^2` is unnecessary: the integer Hausdorff lattice always contains a bounded-distance characteristic ridge.

Along any sequence `delta -> 0` and `M=M(delta)` satisfying

\[
\boxed{M\delta^{3/2}\to0,}
\tag{11}
\]

(9) gives

\[
\arg K_{M-1,q_M}(x_\xi)\to0
\]

for every branch in the finite collision cluster.

---

## 7. Unique-collision-site positivity theorem

Assume that in a one-sided neighborhood below the hypothetical positive threshold all nonreal zeros come from **one positive collision site** `a`; the standard threshold reduction supplies only finitely many nonreal branches there, while all remaining zeros are real.

For real zeros,

\[
y=\frac1{1+x^2}\in(0,1),
\]

so every real Hausdorff atom is positive.

For a nonreal branch and its conjugate, the pair contribution is

\[
8|y|^{n+1}|1-y|^q
\cos\!\left(\arg K_{n,q}\right).
\tag{12}
\]

By (9)–(11), along the integer characteristic ridge every such phase tends to zero whenever

\[
M\delta^{3/2}\to0.
\]

Hence all conjugate-pair blocks are positive for sufficiently small `delta`, and therefore

\[
\boxed{
H_{M-1,q_M}(\Lambda-\delta)>0
}
\tag{13}
\]

for all sufficiently small `delta` along every sequence obeying (11).

### Consequence

A negative Hausdorff witness constrained to bounded distance from the characteristic ridge **cannot occur on the scale**

\[
M=o(\delta^{-3/2}).
\]

Thus the phase-barrier scale along the characteristic ridge is

\[
\boxed{\delta^{-3/2},}
\tag{14}
\]

whereas the boundary row `q=0` has the previously proved barrier scale

\[
\boxed{\delta^{-1/2}.}
\tag{15}
\]

The full Hausdorff lattice is therefore strongly anisotropic near a finite Newman collision.

---

## 8. Explicit double-collision cubic coefficient

Suppose the threshold zero at `a` is exactly double. Put

\[
A=H_\Lambda''(a)\ne0,
\qquad
B=H_\Lambda'''(a).
\]

Expanding

\[
H_{\Lambda-\delta}=H_\Lambda+\delta H_\Lambda''+O(\delta^2)
\]

at the double zero gives

\[
\boxed{
x_\pm(\Lambda-\delta)
=a\pm i\sqrt2\,s
-\frac{2B}{3A}s^2
+O(s^3).
}
\tag{16}
\]

On the exact characteristic ray `q=a^2M`, one has

\[
L''(a)=-\frac{4M}{1+a^2},
\]

and

\[
L'''(a)=
\frac{4M(5a^2+1)}{a(1+a^2)^2}.
\]

Consequently the phase is

\[
\boxed{
\arg K_{M-1,a^2M}(x_+)
=
C_\Lambda(a)\,M\,s^3
+O(Ms^4),
}
\tag{17}
\]

with

\[
\boxed{
C_\Lambda(a)
=
\frac{4\sqrt2}{3}
\left[
\frac{2B}{A(1+a^2)}
-
\frac{5a^2+1}{a(1+a^2)^2}
\right].
}
\tag{18}
\]

The conjugate branch has the opposite phase.

If the coefficient in (18) vanishes, the ridge is even more phase-blind; this only delays a sign witness further.

For the nearest-integer ridge `q=a^2M+Delta`, `|Delta|<=1/2`, the leading additional phase is

\[
\frac{2\sqrt2\,\Delta}{a(1+a^2)}s,
\]

which still tends to zero and does not alter the `M s^3` growing scale.

---

## 9. Geometric interpretation

The boundary row sees the collision transversely and pays the familiar inverse-square-root witness escape:

\[
q=0
\quad\Longrightarrow\quad
n_{\rm barrier}\sim\delta^{-1/2}.
\]

The characteristic ridge follows the Beta-filter saddle associated with the collision radius. There the scalar filter is stationary at the very spectral atom being perturbed, so the finite collision is hidden to first order:

\[
q\approx a^2(n+1)
\quad\Longrightarrow\quad
n_{\rm barrier}\sim\delta^{-3/2}
\]

at the level of the phase guarantee for a unique collision site.

So the full Hausdorff criterion does not have one conditioning exponent. It has a **direction-dependent witness geometry**.

---

## 10. Literature boundary

Relevant classical/external layers include:

- de Bruijn and Newman heat deformation;
- Rodgers–Tao and related de Bruijn–Newman zero-dynamics work;
- Hermite scaling of finite-multiplicity heat collisions;
- Hausdorff moment criteria for genus-zero entire functions and RH, including Ruiming Zhang (2023);
- elementary Beta-filter saddle calculus.

Targeted searches on 2026-09-12 for combinations of de Bruijn–Newman collisions, Hausdorff finite-difference indices, Beta-filter phase sensitivity, characteristic rays, and a `delta^(-3/2)` witness scale did not locate the exact theorem (6)–(14).

That is only `NO_EXACT_COLLISION_FOUND_IN_TARGETED_SEARCH`, not a settled novelty claim.

---

## 11. What is not claimed

This note does **not** claim:

- that `Lambda>0`;
- RH or its negation;
- existence of a negative Hausdorff witness at either barrier scale;
- that every threshold has a unique collision site;
- that the cubic coefficient (18) is nonzero;
- that every possible Hausdorff proof strategy is badly conditioned;
- settled historical novelty.

It proves a conditional full-lattice phase law and, under a unique finite collision site, a cubic-delay positivity regime along an explicit integer characteristic ridge.