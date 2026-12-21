# Newman collision back-pressure determines the Hausdorff cubic-delay constant

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** conditional zeta-specific theorem; **not an RH proof**  
**Novelty boundary:** local de Bruijn–Newman collision dynamics, logarithmic-derivative zero fields, and Hausdorff moment criteria are classical/adjacent. A July 2026 preprint of Mesut Ismail explicitly names the passage from a local collision model to the full zero flow the “lattice back-pressure” problem. The exact bridge below from the full background zero field to the cubic Hausdorff characteristic-ridge phase, including its resonance condition and fifth-order delay consequence, was not located in the targeted search performed on 2026-09-12. Historical priority remains **unverified**.

## 1. Statement in one line

At a hypothetical **double** de Bruijn–Newman threshold collision, the same logarithmic background field of the other zeros that shifts the collision center also fixes the cubic phase coefficient of the Hausdorff characteristic ridge.

That coefficient is explicit. If it vanishes, the characteristic ridge becomes fifth-order blind.

---

## 2. Local double-collision setup

Let `H_t(x)` satisfy

\[
\partial_t H_t=-\partial_x^2H_t
\]

and assume hypothetically that the de Bruijn–Newman threshold satisfies

\[
\Lambda>0.
\]

Let `a>0` be a double zero of `H_\Lambda`:

\[
H_\Lambda(a)=H_\Lambda'(a)=0,
\qquad
H_\Lambda''(a)\ne0.
\]

Factor locally

\[
\boxed{
H_\Lambda(x)=(x-a)^2G_a(x),
\qquad
G_a(a)\ne0.
}
\tag{1}
\]

Define the logarithmic background field

\[
\boxed{
\beta_a:=\frac{G_a'(a)}{G_a(a)}.
}
\tag{2}
\]

Put

\[
\delta=\Lambda-t,
\qquad
s=\sqrt\delta.
\]

---

## 3. The background field is the collision-center drift

From (1),

\[
H_\Lambda''(a)=2G_a(a),
\qquad
H_\Lambda'''(a)=6G_a'(a),
\]

so

\[
\boxed{
\frac{H_\Lambda'''(a)}{H_\Lambda''(a)}=3\beta_a.
}
\tag{3}
\]

Expanding

\[
H_{\Lambda-\delta}
=H_\Lambda+\delta H_\Lambda''+O(\delta^2)
\]

at the double zero gives the two branches

\[
\boxed{
x_\pm(\Lambda-\delta)
=a\pm i\sqrt2\,s
-2\beta_a s^2
+O(s^3).
}
\tag{4}
\]

Thus the real center of the conjugate pair is

\[
\boxed{
\frac{x_++x_-}{2}
=a-2\beta_a\delta+O(\delta^2).
}
\tag{5}
\]

The surrounding zero field is therefore already visible at the first post-square-root correction to the local collision.

---

## 4. Hausdorff characteristic ridge

For one heat-flow zero `x`, the Hausdorff atom is

\[
K_{n,q}(x)
=4\frac{x^{2q}}{(1+x^2)^{n+q+1}}.
\tag{6}
\]

Write

\[
M=n+1.
\]

The characteristic slope attached to the collision site is

\[
\boxed{q=a^2M.}
\tag{7}
\]

On that exact slope,

\[
\log K_{M-1,a^2M}(x)
=\log4+M F_a(x),
\]

where

\[
F_a(x)=2a^2\log x-(1+a^2)\log(1+x^2).
\tag{8}
\]

The defining stationarity identity is

\[
\boxed{F_a'(a)=0.}
\tag{9}
\]

Moreover,

\[
F_a''(a)=-\frac4{1+a^2},
\]

and

\[
F_a'''(a)
=\frac{4(5a^2+1)}{a(1+a^2)^2}.
\tag{10}
\]

---

## 5. Exact cubic phase coefficient

Insert the collision expansion (4) into (8). Because the first derivative vanishes, the first possible imaginary contribution occurs at cubic order in `s`.

One obtains

\[
\boxed{
\arg K_{M-1,a^2M}(x_+)
=C_a\,M\,s^3+O(Ms^5),
}
\tag{11}
\]

with the conjugate branch carrying the opposite phase, where

\[
\boxed{
C_a
=
\frac{4\sqrt2}{3}
\left[
\frac{6\beta_a}{1+a^2}
-
\frac{5a^2+1}{a(1+a^2)^2}
\right].
}
\tag{12}
\]

The `O(Ms^5)` form, rather than merely `O(Ms^4)`, follows from the branch symmetry

\[
x_+(-s)=\overline{x_+(s)}
\]

and the fact that `F_a` is real analytic on the real axis: the phase is an odd analytic function of `s`. Its linear coefficient is killed by (9), leaving the cubic term, then the fifth-order term.

For the actual integer lattice choose

\[
q_M=\operatorname{round}(a^2M).
\]

Writing

\[
\Delta_M=q_M-a^2M,
\qquad
|\Delta_M|\le\frac12,
\]

adds only an `O(s)` phase term independent of the growing factor `M`. Hence

\[
\boxed{
\arg K_{M-1,q_M}(x_+)
=C_a M s^3+O(Ms^5)+O(s).
}
\tag{13}
\]

---

## 6. Explicit cubic witness barrier

Assume this is the unique positive threshold collision site responsible for all nonreal branches immediately below `Lambda`.

Every real spectral atom contributes positively to the Hausdorff sum. A conjugate pair contributes a positive block whenever its phase has absolute value less than `pi/2`.

If

\[
C_a\ne0,
\]

(13) therefore gives the explicit forbidden-region asymptotic

\[
\boxed{
M
<
\frac{\pi}{2|C_a|\,\delta^{3/2}}
(1-o(1))
\quad\Longrightarrow\quad
H_{M-1,q_M}(\Lambda-\delta)>0.
}
\tag{14}
\]

Equivalently, any negative Hausdorff witness on the characteristic ridge must satisfy

\[
\boxed{
M
\ge
\frac{\pi}{2|C_a|\,\delta^{3/2}}
(1+o(1)).
}
\tag{15}
\]

This makes the earlier qualitative `delta^(-3/2)` delay quantitative.

As before, this is a lower barrier on where a negative witness could occur. It does not assert that a negative witness exists once the barrier is crossed.

---

## 7. Canonical-product back-pressure formula

At the threshold all zeros are real. Under the standard even canonical product

\[
H_\Lambda(x)
=H_\Lambda(0)
\prod_{\gamma>0}
\left(1-\frac{x^2}{\gamma^2}\right)^{m_\gamma},
\tag{16}
\]

with the collision multiplicity

\[
m_a=2,
\]

factor the double zero at `+a` into `(x-a)^2G_a(x)`.

The partner double zero at `-a` contributes `1/a` to the logarithmic derivative of `G_a` at `a`; every other positive zero contributes its reciprocal-distance field. Thus

\[
\boxed{
\beta_a
=
\frac1a
-2a
\sum_{\substack{\gamma>0\\\gamma\ne a}}
\frac{m_\gamma}{\gamma^2-a^2}.
}
\tag{17}
\]

The sum converges under the usual Xi/de Bruijn–Newman zero-density/product hypotheses.

Define

\[
\boxed{
S_a
:=
\sum_{\substack{\gamma>0\\\gamma\ne a}}
\frac{m_\gamma}{\gamma^2-a^2}.
}
\tag{18}
\]

Then (12) becomes

\[
\boxed{
C_a
=
\frac{4\sqrt2}
{3a(1+a^2)^2}
\left[
 a^2+5
-12a^2(1+a^2)S_a
\right].
}
\tag{19}
\]

This is the promised bridge:

> **The cubic Hausdorff witness-delay coefficient is an explicit functional of the entire surrounding threshold zero lattice.**

The local finite collision does not determine its own third-order visibility. The rest of the zero configuration supplies the back-pressure coefficient.

---

## 8. Resonance and fifth-order blindness

The cubic term vanishes exactly when

\[
\boxed{
C_a=0
\iff
\beta_a
=
\frac{5a^2+1}{6a(1+a^2)}.
}
\tag{20}
\]

Equivalently, in zero-field coordinates,

\[
\boxed{
S_a
=
\frac{a^2+5}
{12a^2(1+a^2)}.
}
\tag{21}
\]

Call (20)–(21) the **cubic resonance condition**.

At resonance, odd branch symmetry removes the linear, cubic, and every even power from the characteristic-ridge phase expansion. Hence

\[
\boxed{
\arg K_{M-1,q_M}(x_+)
=O(Ms^5)+O(s).
}
\tag{22}
\]

Therefore, under the same unique-double-collision hypothesis,

\[
\boxed{
M\delta^{5/2}\to0
\quad\Longrightarrow\quad
H_{M-1,q_M}(\Lambda-\delta)>0
}
\tag{23}
\]

for sufficiently small `delta`.

Thus a negative characteristic-ridge witness at cubic resonance cannot occur on the scale

\[
\boxed{M=o(\delta^{-5/2}).}
\tag{24}
\]

This is a stronger conditional blindness regime than the generic double-collision `delta^(-3/2)` scale.

---

## 9. Relation to zero dynamics

The quantity `beta_a` has two simultaneous meanings:

1. by (5), it determines the horizontal `O(delta)` drift of the colliding pair's center;
2. by (12), it determines the cubic `O(M delta^(3/2))` phase of the optimally centered Hausdorff detector.

So a physical-space zero-dynamics observable and a moment-space detector-conditioning observable are the **same scalar field viewed through two coordinate systems**.

This is precisely the kind of cross-representation information that the earlier Hausdorff–Schur Möbius bridge was designed to expose.

---

## 10. Literature boundary

The following are external/classical layers and are not claimed as new:

- the de Bruijn–Newman heat flow and local zero dynamics;
- square-root splitting at a double heat-flow collision;
- logarithmic-derivative representations of zero interactions;
- Hausdorff-moment formulations related to RH;
- local four-body collision models and the terminology “lattice back-pressure.”

In particular, Mesut Ismail, *An Exactly Solvable Four-Body Model for Zero Collisions under the de Bruijn Heat Flow* (July 2026, DOI 10.5281/zenodo.21461961), explicitly isolates passage from the comparison model to the full multi-zero flow as the lattice back-pressure problem.

The present theorem does **not** claim to solve that global dynamical problem. It proves a different exact statement: once the full threshold zero configuration is given, its logarithmic background field enters the Hausdorff characteristic-ridge cubic phase through the explicit formulas (12) and (19).

Targeted searches on 2026-09-12 did not locate the exact back-pressure-to-Hausdorff cubic coefficient, the resonance identity (21), or the resulting fifth-order detector-delay statement (23)–(24).

That search result is only `NO_EXACT_COLLISION_FOUND_IN_TARGETED_SEARCH`, not a settled priority claim.

---

## 11. Non-claims

This note does **not** claim:

- that `Lambda>0`;
- RH or its negation;
- that the threshold collision is double or unique;
- that the cubic resonance condition actually holds for the Riemann heat flow;
- existence of a negative Hausdorff witness at the cubic or fifth-order barrier;
- a solution of the external lattice back-pressure problem;
- settled historical novelty.

It gives an exact conditional bridge from the surrounding threshold zero lattice to the first nontrivial phase seen by the characteristic Hausdorff detector.