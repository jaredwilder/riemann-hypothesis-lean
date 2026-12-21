# Finite analytic information cannot exclude a remote quartet — corrected theorem

**Author:** Jared Wilder  
**Status:** adjudication repair of Epoch-32 K7. The original source deformation is retracted; the replacement below is elementary and exact.

## 1. Why the source proof fails

Epoch 32 used

\[
q_{\rm old}(w)=
\frac{(w^2-(a+iY)^2)(w^2-(a-iY)^2)}{(w^2+Y^2)^2}
\]

and asserted that multiplying an xi-like entire function by this factor preserves entire-ness.

For `a>0`, at `w=iY` the denominator has a double zero while

\[
(w^2-(a+iY)^2)(w^2-(a-iY)^2)
\neq0.
\]

Thus `q_old` has a pole. The original K7 construction is invalid.

## 2. Entire replacement

Fix `0<a<1/2` and `Y>0`. Define

\[
\boxed{
q_{a,Y}(w)
=
\frac{(w^2-(a+iY)^2)(w^2-(a-iY)^2)}{(a^2+Y^2)^2}.
}
\tag{1}
\]

Then:

- `q_(a,Y)` is a polynomial, hence entire;
- it is even in `w`;
- it has real coefficients, hence is real on the real axis;
- `q_(a,Y)(0)=1`;
- its zeros are exactly
  \[
  w=\pm(a+iY),\qquad w=\pm(a-iY),
  \]
  a functional-equation/conjugation symmetric quartet.

Expansion gives

\[
\boxed{
q_{a,Y}(w)-1
=
\frac{2(Y^2-a^2)w^2+w^4}{(a^2+Y^2)^2}.
}
\tag{2}
\]

## 3. Uniform compact invisibility

On `|w|<=H`,

\[
|q_{a,Y}(w)-1|
\le
\frac{2H^2}{a^2+Y^2}
+
\frac{H^4}{(a^2+Y^2)^2}.
\tag{3}
\]

Therefore

\[
q_{a,Y}\to1
\]

uniformly on every fixed compact set as `Y -> infinity`.

More strongly, because (2) is a degree-four polynomial whose nonconstant coefficients tend to zero, for every fixed derivative order `k`,

\[
\boxed{
\max_{0\le j\le k}\sup_{|w|\le H}
|q_{a,Y}^{(j)}(w)-\mathbf1_{j=0}|
\to0.
}
\tag{4}
\]

## 4. Correct no-go theorem

Let `X(w)` be any even real entire function of order at most one. Then

\[
X_Y(w)=X(w)q_{a,Y}(w)
\]

has the same even/reality symmetries and still has order at most one, while carrying the additional quartet in (1).

For every compact `K` and every finite jet order `k`,

\[
X_Y\to X
\quad\text{in }C^k(K).
\]

Consequently:

> **Any certificate that depends only continuously on finitely many compact analytic data/finite jets, together with evenness, reality and order-one growth, cannot by itself exclude all sufficiently high off-line quartets.**

The escape must use information not preserved by this deformation, e.g. genuinely zeta-specific arithmetic structure or a global condition that is not encoded by a fixed finite compact jet.

## 5. What this theorem does not say

It does not prove that the Euler product is the unique possible escape. It does not rule out a finite proof of RH. It rules out a named information model: a stable certificate built only from fixed finite compact analytic data and generic xi symmetries.

## 6. Improvement over the source K7

The source's `Y ~ a/sqrt(epsilon)` visibility scale came from the faulty rational deformation. The repaired deformation has compact perturbation size of order

\[
H^2/Y^2,
\]

so the natural fixed-compact invisibility scale is instead

\[
Y\gtrsim H/\sqrt{\epsilon},
\]

up to constants and the requested jet order.
