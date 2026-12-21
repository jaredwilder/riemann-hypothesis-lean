# General-Q finite-moment rigidity for symmetric zero configurations

**Author:** Jared Wilder  
**Public release:** 2026-09-14  
**Scope:** finite algebraic rigidity theorem. **This is not a proof of the Riemann Hypothesis and does not establish that zeta zeros satisfy the moment-matching hypothesis below.**

## The theorem

Fix an integer `Q>=1`.

Consider `Q` off-critical reflection quadruples

\[
\frac12\pm d_j\pm i t_j,
\qquad j=1,\dots,Q,
\]

with real `d_j,t_j`, and compare them with `2Q` critical-line conjugate pairs

\[
\frac12\pm i g_\ell,
\qquad \ell=1,\dots,2Q,
\]

with real `g_\ell`.

Assume the two equal-cardinality multisets have matching raw even power sums through order `4Q`:

\[
\sum z^{2m}
\]

is the same for the two multisets for every

\[
m=1,\dots,2Q.
\]

Then necessarily

\[
\boxed{d_j=0\quad\text{for every }j.}
\]

More precisely, if

\[
u_\ell=g_\ell^2\ge0,
\]

then the moment equalities force the multiset identity

\[
\boxed{
\{u_\ell\}_{\ell=1}^{2Q}
=
\{(t_j+i d_j)^2,(t_j-i d_j)^2\}_{j=1}^{Q}.
}
\]

Since the left-hand multiset consists only of nonnegative real numbers, every `d_j` must vanish.

## Proof

Write every point as

\[
\frac12+x.
\]

Both configurations are symmetric under `x -> -x`, so all centered odd power sums vanish.

For each integer `m>=1`,

\[
\sum (1/2+x)^{2m}
=
\sum_{r=0}^{m}
\binom{2m}{2r}
2^{-(2m-2r)}
\sum x^{2r}.
\]

This relation between raw even moments and centered even moments is triangular, with coefficient `1` on the highest centered moment `sum x^{2m}`. Therefore equality of the raw even moments through order `4Q` implies equality of the centered even moments through order `4Q`.

For one off-line quadruple with parameters `(d,t)`, its centered contribution is

\[
\sum_{x\in\{\pm(d+i t),\,\pm(d-i t)\}}x^{2m}
=
2(-1)^m\left[(t+i d)^{2m}+(t-i d)^{2m}\right].
\]

Define

\[
U_{j,+}=(t_j+i d_j)^2,
\qquad
U_{j,-}=(t_j-i d_j)^2.
\]

For the critical-line model, the centered points are `+/- i g_ell`, so the corresponding centered moment is

\[
2(-1)^m\sum_{\ell=1}^{2Q}u_\ell^m,
\qquad u_\ell=g_\ell^2.
\]

Hence for every

\[
m=1,\dots,2Q,
\]

the first `2Q` power sums of the two `2Q`-element multisets

\[
\{u_\ell\}_{\ell=1}^{2Q}
\]

and

\[
\{U_{j,+},U_{j,-}\}_{j=1}^{Q}
\]

agree.

Newton's identities determine the elementary symmetric polynomials, and therefore the monic polynomial with a given `2Q`-element multiset of roots, from the first `2Q` power sums. Thus the two multisets are equal.

Now each `u_ell` is a nonnegative real number. If some `d_j != 0`, then:

- if `t_j != 0`, the numbers `(t_j +/- i d_j)^2` are nonreal;
- if `t_j = 0`, they equal `-d_j^2<0`.

Either case contradicts equality with a multiset of nonnegative reals. Therefore every `d_j=0`.

## What this does and does not say

This theorem says:

> finite matching of the first `2Q` relevant even moments is rigid enough to prevent a `Q`-quadruple off-line configuration from masquerading as `2Q` critical-line conjugate pairs.

It does **not** say:

- that zeta zeros satisfy those finite moment equalities;
- that a critical-line comparison configuration with the required moments always exists;
- that matching some experimentally observed moments proves RH;
- or that this finite algebra replaces any global analytic step.

The result is therefore preserved as a generic finite-moment rigidity lemma, independent of any unresolved RH bridge.

## Provenance

Recovered during the historical RH Round-2 re-mining and promoted here because the general-`Q` strengthening had not previously been given a reader-facing theorem page. Historical novelty is not claimed without a dedicated literature collision search.
