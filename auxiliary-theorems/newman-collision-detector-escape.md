# Conditional Newman collision → determinant-order escape

**Author:** Jared Wilder  
**Source status:** recovered auxiliary theorem from the canonical Pass-4 estate  
**RH / Newman status:** **conditional transport mathematics only** — this note does not assert `Λ>0`, does not prove RH false, and does not establish a global determinant sign failure.

## Setup

Assume, conditionally, a **generic double collision** at a hypothetical positive de Bruijn–Newman threshold `Λ`:

\[
H_\Lambda(x_*)=0,\qquad
H_\Lambda'(x_*)=0,\qquad
A:=H_\Lambda''(x_*)\ne0,\qquad
x_*\ne0.
\]

Let

\[
\delta=\Lambda-t>0.
\]

Using the backward heat equation

\[
\partial_tH=-H_{xx},
\]

Taylor expansion about `(Λ,x_*)` gives

\[
H_{\Lambda-\delta}(x_*+u)
=
A\delta+\frac A2u^2
+O(\delta|u|+|u|^3+\delta^2).
\]

Therefore the colliding pair below threshold has local form

\[
\boxed{
x_\pm(t)
=
x_*\pm i\sqrt{2(\Lambda-t)}+O(\Lambda-t).
}
\]

This is a local conditional asymptotic law. It does **not** assert that a positive threshold exists.

## Product-coordinate angle

Use

\[
\mathcal G_t(z)=H_t(i\sqrt z),
\qquad
\mathcal G_t(z)=a_0\prod_j(1+\alpha_jz).
\]

A zero `x` of `H_t` maps to `z=-x^2`, hence its product parameter is

\[
\alpha=\frac1{x^2}.
\]

For

\[
x=x_*+i\eta,
\]

the angular defect of `α` from the positive real axis is

\[
\boxed{
|\theta|
=
2\arctan\frac{|\eta|}{|x_*|}
+O(\eta^2/|x_*|^2).
}
\]

Thus the square-root physical collision scale becomes a small angular defect in the determinant-product representation.

## Detector-escape theorem

The previously established single-pair angular criterion says that a consecutive determinant cannot detect the conjugate pair while

\[
r|\theta|<\frac\pi2.
\]

Substituting the generic collision scale gives, to leading collision order, the lower threshold

\[
\boxed{
r_{\rm det}(t)
\ge
\frac{\pi}
{4\arctan\!\left(\sqrt{2(\Lambda-t)}/|x_*|\right)}.
}
\]

Consequently

\[
\boxed{
r_{\rm det}(t)
\sim
\frac{\pi|x_*|}
{4\sqrt{2(\Lambda-t)}}
\qquad(t\uparrow\Lambda).
}
\]

A finite physical double collision is therefore encoded, in this single-pair determinant detector, by a first possible direct sign witness escaping to infinite determinant order.

The natural double-scaling coordinate is

\[
\boxed{
\chi=\frac{r\sqrt{\Lambda-t}}{|x_*|},
}
\]

with the single-pair threshold

\[
\boxed{
\chi\approx\frac{\pi}{4\sqrt2}.
}
\]

## Exact scope

This theorem assumes all of the following:

1. a hypothetical positive Newman threshold;
2. a generic double collision with `H''_Λ(x_*) ≠ 0` and `x_* ≠ 0`;
3. the prior single-conjugate-pair determinant angular threshold.

It does **not** prove:

- `Λ>0`;
- RH failure;
- that the first *global* determinant sign failure is caused by one isolated pair;
- the corresponding law for higher-multiplicity collisions;
- the complete many-zero interaction problem.

Its content is a conditional **cross-representation transport theorem**: a square-root collision in physical zero coordinates is pushed to an inverse-square-root escape scale in determinant order.

## Why it belongs in the estate

This theorem explains a historical observation from the determinant campaigns: bounded determinant orders can remain silent arbitrarily close to a hypothetical finite collision. In that local regime, the PTS/physical-zero coordinate sees one finite collision while the consecutive-determinant coordinate pushes the first possible direct single-pair witness toward `r→∞`.

That is a conditioning statement about two exact representations, not a theorem about the actual zeta zeros.

## Novelty boundary

No historical-priority claim is made here. The theorem is published because the exact conditional derivation survived the canonical forensic court and was otherwise buried inside Pass-4 route synthesis. Dedicated prior-art review around de Bruijn–Newman collision asymptotics, PF/Toeplitz representations, and determinant detection remains separate.
