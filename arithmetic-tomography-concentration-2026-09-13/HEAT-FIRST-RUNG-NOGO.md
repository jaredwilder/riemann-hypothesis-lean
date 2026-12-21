# Heat/tomography coupling: first Laguerre positivity is not a support theorem

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact negative result using a classical counterexample pattern. No novelty claim for the Laguerre inequality or counterexample phenomenon.

The estate's heat-flow package organizes the first Laguerre witness

\[
\mathcal L_1[f](x)=f'(x)^2-f(x)f''(x).
\]

For a real entire function with only real zeros, this is nonnegative on the real axis. At a real zero it equals `f'(x)^2`, so strict positivity is useful for simplicity certification.

It is tempting to couple this to the planar Jensen tomograph and hope that

\[
\mathcal L_1[f](x)>0\quad\forall x\in\mathbb R
\]

forces the zero divisor onto the real axis.

It does not.

Take

\[
f(z)=z(z^2+1)=z^3+z.
\]

Its zeros are

\[
0,\quad i,\quad -i,
\]

so the planar zero divisor is not supported on the real axis. But

\[
f'(x)=3x^2+1,
\qquad
f''(x)=6x,
\]

and therefore

\[
\boxed{
\mathcal L_1[f](x)
=(3x^2+1)^2-(x^3+x)(6x)
=3x^4+1>0
}
\]

for every real `x`.

Hence

\[
\boxed{
\mathcal L_1>0\text{ on }\mathbb R
\not\Longrightarrow
\text{real-rootedness / tomographic support on }\mathbb R.
}
\]

This does not kill the estate's all-order Laguerre hierarchy or PTS program. It kills only the shortcut from the first rung to full support confinement.

The positive heat result remains what the estate already identified: `L1` is a local simplicity witness and its transport is coupled to higher rungs. A global real-rootedness theorem needs stronger/all-order information, not first-rung positivity alone.
