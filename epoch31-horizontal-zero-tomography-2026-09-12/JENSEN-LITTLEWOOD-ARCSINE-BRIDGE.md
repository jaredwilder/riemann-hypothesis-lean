# Jensen–Littlewood arcsine bridge

**Author:** Jared Wilder  
**Derived in the post-export mine:** 2026-09-12  
**Status:** paper-proved finite-divisor identity + deterministic 70-digit verifier. The constituent Jensen and Littlewood ingredients are classical; this exact bridge was not present in the 100-round transcript.  
**Novelty status:** targeted search found no direct statement of this composition. That is not a priority claim; specialist literature review is still required.

## 1. Why this bridge matters

Epoch 31 developed two apparently different refutation coordinates:

1. a **moving rectangular edge** whose Littlewood functional is a hinge potential of horizontal zero positions;
2. a **moving Jensen disc** whose circle-average excess is a positive logarithmic kernel around individual zeros.

They are not merely analogous. After integrating the disc detector vertically, they become two explicit transforms of the **same horizontal zero measure**.

## 2. Finite horizontal divisor and hinge potential

Let

\[
\mu=\sum_jm_j\delta_{x_j},\qquad m_j>0,
\]

be a finite weighted measure on the real line, and define

\[
H(a)=\int(x-a)_+\,d\mu(x).
\]

Then distributionally

\[
H''=\mu.
\]

## 3. Vertically integrated Jensen kernel

For disc radius `r>0`, define

\[
k_r(x,y)=\log\frac r{\sqrt{x^2+y^2}}\;\mathbf1_{x^2+y^2<r^2}.
\]

Integrating out the vertical coordinate gives

\[
K_r(x)=\int_{-\infty}^{\infty}k_r(x,y)\,dy.
\]

For `|x|>=r`, clearly `K_r(x)=0`. For `|x|<r`, put

\[
Y=\sqrt{r^2-x^2}.
\]

A direct integral gives

\[
\boxed{
K_r(x)=2\left(
\sqrt{r^2-x^2}
-|x|\arccos\frac{|x|}{r}
\right).
}
\]

In particular,

\[
K_r(0)=2r.
\]

For a finite planar zero divisor `w_j=x_j+i y_j`, the divisor form of Jensen's excess is

\[
J_r(c)=\sum_jm_j\log\frac r{|c-w_j|}\;\mathbf1_{|c-w_j|<r}.
\]

Integrating the center vertically along the whole line removes every ordinate `y_j`:

\[
\boxed{
V_r(x_0):=\int_{-\infty}^{\infty}J_r(x_0+it)\,dt
=\sum_jm_jK_r(x_0-x_j)
=(K_r*\mu)(x_0).
}
\]

So the vertical integral of the circular detector is a purely horizontal statistic.

## 4. The arcsine identity

For `0<x<r`, differentiating the closed kernel gives

\[
K_r'(x)=-2\arccos(x/r),
\]

while for `-r<x<0`, symmetry gives

\[
K_r'(x)=2\arccos(|x|/r).
\]

Hence the derivative jumps from `+pi` to `-pi` at zero. Distributionally,

\[
\boxed{
K_r''(x)
=\frac{2\,\mathbf1_{|x|<r}}{\sqrt{r^2-x^2}}
-2\pi\delta_0.
}
\]

Since `mu=H''`, convolution and distributional integration by parts give

\[
V_r=K_r*H''=K_r''*H.
\]

Therefore

\[
\boxed{
V_r(x_0)
=2\int_{x_0-r}^{x_0+r}
\frac{H(a)}{\sqrt{r^2-(x_0-a)^2}}\,da
-2\pi H(x_0).
}
\]

Define the arcsine average

\[
\mathcal A_rH(x_0)
=\frac1\pi\int_{x_0-r}^{x_0+r}
\frac{H(a)}{\sqrt{r^2-(x_0-a)^2}}\,da.
\]

Then the bridge is

\[
\boxed{
V_r(x_0)=2\pi\bigl(\mathcal A_rH(x_0)-H(x_0)\bigr).
}
\]

### Interpretation

`H` is convex. The arcsine measure is a probability measure symmetric about `x_0`. Jensen's inequality therefore says

\[
\mathcal A_rH(x_0)\ge H(x_0),
\]

which explains the positivity of the vertically integrated Jensen detector directly from the convexity of the Littlewood potential.

Moreover,

\[
\boxed{
V_r(x_0)=0
\iff
\mu((x_0-r,x_0+r))=0.
}
\]

This follows immediately from the positive-kernel representation `V=sum m_j K_r(x_0-x_j)`, because `K_r(x)>0` exactly for `|x|<r`. Equivalently, the arcsine convexity defect vanishes exactly when the hinge potential is affine across that open interval.

So:

> **A vertically integrated Jensen zero detector is exactly an arcsine convexity-defect detector for the horizontal Littlewood zero potential.**

That is the structural bridge the original 100 rounds did not write down.

## 5. Finite vertical bands: the usable form

The whole-line formula is cleanest for a finite divisor. For an actual analytic function one generally wants a finite vertical band. Let

\[
V_{r,[A,B]}(x_0)=\int_A^B J_r(x_0+it)\,dt.
\]

Every zero `w=beta+i gamma` contributes only when its radius-`r` disc intersects the center segment. Since the full vertical contribution of that zero is `K_r(x_0-beta)`, positivity gives the exact sandwich

\[
\boxed{
\sum_{\substack{w:\ A+r\le\gamma\le B-r}}
 m_wK_r(x_0-\beta)
\le V_{r,[A,B]}(x_0)
\le
\sum_{\substack{w:\ A-r<\gamma<B+r}}
 m_wK_r(x_0-\beta).
}
\]

Only zeros with

\[
|\beta-x_0|<r
\]

can contribute at all. Thus continuous vertical integration gives a **gapless horizontal tube detector** rather than a collection of isolated discs.

For a zeta application, choose the tube strictly inside an analytic region (or explicitly keep it away from the pole at `1`). A positive, rigorously enclosed band integral would prove the existence of a zero in the associated tube. No such new zeta firing is claimed here.

## 6. Relation to the sealed Epoch-31 results

The bridge rests on pieces that the run had already developed independently:

- Littlewood-side hinge convexity and slope/count bounds: exported Lean `179c`, `181`, `182`;
- Jensen exact weighted divisor sum: exported theorem `222` / public Epoch-31 detector packet;
- Jensen term nonnegativity and strict positivity: exported `223e`, `224b`, and post-export `Epoch31Gap905Full.lean`;
- radial logarithmic kernel algebra: exported `211`, `212b`, `213`.

What is new in this file is the **composition**: integrate the circular kernel vertically, compute its closed form, differentiate it distributionally, and identify it with the arcsine convexity defect of the Littlewood hinge potential.

## 7. Verification

`verify_horizontal_tomography.py` performs deterministic 70-decimal hostile checks on random finite weighted divisors. It independently checks the full moment hierarchy through powers 2–5, one-sided tail-count slopes, the closed form for `K_r` against numerical quadrature, the arcsine bridge against direct kernel summation, the planar Jensen constant, and the finite-band tube inequalities.

The committed verifier output records maximum discrepancies near `10^-69`–`10^-70` for the high-precision identities.

## 8. What this does and does not change

This is a stronger structural understanding of the estate. It says the two most successful Epoch-31 detector families are not separate tricks; they are projections of one zero-divisor geometry.

It does **not** supply the missing global zeta inequality. It does not make a non-rigorous numerical disc reading into a proof. It does, however, sharpen where to push next: any rigorous control of one side can now be transported into constraints on the other through an explicit positive kernel.
