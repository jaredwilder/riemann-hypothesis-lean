# Smooth positive Fourier kernels can have infinitely many simultaneous Newman-style threshold collisions

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact negative-control theorem; **not an RH result by itself**

## 1. Why this strengthening matters

A discrete positive-measure control already shows that positivity, evenness, Fourier structure and the exact de Bruijn tilt do not force a unique threshold collision.

One could still hope that **smoothness and strict positivity of the kernel** repair uniqueness.

They do not.

The following explicit Gaussian-mixture kernel is smooth, strictly positive, even, and supports an exact backward-heat family with infinitely many simultaneous double collisions at its threshold.

---

## 2. Smooth positive even kernel

Let

\[
\varphi(u)=\frac1{\sqrt{2\pi}}e^{-u^2/2}
\]

and define

\[
\boxed{
W(u)
=\frac12\varphi(u)
+\frac14\varphi(u-2)
+\frac14\varphi(u+2).
}
\tag{1}
\]

Then `W` is:

- `C^infinity`;
- strictly positive on the real line;
- even;
- rapidly decaying;
- a probability density.

For

\[
t<\frac12,
\]

define the de Bruijn-style tilted Fourier transform

\[
\boxed{
H_t(z)
=\int_{\mathbb R}e^{tu^2}W(u)e^{izu}\,du.
}
\tag{2}
\]

The restriction `t<1/2` is exactly the Gaussian integrability range and includes the full interval `0<t<=0.2` relevant to the present PTS program.

---

## 3. Exact closed form

Put

\[
d=1-2t>0.
\]

Completing the square in each Gaussian component gives

\[
\boxed{
H_t(z)
=
\frac{e^{-z^2/(2d)}}{2\sqrt d}
\left[
1+e^{4t/d}\cos\left(\frac{2z}{d}\right)
\right].
}
\tag{3}
\]

The Gaussian prefactor is entire and zero-free, so every zero is determined by the bracket.

---

## 4. Exact backward heat equation

Either differentiating under the integral in (2), or differentiating (3) directly, gives

\[
\boxed{
\partial_tH_t=-\partial_z^2H_t.
}
\tag{4}
\]

Thus this is not merely a family with similar zero pictures. It obeys the exact same backward heat PDE as the de Bruijn–Newman family.

---

## 5. Threshold geometry

### At the threshold `t=0`

Equation (3) becomes

\[
\boxed{
H_0(z)=e^{-z^2/2}\cos^2z.
}
\tag{5}
\]

Therefore

\[
\boxed{
z_k=\frac\pi2+k\pi,
\qquad k\in\mathbb Z,
}
\tag{6}
\]

are all double real zeros.

There are infinitely many distinct simultaneous collision sites.

### For `0<t<1/2`

The zero equation is

\[
\cos\left(\frac{2z}{d}\right)
=-e^{-4t/d}.
\tag{7}
\]

Now

\[
-e^{-4t/d}\in(-1,0).
\]

For a real constant `c` with `|c|<1`, every solution of `cos w=c` is real: if `w=x+iy`, the imaginary part is `-sin x sinh y`; a nonzero `y` would force `sin x=0`, after which the real part has absolute value `cosh y>1`, contradiction.

Hence every zero of `H_t` is real. Because the right-hand side lies strictly inside `(-1,1)`, all zeros are simple.

So

\[
\boxed{
0<t<1/2
\Longrightarrow
H_t\text{ has only simple real zeros}.
}
\tag{8}
\]

### For `t<0`

Now

\[
-e^{-4t/d}<-1.
\]

There are no real solutions of (7), although the entire function has complex solutions.

Thus

\[
\boxed{
t<0
\Longrightarrow
H_t\text{ has no real zeros}.
}
\tag{9}
\]

Therefore the exact local/global threshold on its full integrability interval is

\[
\boxed{\Lambda_W=0.}
\tag{10}
\]

---

## 6. Smooth-positive uniqueness no-go

The example proves that a unique threshold collision cannot follow merely from:

1. a smooth strictly positive even kernel;
2. Fourier/cosine-transform structure;
3. the exact exponential `e^(t u^2)` de Bruijn tilt;
4. the exact backward heat equation;
5. simple real zeros throughout an open positive-time interval; and
6. a real-rooted threshold.

All six hold here, but the threshold has infinitely many distinct simultaneous double zeros.

---

## 7. What remains genuinely Riemann-specific

This control moves the uniqueness frontier again.

If the actual Riemann heat family has a unique positive threshold collision site, the reason must use structure absent from this smooth Gaussian-mixture model. Candidate sources include:

- the super-exponential theta-kernel tail rather than Gaussian decay;
- the exact theta-series shell hierarchy;
- special differential or variation identities of `Phi`;
- the asymptotic zero-density and spacing law of Xi;
- arithmetic information inherited from zeta;
- or another global invariant specific to the Riemann kernel.

The statement

\[
\text{smooth positive de Bruijn kernel}
\Longrightarrow
\text{unique threshold collision}
\]

is false.

The surviving target is narrower:

\[
\boxed{
\text{specific Riemann theta-kernel structure}
\Longrightarrow
\text{restriction on simultaneous threshold collisions}.
}
\tag{11}
\]

---

## 8. Relation to PTS

This control also clarifies why a direct PTS proof cannot rely on generic positivity/smoothness alone. The model has a perfectly smooth positive kernel and nevertheless develops multiple zeros exactly at its threshold.

The PTS derivative-ratchet, transversality, high-zero, or arithmetic engines therefore need to exploit quantitative properties of the actual Riemann kernel rather than a broad positivity class.

---

## 9. What is not claimed

This note does **not** claim:

- that the Gaussian mixture has the super-exponential decay of the Riemann kernel;
- that the actual Riemann threshold has multiple collision sites;
- that theta-kernel structure cannot enforce uniqueness;
- RH or its negation.

It proves that smoothness and strict positivity do not supply the missing uniqueness theorem.