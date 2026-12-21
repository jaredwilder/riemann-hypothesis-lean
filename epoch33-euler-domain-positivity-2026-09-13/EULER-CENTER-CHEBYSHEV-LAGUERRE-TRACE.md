# Direct Euler-center Chebyshev trace at s = 3/2

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact RH-equivalent specialization of the Euler-point Hausdorff coordinate. **RH remains open.**  
**Prior-art boundary:** Cayley/Chebyshev trace criteria for RH are occupied territory. In particular, Rouyea–Bourgeois (August 2026) develop a cubic Chebyshev trace and an exact Laguerre–Hardy prime-filter hierarchy. The formulas below are recorded as a simpler direct specialization of `EULER-POINT-HAUSDORFF-CRITERION.md`, not as a priority claim for the broad method.

## 1. Start from the Euler-point Hausdorff sequence

Take `x=1` in the Euler-point criterion. Then

\[
u_0=1,
\qquad
s_0=\frac32.
\]

Let

\[
F(\lambda)=u\frac{\xi'}{\xi}\!\left(\frac12+u\right),
\qquad
\lambda=-u^{-2},
\]
and write

\[
G(z):=F(-1+z)=\sum_{k\ge0}A_k z^k.
\tag{1}
\]

Under RH,

\[
A_k=\int_0^1 y^k\,d\mu(y)
\]
for the positive Hausdorff measure supplied by the reciprocal-square zero nodes.

## 2. Chebyshev trace

Define

\[
\boxed{
C_n:=\int_0^1 T_n(1-2y)\,d\mu(y),
}
\tag{2}
\]
where `T_n` is the first-kind Chebyshev polynomial.

Under RH,

\[
\boxed{|C_n|\le A_0}
\qquad(n\ge0)
\tag{3}
\]
by `|T_n|<=1` on `[-1,1]`.

The classical generating function

\[
\sum_{n\ge0}T_n(x)r^n
=\frac{1-rx}{1-2rx+r^2}
\]
gives, after inserting `x=1-2y`,

\[
\sum_{n\ge0}C_nr^n
=
\frac{A_0}{2}
+
\frac{1+r}{2(1-r)}
G\!\left(-\frac{4r}{(1-r)^2}\right).
\tag{4}
\]

## 3. Exact collapse to xi'/xi

At

\[
z=-\frac{4r}{(1-r)^2},
\]
we have

\[
\lambda=-1+z
=-\frac{(1+r)^2}{(1-r)^2}.
\]

Choosing the branch agreeing with `u=1` at `r=0`,

\[
u=\frac{1-r}{1+r}.
\]

Therefore

\[
\frac{1+r}{1-r}F(\lambda)
=
\frac{\xi'}{\xi}\!\left(\frac12+\frac{1-r}{1+r}\right).
\]

Since

\[
\frac12+\frac{1-r}{1+r}
=\frac{3-r}{2(1+r)},
\]
(4) becomes

\[
\boxed{
\sum_{n\ge0}C_nr^n
=
\frac12\frac{\xi'}{\xi}\!\left(\frac32\right)
+
\frac12\frac{\xi'}{\xi}\!\left(
\frac{3-r}{2(1+r)}
\right).
}
\tag{5}
\]

The Möbius map

\[
\boxed{
s(r)=\frac{3-r}{2(1+r)}
=-\frac12+\frac2{1+r}}
\tag{6}
\]
maps the unit disk conformally onto the half-plane `Re s>1/2`, with `r=0` corresponding to `s=3/2`.

Hence an off-line zero in `Re s>1/2` produces a genuine pole of the right side of (5) inside the unit disk. Conversely, under RH the Hausdorff representation gives (3).

Thus

\[
\boxed{
RH
\iff
\sup_{n\ge0}|C_n|\le A_0.
}
\tag{7}
\]

Boundedness of the trace is already enough, since a pole inside the disk would force an exponential coefficient escape.

## 4. Exact prime filters

Write `ell(s)=xi'(s)/xi(s)`. The prime part in the Euler half-plane is

\[
\ell_{\rm prime}(s)
=-\sum_{m\ge2}\frac{\Lambda(m)}{m^s}.
\]

Put `L=log m`. From (6),

\[
m^{-s(r)}
=m^{-3/2}
\exp\!\left(\frac{2Lr}{1+r}\right).
\tag{8}
\]

The generalized Laguerre generating function

\[
\sum_{n\ge0}L_n^{(-1)}(2L)(-r)^n
=
\exp\!\left(\frac{2Lr}{1+r}\right)
\tag{9}
\]
therefore gives, for every `n>=1`,

\[
\boxed{
C_n^{\rm prime}
=-\frac12(-1)^n
\sum_{m\ge2}
\frac{\Lambda(m)}{m^{3/2}}
L_n^{(-1)}(2\log m).
}
\tag{10}
\]

For `n=0`, both terms in (5) contribute the center value, so

\[
\boxed{
C_0^{\rm prime}
=-\sum_{m\ge2}\frac{\Lambda(m)}{m^{3/2}}.
}
\tag{11}
\]

The first filters are

\[
L_1^{(-1)}(2L)=-2L,
\]
\[
L_2^{(-1)}(2L)=2L(L-1),
\]
\[
L_3^{(-1)}(2L)
=-\frac43L^3+4L^2-2L.
\]

Thus the Euler-centered trace has an entirely explicit nonoscillatory prime-filter hierarchy.

## 5. What this coordinate buys and what it does not

This is not a proof of RH and not a new generic Chebyshev criterion. Its operational advantages are:

- the center is the ordinary Euler-product point `s=3/2`;
- every prime coefficient is an absolutely convergent real sum;
- an off-line zero becomes an interior pole in one fixed disk;
- the lossless change from Hausdorff moments to Chebyshev trace turns positivity into the boundedness statement (7).

Its limitation is equally clear. A zero at height `gamma` and horizontal displacement `a` maps only `O(a/gamma^2)` inside the unit circle at this fixed center. Hence the trace order needed to expose a very high defect is quadratic in height, in agreement with `CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md`.

The difficult theorem remains a uniform all-order bound on the completed trace or an arithmetic recurrence compressing that order.