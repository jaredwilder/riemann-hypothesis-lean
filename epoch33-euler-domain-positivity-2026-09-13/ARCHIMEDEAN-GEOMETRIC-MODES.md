# Exact archimedean geometric modes in the adaptive Euler trace

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact coefficient decomposition. **RH remains open.**

## 1. Archimedean part of xi'/xi

Write

\[
\frac{\xi'}{\xi}(s)
=A(s)+\frac{\zeta'}{\zeta}(s),
\]

where

\[
\boxed{
A(s)=
\frac1s+\frac1{s-1}
-\frac12\log\pi
+\frac12\psi(s/2).
}
\tag{1}
\]

The adaptive trace uses

\[
s_c(r)=\frac12+c\frac{1-r}{1+r}
\]

and, for `n>=1`, its archimedean coefficients are those of

\[
\frac c2 A(s_c(r)).
\]

The constant term `A(1/2+c)` in the full generating function affects only `n=0`.

## 2. Pole structure of A(s)

The digamma partial fraction expansion shows:

- at `s=0`, the pole of `1/s` is exactly canceled by the pole of `(1/2) psi(s/2)`;
- `A` has a simple pole at `s=1` with residue `+1`;
- `A` has simple poles at
  \[
  s=-2k,\qquad k=1,2,3,\ldots,
  \]
  each with residue `-1`;
- the remaining part is constant with respect to the coefficient extraction relevant for `n>=1` after the convergent partial-fraction differences are grouped.

For a real pole `s_p`, put

\[
u_p=s_p-\frac12,
\qquad
r_p(c)=\frac{c-u_p}{c+u_p}.
\]

Since

\[
s_c(r)-s_p
=\frac{(c+u_p)(r_p-r)}{1+r},
\]
we have

\[
\frac1{s_c(r)-s_p}
=\frac{1+r}{(c-u_p)(1-r/r_p)}.
\]

Therefore, for `n>=1`, a pole of residue `R_p` contributes exactly

\[
\boxed{
\frac{c^2R_p}{c^2-u_p^2}\,r_p^{-n}.
}
\tag{2}
\]

## 3. Exact archimedean coefficient expansion

The `s=1` pole has

\[
u_+=\frac12,
\qquad
r_+(c)=\frac{c-1/2}{c+1/2}\in(0,1).
\]

The gamma poles `s=-2k` have

\[
u_k=-\left(2k+\frac12\right),
\qquad
r_k(c)=
\frac{c+2k+1/2}{c-2k-1/2},
\]
with `|r_k(c)|>1` whenever the denominator is nonzero. At the isolated parameter values where a denominator vanishes, the coefficient is obtained by the corresponding limit and remains harmless for the asymptotic statements below.

Thus, for every `n>=1`,

\[
\boxed{
C_n^{\rm arch}(c)
=
\frac{c^2}{c^2-1/4}\,r_+(c)^{-n}
-
\sum_{k=1}^{\infty}
\frac{c^2}{c^2-(2k+1/2)^2}\,r_k(c)^{-n}.
}
\tag{3}
\]

The series is convergent after the standard digamma partial-fraction grouping. Equation (3) is the archimedean analogue of the zero-side geometric pole expansion.

## 4. Semiclassical arch mode

Let

\[
n_c\sim\tau c,
\qquad
j\sim tc,
\qquad 0\le t\le\sigma.
\]

For the unique growing arch pole,

\[
\log r_+(c)^{-1}
=\log\frac{c+1/2}{c-1/2}
=\frac1c+O(c^{-3}).
\]

Hence

\[
\boxed{
r_+(c)^{-(n_c+j)}
=e^{\tau+t+o(1)}.
}
\tag{4}
\]

Every fixed negative gamma pole has `|r_k|>1` and contributes instead

\[
O(e^{-(4k+1)(\tau+t)+o(1)}).
\]

So the normalized archimedean block is asymptotically a single real phase-zero mode with slow envelope `e^t`.

## 5. Arch mode versus the forbidden optimal-center pole

For a hypothetical off-line pole `u=a+i gamma` at the exact optimal center `c=|u|`, `SEMICLASSICAL-PRIME-POLE-ANGLE.md` gives

\[
q_c=r_c(u)^{-1}
=i\exp\!\left(\operatorname{artanh}\frac ac\right).
\]

Thus over the same block

\[
q_c^j=i^j e^{at+o(1)}.
\]

The dominant arch/pole scalar product is therefore a geometrically oscillating sum

\[
\sum_{j=0}^{J_c}
 e^{(1+a)j/c}\,i^{-j}
\]
whose modulus is uniformly bounded as `c -> infinity`, because its ratio tends `-i`, bounded away from `1`.

Both block norms are of order `sqrt(c)`. Consequently

\[
\boxed{
|\langle \widehat a_c,\widehat p_c\rangle|
=O(c^{-1}).
}
\tag{5}
\]

The decaying gamma modes satisfy the same or stronger phase-separation bound.

Hence the deterministic archimedean vector cannot asymptotically swallow the forbidden pole direction.

## 6. Meaning

The arithmetic split creates an artificial `s=1` pole in the archimedean component, canceled in the full `xi'/xi` by the Euler-product pole of `zeta'/zeta`. Rather than estimate this compensation, the nullspace program can simply annihilate the **known arch coefficient vector itself**.

This costs one linear constraint and removes the entire deterministic archimedean side of the adaptive trace exactly.
