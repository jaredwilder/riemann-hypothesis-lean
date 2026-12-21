# Epoch 44 — Stieltjes heat transport and the PTS collision bridge

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact PDE / coefficient-hierarchy synthesis for the de Bruijn–Newman flow. **RH remains open.**

## Executive result

Epoch 43 rewrote RH as a Stieltjes property of the squared central variable and identified the repository's already-certified theta inequality

\[
3I_2^2-I_0I_4>0
\]

as exactly the first nontrivial Stieltjes derivative sign.

This note asks whether a finite number of such signs can be propagated through the de Bruijn–Newman heat flow.

The answer is exact and negative: the Stieltjes hierarchy obeys an infinite nearest-forward transport law. Every rung is driven by the next rung. Thus no finite prefix of derivative/Hankel certificates is dynamically closed.

At the same time, the calculation identifies the geometric event that can destroy the full Stieltjes property: the same real-zero collision / multiple-zero event targeted by the repository's frozen PTS program. The Stieltjes and PTS lanes are therefore two coordinates on the same terminal obstruction.

---

## 1. Heat-flow convention

Use the repository's de Bruijn–Newman normalization

\[
\boxed{\partial_t H_t(x)=-\partial_x^2H_t(x).}
\tag{1}
\]

Each `H_t` is even in `x`.

To put real zeros of `H_t` on the negative real axis of the squared variable, define

\[
\boxed{F_t(y):=H_t(i\sqrt y).}
\tag{2}
\]

Because `H_t` is even, `F_t` is entire in `y`; the square root is only notation.

Equivalently,

\[
H_t(x)=F_t(-x^2).
\]

Differentiating,

\[
H_{xx}=-2F_y-4yF_{yy}.
\]

Hence (1) becomes the exact linear PDE

\[
\boxed{
\partial_tF_t=2F_y+4yF_{yy}.
}
\tag{3}
\]

---

## 2. Nonlinear transport of the logarithmic derivative

Define

\[
\boxed{G_t(y):=2\,\partial_y\log F_t(y)=2\frac{F_y}{F}.}
\tag{4}
\]

Multiplying `F_t` by a nonzero function of `t` changes neither `G_t` nor any formula below.

Write

\[
L=F_y/F=G/2.
\]

From (3),

\[
\frac{F_t}{F}
=2L+4y(L_y+L^2)
=G+2yG_y+yG^2.
\]

Differentiate in `y` and use `G_t=2\partial_y(F_t/F)` to obtain

\[
\boxed{
\partial_tG
=6G_y+4yG_{yy}+2G^2+4yGG_y.
}
\tag{5}
\]

This identity is exact wherever `F_t` is nonzero and hence meromorphically by continuation.

---

## 3. Exact infinite Stieltjes coefficient hierarchy

Expand at the central point

\[
\boxed{
G_t(y)=\sum_{n\ge0}(-1)^n\mu_n(t)y^n.
}
\tag{6}
\]

Substituting (6) into (5) and comparing coefficients gives, for every `n>=0`,

\[
\boxed{
\dot\mu_n
=2(n+1)
\left[
\sum_{k=0}^{n}\mu_k\mu_{n-k}
-(2n+3)\mu_{n+1}
\right].
}
\tag{7}
\]

The first equations are

\[
\dot\mu_0=2(\mu_0^2-3\mu_1),
\]

\[
\dot\mu_1=4(2\mu_0\mu_1-5\mu_2),
\]

\[
\dot\mu_2=6(2\mu_0\mu_2+\mu_1^2-7\mu_3),
\]

and so on.

The decisive structural feature is the term

\[
\boxed{-2(n+1)(2n+3)\mu_{n+1}.}
\]

No finite prefix

\[
\mu_0,\ldots,\mu_N
\]

is dynamically closed.

Therefore a proof strategy of the form

> certify finitely many Stieltjes derivative signs at one time and propagate only those signs to `t=0`

cannot close by finite induction without an independent estimate controlling the next rung / tail.

This is a route boundary, not a failure of the Stieltjes coordinate.

---

## 4. Under real-rootedness the coefficients are zero moments

If all zeros of `H_t` are real and nonzero, write them as

\[
\pm x_j(t).
\]

Then the zeros of `F_t` are

\[
y_j(t)=-x_j(t)^2<0,
\]

and the logarithmic derivative has the Stieltjes expansion

\[
\boxed{
G_t(y)=2\sum_j\frac1{y+x_j(t)^2}.
}
\tag{8}
\]

Consequently

\[
\boxed{
\mu_n(t)=2\sum_j x_j(t)^{-2n-2}>0.
}
\tag{9}
\]

and every Stieltjes Hankel matrix built from `(mu_n(t))` is positive semidefinite.

Thus the full infinite cone encoded by (6), not any finite prefix, is the natural moment image of the real-zero regime.

---

## 5. Collision interpretation

As long as all real zero tracks remain simple, the zeros move continuously and the representation (8) remains in the Stieltjes class.

To leave the real-rooted regime under reverse heat evolution, a conjugate pair cannot appear from nowhere: real zero tracks must first meet in a multiple real zero. At that collision time the logarithmic derivative still has real negative poles with positive integer multiplicities, but immediately beyond a genuine departure from the real axis the corresponding poles of `G_t` leave the negative real `y` axis and the Stieltjes property fails.

Therefore the boundary event for the full Stieltjes cone is the same event targeted by the repository's frozen Positive-Time Simplicity theorem:

\[
\boxed{
H_t(x)=0\Longrightarrow H_t'(x)\ne0
\qquad(0<t\le0.2).
}
\tag{10}
\]

The two programs are now explicitly linked:

\[
\boxed{
\text{Stieltjes moment cone}
\longleftrightarrow
\text{real Newman zero configuration}
\longleftrightarrow
\text{PTS collision exclusion}.
}
\tag{11}
\]

This does not prove PTS. It explains why a finite Stieltjes-rung campaign cannot substitute for PTS and why a global collision theorem would propagate the entire infinite hierarchy at once.

---

## 6. Relation to the frozen terminal chain

The repository's frozen terminal record uses the published bound `Lambda<=0.2` and the Rodgers–Tao lower bound `Lambda>=0`:

\[
PTS
\Longrightarrow \Lambda\le0
\Longrightarrow \Lambda=0
\Longrightarrow RH.
\]

Epoch 44 does not alter that chain. It supplies a second coordinate for its load-bearing theorem.

The practical consequence is strategic:

- extending exact-rational theta certificates to more finite Stieltjes rungs produces valid new theorems but does not create a closed heat-flow induction;
- the globally meaningful target remains collision exclusion / PTS, or an equivalent estimate controlling the entire Stieltjes tail simultaneously.

---

## 7. Verification

`verify_stieltjes_heat.py` checks (7) with exact rational arithmetic on a frozen finite formal series. It independently computes the coefficient of the PDE right-hand side (5) and compares it with the closed formula (7).

The verifier is algebraic. It does not evaluate zeta or claim PTS/RH.

---

## 8. Prior-art boundary

The heat equation, logarithmic-derivative transformations, zero dynamics under de Bruijn–Newman flow, and moment/Stieltjes theory are classical parent mathematics. No broad novelty claim is made for them.

The purpose of this packet is the exact cross-estate synthesis:

1. the Epoch-43 Stieltjes coordinate;
2. the repository's Newman heat convention;
3. the explicit coefficient transport law (7);
4. the identification of finite-prefix nonclosure and its connection to the already-frozen PTS collision target.

Historical priority for the exact displayed hierarchy (7) is unverified.

\[
\boxed{\textbf{RH remains open.}}
\]
