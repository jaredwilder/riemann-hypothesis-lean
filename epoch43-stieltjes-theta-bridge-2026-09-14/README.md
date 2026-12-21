# Epoch 43 — Stieltjes / theta-kernel bridge

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact RH reformulation + exact bridge to the repository's theta moments + one previously certified Stieltjes rung + deterministic higher-rung reconnaissance. **RH remains open.**

## Executive result

The Toeplitz program has now isolated a genuinely zeta-arithmetic obstruction. This note opens a second front using the positive theta-kernel representation of the same completed function.

Put

\[
H(x):=\frac{\xi(\tfrac12+x)}{\xi(\tfrac12)}.
\]

By the functional equation, `H` is an even entire function. Hence

\[
\boxed{F(y):=H(\sqrt y)}
\tag{1}
\]

is a single-valued entire function of `y`.

Define

\[
\boxed{
G(y):=2\frac{F'(y)}{F(y)}
=\frac1{\sqrt y}\frac{\xi'}{\xi}\!\left(\frac12+\sqrt y\right),
}
\tag{2}
\]

with the removable value at `y=0` understood by continuity.

Then

\[
\boxed{
RH\iff G\text{ is a Stieltjes function}.
}
\tag{3}
\]

Under RH, writing the positive ordinates with multiplicity as `gamma`, the genus-zero product in the `y` variable gives

\[
F(y)=\prod_{\gamma>0}\left(1+\frac{y}{\gamma^2}\right),
\]

and therefore

\[
\boxed{
G(y)=2\sum_{\gamma>0}\frac1{y+\gamma^2}.
}
\tag{4}
\]

This is the Stieltjes transform of the positive discrete measure

\[
2\sum_{\gamma>0}\delta_{\gamma^2}.
\]

Conversely, if the meromorphic function (2) is Stieltjes, all of its poles lie on the negative real `y` axis. The poles are exactly the zeros of `F`, with their multiplicities. Hence every zero of `H(x)` has `x^2<0`, so every nontrivial zeta zero satisfies `Re rho=1/2`.

The broad Stieltjes/complete-Bernstein reformulation is not claimed as new; closely related formulations appear in recent literature and preprints. The estate-specific point is the bridge below to the already certified theta-kernel moment inequalities.

---

## 1. Theta moments

Use the standard positive theta kernel `Phi(u)` in

\[
\xi\!\left(\frac12+x\right)
=\int_0^\infty \Phi(u)\cosh(xu)\,du
\]

up to the common normalization used throughout the repository.

Write

\[
m_{2k}:=\int_0^\infty u^{2k}\Phi(u)\,du.
\]

Then

\[
F(y)=\frac1{m_0}
\sum_{k\ge0}\frac{m_{2k}}{(2k)!}y^k.
\tag{5}
\]

The exact-rational certificate scripts use the rescaled variable `x=4u`, so their printed moments satisfy

\[
I_{2k}=4^{2k+1}m_{2k}.
\tag{6}
\]

All homogeneous sign expressions below therefore have the same sign in either normalization.

---

## 2. The first Stieltjes rung was already certified

Differentiating (2) at the origin gives

\[
G(0)=\frac{m_2}{m_0}>0,
\]

and

\[
\boxed{
G'(0)
=\frac{m_0m_4-3m_2^2}{6m_0^2}.
}
\tag{7}
\]

A Stieltjes function must satisfy

\[
G'(0)\le0.
\]

Therefore the first nontrivial Stieltjes condition is exactly

\[
\boxed{3m_2^2-m_0m_4\ge0.}
\tag{8}
\]

By (6), this is equivalent to

\[
\boxed{3I_2^2-I_0I_4\ge0.}
\tag{9}
\]

But `theta-kernel-certificates/certify_full_kernel.py` already proves by exact-rational outward enclosure that

\[
3I_2^2-I_0I_4
\in
[3.144319836807\times10^{-4},\ 5.675693447454\times10^{-4}].
\]

Hence

\[
\boxed{G'(0)<0}
\]

is already a rigorous theorem of the published certificate estate.

This is not a new numerical observation. It is a new identification of what the old certificate is certifying.

---

## 3. Higher derivative hierarchy

The next exact derivatives are

\[
\boxed{
G''(0)
=\frac{
 m_0^2m_6-15m_0m_2m_4+30m_2^3
}{60m_0^3},
}
\tag{10}
\]

and

\[
\boxed{
G'''(0)
=\frac{
 m_0^3m_8
-28m_0^2m_2m_6
-35m_0^2m_4^2
+420m_0m_2^2m_4
-630m_2^4
}{840m_0^4}.
}
\tag{11}
\]

Stieltjes complete monotonicity requires

\[
\boxed{(-1)^nG^{(n)}(0)\ge0\qquad(n\ge0).}
\tag{12}
\]

The repository's four-rung Gaussian-normalized moment inequalities are related positive information, but they are **not automatically identical** to (10)–(12). No such identification is claimed without proof.

---

## 4. Stieltjes moment / Hankel hierarchy

Write the Maclaurin series in Stieltjes orientation:

\[
\boxed{
G(y)=\sum_{n\ge0}(-1)^n\mu_ny^n,
\qquad
\mu_n:=\frac{(-1)^n}{n!}G^{(n)}(0).
}
\tag{13}
\]

Under RH, (4) gives

\[
\boxed{
\mu_n=2\sum_{\gamma>0}\gamma^{-2n-2}>0.
}
\tag{14}
\]

Thus `(mu_n)` is a Stieltjes moment sequence. In particular every finite Hankel pair must be PSD:

\[
\boxed{
[\mu_{i+j}]_{i,j=0}^r\succeq0,
\qquad
[\mu_{i+j+1}]_{i,j=0}^r\succeq0
\quad(r\ge0).
}
\tag{15}
\]

Equations (12) and (15) provide a concrete certificate ladder in the **positive theta-kernel coordinate**.

Failure of any rung would disprove RH. Proving every rung from the theta kernel without using the zero expansion would prove RH.

---

## 5. Deterministic reconnaissance

`verify_stieltjes_theta.py` evaluates the same theta kernel at high precision and forms the exact algebraic combinations (7), (10), (11), the fourth derivative, and the first Hankel determinants.

The frozen numerical output has the alternating signs

\[
G'(0)<0,
\qquad
G''(0)>0,
\qquad
G'''(0)<0,
\qquad
G^{(4)}(0)>0,
\]

and positive first Hankel minors, including the `3 x 3` determinant.

These higher statements are **numerical evidence only** in this release. They are not promoted to rational certificates until the exact-rational moment enclosure engine is extended to the corresponding nonlinear combinations.

---

## 6. Why this lane is materially different

Epoch 40 proves that generic positive off-line packets can mask the adaptive Toeplitz defect; Epoch 42 proves that high-rank PSD tests do not enlarge the Toeplitz test cone beyond one Fejér–Riesz spectral factor.

The present coordinate does not ask generic packet geometry to distinguish zeta zeros. It asks whether the **specific positive Riemann theta kernel** forces the logarithmic derivative in the squared central variable to be Stieltjes.

The hard theorem is therefore:

> derive the complete Stieltjes/Hankel hierarchy (12), (15) directly from `Phi`, or find the first rung that cannot be forced by positivity/shape information available for `Phi`.

That is an actual zeta-specific question.

---

## 7. Prior-art boundary

Stieltjes and complete-Bernstein reformulations of real-zero problems are classical in the Laguerre–Pólya literature, and recent 2026 work explicitly discusses Stieltjes/complete-Bernstein frameworks for Riemann `Xi`. No broad priority claim is made for (3).

Relevant recent examples found during this release include work titled *Parity Bifurcation, PIII(D6) Topology, and a Stieltjes Framework to Jensen Polynomial Hyperbolicity* and *A Moment Framework for the Riemann Hypothesis*. Their correctness/priority does not affect the exact algebra in this packet; they are cited to prevent an inflated novelty claim.

The narrow estate contribution recorded here is the exact cross-identification

\[
\boxed{
\text{published rational theta certificate }3I_2^2-I_0I_4>0
\iff
\text{first Stieltjes derivative sign }G'(0)<0.
}
\]

\[
\boxed{\textbf{RH remains open.}}
\]
