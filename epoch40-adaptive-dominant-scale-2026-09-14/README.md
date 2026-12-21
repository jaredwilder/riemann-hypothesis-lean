# Epoch 40 — Adaptive Cayley-dominant scale and legal-line closure

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact cross-epoch theorem plus hostile regime correction. **RH remains open.**

## Executive result

Assume RH is false and write

\[
A:=\sup_{\rho:\Re\rho>1/2}\left(\Re\rho-\frac12\right)>0.
\]

For each large Euler center `c`, choose a right-half off-line zero

\[
u_c=a_c+i\gamma_c
\]

maximizing its Cayley escape

\[
g_c(u)=\log\left|\frac{c+u}{c-u}\right|.
\]

Then

\[
\boxed{a_c\to A,\qquad |u_c|/c\to0,\qquad c\,g_c(u_c)\to2A.}
\]

Thus the adaptive dominant zero stays a fixed positive horizontal distance from the critical line and has ordinate `o(c)`.

Through the Epoch-37 dictionary

\[
L=\frac{N}{2c},
\]

take

\[
\boxed{L_c=\frac{1+\epsilon}{2A}\log\log c.}
\]

The repaired Epoch-32 Gallagher theorem then gives

\[
\boxed{
\frac{E_{\rm legal}(\gamma_c)}{|\text{dominant target}|}
=O_A\!\left(\log\log c\,(\log c)^{-\epsilon+o(1)}\right)
\to0.
}
\]

This is a bound for the **entire legal critical-line multiset**, not merely a local unit-height count.

The conservative Epoch-34 common-radius prime cutoff remains polylogarithmic at this scale. Hence the legal line and inactive-prime tail are not the live obstructions.

The remaining zero-side obstruction is a near-dominant off-line shell in **scaled Cayley score**. A hostile check recorded below is important: score-nearness is *not* the same thing as vertical detuning `O(1/L)` once `aL->infinity`.

---

## 1. Exact Cayley score

For

\[
u=a+i\gamma,\qquad a>0,
\]

one has exactly

\[
\boxed{
\tanh g_c(u)
=\frac{2ac}{c^2+a^2+\gamma^2}
=\frac{2ac}{c^2+|u|^2}.}
\tag{1}
\]

Because `artanh` is increasing, maximizing `g_c` is equivalent to maximizing

\[
\boxed{\Phi_c(u)=\frac{a}{c^2+|u|^2}.}
\tag{2}
\]

---

## 2. Dominant horizontal displacement tends to the supremum

Fix any off-line zero `u_0=a_0+i gamma_0`. Maximality gives

\[
\frac{a_c}{c^2+|u_c|^2}
\ge
\frac{a_0}{c^2+|u_0|^2}.
\]

Hence

\[
\boxed{
a_c\ge a_0\frac{c^2}{c^2+|u_0|^2}.}
\tag{3}
\]

For every `delta>0`, choose one fixed zero with displacement `a_delta>A-delta`. Applying (3) and then letting `delta->0` gives

\[
\boxed{a_c\to A.}
\tag{4}
\]

---

## 3. Dominant ordinate is sublinear

Using the same comparator,

\[
1+\frac{|u_c|^2}{c^2}
\le
\frac{a_c}{a_\delta}
\left(1+\frac{|u_\delta|^2}{c^2}\right).
\]

Thus

\[
\limsup_{c\to\infty}\frac{|u_c|^2}{c^2}
\le\frac{A}{A-\delta}-1.
\]

Letting `delta->0`,

\[
\boxed{|u_c|/c\to0,\qquad |\gamma_c|=o(c).}
\tag{5}
\]

Combining (1), (4), and (5),

\[
\boxed{c\,g_c(u_c)\to2A.}
\tag{6}
\]

At degree `N=2cL`, the dominant growing Cayley factor therefore has scale

\[
\exp(Ng_c(u_c))=\exp((4A+o(1))L).
\]

---

## 4. Entire legal critical-line background loses

Epoch-32 Pass 2 proved, for the tuned odd window,

\[
E_{\rm legal}(Y)
\le C(1+L)S_a(L)[\log(Y+3)+1],
\tag{7}
\]

with

\[
S_a(L)=\frac{\sinh(2aL)}{2a}-L\asymp_a e^{2aL},
\]

while the target quartet contributes negative magnitude `asymp S_a(L)^2`.

For `a=a_c=A+o(1)` and `Y=gamma_c=o(c)`, choose

\[
L_c=\frac{1+\epsilon}{2A}\log\log c.
\]

Then

\[
S_{a_c}(L_c)=(\log c)^{1+\epsilon+o(1)},
\]

so

\[
\boxed{
\frac{E_{\rm legal}(\gamma_c)}{S_{a_c}(L_c)^2}
\ll
\log\log c\,(\log c)^{-\epsilon+o(1)}\to0.}
\tag{8}
\]

Thus the whole legal line is asymptotically negligible at the adaptive dominant scale.

---

## 5. The arithmetic cutoff stays polylogarithmic

Since `L=N/(2c)`, the above choice gives

\[
N_c=\frac{1+\epsilon}{A}\,c\log\log c.
\]

The Epoch-34 common-radius Laguerre tail theorem requires `Q>2N/c=4L`. For any fixed `delta>0`, take

\[
Q_c=\left(\frac{2(1+\epsilon)}A+\delta\right)\log\log c.
\]

Then

\[
\boxed{
e^{Q_c}=(\log c)^{2(1+\epsilon)/A+\delta},}
\tag{9}
\]

still polylogarithmic. The factor-of-two difference from the compact-support Weil prime range is deliberate and recorded explicitly.

---

## 6. Exact near-dominant score shell

Put

\[
\Sigma_c(u):=c\,g_c(u),
\qquad
\Sigma_*(c):=\max_u\Sigma_c(u).
\]

At degree `N=2cL`, a competitor `v` has growing-exponential ratio

\[
\boxed{
\exp\{-2L[\Sigma_*(c)-\Sigma_c(v)]\}.}
\tag{10}
\]

Hence any competitor satisfying

\[
L[\Sigma_*(c)-\Sigma_c(v)]\to\infty
\]

is exponentially negligible relative to the dominant Cayley growth. The only score-competitive off-line zeros satisfy

\[
\boxed{\Sigma_*(c)-\Sigma_c(v)=O(1/L_c).}
\tag{11}
\]

This is a thin shell in **scaled Cayley escape**, not automatically in vertical ordinate.

---

## 7. Hostile correction: the vertical resolution is not globally `1/L`

Epoch 37 proved the local confluent scaling `X=Delta gamma * L` when `Delta gamma=O(1/L)`. That statement is correct. It must not be extrapolated to claim that every fixed nonzero vertical detuning disappears when `aL->infinity`.

For a co-maximal partner `b=a` with vertical detuning `xi`, the exact target-odd / partner-positive overlap is

\[
I_{a,\xi}(L)
=\frac12\left[
\frac{\sinh((2a-i\xi)L)}{2a-i\xi}
-
\frac{\sinh((2a+i\xi)L)}{2a+i\xi}
\right].
\tag{12}
\]

Since

\[
S_a(L)\sim\frac{e^{2aL}}{4a},
\]

one obtains, for fixed `xi`,

\[
\boxed{
\frac{I_{a,\xi}(L)}{S_a(L)}
=
\frac{2ia[\xi\cos(\xi L)-2a\sin(\xi L)]}
{4a^2+\xi^2}
+o(1).}
\tag{13}
\]

Therefore fixed nonzero detuning generally remains order one and oscillatory as `L->infinity`; only the envelope decays for large `|xi|`:

\[
\boxed{
\limsup_{L\to\infty}
\left|\frac{I_{a,\xi}(L)}{S_a(L)}\right|
\le\frac{2a}{\sqrt{4a^2+\xi^2}}.}
\tag{14}
\]

So the unresolved near-dominant shell can be vertically broad. The Epoch-37 endpoint jet controls its local confluent sector, but it does not by itself dispose of fixed or mesoscopic detunings.

This correction kills the tempting shortcut “only `|Delta gamma|=O(1/L)` matters.”

---

## 8. Current frontier

Epoch 40 closes, in the adaptive-dominant regime:

- collapse of the dominant horizontal displacement: **no** (`a_c->A>0`);
- escape of the dominant ordinate faster than the Euler center: **no** (`gamma_c=o(c)`);
- the complete legal critical-line background: **negligible** at `L=(1+epsilon)/(2A) log log c`;
- the inactive prime tail: still controlled with a polylogarithmic conservative cutoff.

What remains is genuinely narrower but still nontrivial:

\[
\boxed{
\text{broad near-dominant off-line shell}
+\text{Euler/archimedean PSD retention}.
}
\]

In particular, this note does **not** prove that the shell is vertically local, uniformly finite, or unable to realize the endpoint masking hierarchy.

\[
\boxed{\textbf{RH remains open.}}
\]

## 9. Provenance

The ingredients are classical or previously published in this repository: Riemann--von Mangoldt/Gallagher legal-line control, Cayley transforms, Toeplitz/Caratheodory theory, and the Epoch-32/34/37/38 adaptive specializations. No broad novelty claim is made for the parent tools. Historical priority for the narrower cross-epoch synthesis is unverified.
