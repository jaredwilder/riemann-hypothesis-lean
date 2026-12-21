# Epoch 37 — Adaptive Cayley packet to endpoint phase-moment bridge

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact scaling dictionary + high-height endpoint-jet limit + double-scaling reconciliation + abstract masking route kill. **RH remains open.**

## Executive result

Epoch 36 produced an exact divided-difference hierarchy for near-coalescing adaptive Toeplitz quartet packets. Epoch 32 independently produced an endpoint phase-moment hierarchy for resolution-scale quartet clusters in compact-support Weil coordinates. The two theories had the same crowding scale and the same jet/cancellation grammar, but the precise map between them had not been proved.

Epoch 37 supplies that map.

For an off-line target

\[
u_0=a+i\gamma,
\qquad a>0,
\]

choose its exact optimal Euler center

\[
c=|u_0|=\sqrt{a^2+\gamma^2}.
\]

Let `N` be the Toeplitz degree and define the physical window coordinate

\[
\boxed{L_N:=\frac{N}{2c}.}
\tag{1}
\]

For Toeplitz lag `n=j-k`, put

\[
\boxed{s:=\frac{2n}{N}\in[-2,2].}
\tag{2}
\]

Thus the Toeplitz endpoints `n=+/-N` become the Epoch-32 continuum endpoints `s=+/-2`.

If a competing horizontally co-maximal quartet is vertically detuned by

\[
\boxed{\delta\gamma=\frac{X}{L_N}=\frac{2cX}{N},}
\tag{3}
\]

then after demodulating by the target Cayley carrier, its exact adaptive geometric factor converges to

\[
\boxed{e^{iXs}.}
\tag{4}
\]

At the positive endpoint `s=2`, this is exactly

\[
\boxed{e^{2iX},}
\tag{5}
\]

which is the phase in the Epoch-32 endpoint moments

\[
M_k=\int X^k e^{2iX}\,d\nu(X).
\]

More strongly, the entire endpoint derivative jet of the normalized adaptive packet converges to the Epoch-32 phase-moment jet:

\[
\boxed{
\Psi_N^{(k)}(2)\longrightarrow i^kM_k
\qquad(k\text{ fixed}).
}
\tag{6}
\]

The apparent conflict with the fixed-`N` Epoch-36 hierarchy also disappears. In the RH double scaling, physical detunings shrink like `1/L_N`, while the `k`th quartet feature derivative grows like `L_N^k`; the factors cancel. The confluent derivative tower therefore resums into the finite Fourier packet `e^{iXs}`.

This is an exact coordinate bridge, not an RH proof.

---

## 1. Exact target Cayley coordinate

At the optimal center define

\[
q_0=\frac{c+u_0}{c-u_0},
\qquad
w_0=\frac{c^2}{c^2-u_0^2}.
\]

Writing

\[
\eta=\frac a\gamma,
\qquad
g=\operatorname{arsinh}\eta,
\]

one has exactly

\[
\boxed{q_0=i e^g,}
\qquad
\boxed{w_0=\frac12(1+i\eta).}
\tag{7}
\]

Hence the growing target carrier at lag `n=Ns/2` is

\[
q_0^n=i^n e^{A_Ns},
\qquad
\boxed{A_N:=\frac{Ng}{2}.}
\tag{8}
\]

Since `c=gamma sqrt(1+eta^2)` and `g=asinh eta`,

\[
cg=a+O\!\left(\frac{a^3}{\gamma^2}\right).
\]

Therefore, whenever `L_N=o(gamma^2)`, and in particular at the self-consistent `L_N=O(log log gamma)` scale,

\[
\boxed{A_N=aL_N+o(1).}
\tag{9}
\]

This identifies the Epoch-36 adaptive growth exponent with the Epoch-32 dimensionless parameter `A=aL`.

---

## 2. Exact vertical-detuning derivative

Keep the target center `c` fixed and vertically perturb the zero:

\[
u_X=a+i(\gamma+\delta\gamma).
\]

Let

\[
q_X=\frac{c+u_X}{c-u_X}.
\]

Direct differentiation gives

\[
\frac{d}{d(\delta\gamma)}\log q_X
=
i\left(\frac1{c+u_X}+\frac1{c-u_X}\right).
\]

At the target `delta gamma=0`, optimal centering simplifies this exactly to

\[
\boxed{
\left.\frac{d}{d(\delta\gamma)}\log q_X\right|_0
=\frac{i-\eta}{c}.
}
\tag{10}
\]

Now impose the resolution scaling (3). For bounded `X`, Taylor expansion yields

\[
\boxed{
\lambda_N(X)
:=\frac N2\log\frac{q_X}{q_0}
=(i-\eta)X+O_R(N^{-1}),
}
\tag{11}
\]

uniformly for `|X|<=R` under the self-consistent high-height scaling.

Therefore at lag `n=Ns/2`,

\[
\boxed{
\left(\frac{q_X}{q_0}\right)^n
=\exp[s\lambda_N(X)]
=e^{(i-\eta)Xs}\left(1+O_R(N^{-1})\right).
}
\tag{12}
\]

Finally `eta=a/gamma ->0`, so

\[
\boxed{
\left(\frac{q_X}{q_0}\right)^n
\longrightarrow e^{iXs}.
}
\tag{13}
\]

At `s=2`, equation (13) becomes the endpoint phase `e^(2iX)`.

---

## 3. Full endpoint-jet theorem

Let `nu` be a positive probability measure supported in a fixed bounded dimensionless detuning interval `[-R,R]`. For each `X`, let

\[
w_X=\frac{c^2}{c^2-u_X^2}.
\]

Define the normalized growing-carrier envelope

\[
\boxed{
\Psi_N(s)
:=
\int
\frac{w_X}{w_0}
\exp[s\lambda_N(X)]
\,d\nu(X).
}
\tag{14}
\]

For bounded `X`, `w_X/w_0 ->1` uniformly as `gamma->infinity`. Differentiating (14), for every fixed integer `k>=0`,

\[
\Psi_N^{(k)}(2)
=
\int
\frac{w_X}{w_0}
\lambda_N(X)^k e^{2\lambda_N(X)}
\,d\nu(X).
\]

Using (11) and dominated convergence,

\[
\boxed{
\Psi_N^{(k)}(2)
\longrightarrow
\int(iX)^k e^{2iX}\,d\nu(X)
=i^kM_k(\nu).
}
\tag{15}
\]

Thus the Epoch-32 endpoint moments are literally the high-height endpoint jet of the demodulated adaptive Cayley quartet packet.

The vanishing hierarchy

\[
M_0=\cdots=M_{r-1}=0,
\qquad M_r\ne0,
\]

is therefore the continuum endpoint form of the first nonvanishing adaptive derivative rung.

---

## 4. Double-scaling reconciliation with Epoch 36

Epoch 36 fixes `N` and lets quartet separation `epsilon->0`. Its exact divided-difference theorem then produces spectral scales

\[
1,\epsilon^2,\epsilon^4,\ldots.
\]

The RH resolution limit is different. Equation (3) sets

\[
\epsilon=\delta\gamma=\frac X{L_N}.
\]

Differentiating a geometric feature `q(u)^j` with respect to vertical position introduces the factor

\[
j\,\frac{d}{d\gamma}\log q
=O\!\left(\frac Nc\right)
=O(L_N)
\]

for endpoint-scale indices `j=Theta(N)`. Hence for every fixed `k`,

\[
\boxed{F_N^{(k)}(0)=O(L_N^k).}
\tag{16}
\]

Consequently

\[
\boxed{
\epsilon^kF_N^{(k)}(0)
=(X/L_N)^kO(L_N^k)
=O(X^k).
}
\tag{17}
\]

In the exact Epoch-36 divided-difference factorization, the shrinking scalar Vandermonde powers `L_N^{-k}` are therefore cancelled by the growth of the derivative tower `L_N^k`.

This is the precise reason the fixed-`N` confluent hierarchy resums, in the high-height RH scaling, into the nondegenerate Fourier packet (13).

---

## 5. Two-carrier interpretation

A discrete quartet has exact rank four, whereas one Epoch-32 exponential/hyperbolic carrier is rank two. There is no contradiction.

At the optimal center the four Cayley nodes are

\[
\pm i e^g,
\qquad
\pm i e^{-g}.
\]

After demodulation, the `+pi/2` and `-pi/2` oscillatory carriers decouple asymptotically into two conjugate continuum sectors. Each sector yields one copy of the Epoch-32 rank-two exponential packet.

Thus the rank-four adaptive quartet is the discrete two-carrier realization of the continuum endpoint mechanics.

---

## 6. Abstract masking route kill

The bridge also prevents a false closure.

For a horizontally co-maximal positive packet distribution with physical vertical detuning measure `mu`, Epoch 32 gives the kernel

\[
K_\mu(u,v)
=2\cosh(a(u-v))\,\widehat\mu(u-v).
\tag{18}
\]

There exists an explicit positive probability distribution whose characteristic function is

\[
\boxed{\widehat\mu(t)=\operatorname{sech}(at).}
\tag{19}
\]

For example the scaled hyperbolic-secant density

\[
\boxed{
 d\mu(\xi)
 =\frac1{2a}\operatorname{sech}\!\left(\frac{\pi\xi}{2a}\right)d\xi
}
\tag{20}
\]

has characteristic function (19). Substituting into (18),

\[
\boxed{K_\mu(u,v)=2.}
\tag{21}
\]

So the abstract positive-packet class can perfectly erase the co-maximal signed defect and leave a positive rank-one kernel.

Therefore no theorem of the form

> every positive vertical packet distribution leaves a negative defect

can prove RH. A successful closure must use information special to the actual zeta zero set / Euler side.

---

## 7. Frozen numerical bridge check

`verify_adaptive_endpoint_bridge.py` checks the finite adaptive packet against the endpoint limits.

For `a=0.49`, `L=8`, and the first-order Epoch-32 masking packet

\[
\nu=\tfrac12\delta_{-\pi/4}+\tfrac12\delta_{\pi/4},
\]

one has `M_0=0` and `iM_1=-pi/4`. The exact adaptive endpoint envelope gives

| `gamma` | `|Psi_N(2)|` | `Psi_N'(2)` real part |
|---:|---:|---:|
| 100 | `8.6788e-3` | `-0.7854369` |
| 1000 | `8.6787e-4` | `-0.7853986` |
| 10000 | `8.6786e-5` | `-0.7853982` |

against the limiting derivative `-pi/4=-0.785398163...`.

For the order-two binomial packet

\[
\nu=\tfrac14\delta_{-\pi/2}+\tfrac12\delta_0+\tfrac14\delta_{\pi/2},
\]

both limiting endpoint values of orders zero and one vanish, while

\[
\boxed{\Psi_N''(2)\to\pi^2/8=1.233700550\ldots.}
\]

The frozen output records this convergence through `gamma=10^4`.

---

## 8. What the next theorem must actually do

The local masking obstruction has now been translated completely into the adaptive arithmetic coordinate.

The next theorem cannot be generic packet positivity. It must be zeta-specific and pointwise.

A successful statement must force, at the ordinate of an actual hypothetical off-line zeta zero, failure of the masking jet

\[
\boxed{
M_0\approx M_1\approx\cdots\approx M_r\approx0
}
\tag{22}
\]

at the depth required to overwhelm the retained target defect.

Because (15) expresses those `M_k` as limits of derivatives of the same adaptive Cayley packet whose arithmetic prime tail was closed in Epoch 34, the zero-side and Euler-side problems now live in one coordinate.

The present attack surface is therefore:

\[
\boxed{
\text{actual zeta zero condition}
+\text{adaptive Euler/Laguerre arithmetic}
\Longrightarrow
\text{obstruction to the endpoint masking jet}.
}
\]

That is the next closure attempt.

---

## 9. Status

\[
\boxed{\textbf{RH remains open.}}
\]

What closed here is the translation problem:

\[
\boxed{
\text{Epoch-36 confluent derivative tower}
\longleftrightarrow
\text{Epoch-32 endpoint phase-moment jet}.
}
\]

The remaining local obstruction is now zeta-specific rather than coordinate-specific.