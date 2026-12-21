# Epoch 35 — Rank-4 quartet packets, J-Gram cluster inertia, and Finsler arithmetic-null bridge

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact all-center quartet factorization + exact finite-cluster inertia + exact arithmetic-null kernel-reservoir theorem + deterministic numerical audit. **RH remains open.**

## Executive result

Epoch 34 put the adaptive Euler trace into the correct positive cone and then closed the inactive-prime Toeplitz tail at the self-consistent polylogarithmic arithmetic scale. The live problem became quantitative retention of a target off-line defect under the explicit arithmetic-null constraint and against the remaining zero spectrum.

Epoch 35 compresses that target geometry sharply.

A single off-line quartet does **not** occupy an `(N+1)`-dimensional Toeplitz space. At every Euler center `c>1/2`, its whole Toeplitz block has exact rank four and exact inertia

\[
\boxed{(2\text{ positive},\ 2\text{ negative},\ N-3\text{ zero})}
\]

for every `N>=3`.

More generally, `m` distinct off-line quartets form an exact `4m`-mode Vandermonde/J-Gram packet. Once `N+1>=4m`, the standalone cluster has inertia

\[
\boxed{(2m\text{ positive},\ 2m\text{ negative},\ N+1-4m\text{ zero}).}
\]

This is the discrete Toeplitz analogue of the finite-cluster J-Gram mechanics isolated in Epoch 32. The two branches of the program are now algebraically in the same coordinate.

The huge target kernel is not dead space. It acts as an **arithmetic correction reservoir**. If the known arithmetic matrix has both signs on `ker K`, then every negative target direction can be corrected to exact arithmetic null without changing the target form before normalization. A quantitative one-vector correction bound follows.

Classical finite-rank Toeplitz/Vandermonde factorization, Finsler/S-lemma theory, and inertia-additivity are established mathematics. No broad priority claim is made for those tools. The object recorded here is their exact specialization and synthesis in the adaptive zeta quartet/arithmetic cone.

---

## 1. Exact quartet moments at an arbitrary center

Let

\[
u=u_\rho=\rho-\frac12=a+i\gamma,
\qquad a>0,
\]

and fix any real Euler center

\[
c>\frac12.
\]

For the paired centered zeros `+/-u`, define

\[
\boxed{
q=\frac{c+u}{c-u},
\qquad
w=\frac{c^2}{c^2-u^2}.
}
\tag{1}
\]

Since `Re u>0`,

\[
|q|>1.
\]

From

\[
H_c(z)=c\frac{\xi'}{\xi}\!\left(\frac12+c\frac{1-z}{1+z}\right),
\]

the `+/-u` pair contributes

\[
\frac{c}{u(z)-u}+\frac{c}{u(z)+u}.
\]

Partial fractions in the Cayley variable give, for every `n>=0`, the pair moment

\[
C_n^{(+/-u)}=w(q^n+q^{-n}).
\]

Adding the conjugate pair gives the complete real symmetric quartet:

\[
\boxed{
C_n^{(\rho)}
=2\Re\left[w(q^n+q^{-n})\right].
}
\tag{2}
\]

At the exact optimal center `c=|u|`, writing `eta=a/gamma`, one has

\[
q=i\exp(\operatorname{arsinh}\eta),
\qquad
w=\frac12(1+i\eta),
\]

so (2) reduces exactly to the Epoch-34 optimal-center formula.

---

## 2. Exact rank-4 J-Gram factorization

For `0<=j<=N`, define the four geometric columns

\[
U_j=
\left(q^j,q^{-j},\bar q^j,\bar q^{-j}\right).
\]

Let

\[
\boxed{
J_w=
\begin{pmatrix}
0&0&0&w\\
0&0&w&0\\
0&\bar w&0&0\\
\bar w&0&0&0
\end{pmatrix}.
}
\tag{3}
\]

Then, entrywise,

\[
\boxed{
K_{\rho,N}
:=[C_{|j-k|}^{(\rho)}]_{j,k=0}^{N}
=U J_w U^*.
}
\tag{4}
\]

Indeed the four nonzero terms are precisely

\[
wq^jq^{-k},\quad
wq^{-j}q^k,\quad
\bar w\bar q^j\bar q^{-k},\quad
\bar w\bar q^{-j}\bar q^k.
\]

The matrix `J_w` has eigenvalues

\[
\boxed{+|w|,+|w|,-|w|,-|w|.}
\tag{5}
\]

For a nontrivial off-line zero the four nodes

\[
q,\ q^{-1},\ \bar q,\ \bar q^{-1}
\]

are distinct. Therefore the first four rows of `U` form a nonsingular Vandermonde matrix. Hence for every `N>=3`, `U` has full column rank four.

By Sylvester inertia invariance under a full-column-rank Gram factorization,

\[
\boxed{
\operatorname{rank}K_{\rho,N}=4,
\qquad
\operatorname{inertia}K_{\rho,N}
=(2,2,N-3).
}
\tag{6}
\]

This strengthens the Epoch-34 three-moment micro-certificate: the quartet carries exactly two negative directions at every higher order, no matter how large `N` becomes.

---

## 3. Finite-cluster J-Gram theorem

Take `m` distinct off-line quartets with right-half representatives

\[
u_r=a_r+i\gamma_r,
\qquad r=1,\ldots,m,
\]

at one common center `c`. For each define `q_r,w_r,U_r,J_r` as above.

Concatenate

\[
U_{\rm cl}=[U_1\ \cdots\ U_m]
\]

and set

\[
J_{\rm cl}=\operatorname{diag}(J_{w_1},\ldots,J_{w_m}).
\]

Then the complete standalone off-line cluster is exactly

\[
\boxed{
K_{\rm cl}=U_{\rm cl}J_{\rm cl}U_{\rm cl}^*.
}
\tag{7}
\]

If the quartets are distinct, their `4m` Cayley nodes are distinct. Therefore, when

\[
N+1\ge4m,
\]

the generalized Vandermonde `U_cl` has full column rank `4m`. Since each `J_w` contributes inertia `(2,2)`, one obtains

\[
\boxed{
\operatorname{rank}K_{\rm cl}=4m,
\qquad
\operatorname{inertia}K_{\rm cl}
=(2m,2m,N+1-4m).
}
\tag{8}
\]

Thus a finite off-line cluster does not destroy the negative spectrum internally. Masking arises only after the legal positive spectrum and arithmetic/other packets are added, or when one asks for a quantitative floor under near-coalescence.

This is the exact discrete counterpart of the Epoch-32 J-Gram cluster theorem. Near-colliding Cayley nodes are the Toeplitz/Vandermonde avatar of Epoch-32 near-co-maximal packet crowding, so the older divided-difference/confluent machinery is now directly relevant.

---

## 4. Kernel-reservoir arithmetic-null theorem

Let `K` be one quartet Toeplitz block, and let `A` be any Hermitian arithmetic matrix of the same size. Write

\[
\mathcal R=\operatorname{ran}K,
\qquad
\mathcal Z=\ker K.
\]

For `N>=3`,

\[
\dim\mathcal R=4,
\qquad
\dim\mathcal Z=N-3.
\]

Take a unit vector `x in R` with

\[
k:=x^*Kx<0,
\qquad
a_x:=x^*Ax.
\]

Assume first `a_x>0`, and define

\[
\beta_-:=-\min_{\substack{v\in\mathcal Z\\\|v\|=1}}v^*Av.
\]

If `beta_->0`, choose a unit minimizer `v in Z`. Since `x` is orthogonal to `Z`,

\[
K v=0,
\qquad
x^*Kv=0.
\]

The arithmetic-null equation along the kernel correction is

\[
(x+t v)^*A(x+t v)=0.
\tag{9}
\]

Its quadratic leading coefficient has sign opposite to its constant term. Hence it has two real roots of opposite signs. Their product is

\[
\frac{a_x}{v^*Av}=-\frac{a_x}{\beta_-}.
\]

Therefore one root obeys

\[
\boxed{|t|^2\le\frac{a_x}{\beta_-}.}
\tag{10}
\]

After normalization,

\[
d=\frac{x+t v}{\sqrt{1+t^2}},
\]

we have `d^*Ad=0` and

\[
\boxed{
d^*Kd
=\frac{k}{1+t^2}
\le
\frac{k}{1+a_x/\beta_-}
<0.
}
\tag{11}
\]

The case `a_x<0` is identical using

\[
\beta_+:=\max_{v\in\mathcal Z,\|v\|=1}v^*Av>0.
\]

If `a_x=0`, the target vector is already arithmetic-null.

### Corollary — automatic existence

If `A|_Z` is indefinite, then **every negative target direction in `R` can be lifted to an exact arithmetic-null negative direction.**

So the arithmetic-null existence question is generically much easier than the quantitative-retention question.

### Corollary — codimension-four sign survival

If `A` itself has at least five positive and at least five negative directions, then every codimension-four subspace intersects both the positive and negative spectral subspaces nontrivially. In particular `A|_Z` is indefinite.

Thus

\[
\boxed{
n_+(A)>4\ \text{and}\ n_-(A)>4
\Longrightarrow
\exists d:\ d^*Ad=0,\ d^*Kd<0.
}
\tag{12}
\]

This is an existence theorem, not yet the asymptotic retention theorem needed for RH.

---

## 5. Exact Finsler dual for the constrained target value

Define the homogeneous constrained Rayleigh value

\[
\mu_*(K,A)
=
\inf_{\substack{d\ne0\\d^*Ad=0}}
\frac{d^*Kd}{d^*d}.
\tag{13}
\]

When `A` is indefinite, classical nonstrict Finsler/S-lemma theory gives

\[
\boxed{
\mu_*(K,A)
=\sup_{\lambda\in\mathbb R}
\lambda_{\min}(K+\lambda A).
}
\tag{14}
\]

This is not claimed as new optimization theory. Its importance here is that the Epoch-34 arithmetic-null experiment has an exact one-parameter dual rather than a generic high-dimensional nonlinear search.

At a smooth maximizing eigenvalue branch, the minimizing eigenvector satisfies

\[
d^*Ad=0
\]

by the Hellmann--Feynman derivative. At a cusp/eigenvalue crossing, zero lies in the subgradient and an arithmetic-null combination lies in the minimal eigenspace.

---

## 6. Four-dimensional secular/inertia reduction

Write the quartet as

\[
K=UJU^*,
\qquad U\in\mathbb C^{(N+1)\times4}.
\]

For any regular pair `(lambda,mu)`, set

\[
B=\lambda A-\mu I.
\]

The full pencil is

\[
K+\lambda A-\mu I=B+UJU^*.
\]

The matrix determinant lemma gives

\[
\boxed{
\det(B+UJU^*)
=\det(B)\det(J)
\det\left(J^{-1}+U^*B^{-1}U\right).
}
\tag{15}
\]

Thus every eigenvalue introduced by the quartet is governed by the `4 x 4` secular matrix

\[
\boxed{
S_{\lambda,\mu}
=J^{-1}+U^*(\lambda A-\mu I)^{-1}U.
}
\tag{16}
\]

The corresponding Haynsworth inertia identity follows from the two Schur complements of

\[
\begin{pmatrix}
B&U\\
U^*&-J^{-1}
\end{pmatrix}.
\]

So after one spectral factorization/solver for `A`, the target update is genuinely four-dimensional. For an `m`-quartet cluster it is `4m`-dimensional.

This is the promised Schur/Finsler bridge: the large Toeplitz cone remains present through the resolvent of `A`, but the off-line target mechanics themselves have collapsed to dimension four.

---

## 7. Frozen numerical audit

`verify_rank4_jgram_finsler.py` checks the exact identities numerically.

For a non-optimal center

\[
c=20,
\qquad u=0.37+13.4i,
\qquad N=20,
\]

it records:

- quartet factorization error below `9e-16`;
- Vandermonde rank `4`;
- quartet inertia `(2+,2-,17 zero)`;
- packet-sign matrix inertia `(2+,2-)`.

For three distinct quartets at the same center with `N=20`, it records:

- feature rank `12`;
- cluster factorization error below `4e-15`;
- cluster inertia `(6+,6-,9 zero)`.

The verifier also imports the Epoch-34 arithmetic construction when run from the repository. For the frozen Epoch-34 case

\[
c=20,\quad a=0.49,\quad N=60,\quad X=403,
\]

the arithmetic matrix has `39` positive and `5` negative directions. Its restriction to the 57-dimensional target kernel still has `38` positive and `5` negative directions.

Using the most negative target eigenvector and one negative kernel-reservoir direction gives an exact arithmetic-null vector with target value about

\[
-5.378,
\]

while the elementary bound (11) guarantees at least about

\[
-4.851.
\]

The full Epoch-34 constrained optimum remains about `-6.68277`.

These finite numbers are evidence/calibration only. The theorems above are exact.

---

## 8. Prior-art boundary

No broad novelty claim is made for:

- finite-rank Toeplitz or Hankel factorization;
- generalized Vandermonde representations;
- Sylvester/Haynsworth inertia laws;
- Finsler's theorem or the S-lemma with equality;
- generalized trust-region duality;
- Weil/Carathéodory/Toeplitz RH criteria.

Relevant parent literature includes Robert L. Ellis and David C. Lay, *Factorization of finite rank Hankel and Toeplitz matrices*, Linear Algebra and its Applications **173** (1992), 19--38, and the modern S-lemma literature including Pólik--Terlaky (2007) and Xia--Wang--Sheu (2016).

The narrower object being published is the exact adaptive-zeta specialization:

\[
\boxed{
\text{one off-line quartet}
\longrightarrow
\text{four Cayley modes}
\longrightarrow
(2,2)\text{ sign packet}
\longrightarrow
\text{kernel-reservoir/Finsler arithmetic-null bridge}.
}
\]

A targeted search on 2026-09-13 did not locate this exact combined specialization in the RH literature. **Historical priority remains unverified.**

---

## 9. What is still open

Epoch 35 removes another ambiguity from the local problem.

The question is no longer whether a single target quartet has a stable negative subspace: it has exactly two negative directions at every order.

The question is no longer whether finite clusters internally lose all negative inertia: a distinct `m`-quartet cluster has exactly `2m` negative directions once the degree resolves its `4m` modes.

And the finite arithmetic-null **existence** problem is automatic whenever the large target kernel retains both arithmetic signs.

The load-bearing problem is now quantitative:

\[
\boxed{
\text{how much target negativity survives the required kernel correction}
}
\]

at the self-consistent scale, while simultaneously controlling

1. the positive legal critical-line background;
2. near-coalescing / near-co-maximal competing off-line packets;
3. the remaining all-height global quantifier.

The natural next object is a **quantitative kernel-reservoir spectral floor** or an equivalent four-dimensional Finsler/secular bound, then a confluent/divided-difference treatment of near-colliding quartet nodes.

---

## 10. Status

\[
\boxed{\textbf{RH remains open.}}
\]

But the geometry has compressed again:

\[
\boxed{
\text{Epoch 32 continuous J-Gram packets}
\quad\leftrightarrow\quad
\text{Epoch 35 discrete Toeplitz J-Gram packets}.
}
\]

The target side is now finite-rank exactly. The next mountain is the quantitative coupling of that four-dimensional target packet to the arithmetic kernel reservoir and the legal/competing zero spectrum.