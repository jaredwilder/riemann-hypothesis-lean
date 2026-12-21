# Two-dimensional confluent compression for near-maximal zero cells

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** uniform finite-jet theorem for simultaneous horizontal and vertical packet collisions. **RH remains open.**

## 1. Setup

Fix a target quartet at horizontal displacement `a>0`, vertical center `Y`, and support `L`. Put

\[
A=aL.
\]

For a partner quartet with displacement `b<=a` and vertical detuning `xi=gamma-Y`, define the dimensionless complex deficit

\[
\boxed{
Z=(a-b)L-i\xi L.
}
\tag{1}
\]

Thus `Re Z>=0` for a target that is horizontally maximal in the local family, while `Im Z` records vertical phase displacement.

Let `nu` be any positive probability measure of such packet deficits, supported in

\[
|Z|\le D,
\qquad
\Re Z\ge0.
\tag{2}
\]

The target itself corresponds to `Z=0`.

Define the complex Laplace transform

\[
\boxed{
\Phi(t)=\int e^{-tZ}\,d\nu(Z).
}
\tag{3}
\]

Since `nu` is a probability measure,

\[
\Phi(0)=1.
\tag{4}
\]

## 2. Exact boundary-layer coordinate

After scaling the physical interval to `[-1,1]`, a packet with deficit `Z=H-iX`, where

\[
H=(a-b)L,
\qquad X=\xi L,
\]
has right-left kernel factor

\[
\exp((A-H+iX)(x-y)).
\]

Use endpoint coordinates

\[
x=1-u/A,
\qquad
y=-1+v/A.
\]

Then

\[
\exp((A-H+iX)(x-y))
=
 e^{2A}e^{-(u+v)}
 e^{-2Z}e^{Z(u+v)/A}.
\]

Averaging over the packet distribution gives the exact boundary expression

\[
\boxed{
 e^{2A}e^{-(u+v)}
 \Phi\left(2-\frac{u+v}{A}\right).
}
\tag{5}
\]

Thus simultaneous horizontal and vertical crowding enters through **one analytic function `Phi`**.

The purely co-maximal vertical theory is the special case `Re Z=0`, where `Phi(t)` is the characteristic function of the vertical detuning distribution.

## 3. Uniform finite-jet lower bound

Because `Re Z>=0`, for real `0<=t<=2`,

\[
|\Phi^{(r)}(t)|
=
\left|\int(-Z)^r e^{-tZ}\,d\nu(Z)\right|
\le D^r.
\tag{6}
\]

Choose an integer `N>=0` satisfying

\[
\boxed{
\frac{(2D)^{N+1}}{(N+1)!}\le\frac12.
}
\tag{7}
\]

Taylor's theorem from `t=2` back to `t=0`, together with (4) and (6), gives

\[
1
\le
\sum_{k=0}^{N}\frac{2^k}{k!}|\Phi^{(k)}(2)|
+\frac{(2D)^{N+1}}{(N+1)!}.
\]

Hence

\[
\boxed{
\max_{0\le k\le N}|\Phi^{(k)}(2)|
\ge
\delta_N
:=\frac1{2\sum_{k=0}^{N}2^k/k!}
\ge\frac1{2e^2}.
}
\tag{8}
\]

So no positive packet distribution inside a fixed two-dimensional resolution cell can make all endpoint jets small.

## 4. The same universal Hankel jet battery appears

Expanding (5),

\[
\Phi\left(2-\frac{s}{A}\right)
=
\sum_{k=0}^{N}
\frac{(-1)^k\Phi^{(k)}(2)}{k!A^k}s^k
+O_D(A^{-N-1}s^{N+1}).
\]

Therefore the normalized endpoint block is a combination of the same finite-rank Hankel operators

\[
(H_kf)(u)
=\int_0^\infty (u+v)^ke^{-(u+v)}f(v)\,dv.
\]

Their Hilbert--Schmidt Gram matrix is

\[
G^{(N)}_{jk}
=\frac{(j+k+1)!}{2^{j+k+2}},
\]
which is positive definite. Let `g_N` denote its smallest eigenvalue.

Exactly as in `UNIFORM-FINITE-JET-FLOOR.md`, finite rank gives

\[
\left\|\sum_{k=0}^Nb_kH_k\right\|_{op}
\ge
\sqrt{\frac{g_N}{N+1}}\,\|b\|_2.
\tag{9}
\]

Combining (8)--(9) with the uniform Taylor remainder yields constants `c_D>0`, `A_D<infinity` such that for all `A>=A_D`,

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu})|}
{|\lambda_{\rm iso}(A)|}
\ge
c_DA^{-N(D)}.
}
\tag{10}
\]

Here `Q_(A,nu)` is the averaged raw quartet defect operator. For an unnormalized finite cluster with total positive weight `W`, the full operator is `WQ_(A,nu)`, so the negative magnitude is multiplied by `W` rather than weakened.

## 5. The theorem

> **Theorem (two-dimensional resolution-cell compression).** Fix `D>0`. There is a finite integer `N(D)` and constants `c_D,A_D>0` such that every positive finite or continuous packet distribution whose simultaneous dimensionless horizontal/vertical deficits obey
> \[
> |(a-b)L-i(\gamma-Y)L|\le D,
> \qquad b\le a,
> \]
> retains, for `aL>=A_D`, a relative negative defect floor at least
> \[
> c_D(aL)^{-N(D)}.
> \]
> The bound is uniform in packet count, multiplicity, weights, and the exact collision geometry inside the cell.

Thus

\[
\boxed{
\text{arbitrary many-body crowding in one bounded 2D resolution cell}
\longrightarrow
\text{one fixed finite confluent battery}.
}
\]

## 6. Why this matters

The earlier softmax theorem handled partners with a fixed horizontal gap. The co-maximal endpoint hierarchy handled `b=a`. Equation (10) fills the seam between them: horizontal gaps of order `1/L` and vertical detunings of order `1/L` can collide simultaneously without creating an infinite new hierarchy.

The local difficulty is therefore not the number of zeros packed into a single resolution cell. It is how many **different resolution cells / scales** must interact before the arithmetic side forces exposure.

## 7. Classical exposed-zero bridge

Classical Turan/Pintz zero-detection theory already provides a compatible right-edge localization. In particular, Schlage-Puchta's exposed-zero lemma says that, from a sufficiently high off-critical zeta zero, one may pass to an exposed zero no farther left and at controlled height; an exposed zero has no zero to its right in a logarithmically tall vertical neighborhood. A companion local-density lemma bounds the number of zeros in a thin rectangle immediately to its left.

This is important context, not estate novelty: **right-edge localization is classical**. The new point is that once a right-edge zero is selected, the entire many-body population inside any bounded dimensionless neighborhood of that edge is compressed by (10) independently of its raw cardinality.

## 8. Remaining seam

This theorem still does not control the union of many separated resolution cells. That is now the precise local question:

- fixed-gap cells are suppressed exponentially by the softmax theorem;
- far vertical cells are suppressed by the Gevrey theorem;
- each bounded near-edge cell is finite-jet compressible by the present theorem;
- what remains is a **finite multiscale assembly theorem** joining those cells without letting their signed contributions mask one another.

The all-height Euler-product/arithmetic tail remains a separate global problem.