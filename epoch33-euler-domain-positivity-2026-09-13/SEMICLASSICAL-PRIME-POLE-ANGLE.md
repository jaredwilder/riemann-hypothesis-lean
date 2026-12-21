# Semiclassical separation of the forbidden pole mode from the active-prime Laguerre span

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** asymptotic theorem obtained from the classical uniform Plancherel--Rotach / Airy asymptotics for Laguerre polynomials. **RH remains open.**

## 1. Why this is the right angle problem

The finite-prime nullspace stripper reduced the next obstruction to the angle between

- the active-prime Laguerre rows, and
- the geometric coefficient vector created by a hypothetical off-line pole in the adaptive Cayley disk.

The important point is that these are not generic vectors. In the adaptive scaling they have incompatible semiclassical phase laws.

Fix

\[
\tau>0,\qquad \sigma>0,
\]

and let

\[
n_c=\lfloor \tau c\rfloor,
\qquad
J_c=\lfloor \sigma c\rfloor.
\]

For a fixed prime power `m`, put

\[
\ell_m=\log m,
\qquad
x_m(c)=2c\ell_m,
\]

and define the row on `0<=j<=J_c`

\[
\boxed{
 v_{m,c}(j)=(-1)^{n_c+j}m^{-c}
 L_{n_c+j}^{(-1)}(2c\log m).
}
\tag{1}
\]

Multiplication by the scalar `m^-c` does not change the row span; it removes the dominant `exp(x/2)` factor from the oscillatory Laguerre asymptotics.

Let `a>0` be fixed. Put

\[
\gamma_c=\sqrt{c^2-a^2},
\qquad
u_c=a+i\gamma_c,
\]

so `c=|u_c|` is the exact optimal Cayley center for this model pole. Then

\[
q_c:=r_c(u_c)^{-1}
=\frac{c+u_c}{c-u_c}
\]

has the exact form

\[
\boxed{
q_c=i\sqrt{\frac{c+a}{c-a}}
=i\exp\!\left(\operatorname{artanh}\frac ac\right).
}
\tag{2}
\]

Thus the forbidden pole block is

\[
\boxed{p_c(j)=q_c^j.}
\tag{3}
\]

Its phase increment is exactly `pi/2`, while its envelope varies only on the macroscopic scale `j/c`.

## 2. Local Laguerre phase law

Write

\[
k=n_c+j\sim c(\tau+t),
\qquad t=j/c.
\]

The three-term Laguerre recurrence is

\[
(k+1)L_{k+1}^{(-1)}(x)
=(2k-x)L_k^{(-1)}(x)-(k-1)L_{k-1}^{(-1)}(x).
\tag{4}
\]

Its leading WKB characteristic equation in the oscillatory region is

\[
e^{i\theta}+e^{-i\theta}
=2-\frac{x}{k},
\]

hence for the prime node `x=2c ell_m`,

\[
\boxed{
\cos\theta_m(t)
=1-\frac{\ell_m}{\tau+t}.
}
\tag{5}
\]

The oscillatory condition is precisely

\[
\boxed{\ell_m<2(\tau+t),}
\tag{6}
\]

the same turning boundary `log m=2n/c` obtained independently from the exact Cauchy estimate in `ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md`.

Equation (5) is also the phase supplied by the classical Plancherel--Rotach expansions. Uniform Bessel/Airy forms across the turning point are standard; see DLMF §18.15(iv), especially 18.15.19 and 18.15.22, and Frenzen--Wong, *Uniform Asymptotic Expansions of Laguerre Polynomials*.

## 3. Pole/prime stationary phase

The factor `(-1)^k` in (1) shifts a Laguerre branch by phase `pi k`. Against the pole mode (3), a possible stationary point therefore satisfies

\[
\pi-\theta_m(t)=\frac\pi2,
\]

or

\[
\theta_m(t)=\frac\pi2.
\]

By (5), this occurs exactly when

\[
\boxed{t=\ell_m-\tau.}
\tag{7}
\]

if that point lies in `[0,sigma]`.

It is nondegenerate. Differentiating (5),

\[
-\sin\theta_m(t)\,\theta_m'(t)
=\frac{\ell_m}{(\tau+t)^2},
\]

and at (7), where `tau+t=ell_m` and `sin theta=1`,

\[
\boxed{\theta_m'(t)=-\frac1{\ell_m}\ne0.}
\tag{8}
\]

Therefore each fixed prime row can correlate with the forbidden pole wave only through at most one ordinary stationary-phase point. Away from it, summation by parts / nonstationary phase applies. The Airy turning region does not coincide with this pole stationary point.

Consequently, after `l2` normalization,

\[
\boxed{
|\langle \widehat v_{m,c},\widehat p_c\rangle|
=O_m(c^{-1/2})
}
\tag{9}
\]

for a fixed node away from an endpoint turning degeneracy. The fully uniform Airy estimate gives the safe bound `O(c^-1/3)` if an endpoint turning point is allowed.

## 4. Distinct prime rows asymptotically decouple

For distinct prime powers `m!=m'`, equation (5) gives distinct local phase increments throughout every common oscillatory region:

\[
\theta_m(t)\ne\theta_{m'}(t).
\]

For a fixed finite node set the separation is uniform away from the finite turning neighborhoods. The same classical uniform Laguerre expansions plus nonstationary phase imply

\[
\boxed{
\langle \widehat v_{m,c},\widehat v_{m',c}\rangle=o(1)
\qquad(m\ne m').
}
\tag{10}
\]

and hence the normalized row Gram matrix tends to the identity.

## 5. The angle theorem

Let `S` be any fixed finite set of distinct prime powers. Let `V_c` be the matrix whose rows are (1), restricted to those rows which are not identically exponentially negligible on the block. Then

\[
\boxed{
\left\|P_{\operatorname{rowspan}V_c}\widehat p_c\right\|_2
=O_S(c^{-1/2})
}
\tag{11}
\]

in the nondegenerate fixed-node case, with `O_S(c^-1/3)` as a uniform Airy-safe statement.

Therefore

\[
\boxed{
\operatorname{dist}
(\widehat p_c,\operatorname{rowspan}V_c)
=1-o(1).
}
\tag{12}
\]

Equivalently, if `N_c=ker V_c`, then

\[
\boxed{
\|P_{N_c}\widehat p_c\|_2=1-o(1).
}
\tag{13}
\]

So the forbidden pole mode does not merely survive the exact active-prime null channel: for a fixed active arithmetic sector it becomes asymptotically **orthogonal** to the entire prime span.

## 6. What makes this stronger than rank-nullity

Rank-nullity said only that prime-annihilating directions exist once the order block has enough coordinates.

The present theorem says the pole mode itself lies almost completely in those directions:

\[
\boxed{
\text{active prime span}\ \perp_{c\to\infty}\ \text{forbidden pole mode}.
}
\]

This is the quantitative signal-survival statement missing from `FINITE-PRIME-NULLSPACE-STRIPPER.md` in the fixed-sector semiclassical regime.

## 7. Growing arithmetic sectors

The RH application does not ultimately keep the prime cutoff fixed. In the efficient regime the active cutoff is polylogarithmic in the putative zero height. The theorem above does not, by itself, prove uniformity for a growing number of nodes.

It does identify the required extension. If

\[
X(c)=c^{o(1)},
\]
then distinct integer prime powers satisfy a minimum logarithmic separation of order at worst `1/X(c)`, while the oscillation parameter is `c`. Thus the natural uniform small parameter is still

\[
\boxed{X(c)/c\to0.}
\]

For the estate's polylogarithmic range

\[
X(c)=(\log c)^B,
\]
this condition holds with enormous room. A uniform growing-sector version of (11)--(13) is therefore the next analytic target.

That extension must control the accumulation of stationary-phase constants and the smallest eigenvalue of the growing prime-row Gram matrix. It is **not claimed proved in this note**.

## 8. Numerical receipt

`verify_semiclassical_prime_pole_angle.py` evaluates the exact Laguerre recurrence, forms the active-prime row span, and measures the normalized pole projection. A representative fixed-sector run gives

```text
c      projection onto prime span    distance to prime span
100    0.79940697                    0.60078990
200    0.70034889                    0.71380069
400    0.54568273                    0.83799186
800    0.29462673                    0.95561242
1200   0.24001466                    0.97076926
1600   0.19491775                    0.98081959
2400   0.16000206                    0.98711668
```

For the final four rows, `projection * sqrt(c)` is approximately constant, matching the predicted `c^-1/2` stationary-phase law.

The numerical receipt is evidence only; the theorem uses the classical uniform Laguerre asymptotics.

## 9. Prior-art boundary

Plancherel--Rotach asymptotics, Airy turning-point analysis, and stationary phase are classical. This note does not claim those tools as new. The estate-specific synthesis is their application to the adaptive Euler/Cayley trace, where the forbidden zero mode has exact quarter-turn phase and the arithmetic noise is carried by the Laguerre prime rows.

References:

- NIST DLMF §18.15(iv), Laguerre asymptotic approximations: https://dlmf.nist.gov/18.15
- C. L. Frenzen and R. Wong, *Uniform Asymptotic Expansions of Laguerre Polynomials*, SIAM J. Math. Anal.

Historical priority for the exact prime-span/pole-angle formulation has not been established.
