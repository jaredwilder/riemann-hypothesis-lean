# Multi-site Newman collisions and the optimal Hausdorff hiding slope

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** conditional zeta-specific theorem; **not an RH proof**  
**Novelty boundary:** de Bruijn–Newman collision scaling and Hausdorff moment criteria are classical. The weighted minimax synthesis below is new to this research estate; historical priority is **unverified**.

## 1. Why this theorem exists

The full-lattice characteristic-ray theorem shows that a single threshold collision site `a` has a Hausdorff phase-neutral direction

\[
q\approx a^2(n+1),
\]

along which first-order sensitivity vanishes and the phase barrier is delayed from `(Lambda-t)^(-1/2)` to `(Lambda-t)^(-3/2)`.

A natural question is whether several simultaneous collision sites can share such a cubic ridge.

The answer is no unless their squared locations coincide.

For distinct positive collision sites, the best single Hausdorff slope is an explicit weighted Chebyshev center, and its residual first-order sensitivity is strictly positive.

---

## 2. Setup

Assume hypothetically that the de Bruijn–Newman constant satisfies

\[
\Lambda>0.
\]

Let the positive finite-multiplicity threshold collision sites be

\[
a_1,\dots,a_J>0.
\]

At site `a_j`, let `xi_j` denote the largest positive zero of the physicists' Hermite polynomial associated with that collision multiplicity.

Put

\[
\delta=\Lambda-t,
\qquad
s=\sqrt\delta,
\qquad
M=n+1,
\qquad
\rho=\frac qM.
\]

The full Hausdorff-lattice phase theorem gives, for a branch at site `a_j`,

\[
\arg K_{n,q}
=
\frac{4\xi}{a_j(1+a_j^2)}
\bigl(q-a_j^2M\bigr)s
+O((n+q+1)s^2).
\]

For the largest Hermite defect at that site define

\[
\boxed{
w_j:=\frac{\xi_j}{a_j(1+a_j^2)},
\qquad
c_j:=a_j^2.
}
\tag{1}
\]

Then the worst first-order phase coefficient at slope `rho` is governed by

\[
\boxed{
\Psi(\rho):=
\max_{1\le j\le J}w_j|\rho-c_j|.
}
\tag{2}
\]

---

## 3. The minimax constant

Define

\[
\boxed{
\kappa_\Lambda
:=
\min_{\rho\ge0}\Psi(\rho).
}
\tag{3}
\]

Then

\[
\boxed{
\kappa_\Lambda
=
\max_{1\le i<j\le J}
\frac{w_iw_j}{w_i+w_j}
|c_i-c_j|.
}
\tag{4}
\]

For `J=1`, the maximum over pairs is interpreted as zero.

### Proof

For a candidate tolerance `K>=0`, the inequalities

\[
w_j|\rho-c_j|\le K
\]

are equivalent to

\[
\rho\in I_j(K)
:=
\left[c_j-\frac K{w_j},\ c_j+\frac K{w_j}\right].
\]

A common slope exists exactly when the intervals `I_j(K)` have nonempty intersection.

For intervals on the real line, pairwise intersection is equivalent to total intersection. Thus a common slope exists iff for every pair `i,j`,

\[
|c_i-c_j|
\le
K\left(\frac1{w_i}+\frac1{w_j}\right).
\]

Equivalently,

\[
K
\ge
\frac{w_iw_j}{w_i+w_j}|c_i-c_j|.
\]

The smallest feasible `K` is therefore exactly (4). QED.

Because every `c_j=a_j^2` is positive, a minimizing common intersection point lies on the nonnegative slope axis, so the restriction `rho>=0` does not change the value.

---

## 4. Unique-site versus multi-site dichotomy

Equation (4) immediately gives

\[
\boxed{
J=1
\Longrightarrow
\kappa_\Lambda=0.
}
\tag{5}
\]

That is the single-site characteristic ray already found:

\[
\rho=a_1^2.
\]

If there are two or more distinct positive collision sites, then some `c_i!=c_j`, so

\[
\boxed{
J\ge2\text{ with distinct sites}
\Longrightarrow
\kappa_\Lambda>0.
}
\tag{6}
\]

Therefore no single Hausdorff slope can cancel the first-order phase of every collision site simultaneously.

This is the exact obstruction to a global cubic characteristic ridge in the multi-site case.

---

## 5. Optimal integer Hausdorff ridge

Let `rho_*` be any minimizer of (3), and choose integer indices by

\[
\boxed{
q_M=\operatorname{round}(\rho_* M).
}
\tag{7}
\]

Then

\[
\frac{q_M}{M}=\rho_*+O(M^{-1}),
\]

so

\[
\Psi\!\left(\frac{q_M}{M}\right)
=\kappa_\Lambda+O(M^{-1}).
\tag{8}
\]

If

\[
M=O(s^{-1}),
\]

the full phase law therefore gives, uniformly across the finitely many nonreal threshold branches,

\[
\max|\arg K_{M-1,q_M}|
\le
4\kappa_\Lambda Ms+o(1).
\tag{9}
\]

Hence whenever

\[
4\kappa_\Lambda Ms<\frac\pi2-o(1),
\]

every nonreal conjugate-pair block is positive; every real spectral atom is positive as well.

Thus

\[
\boxed{
H_{M-1,q_M}(\Lambda-\delta)>0
}
\tag{10}
\]

through the minimax phase-safe region.

Taking the contrapositive, any negative Hausdorff witness on this optimally tuned ridge must obey the asymptotic lower barrier

\[
\boxed{
M
\ge
\frac{\pi}{8\kappa_\Lambda\sqrt\delta}
\bigl(1+o(1)\bigr),
\qquad
\kappa_\Lambda>0.
}
\tag{11}
\]

As throughout this program, (11) is a forbidden-region bound. It does not assert that a negative witness actually appears once the barrier is crossed.

---

## 6. Two-site closed form

For two sites with

\[
c_1<c_2,
\]

the unique minimax slope is

\[
\boxed{
\rho_*
=
\frac{w_1c_1+w_2c_2}{w_1+w_2},
}
\tag{12}
\]

and

\[
\boxed{
\kappa_\Lambda
=
\frac{w_1w_2}{w_1+w_2}(c_2-c_1).
}
\tag{13}
\]

At this slope the two active weighted phase defects are equal and opposite.

For more than two sites, the optimal value is still given exactly by (4); an active pair realizes the maximum pair obstruction.

---

## 7. Conditioning phase diagram

The Hausdorff detector now has a sharp collision-geometry dichotomy.

### One positive collision site

\[
\kappa_\Lambda=0.
\]

The first-order phase can be canceled, and the previously proved characteristic-ridge theorem gives the deeper scale

\[
\boxed{M_{\rm barrier}\sim\delta^{-3/2}}
\]

at the level of the phase guarantee.

### Two or more distinct positive collision sites

\[
\kappa_\Lambda>0.
\]

No global first-order cancellation is possible. Even the optimally tuned interior Hausdorff ridge has only the inverse-square-root safe scale

\[
\boxed{M_{\rm barrier}\sim\delta^{-1/2}}.
\]

Thus the conditioning exponent of the best Hausdorff direction detects a structural property of the hypothetical threshold itself: **one collision site versus several distinct simultaneous sites**.

---

## 8. Relation to the boundary row

The boundary row `q=0` corresponds to slope

\[
\rho=0.
\]

Its first-order cost is

\[
\Psi(0)
=
\max_j w_j a_j^2
=
\max_j\frac{a_j\xi_j}{1+a_j^2},
\]

which reproduces the constant in the previously released Hausdorff boundary-order theorem.

Therefore the present minimax theorem strictly contains the boundary-row phase geometry as one nonoptimized slope.

---

## 9. What is and is not learned

What is proved conditionally:

- every collision site defines its own neutral Hausdorff slope `rho=a_j^2`;
- the optimal compromise across all sites is a weighted one-dimensional minimax problem;
- its exact residual sensitivity is (4);
- distinct simultaneous sites force a nonzero first-order residual;
- the single-site cubic-delay mechanism cannot cancel all distinct sites at once.

What is **not** proved:

- that `Lambda>0`;
- that the threshold has one site or several;
- that a negative Hausdorff witness exists at the barrier scale;
- that the minimax ridge is the globally best possible RH proof coordinate;
- settled historical novelty.

---

## 10. Research consequence

The full estate now distinguishes three levels of Hausdorff conditioning near a hypothetical positive Newman threshold:

\[
\boxed{
\begin{array}{c}
\text{boundary row }q=0
\quad\Rightarrow\quad
\delta^{-1/2},\\[1mm]
\text{best ridge, multiple distinct collision sites}
\quad\Rightarrow\quad
\delta^{-1/2},\\[1mm]
\text{characteristic ridge, unique collision site}
\quad\Rightarrow\quad
\delta^{-3/2}.
\end{array}}
\]

This is a genuine geometry-of-representation statement: the location and multiplicity pattern of the finite physical collision controls how far the Hausdorff hierarchy pushes the first possible sign witness into index space.