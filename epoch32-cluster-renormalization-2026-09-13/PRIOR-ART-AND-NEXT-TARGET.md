# Prior-art boundary and next target — cluster renormalization

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Scope:** targeted follow-up after the Epoch-32 adjudication factory. This is not a priority certificate.

## 1. Divided differences are classical

Clustered exponential families and generalized divided differences are established nonharmonic-Fourier theory.

Avdonin--Ivanov and Avdonin--Moran study exponential families whose frequencies approach one another and replace the ill-conditioned raw exponentials by generalized/exponential divided differences. In the confluent limit those coordinates become derivative towers such as

\[
e^{i\lambda t},\quad
it e^{i\lambda t},\quad
\frac{(it)^2}{2!}e^{i\lambda t},\ldots
\]

and can recover Riesz-basis behavior under appropriate global hypotheses.

References:

- S. A. Avdonin, S. A. Ivanov, *Exponential Riesz bases of subspaces and divided differences*, Algebra i Analiz 13:3 (2001); St. Petersburg Math. J. 13:3 (2002), 339--351. arXiv:math/0103160.
- S. Avdonin, W. Moran, *Ingham-type inequalities and Riesz bases of divided differences*, Int. J. Appl. Math. Comput. Sci. 11 (2001), 803--820.

The present packet makes **no novelty claim** for divided-difference stabilization itself.

## 2. Why the RH quartet operator is not an ordinary frame problem

The adjudicated quartet cluster is a signed operator

\[
Q=PR^*+RP^*.
\]

A basis change `P -> PA` preserves the physical operator only when the reflected side transforms dually,

\[
R\to R(A^{-1})^*.
\]

Therefore a well-conditioned divided-difference basis for one packet family does not automatically give a lower bound on the signed extreme spectrum.

The simplest diagnostic is exact coalescence:

- the ordinary packet Gram lower bound collapses to zero;
- the principal negative defect tends to `m` times the isolated negative defect.

Thus classical frame conditioning and the Epoch-32 exposure eigenvalue are genuinely different quantities.

## 3. Jordan-product theory is also classical

For horizontally co-maximal packets, the cluster becomes

\[
Q=\mathcal S W+W\mathcal S,
\]

with `\mathcal S>=0` an exponential frame operator and `W>0` a hyperbolic multiplication operator.

The spectral theory of Jordan products `AB+BA` for positive Hermitian matrices is classical. Relevant references include:

- D. W. Nicholson, *Eigenvalue bounds for AB+BA, with A,B positive definite matrices*, Linear Algebra Appl. 24 (1979), 173--184.
- N. Alikakos, P. W. Bates, *Estimates for the eigenvalues of the Jordan product of Hermitian matrices*, Linear Algebra Appl. 57 (1984), 41--56.
- W. Gilbert Strang, *Eigenvalues of Jordan products*, Amer. Math. Monthly 69 (1962), 37--40.

Generic Jordan-product bounds therefore belong to prior art.

## 4. Distinctive specialization left by this packet

The potentially distinctive content is narrower:

1. the exact dilation showing that quartet masking is a dimensionless problem in `(aL,(a-b)L,xi L)`;
2. the quantitative coalescence theorem showing that true packet collision strengthens the principal negative mode even while the packet Gram collapses;
3. the explicit divided-difference **dual** transformation forced by the signed quartet factorization;
4. the reduction of the horizontally co-maximal RH cluster to a Jordan product where one factor is a highly structured nonharmonic exponential frame operator and the other is the exact multiplier `e^{-2Ax}`;
5. the resulting three-regime phase diagram isolating the only unresolved local zone at resolution-scale spread.

Targeted searches have not been used to assert historical priority for these exact statements.

## 5. Correct next local theorem

The next theorem should not be "prove a Riesz lower bound for clustered packets." Coalescence shows that such a lower bound is not even necessary for defect exposure.

The sharper target is:

\[
\boxed{
\text{control the most negative eigenvalue of the structured Jordan product}
\quad
\mathcal S_XW_A+W_A\mathcal S_X
}
\]

for

\[
W_A=M_{e^{-2Ax}},\qquad
\mathcal S_X=\sum_j e^{(A+iX_j)x}\otimes e^{(A+iX_j)x\,*},
\]

in the dimensionless resolution-scale regime `A>=4`, `X_j=O(1)`.

The tools to combine are now external and precise:

- Jordan-product eigenvalue inequalities;
- generalized divided differences for clustered `X_j`;
- the exact Epoch-32 J-Gram/Schur reduction;
- and the Pass-3 tomography/exponential-moment control of horizontal displacement.

## 6. Global obligation unchanged

Even a complete solution of this local Jordan-product problem would leave the global all-height step open. The separate terminal requirement is still a zeta-specific arithmetic propagation/tail theorem capable of excluding the first exceptional window at arbitrarily high height.
