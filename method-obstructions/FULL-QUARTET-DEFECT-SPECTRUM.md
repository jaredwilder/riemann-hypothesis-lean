# Full spectrum of the single-quartet line-relative defect

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** second adjudication extraction/strengthening from Epoch-32 D14/K21. Exact finite-rank theorem.

Let

\[
c(u)=\cosh(au),\qquad s(u)=\sinh(au),\qquad e(u)=1
\]

in `L^2([-L,L])`, with `a != 0`, `L>0`. Consider the line-relative quartet defect operator

\[
D_a=2(c\otimes c-s\otimes s-e\otimes e).
\tag{1}
\]

Its kernel is exactly

\[
2(\cosh(a(u-v))-1).
\]

Define

\[
A=\|c\|^2=L+\frac{\sinh(2aL)}{2a},
\]

\[
B=\|e\|^2=2L,
\]

\[
C=\langle c,e\rangle=\frac{2\sinh(aL)}a,
\]

\[
S=\|s\|^2=\frac{\sinh(2aL)}{2a}-L=A-B.
\]

Because `s` is odd while `c,e` are even, `s` is orthogonal to both even vectors and is an exact eigenvector with

\[
\boxed{\lambda_{\rm odd}=-2S=-\left(\frac{\sinh(2aL)}a-2L\right).}
\tag{2}
\]

On the even span `span{c,e}`, the two nonzero eigenvalues are the eigenvalues of

\[
\begin{pmatrix}2&0\\0&-2\end{pmatrix}
\begin{pmatrix}A&C\\C&B\end{pmatrix}.
\]

Hence

\[
\boxed{
\lambda_{\pm}
=(A-B)\pm\sqrt{(A+B)^2-4C^2}.
}
\tag{3}
\]

Strict Cauchy-Schwarz gives

\[
AB-C^2>0
\]

because `cosh(au)` is not constant when `a != 0`. Therefore

\[
\lambda_+\lambda_-=-4(AB-C^2)<0.
\]

Thus one even eigenvalue is positive and one is negative.

## Theorem

For every `a != 0`, `L>0`, the operator (1) has rank exactly three and inertia

\[
\boxed{(n_+,n_-,n_0)=(1,2,\infty).}
\]

Its three nonzero eigenvalues are exactly (2) and (3).

This clarifies two Epoch-32 objects that used different operators:

- the **raw quartet sector** `2(c⊗c-s⊗s)` has one positive and one negative direction;
- the **line-relative defect** `2(c⊗c-s⊗s-e⊗e)` has one positive and **two** negative directions.

K21's `sinh` mode is therefore the exponentially strong odd negative mode, but not the complete negative spectrum of the line-relative defect.

For large `aL`, the odd negative eigenvalue grows exponentially, whereas the second even negative eigenvalue is only polynomial-scale. This explains why the tuned `sinh` mode remains the natural asymptotic exposure direction even though it is not the only negative direction.
