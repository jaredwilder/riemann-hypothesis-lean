# Consecutive Toeplitz positivity is blind to zero multiplicity

**Status:** exact universal method-obstruction theorem.  
**RH status:** **NOT RH PROGRESS BY ITSELF.**  
**Historical novelty:** deferred to later literature court.

## The example

Consider

\[
F(z)=(1+z)^2e^z=\sum_{n\ge0}a_nz^n.
\]

The function has a **double zero** at

\[
z=-1.
\]

Nevertheless every consecutive Toeplitz minor of its coefficient sequence is strictly positive.

Thus strict positivity of all consecutive Toeplitz minors cannot distinguish a simple real negative zero from a repeated real negative zero.

---

## Conventions

Set `a_n=0` for `n<0`. For `r>=1` and `k>=0`, define the consecutive Toeplitz minor

\[
D_{r,k}(a)
=
\det\bigl[a_{k+j-i}\bigr]_{0\le i,j<r}.
\]

The theorem is

\[
\boxed{D_{r,k}(F)>0\qquad\text{for every }r\ge1,\ k\ge0.}
\]

---

# Step 1 — the exponential factor has explicit strictly positive solid minors

Let

\[
E(z)=e^z=\sum_{n\ge0}\frac{z^n}{n!}.
\]

Then

\[
D_{r,k}(E)
=
\det\left[\frac1{(k+j-i)!}\right]_{0\le i,j<r},
\]

with `1/m!:=0` for `m<0`.

The classical factorial determinant evaluates to

\[
\boxed{
D_{r,k}(E)
=
\frac{\prod_{j=0}^{r-1}j!}
{\prod_{j=0}^{r-1}(k+j)!}
>0.
}
\tag{1}
\]

For `k=0`, this is the obvious unit-triangular determinant `1`. For `k>0`, (1) follows, for example, by multiplying column `j` by `(k+j)!` and recognizing the resulting entries as falling-factorial polynomials in `k+j`; their determinant is the Vandermonde product on the consecutive nodes `k,k+1,...,k+r-1`.

So the Toeplitz matrix of `e^z` has every consecutive minor strictly positive.

---

# Step 2 — the repeated-zero factor is totally nonnegative

Let

\[
P(z)=(1+z)^2=1+2z+z^2.
\]

Its coefficient sequence is a finite Pólya-frequency sequence: equivalently, `P` has only real nonpositive zeros and nonnegative coefficients. Hence its Toeplitz matrix `T(P)` is totally nonnegative.

Concretely, this can also be seen from

\[
T(P)=T(1+z)\,T(1+z),
\]

where `T(1+z)` is the unit bidiagonal Toeplitz matrix; every minor of a unit bidiagonal matrix is `0` or `1`, so it is totally nonnegative, and products preserve total nonnegativity by Cauchy–Binet.

The diagonal entries of `T(P)` are all `1`.

---

# Step 3 — convolution + Cauchy–Binet gives strict positivity

Coefficient convolution gives

\[
T(F)=T(E)T(P).
\]

Fix a consecutive `r x r` minor of `T(F)` corresponding to `D_{r,k}(F)`. By Cauchy–Binet, it is a sum over intermediate index sets `K`:

\[
\det T(F)_{I,J}
=
\sum_K
\det T(E)_{I,K}\,
\det T(P)_{K,J}.
\]

Every summand is nonnegative because both factors are totally nonnegative on the relevant minors.

Take the intermediate set `K=J`. Since `T(P)_{J,J}` is unit triangular,

\[
\det T(P)_{J,J}=1.
\]

The corresponding first factor is exactly the same consecutive minor of `T(E)`, hence by (1) is strictly positive.

Therefore the entire Cauchy–Binet sum is strictly positive:

\[
\boxed{D_{r,k}(F)>0.}
\]

This holds for every `r>=1` and `k>=0`.

---

# The multiplicity-blindness conclusion

The function

\[
F(z)=(1+z)^2e^z
\]

has a zero of multiplicity two, yet its complete consecutive-minor array has the same binary positivity verdict—strictly positive everywhere—as members of the same real-negative-zero class with separated simple factors, such as

\[
(1+z)(1+2z)e^z.
\]

Hence:

> **Strict positivity of all consecutive Toeplitz minors does not characterize simplicity of the zeros.**

Any proof architecture that needs a determinant coordinate to distinguish simple from repeated real negative zeros must use information beyond the mere sign pattern `D_{r,k}>0`.

---

# Relation to the recovered campaign

The September 11 RH campaign first found this obstruction computationally:

- both a repeated-zero function and a separated-zero control were tested on the 24 minors with `1<=r<=4`, `0<=k<=5`;
- all 24 were strictly positive in both examples;
- the decision used exact rational arithmetic over factorial coefficients.

The campaign then promoted the observation to a world-level lemma, but its stored proof sketch still leaned on the finite witness.

The publication sweep supplies the universal proof above, removing the finite-range dependency.

---

# Scope boundary

This theorem does **not** say:

- that Toeplitz positivity is useless for RH;
- that the full Toeplitz-minor array cannot characterize reality of zeros;
- that RH is false or proved;
- that every determinant statistic is multiplicity-blind.

It says exactly that the **strict positivity verdict of consecutive coefficient Toeplitz minors** can hold for an entire function with a repeated real negative zero.

That kills a simplicity-detection route while leaving the separate zero-reality / total-positivity route open.
