# Top-k angular positivity for rectangular Schur polynomials

**Author:** Jared Wilder  
**Recovered from:** final 100-round theorem court / Round 26  
**Public release:** 2026-09-14  
**Scope:** finite-variable Schur-polynomial theorem, with Toeplitz-determinant motivation as a corollary. **No Riemann-Hypothesis claim is made.**

## Theorem

Let `α = (α_1,...,α_n)` be a finite conjugation-symmetric collection of nonzero complex variables. Order their absolute arguments as

```text
θ_1 ≥ θ_2 ≥ ... ≥ 0,
```

where `θ_j = |arg α_j|` after sorting.

For the rectangular Schur polynomial `s_(r^k)(α)`, if

```text
r (θ_1 + ... + θ_k) < π/2,
```

then

```text
s_(r^k)(α) > 0.
```

Equivalently, in the Toeplitz representation used by the source campaign,

```text
D_{r,k} = a_0^r s_(r^k)(α),
```

with positive `a_0`, the same angular condition implies

```text
D_{r,k} > 0.
```

This is a finite-variable theorem. Any infinite-variable or zeta-specific application requires its own convergence and limit-interchange argument.

---

## Proof

Use the semistandard Young-tableau expansion of the rectangular Schur polynomial.

For shape `(r^k)`:

- every tableau monomial has total degree `rk`;
- columns are strictly increasing;
- therefore any one variable occurs at most once per column, so its exponent is at most `r`.

Take any tableau monomial

```text
M = ∏_j α_j^{e_j}.
```

Its exponents obey

```text
0 ≤ e_j ≤ r,
∑_j e_j = rk.
```

Therefore the largest possible absolute phase is obtained by loading exponent `r` onto the `k` variables with largest angular defects:

```text
|arg M|
  ≤ ∑_j e_j θ_j
  ≤ r ∑_{j=1}^k θ_j.
```

Under

```text
r ∑_{j=1}^k θ_j < π/2,
```

every tableau monomial lies in the open right half-plane, hence has strictly positive real part.

The Schur polynomial is a sum of these monomials with positive integer coefficients, so

```text
Re s_(r^k)(α) > 0.
```

Because the variable multiset is conjugation symmetric, the Schur value is real. Therefore

```text
s_(r^k)(α) > 0.
```

This proves the theorem.

---

## Single-pair detector-delay corollary

For one conjugate pair with angular defect `|θ|`, the sufficient nondetection condition reduces to

```text
r |θ| < π/2
    ⇒
D_{r,k} > 0  for every k.
```

Consequently any determinant-order sign detector capable of seeing that pair must satisfy

```text
r ≥ π/(2|θ|).
```

This is a **sufficient nondetection region / detector-delay bound**. It is not a formula for the first global determinant failure in an arbitrary multi-pair configuration.

---

## Authority and novelty boundary

The final source court explicitly rechecked the finite-variable proof rather than inheriting a summary label. Its proof spine is exactly:

1. Schur is a positive sum of semistandard-tableau monomials;
2. each variable exponent is at most `r`;
3. total degree is `rk`;
4. the worst phase loads exponent `r` onto the `k` largest angular defects;
5. right-half-plane monomials have a positive-real-part sum;
6. conjugation symmetry makes that sum real.

The source-level literature court found abundant classical ingredients—Schur/SSYT expansion, rectangular Schur/Jacobi–Trudi structure, exponent geometry, stable/nonvanishing polynomial theory, and Toeplitz-minor representations—but did **not** locate this exact top-k angular right-half-plane criterion or its detector-order interpretation.

The correct status is therefore:

> **finite theorem judged sound; plausible novelty after targeted search, not established historical novelty.**

No priority claim is made here.
