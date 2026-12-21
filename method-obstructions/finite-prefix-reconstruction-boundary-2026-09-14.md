# Finite sign prefixes are incomparable; finite value data is reconstructive

**Author:** Jared Wilder  
**Recovered from:** canonical mathematics-estate Round 23 / Beast Pass 4  
**Public release:** 2026-09-14  
**Scope:** exact finite-spectrum identities and finite-prefix obstruction theorems for the determinant/Hausdorff architecture. **This is not a proof of the Riemann Hypothesis and contains no new claim about zeta zeros.**

## Result in one line

> **SIGN PREFIXES ARE INCOMPARABLE; VALUE DATA IS RECONSTRUCTIVE.**

The package separates two questions that had previously been mixed together:

1. Can finitely many *signs* from the Hausdorff and Toeplitz-determinant hierarchies force the corresponding global positivity property? **No, at arbitrary finite depth.**
2. If the spectrum is known to have finite size `m`, can finitely many *values* reconstruct the whole coefficient law? **Yes: the first `m` Hausdorff boundary values, together with `a_0`, determine every coefficient and hence every Toeplitz determinant.**

The missing infinite-spectrum bridge is therefore not another finite sign implication. It is a **tail-controlled reconstruction theorem**.

---

## 1. Bernoulli / Poisson-binomial coordinates

Let

```text
G(z) = a_0 ∏_j (1 + α_j z)
```

and set

```text
y_j = α_j / (1 + α_j).
```

Then `α_j = y_j/(1-y_j)`, so after normalization at `z=1`,

```text
P(z) := G(z)/G(1) = ∏_j (1 - y_j + y_j z).
```

When every `y_j ∈ (0,1)`, this is the probability-generating function of a Poisson-binomial law.

The Hausdorff/Beta hierarchy is

```text
H_{n,q} = 4 ∑_j y_j^(n+1) (1-y_j)^q.
```

Thus the Hausdorff hierarchy and the coefficient hierarchy are two coordinate systems on the same parameter cloud.

The Poisson-binomial / Pólya-frequency equivalence is classical. The estate contribution here is the explicit bridge between the two determinant/Hausdorff machines used in this program.

---

## 2. Boundary row = factorial-cumulant jet

From

```text
log P(z) = ∑_j log(1 + y_j(z-1))
```

we obtain

```text
(d^s/dz^s log P)(1)
  = (-1)^(s-1) (s-1)! ∑_j y_j^s.
```

Since

```text
H_{s-1,0} = 4 ∑_j y_j^s,
```

it follows that

```text
H_{s-1,0}
  = 4 (-1)^(s-1)/(s-1)! · (log P)^(s)(1).
```

So the Hausdorff boundary row is exactly the alternating factorial-cumulant data of the coefficient distribution.

A second exact coordinate identity is obtained by defining

```text
Q(t) = G(1-t)/G(1) = ∏_j (1-y_j t).
```

Then

```text
G'(1-t)/G(1-t) = (1/4) ∑_{n≥0} H_{n,0} t^n,
```

or equivalently

```text
H_{n,0}
  = 4 (-1)^n/n! · [d^n/dz^n (G'(z)/G(z))]_{z=1}.
```

The finite transfer problem is therefore a logarithmic-jet reconstruction problem, not merely a comparison of sign criteria.

---

## 3. The q-axis contains no independent numerical information

Expanding `(1-y)^q` gives

```text
H_{n,q}
  = ∑_{ℓ=0}^q (-1)^ℓ binom(q,ℓ) H_{n+ℓ,0}.
```

Hence the two-dimensional `H`-lattice is **informationally one-dimensional**: the `q`-axis can reweight or localize the data, but it adds no independent numerical information beyond the boundary row `H_{n,0}`.

---

## 4. Finite-spectrum reconstruction theorem

Assume the spectrum has known finite size `m`:

```text
G(z) = a_0 ∏_{j=1}^m (1 + α_j z).
```

Define the first `m` power sums

```text
p_s = ∑_{j=1}^m y_j^s = (1/4) H_{s-1,0},
      s = 1,...,m.
```

Newton's identities recover the elementary symmetric functions:

```text
k e_k = ∑_{s=1}^k (-1)^(s-1) e_{k-s} p_s,
e_0 = 1.
```

Therefore `p_1,...,p_m` determine

```text
Q(t) = ∏_{j=1}^m (1-y_j t).
```

But

```text
Q(t) = G(1-t)/G(1),
```

so

```text
G(z)/G(1) = Q(1-z).
```

If `a_0 = G(0)` is known, then

```text
G(1) = a_0 / Q(1).
```

Therefore

> **`H_{0,0},...,H_{m-1,0}` together with `a_0` determine every coefficient `a_k` of `G`, and hence every Toeplitz determinant `D_{r,k}`.**

This is the positive finite-transfer theorem. **Signs alone are insufficient; the values are reconstructive.**

---

## 5. Arbitrary-depth no-go I: finite Hausdorff rectangles

Fix arbitrary finite `N,Q` and use the unit conjugate-pair model

```text
α_± = e^{±iθ}.
```

For sufficiently small `θ`, every prescribed Hausdorff quantity remains positive:

```text
H_{n,q} > 0
for 0 ≤ n ≤ N, 0 ≤ q ≤ Q.
```

Choose `r` so that

```text
π < (r+1)θ < 2π.
```

The exact tridiagonal formula then gives

```text
D_{r,1} < 0.
```

Hence:

> **No fixed finite Hausdorff sign rectangle implies global determinant positivity.**

This is an explicit arbitrary-depth construction, stronger than a merely local continuity observation.

---

## 6. Arbitrary-depth no-go II: finite determinant rectangles

Fix arbitrary finite `R,K`. Choose `M ≥ K` and begin with

```text
G_0(z) = (1+z)^M.
```

Its relevant consecutive Toeplitz minors are positive. Replace two parameters `1` by

```text
e^{±iθ}
```

for sufficiently small `θ>0`. Every prescribed finite set

```text
D_{r,k} > 0,
1 ≤ r ≤ R, 1 ≤ k ≤ K,
```

remains strictly positive by continuity.

But for the conjugate pair,

```text
|e^{iθ}/(1+e^{iθ})|
  = 1/(2 cos(θ/2))
  > 1/2.
```

The pair eventually dominates the high power sums, and a suitable arithmetic subsequence of `n` has

```text
H_{n,0} < 0.
```

Therefore:

> **No fixed finite determinant rectangle implies global Hausdorff positivity.**

Again the obstruction holds at arbitrary finite depth.

---

## 7. Mixed finite sign battery

The same continuity mechanism gives a broader statement:

> Any fixed finite collection of strict `H`/`D` sign tests that is positive at an all-real interior spectrum remains positive after a sufficiently small conjugate nonreal perturbation.

Thus **no finite mixed sign battery from these generic hierarchies characterizes the full positive-real spectral cone**.

This scope restriction is load-bearing. It does **not** rule out a finite RH proof that uses additional zeta-specific structure.

---

## 8. The actual open bridge

For finite spectra, boundary **value data** reconstruct the coefficient law and determinant lattice exactly.

For the infinite RH architecture, the missing result is therefore:

> **TAIL-CONTROLLED RECONSTRUCTION:** how much of the infinite parameter cloud is certified by finitely many values, what rigorous residual tail remains, and can that tail still flip a determinant?

That bridge is open in this program.

---

## Truth boundary

### Proved in the recovered Round-23 package

- the Bernoulli / Hausdorff / coefficient cross-representation identities above;
- redundancy of the `q`-axis as numerical information;
- exact finite-spectrum reconstruction from the first `m` boundary values plus `a_0`;
- arbitrary-depth finite-Hausdorff-prefix failure;
- arbitrary-depth finite-determinant-prefix failure;
- the finite mixed-sign-battery no-go.

### Not proved here

- any theorem about the actual zeros of `ζ(s)`;
- the required infinite tail-control theorem;
- global determinant positivity for the zeta-specific infinite spectrum;
- the Riemann Hypothesis.

The historical novelty of the individual generic finite-spectrum identities is not asserted here. This note publishes the exact theorem/reduction package and its scope; it is not a priority claim.
