# Critical-value / squared-gap monotonicity under backward heat flow

**Author:** Jared Wilder  
**Recovered from:** final 100-round theorem court / Round 26  
**Public release:** 2026-09-14  
**Scope:** finite real-rooted polynomial dynamics under the source campaign's backward-heat-flow convention. The entire-function extension is **not** claimed here.

## Theorem

Let `H_t` be a finite real-rooted polynomial evolving under the backward heat flow used in the source campaign. Let

```text
x_j < x_{j+1}
```

be adjacent simple real zeros, and let `c_j` be the critical point between them. Define

```text
V_j = H_t(c_j),
g_j = x_{j+1} - x_j,
R_j = |V_j| / g_j^2.
```

Then, while the zeros remain in the stated simple real-rooted regime,

```text
R_j'(t) ≥ 0.
```

Thus the absolute critical value, normalized by the square of its adjacent zero gap, is a Lyapunov-type nondecreasing quantity for the finite polynomial dynamics.

---

## Exact local factor

The source derives

```text
d/dt log |V_j|
  = ∑_k 1/(c_j-x_k)^2
```

together with the standard zero/gap dynamics.

Write

```text
a = c_j - x_j,
b = x_{j+1} - c_j.
```

The contribution of the nearest pair to

```text
R_j'/R_j
```

factors exactly as

```text
(a-b)^2 (a^2 + 4ab + b^2)
--------------------------------  ≥ 0.
      a^2 b^2 (a+b)^2
```

Every outer-zero summand is positive: an outer zero lies on the same side of both adjacent endpoints. Adding the nearest-pair term and all outer-zero terms gives

```text
R_j'(t) ≥ 0.
```

---

## Equality and strictness correction

The earlier broad wording "strictly increasing" is too strong.

For a symmetric two-zero quadratic:

- there are no outer zeros;
- the critical point is symmetric, so `a=b`;
- the nearest-pair factor vanishes.

Hence `R_j` can be constant.

The corrected strict statement is

```text
R_j'(t) > 0
```

whenever either

- the nearest pair is asymmetric (`a ≠ b`), or
- there is a positive outer-zero contribution.

This is a correction of strictness, not a failure of the monotonicity theorem.

---

## Entire-function boundary

For the de Bruijn–Newman entire function there are infinitely many outer zeros. Extending the displayed argument requires a convergence proof for the relevant zero sums before importing the finite-polynomial theorem.

The correct hierarchy is therefore:

1. **proved here:** finite-polynomial monotonicity with equality cases;
2. **open in this package:** entire-function extension after convergence control;
3. **not implied:** an RH or positive-Newman-threshold conclusion.

The theorem does not exclude ordinary heat-flow collisions and does not settle the Newman-threshold problem.

---

## Novelty boundary

The source court records that zero motion in de Bruijn–Newman-type flows is classical and extensively studied. Its targeted literature pass did not locate a direct match for the particular normalized quantity

```text
|H_t(c_j)| / (x_{j+1}-x_j)^2,
```

but that is **not** a historical novelty certificate.

Correct status:

> **finite theorem retained as sound auxiliary dynamics mathematics; historical novelty plausible but unresolved; entire-function application still requires convergence work.**
