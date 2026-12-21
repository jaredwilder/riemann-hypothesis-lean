# RIEMANN HYPOTHESIS — ENCIRCLEMENT III
## Ten faithful internal rounds + terminal encirclement

**Date:** 2026-08-11  
**Disposition:** Major Reduction / Strict Frontier  
**RH closed:** NO

## Terminal close

The strongest output of this campaign is a new normalization and an exact comparison principle.

The correct globally compatible benchmark is not the shifted rational interior solution from Encirclement II.  The shifted family
\[
Y_{r,k}=\frac{r+\mu}{k+\nu}
\]
solves the interior odds equation, but the one-sided Toeplitz boundary forces
\[
Y_{0,k}=0,\qquad Y_{r,0}=+\infty,
\]
so the only member compatible with both boundaries is the factorial case
\[
Y_{r,k}=\frac rk.
\]

The more informative *global* PF-infinity comparison sequence for the Riemann coefficients is instead
\[
\boxed{b_k=\frac{1}{k!(k+1)!}.}
\]
This is the \(d=2\) Hoggatt/Narayana Toeplitz sequence.  It is PF-infinity, and its first Toeplitz curvature is
\[
\boxed{
\frac{b_{k-1}b_{k+1}}{b_k^2}=\frac{k}{k+2},
\qquad
\tau_k^{(B)}=\log\!\left(1+\frac2k\right).
}
\]

The saddle structure of the Riemann coefficient continuation strongly yields
\[
\boxed{\tau_k^{(\xi)}=\frac2k+o(k^{-1}),}
\]
so the Riemann and Hoggatt-2 first-row curvatures are asymptotically matched:
\[
\tau_k^{(\xi)}-\tau_k^{(B)}=o(k^{-1}).
\]
This asymptotic extraction is supplied here as a proof skeleton rather than a formally certified lemma.

---

# 1. Exact determinant geometry

For any positive consecutive Toeplitz determinant array
\[
D_{r,k},
\]
Desnanot--Jacobi gives
\[
D_{r,k}^{2}
=
D_{r,k-1}D_{r,k+1}
+
D_{r-1,k}D_{r+1,k}.
\]

Define
\[
R_{r,k}=\frac{D_{r,k-1}D_{r,k+1}}{D_{r,k}^{2}},
\qquad
A_{r,k}=\frac{D_{r-1,k}D_{r+1,k}}{D_{r,k}^{2}}.
\]
Then
\[
\boxed{R_{r,k}+A_{r,k}=1.}
\]

---

# 2. Exact normalized comparison equation

Let \(B_{r,k}>0\) be **any** positive comparison determinant array satisfying the same Desnanot identity, and put
\[
U_{r,k}=\log\frac{D_{r,k}}{B_{r,k}}.
\]

Since
\[
R^{D}_{r,k}
=
R^{B}_{r,k}e^{\Delta_k^2 U_{r,k}},
\qquad
A^{D}_{r,k}
=
A^{B}_{r,k}e^{\Delta_r^2 U_{r,k}},
\]
the identity \(R^D+A^D=1\) becomes

\[
\boxed{
R^{B}_{r,k}e^{\Delta_k^2U_{r,k}}
+
A^{B}_{r,k}e^{\Delta_r^2U_{r,k}}
=
1.
}
\tag{EIII-1}
\]

This is exact.

For the factorial benchmark
\[
B^{(1)}_{r,k}
=
\prod_{j=0}^{r-1}\frac{j!}{(k+j)!},
\]
one has
\[
R^{(1)}_{r,k}=\frac{k}{k+r},
\qquad
A^{(1)}_{r,k}=\frac{r}{k+r},
\]
hence
\[
\boxed{
k\,e^{\Delta_k^2U}
+
r\,e^{\Delta_r^2U}
=
k+r.
}
\tag{EIII-2}
\]

---

# 3. Strong discrete maximum/comparison principle

Equation (EIII-1) is strictly increasing in each second-difference argument.

Let \(U,V\) solve the same normalized equation in a finite lattice domain.  If
\[
W=U-V
\]
had a strict interior maximum, then
\[
\Delta_k^2W\le0,\qquad \Delta_r^2W\le0,
\]
with at least one strict inequality at a strict local extremum.  Hence
\[
\Delta_k^2U\le\Delta_k^2V,
\qquad
\Delta_r^2U\le\Delta_r^2V,
\]
and strict monotonicity of the exponentials contradicts equality of the two normalized equations.

The same argument applies to an interior minimum.

Therefore:

\[
\boxed{
\max_\Omega(U-V)\le\max_{\partial\Omega}(U-V),
\qquad
\min_\Omega(U-V)\ge\min_{\partial\Omega}(U-V).
}
\tag{EIII-3}
\]

A strong version follows by the usual plateau propagation.

This is the central exact theorem of Encirclement III.

---

# 4. Boundary-homotopy positivity theorem

Let \(a_k(t)>0\), \(0\le t\le1\), be a continuous coefficient homotopy, and let
\[
D_{r,k}(t)
\]
be its consecutive Toeplitz minors.

Fix a finite lattice domain \(\Omega\) with \(r,k>0\).  Assume:

1. \(D_{r,k}(0)>0\) throughout \(\Omega\cup\partial\Omega\);
2. \(D_{r,k}(t)>0\) on \(\partial\Omega\) for every \(t\in[0,1]\);
3. the comparison determinant array \(B\) is positive.

Then
\[
\boxed{
D_{r,k}(t)>0
\quad
\text{throughout }\Omega
\quad\text{for every }t\in[0,1].
}
\tag{EIII-4}
\]

### Proof

If not, take the first time \(t_*\) at which an interior determinant vanishes. For \(t<t_*\),
\[
U(t)=\log(D(t)/B)
\]
is finite and satisfies (EIII-1).  Boundary positivity and compactness in \(t\) give a uniform finite lower bound for \(U\) on \(\partial\Omega\).  The minimum principle gives the same lower bound in the interior.  Hence no interior \(U\) can tend to \(-\infty\) as \(t\uparrow t_*\), contradicting the alleged first zero.

QED.

This theorem converts a two-dimensional positivity proof into a boundary-certification problem along a homotopy.

---

# 5. Why Hoggatt-2 is the correct new benchmark

The \(d\)-Hoggatt PF sequence is
\[
\alpha_n^{(d)}
=
\frac1{n!}\prod_{j=2}^{d}\frac1{(j)_n}.
\]

For \(d=2\),
\[
b_k=\frac1{k!(k+1)!}.
\]

Its coefficient ratio gives
\[
\frac{b_{k-1}b_{k+1}}{b_k^2}
=
\frac{k}{k+2},
\]
so
\[
\tau_k^{(B)}
=
-\log\frac{k}{k+2}
=
\log\!\left(1+\frac2k\right)
=
\frac2k+O(k^{-2}).
\]

The Riemann coefficient saddle factorization
\[
f(z)
=
S_0(z)
-\frac12\log(-\Psi_z''(u(z)))
+\log(1+\varepsilon(z))
+\frac12\log(2\pi)
-\log\Gamma(2z+1)
\]
has:

- \(S_0''(k)=o(1/k)\), from the exact envelope identity and \(u_k\to\infty\);
- amplitude and error second derivatives \(o(1/k)\) on a relative analytic disk;
- gamma contribution
  \[
  -4\psi_1(2k+1)=-\frac2k+O(k^{-2});
  \]
- third derivative \(O(k^{-2})\), which controls the discrete/continuous second-difference error.

Consequently the campaign obtains the asymptotic extraction
\[
\boxed{
\tau_k^{(\xi)}=\frac2k+o(k^{-1}).
}
\tag{EIII-5}
\]

This makes \(d=2\), rather than \(d=1\), the asymptotically curvature-matched PF-infinity benchmark.

**Authority:** proof skeleton from the cited saddle framework; not machine-certified in this packet.

---

# 6. Ten internal rounds — compressed ledger

## Pass 1
Re-derived the factorial-normalized determinant equation and recognized it as a fully nonlinear discrete elliptic equation.

## Pass 2
Proved the strong comparison principle (EIII-3).

## Pass 3
Derived the boundary-homotopy positivity theorem (EIII-4).

## Pass 4
Stress-tested the shifted rational odds family from Encirclement II.

**Kill:** shifted rational solutions are interior solutions only; the one-sided Toeplitz boundaries select the factorial member globally.

## Pass 5
Searched the PF-infinity benchmark space rather than forcing the factorial model.

**Hit:** Hoggatt sequences provide a natural hierarchy
\[
\alpha^{(d)}_n.
\]

## Pass 6
Observed
\[
\tau^{(d)}_k=\log(1+d/k)
\]
at the first Toeplitz level.

## Pass 7
Used the Riemann saddle structure to identify the asymptotic curvature constant \(d=2\).

## Pass 8
Selected
\[
b_k=1/[k!(k+1)!]
\]
as the curvature-matched global PF-infinity benchmark.

## Pass 9
Recast the remaining RH front as stability of the Hoggatt-normalized potential
\[
U=\log(D^\xi/D^{(2)})
\]
under the exact comparison equation.

## Pass 10
Tried to close positivity from boundary data alone.

**Kill:** target-time boundary positivity is not enough because \(U\) is undefined past a negative interior determinant.  A homotopy is essential.

---

# 7. Terminal close target

The remaining proof package is now:

## Gate H — Homotopy

Choose an explicit coefficient homotopy from the Hoggatt-2 sequence to the Riemann sequence, preferably log-linear in a zero-free coefficient continuation:
\[
f_t=(1-t)f_{H2}+t f_\xi.
\]

## Gate B — Boundary positivity

Construct an exhausting family of finite lattice domains \(\Omega_N\) and prove that every boundary minor remains positive for the entire homotopy \(t\in[0,1]\).

Then the boundary-homotopy theorem automatically fills every interior minor.

## Available boundary assets

- coefficient/axis positivity;
- the existing Riemann cubic tail at \(t=1\);
- strong analytic continuation and all-degree coefficient bounds in the large-\(k\) region.

## Missing exact gate

A **homotopy-uniform closing boundary** in the high-order / fixed-slope region.

If that one-dimensional boundary gate is proved on an exhausting sequence of contours, (EIII-4) closes all consecutive minors and the strict consecutive-minor criterion closes RH.

This boundary theorem is **unproved**.

---

# 8. Court disposition

### Banked exact theorems

- normalized determinant equation (EIII-1);
- factorial special form (EIII-2);
- strong comparison principle (EIII-3);
- boundary-homotopy positivity theorem (EIII-4).

### Banked external benchmark

- \(d=2\) Hoggatt sequence is PF-infinity.

### Derived asymptotic, not fully certified here

- \(\tau_k^\xi=2/k+o(1/k)\).

### Killed

- shifted rational family as a global Toeplitz benchmark;
- simple componentwise odds comparison;
- positivity from target boundary without a homotopy;
- generic smooth/slowly-varying odds as sufficient for positivity.

### RH status

**NOT CLOSED.**

The terminal residual is no longer the entire \((r,k)\) determinant plane.  It is:

\[
\boxed{
\text{construct one homotopy-uniform positive closing boundary around the Hoggatt-2 benchmark.}
}
\]

That is the close produced by the ten internal rounds.