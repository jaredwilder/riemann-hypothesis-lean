# Current RH research release index — 2026-09-13

**Author:** Jared Wilder  
**Status:** canonical public theorem / falsifier / audit index. **RH remains open.**

This page is deliberately compact. Detailed proofs, hostile checks, negative controls, and provenance live in the epoch packets themselves.

## 0. Newest — Epoch 38: Cayley-dominant cluster

Start here:

`epoch38-cayley-dominant-cluster-2026-09-13/`

Immediate predecessors:

- `epoch37-adaptive-endpoint-bridge-2026-09-13/`
- `epoch36-confluent-quartet-crowding-2026-09-13/`
- `epoch35-rank4-jgram-finsler-bridge-2026-09-13/`
- `epoch34-cone-preserving-arithmetic-stripper-2026-09-13/`
- `epoch33-euler-domain-positivity-2026-09-13/`
- `epoch32-cluster-renormalization-2026-09-13/`

For fixed `c>1/2`, an off-line zero `u=a+i gamma` has Cayley escape

\[
\boxed{
g_c(u)=\log\left|\frac{c+u}{c-u}\right|
=\frac12\log\frac{(c+a)^2+\gamma^2}{(c-a)^2+\gamma^2}>0.}
\]

Since `g_c(u)=O_c(gamma^-2)->0` uniformly in the critical strip, RH failure forces an **attained positive maximum** `g_*(c)`. Only finitely many off-line quartets attain it. With

\[
R_*=e^{g_*}>1,
\]

all other off-line zeros lie at a strictly smaller Cayley radius `R_2<R_*`.

The finite dominant cluster has exact J-Gram inertia `(2m+,2m-)`, and its nonzero eigenvalues have size

\[
\boxed{\Theta(R_*^N).}
\]

The entire remaining off-line zero set contributes `O(R_2^N)`, while the complete critical-line background is only `O(N)`. Hence the dominant cluster exponentially separates from the whole zero spectrum at high Toeplitz order.

The theorem gives a concrete fixed-center zero-side reduction:

\[
\boxed{
\text{finite dominant off-line cluster}
+\text{strictly subdominant off-line tail}
+\text{polynomial legal-line background}.
}
\]

This is stronger structural information than the bare Caratheodory--Toeplitz criterion. Note, however, that persistence of non-PSD sections after the first negative principal section is already automatic from Toeplitz-section nesting; the new content is the **finite dominant-cluster identification and exponential spectral separation**, not a special PSD-subsequence criterion.

## 1. Epoch 37 — adaptive endpoint bridge

`epoch37-adaptive-endpoint-bridge-2026-09-13/`

Define

\[
L_N=\frac{N}{2c},
\qquad
s=\frac{2(j-k)}N\in[-2,2].
\]

A vertically detuned quartet at `delta gamma=X/L_N` has demodulated Cayley factor

\[
\boxed{
\left(\frac{q_X}{q_0}\right)^{j-k}
\longrightarrow e^{iXs}.
}
\]

At the endpoint `s=2` this is exactly `e^(2iX)`. If

\[
M_k=\int X^k e^{2iX}\,d\nu(X),
\]

then the normalized adaptive growing-carrier envelope satisfies

\[
\boxed{\Psi_N^{(k)}(2)\longrightarrow i^kM_k.}
\]

Thus the Epoch-32 endpoint phase-moment hierarchy is literally the high-height endpoint jet of the Epoch-36 adaptive quartet packet.

The packet also records the exact generic route kill

\[
\widehat\mu(t)=\operatorname{sech}(at)
\quad\Longrightarrow\quad
2\cosh(at)\widehat\mu(t)=2,
\]

so generic positive vertical packet geometry can perfectly mask the co-maximal defect. Any closure must use zeta-specific / Euler-side information.

## 2. Epoch 36 — confluent quartet hierarchy

`epoch36-confluent-quartet-crowding-2026-09-13/`

For two coalescing quartets the extra four modes are born quadratically:

\[
\boxed{
\lambda_j^{\rm new}(\epsilon)
=\frac{\epsilon^2}{2}\nu_j+O(\epsilon^3).
}
\]

For an `m`-quartet confluent family the exact divided-difference factorization gives four spectral modes at each absolute scale

\[
1,\epsilon^2,\epsilon^4,\ldots,\epsilon^{2(m-1)}
\]

under the generic full-rank confluent condition.

## 3. Epoch 35 — rank-four packet / arithmetic bridge

`epoch35-rank4-jgram-finsler-bridge-2026-09-13/`

Every single off-line quartet has exact Toeplitz rank four and inertia `(2+,2-)`. A resolved `m`-quartet cluster has rank `4m` and inertia `(2m+,2m-)`.

The target kernel is an arithmetic correction reservoir; Finsler duality reduces the arithmetic-null problem to a one-parameter spectral optimization, and the quartet update reduces to a `4 x 4` secular problem. `ANGLE-RETENTION-BOUND.md` gives the finite-dimensional angle criterion.

## 4. Epoch 34 — cone preservation / inactive-prime-tail closure

`epoch34-cone-preserving-arithmetic-stripper-2026-09-13/`

Epoch 34 moves the trace into the PSD Toeplitz cone. An isolated optimal-center quartet already has determinant defect

\[
\boxed{-8\eta^2(1+\eta^2)<0.}
\]

The complete omitted generalized-Laguerre prime Toeplitz tail is uniformly super-polynomially small at the self-consistent arithmetic scale. The inactive-prime tail is not the current blocker.

## 5. Epoch 33 — adaptive Euler / Laguerre / Hardy geometry

`epoch33-euler-domain-positivity-2026-09-13/`

This packet supplies the adaptive trace, generalized-Laguerre prime filters, exact archimedean modes, the Cayley--Laguerre uncertainty law, and the singular-inner Hardy semigroup

\[
S_{m,c}(z)=\exp\left[-c\log m\frac{1-z}{1+z}\right].
\]

The finite/polylogarithmic active-prime span is asymptotically orthogonal to an optimally centered forbidden evaluation functional. The tempting infinite model-space all-prime annihilator remains an explicit negative control: termwise boundary orthogonality cannot simply be interchanged with the non-absolutely-summable prime series; a legitimate continuation pays zero residues through the explicit formula.

## 6. Epoch 32 — continuous cluster mechanics

Primary packets:

- `epoch32-cluster-renormalization-2026-09-13/`
- `epoch32-noise-stripper-adjudication-2026-09-13/`

They contain the continuous Weil/J-Gram quartet model, dilation law, coalescence safety, vertical-variance barrier, Jordan-product reduction, endpoint phase-moment hierarchy, exact endpoint asymptotic hierarchy, divided-difference machinery, and fixed-gap exposure.

Epoch 37 now supplies the exact adaptive-to-endpoint dictionary.

## 7. Tomography / arithmetic packets

Primary entry points:

- `epoch31-horizontal-zero-tomography-2026-09-12/`
- `epoch31-jensen-disc-refutation-2026-09-12/`
- `arithmetic-tomography-concentration-2026-09-13/`

Finite normalized concentration remains insufficient for support exclusion; those route kills stay in force.

## 8. Current terminal frontier

The coordinate bridge, inactive prime tail, and zero-side fixed-center dominance are now explicit. The remaining local theorem is arithmetic:

\[
\boxed{
\text{Euler/Laguerre/archimedean structure}
\Longrightarrow
\text{exclusion of the finite dominant cluster's negative Toeplitz signature}.
}
\]

Equivalently, one must rule out the endpoint masking jet / generalized negative-square signature **using information special to zeta**, not generic positive packet geometry.

\[
\boxed{\textbf{RH remains open.}}
\]

## 9. Prior-art discipline

Broad Weil positivity, Caratheodory/Toeplitz theory, meromorphic singularity dominance, finite-rank Toeplitz/Vandermonde factorization, generalized Laguerre theory, Hardy/model-space theory, Finsler/S-lemma optimization, confluent Vandermonde theory, characteristic-function theory, and standard perturbation theory are parent mathematics and are not claimed as new.

The estate-specific objects are the adaptive-zeta specializations and cross-coordinate synthesis. Historical priority for those narrower statements remains unverified.

## 10. Historical entry points

- `100-ROUND-FINAL-RELEASE-2026-09-12.md`
- `POST-EXPORT-DEEP-MINE-2026-09-12.md`
- `PUBLICATION-MANIFEST-100-ROUND-2026-09-12.md`
- `CURRENT-RELEASE-INDEX-2026-09-12.md`
