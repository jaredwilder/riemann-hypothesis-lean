# Xi theta Hankel rank 18 — a rational Schur certificate for the remaining shifted pivot

**Programme:** Jared Wilder, theta/Stieltjes research, 31 October–2 November 2026.  
**Status:** universally valid finite-dimensional *mathematical certificate construction*, not a claim that the existing theta moment enclosures pass the new test.  
**Upstream evidence:** open [theta PR #1](https://github.com/jaredwilder/riemann-hypothesis/pull/1), [rank-17 theorem](https://github.com/jaredwilder/riemann-hypothesis/blob/mathlm-theta-8x8-exact-20261031/epoch46-theta-hankel-17x17/README.md), [rank-18 partial verifier](https://github.com/jaredwilder/riemann-hypothesis/blob/mathlm-theta-8x8-exact-20261031/epoch47-theta-hankel-18x18/audit_rank18_partial.py), [failed-to-seal shifted refinement](https://github.com/jaredwilder/riemann-hypothesis/blob/mathlm-theta-8x8-exact-20261031/epoch48-theta-rank18-refinement/README.md).

## 1. Connect the theta integral to the zeta zero spectrum

Define
\[
\Phi(u)=\sum_{n\ge1}(2\pi^2n^4e^{9u}-3\pi n^2e^{5u})e^{-\pi n^2e^{4u}},\quad
m_{2k}=\int_0^\infty u^{2k}\Phi(u)\,du.
\]
With normalized generating function
\[
F(y)=\sum_{k\ge0}\frac{m_{2k}}{(2k)!m_0}y^k,\qquad
\frac{2F'(y)}{F(y)}=\sum_{k\ge0}(-1)^k\mu_k y^k,
\]
the standard theta/Xi integral normalization identifies \(F(y)\) with \(\xi(1/2+\sqrt{y})/\xi(1/2)\). For the completed Xi zero divisor, putting \(v_\rho=-(\rho-1/2)^{-2}\) yields the formal/local analytic coefficient identity
\[
\mu_k=\sum_\rho v_\rho^{k+1},
\]
zeros counted with multiplicity. The factor and sign convention must be checked directly when importing a different Xi normalization; the finite arithmetic certificates **do not depend on assuming RH**.

Under RH, all \(v_\rho>0\). Infinite moment positivity is thus natural. **Finite positivity does not establish the infinite hierarchy.**

## 2. Actual certificates on the PR

For \(H_n^{(s)}=(\mu_{i+j+s})_{0\le i,j<n}\):

| Rank | Unshifted s=0 | Shifted s=1 | Grade |
|---|---|---|---|
| 17 | 17/17 positive pivot enclosures | 17/17 positive | exact-rational computer-assisted, GitHub cold CI, not Lean |
| 18 | 18/18 positive, det>10^-1247 | final pivot INCONCLUSIVE | exact-rational computer-assisted for unshifted only |

A 25-node, order-26 refinement and 4,450-panel CI completed successfully as a computation but printed \`MATHEMATICAL_STATUS: OPEN: shifted rank18 still INCONCLUSIVE\`. This is a *proof-grade* distinction, not a failing of CI infrastructure.

## 3. One scalar question remains

Since \(A=H_{17}^{(1)}\succ0\) is already certified within the assumptions of the rank-17 analytic input intervals, write
\[
H_{18}^{(1)}
=\begin{pmatrix}A&b\\b^T&c\end{pmatrix},\quad
b=(\mu_{18},\ldots,\mu_{34})^T,\quad c=\mu_{35}.
\]
Then the exact Schur complement test says
\[
\boxed{H_{18}^{(1)}\succ0\iff S:=c-b^TA^{-1}b>0.}
\tag{S1}
\]
This does **not** remove the need for rigorous moment enclosures; it identifies which scalar combination their errors must resolve.

## 4. Rational residual/Gershgorin certificate (new reusable lemma)

Choose any *invertible rational* matrix \(P\) and set \(B=P^TAP\), \(d=P^Tb\). Choose any rational vector \(q\) approximating \(B^{-1}d\) and set \(r=Bq-d\). Define the rationally evaluable quadratic objective
\[
R=c-2q^Td+q^TBq.
\]
If \(B\succeq mI\) for a *proved rational* \(m>0\), then
\[
\boxed{S=R-r^TB^{-1}r\ge R-\frac{\|r\|_2^2}{m}.}
\tag{S2}
\]
**Proof:** \(S=c-d^TB^{-1}d\). Completing the square gives \(R=S+(q-B^{-1}d)^TB(q-B^{-1}d)=S+r^TB^{-1}r\). Since \(B^{-1}\preceq m^{-1}I\), equation (S2) follows.

One sufficient rational eigenvalue lower bound is
\[
m\le \min_i\left(B_{ii}-\sum_{j\ne i}|B_{ij}|\right).
\tag{S3}
\]
With *interval* entries for A,b,c, every step can be performed in outward exact-rational interval arithmetic. A valid certificate requires a strictly positive **lower endpoint** for \(R-\|r\|^2/m\), uniformly across all allowed symmetric data.

No numerical floating-point decisions are allowed. Approximate q and P can be proposed by floats, but every acceptance test must treat their rounded rational representations as untrusted and reprove the necessary bounds. A small Schur complement may require block preconditioning or a different basis; the identity alone does not guarantee that Gershgorin succeeds.

## 5. Why the September mathematics matters here

The [confluent quartet hierarchy](../../epoch36-confluent-quartet-crowding-2026-09-13/MULTI-QUARTET-CONFLUENT-HIERARCHY.md) proves a repeated \(1,\varepsilon^2,\varepsilon^4,\ldots\) spectral-scale pattern for *signed Cayley quartet clusters*. The [Newman collision barrier](../../newman-collision-determinant-order-barrier-2026-09-12/README.md) shows near-collision positivity tests can require growing order. Those are **not** the same operators as the theta Hankel matrices; no direct equality of conditioning constants is asserted.

The defensible shared idea is narrower but useful: **exact positivity certificates must carry their conditioning and resolution requirements**. The rank-18 Schur scalar isolates an actual measurable resolution target, whereas the earlier quartet/jet analyses explain why finite detectors can be insensitive to near-degenerate spectral structure. An operator-to-operator transport theorem would be a separate new result.

## 6. Integration and acceptance

- Import the frozen rank-18 moment intervals from PR #1; do not recompute them without honoring their analytic tails.
- Convert \(\mu_1,\ldots,\mu_{35}\) to exact outward rational intervals using the PR's verified recurrence, retaining input provenance.
- Build A,b,c, then try rational congruence P and q with the exact checker; print \(m\), interval R, residual upper bound, strict S lower bound.
- Reject symmetric interval inconsistencies, non-positive Gershgorin lower bounds, ambiguous Schur signs, and deliberately poisoned moments.
- Re-run the original rank-18 unshifted audit as independent regression. A successful CI process can yield **INCONCLUSIVE**, and that state must be preserved.
- Record \`SHIFTED_RANK18_CERTIFIED\` only if a proof of the strict scalar inequality is emitted with valid analytic input provenance. No RH implication follows from one more finite rank.

**OPEN:** no actual positive theta-rank-18 shifted Schur lower bound is claimed in this paper. No new Lean compilation has occurred.
