# T01 — Explicit endpoint witness for bounded co-maximal clusters

**Author:** Jared Wilder (original research program), with a 2026-11-21 independent proof addendum.
**Status:** PRIVATE research, not a Lean kernel-checked proof, not peer-reviewed, and not an established historical novelty claim.
**Canonical index:** publication-ledger/README.md; T01; RH-083/084/085/095 as **related** claims. The exact bounded-cell theorem is separately sourced from \`epoch32-cluster-renormalization-2026-09-13/UNIFORM-FINITE-JET-FLOOR.md\`; it is **not** the verbatim mathematical content of any one of those numbered RH claims.

## A fully quantified theorem

Let \(\nu\) be an arbitrary probability measure supported in an interval of real diameter at most \(d\ge0\). Put \(\phi(t)=\int e^{iXt}\,d\nu(X)\). On \(L^2([-1,1])\) consider the compact self-adjoint integral operator with kernel
\[
K_{A,\nu}(x,y)=(e^{A(x-y)}+e^{-A(x-y)})\phi(x-y),\qquad A\ge1.
\]
Set \(\Lambda_A=\sinh(2A)/A-2>0\). Choose any integer \(N\ge0\) with \(d^{N+1}/(N+1)!\le1/2\), and define
\[
S_N=\sum_{k=0}^N 2^k/k!,\quad \delta_N=(2S_N)^{-1},\quad
M_{jk}=\frac{2^{j+k+2}-2}{(j+k+1)(j+k+2)}\quad(0\le j,k\le N),
\]
\[
g_N=e^{-4}\frac{\det M}{(\operatorname{tr}M)^N}>0,\quad
h_N=\frac{\delta_N}{N!}\sqrt{\frac{g_N}{N+1}},\quad
E_{d,N}=\frac{d^{N+1}}{(N+1)!}.
\]
Let \(A_*\ge\max(1,N/2,2E_{d,N}/h_N)\) satisfy both
\[
e^{4A_*}\ge4e^2 A_*^N/h_N,\qquad e^{2A_*}\ge16e A_*^N/h_N.
\]
Such an \(A_*\) exists, and integer search finds one because both exponential-over-polynomial ratios are increasing beyond \(N/2\).

**Claim:** for every \(A\ge A_*\), uniformly in \(\nu\),
\[
\boxed{\lambda_{\min}(Q_{A,\nu})\le-\frac{h_Ne^{2A}}{8A^{N+1}}<0,\qquad
\frac{|\lambda_{\min}(Q_{A,\nu})|}{\Lambda_A}\ge\frac{h_N}{4A^N}.}
\]
In particular the negative-eigenvalue floor is independent of packet count, multiplicities, and weights; the constants depend only on the fixed support diameter. The statement includes non-atomic probability measures.

## Direct proof by localized Rayleigh test

**(1) Centering and finite jet.** Translation of \(\nu\) unitarily conjugates \(Q\), so assume \(|X|\le d/2\). Thus \(|\phi|\le1\) and \(|\phi^{(k)}|\le(d/2)^k\) on the real line. Taylor's theorem from \(2\) to \(0\) gives
\[
1=\phi(0)=\sum_{k=0}^N(-2)^k\phi^{(k)}(2)/k!+R,\qquad
|R|\le d^{N+1}/(N+1)!\le\tfrac12.
\]
Therefore \(\max_{0\le k\le N}|\phi^{(k)}(2)|\ge\delta_N\).

**(2) Explicit finite-rank Gram bound.** On \(L^2([0,1])\), let \(H_k\) have kernel \(e^{-(u+v)}(u+v)^k\). The \(H_k\) are finite-rank Hankel operators, and their Hilbert–Schmidt Gram matrix is
\[
G_{jk}=\int_0^1\int_0^1e^{-2(u+v)}(u+v)^{j+k}\,du\,dv.
\]
For \(z\in\mathbb C^{N+1}\), \(z^*Gz\ge e^{-4}z^*Mz\), where the rational matrix \(M\) has the entries shown in the theorem. It is positive definite because a polynomial vanishing on an interval vanishes identically. Since \(\lambda_{\max}(M)\le\operatorname{tr}M\), \(\lambda_{\min}(M)\ge\det M/(\operatorname{tr}M)^N\). Every linear combination of \(H_0,\ldots,H_N\) has rank at most \(N+1\); using \(\|T\|_{HS}\le\sqrt{N+1}\|T\|_{op}\) yields
\[
\left\|\sum_{k=0}^Nb_kH_k\right\|_{op}\ge
\sqrt{\frac{g_N}{N+1}}\|b\|_2.
\]

**(3) The endpoint cross-block.** Restrict to endpoint windows \(I_+=[1-1/A,1]\) and \(I_-=[-1,-1+1/A]\). Unitary variables \(x=1-u/A,\ y=-1+v/A\) for \(u,v\in[0,1]\) transform the crossing block exactly to
\[
B_A=\frac{e^{2A}}A T_A+\frac{e^{-2A}}A S_A,
\]
where \(T_A(u,v)=e^{-(u+v)}\phi(2-(u+v)/A)\) and \(S_A(u,v)=e^{u+v}\phi(2-(u+v)/A)\). Taylor expansion gives
\[
T_A=\sum_{k=0}^N\frac{(-1)^k\phi^{(k)}(2)}{k!A^k}H_k+\mathcal E_A,
\qquad \|\mathcal E_A\|_{op}\le\|\mathcal E_A\|_{HS}\le
E_{d,N}A^{-N-1}.
\]
The finite-jet bound and Step (2) imply that the finite sum has norm at least \(h_NA^{-N}\). Hence for \(A\ge2E_{d,N}/h_N\),
\[
\|T_A\|_{op}\ge h_N/(2A^N).
\]
Since \(\|S_A\|_{op}\le e^2\) and \(e^{4A}\ge4e^2A^N/h_N\),
\[
\|B_A\|_{op}\ge \frac{h_Ne^{2A}}{4A^{N+1}}.
\]

**(4) Signed Rayleigh quotient.** On either endpoint window, \(|A(x-y)|\le1\), \(|\phi|\le1\), and the diagonal restricted block has norm at most \(2e/A\). Select a singular pair for the cross-block, with relative phase chosen to make the crossing contribution negative; its balanced direct sum has Rayleigh quotient no larger than
\[
\frac{2e}A-\|B_A\|_{op}
\le\frac{2e}A-\frac{h_Ne^{2A}}{4A^{N+1}}
\le-\frac{h_Ne^{2A}}{8A^{N+1}}.
\]
The last step uses \(e^{2A}\ge16e A^N/h_N\). Min–max gives the first claim; \(0<\Lambda_A\le e^{2A}/(2A)\) gives the second. QED.

## Scientific scope / ledger correction

- **RH-085's no-go result is preserved.** It concerns unrestricted/global quartet clusters, while this proof assumes a *fixed width bound* \(d\). This statement cannot be promoted into global RH closure.
- **RH-083/084** concern a separate horizontal-gap mask and legal-line background; **RH-095** concerns the adaptive-to-endpoint bridge. None is discharged by the present local witness.
- The original source note asserted an \(O_d(A^{-N-1})\) endpoint remainder and transferred an off-diagonal norm to a negative eigenvalue. The present addendum supplies explicit remainders, an explicit rational Gram certificate, and the signed Rayleigh transfer directly.
- The precise bounded-cell theorem had no dedicated RH-001–210 record. It belongs in a non-destructive **auxiliary source-theorem register**, not as a rewrite of the locked historical ledger.
- Historical novelty is **not** settled by this proof. Relevant antecedents include Batenkov–Demanet–Goldman–Yomdin (2020), *Conditioning of Partial Nonuniform Fourier Matrices with Clustered Nodes*, https://epubs.siam.org/doi/10.1137/18M1212197 ; *Super-resolution of generalized spikes and spectra of confluent Vandermonde matrices* (2023), https://arxiv.org/abs/2203.11923 ; and finite-rank Hankel spectral theory, https://doi.org/10.1016/j.jfa.2014.12.005 .

## Reproduction and next gates

The companion \`t01_gram_audit.py\` computes \(M_N\) as exact \`Fraction\` values and verifies rational \(LDL^T\) positivity. That is one **algebraic** check, not a kernel proof of this theorem. The proof is presently a referee-reviewable derivation rather than a Lean acceptance receipt. Next gates: independent checking of the unitary block normalization and min–max transfer; exact prior-art statement comparison; formalized version of the variational proof; a theorem-led manuscript integrated with the existing T01 family. No paper has been submitted or public visibility changed.
