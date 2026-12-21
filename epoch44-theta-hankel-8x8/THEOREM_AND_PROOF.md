# Finite Stieltjes–Hankel positivity for the Riemann theta kernel, rank 8

## Theorem

Let

\[
\Phi(u)=\sum_{n=1}^{\infty}(2\pi^2n^4e^{9u}-3\pi n^2e^{5u})e^{-\pi n^2e^{4u}},\qquad u\ge0.
\]

Let \(m_{2k}=\int_0^\infty u^{2k}\Phi(u)\,du\), and define

\[
F(y)=\sum_{k\ge0}\frac{m_{2k}}{(2k)!m_0}y^k,\quad
G(y)=\frac{2F'(y)}{F(y)}=\sum_{k\ge0}(-1)^k\mu_k y^k.
\]

**Theorem A.** The symmetric matrices \(H_8^{(0)}=(\mu_{i+j})_{0\le i,j\le7}\) and \(H_8^{(1)}=(\mu_{i+j+1})_{0\le i,j\le7}\) are positive definite. In fact the exact-rational certificate establishes

\[
\det H_8^{(0)}>10^{-221},\qquad \det H_8^{(1)}>10^{-252}.
\]

**Theorem B.** There exist eight distinct positive nodes \(\lambda_1,\ldots,\lambda_8\) and eight strictly positive weights \(w_1,\ldots,w_8\) satisfying

\[
\mu_k=\sum_{r=1}^8w_r\lambda_r^k\qquad(0\le k\le15).
\]

These statements are **finite**; they do not prove the Riemann Hypothesis.

## Proof of Theorem A: exact computer-assisted inequalities

Put \(x=4u\) and

\[
K_n(x)=(2\pi^2n^4e^{9x/4}-3\pi n^2e^{5x/4})e^{-\pi n^2e^x}.
\]

The moment relation is \(m_j=4^{-j-1}I_j\), where \(I_j=\int_0^\infty x^j\sum_{n\ge1}K_n(x)\,dx\). The checker constructs rational enclosures for all seventeen even moments \(I_0,I_2,\ldots,I_{32}\).

### 1. Finite quadrature and signed Peano kernel

For each rational panel \([a,a+h]\subset[0,4]\), the checker integrates the terms \(n=1,\ldots,6\) with the 11-node closed Newton–Cotes formula. Its rational weights are

\[
\frac1{598752}(16067,106300,-48525,272400,-260550,427368,
-260550,272400,-48525,106300,16067).
\]

The code verifies exactly that these weights integrate every polynomial of degree at most 11. The Peano kernel of order 12 is, for \(0\le t\le1\),

\[
K(t)=\frac1{11!}\left[\frac{(1-t)^{12}}{12}-\sum_{i/10>t}w_i(i/10-t)^{11}\right].
\]

On each of the ten intervals \([i/10,(i+1)/10]\), the kernel is a rational polynomial. The checker converts that polynomial to the degree-12 Bernstein basis and verifies **every coefficient is nonpositive**. Thus \(K(t)\le0\) throughout. The exact integral of its absolute value equals the monomial error constant

\[
\int_0^1|K(t)|\,dt=\frac{26927}{65383718400000000000}.
\]

The Peano representation therefore yields the rigorous bound

\[
\left|\int_a^{a+h}f(x)\,dx-Q_h(f)\right|
\le h^{13}\frac{26927}{65383718400000000000}
\sup_{x\in[a,a+h]}|f^{(12)}(x)|.
\]

The 12th derivative is bounded by the complete Bell-polynomial recurrence for \(\exp(\alpha x-\beta e^x)\), combined with Leibniz's rule for \(x^j\). All numerical quantities used in the bounds are enclosed by rational fixed-point intervals. The panel allocation is adaptive but **the allocation heuristic does not enter the proof**.

### 2. Infinite theta-series and integration tails

The omitted terms \(n\ge7\) are bounded using \(e^x\ge1+x\), \(\pi>3\), and \(2\pi^2<20\):

\[
\int_0^\infty x^j K_n(x)\,dx\le
\frac{20n^4e^{-\pi_{\rm lo}n^2}j!}{(\pi_{\rm lo}n^2-9/4)^{j+1}}.
\]

For \(n\ge7\), the ratio of successive majorants is bounded by

\[
(8/7)^4(3/8)^{15}<1/2,
\]

so twice the \(n=7\) majorant bounds the full omitted series. The \(x\ge4\) tail for \(n\le6\) is bounded using \(e^4>50\), \(e^9<10000\), and the geometric exponential envelope implemented in `tail_upper`. The resulting intervals for \(I_j\) include both tails.

### 3. Recover logarithmic-derivative coefficients

Set \(a_k=m_{2k}/((2k)!m_0)\). If \(G(y)=\sum g_ny^n\), the exact identity \(FG=2F'\) yields

\[
g_n=2(n+1)a_{n+1}-\sum_{k=1}^na_kg_{n-k},\qquad\mu_n=(-1)^ng_n.
\]

Interval arithmetic encloses all \(\mu_0,\ldots,\mu_{15}\). Each matrix is then checked by outward-rounded interval \(LDL^{\mathsf T}\) elimination. Every diagonal pivot has a **strictly positive rational lower bound**. Hence both matrices are positive definite. Multiplying the pivot lower endpoints as exact rational numbers proves the determinant thresholds in Theorem A.

The independent `audit_frontier.py` recomputes the matrix checks from the frozen moment intervals, checks both determinant thresholds, compares with an earlier independent 6×6 moment enclosure, and rejects a deliberately corrupted highest moment. Full independent integral replay requires regenerating the moment file from the analytic code.

## Proof of Theorem B: positive eight-atom representation

Let \(H_0=H_8^{(0)}\), \(H_1=H_8^{(1)}\), and \(T=H_0^{-1}H_1\). In the inner product \(\langle v,w\rangle=v^\mathsf TH_0w\), the operator \(T\) is positive and self-adjoint. Hankel structure gives \(Te_j=e_{j+1}\) for \(0\le j<7\), hence \(e_0\) is cyclic. A self-adjoint operator with a cyclic vector has simple eigenvalues and a nonzero projection of that vector onto every eigenspace.

Let \(\lambda_r>0\) be its eight distinct eigenvalues and \(P_r\) its spectral projections. Define \(w_r=\|P_re_0\|_{H_0}^2>0\). For \(0\le k\le14\), write \(k=i+j\) with \(0\le i,j\le7\), then

\[
\langle e_0,T^ke_0\rangle=\langle e_i,e_j\rangle=\mu_k.
\]

For \(k=15\), use \(\langle T^7e_0,T(T^7e_0)\rangle=e_7^\mathsf TH_1e_7=\mu_{15}\). The spectral theorem yields \(\mu_k=\sum_rw_r\lambda_r^k\) for \(0\le k\le15\), as claimed.

## Boundaries and provenance

This is a finite exact-rational certificate, not a Lean kernel proof, not an infinite Stieltjes theorem, and not RH. It is a proof within the explicit analytic inequalities and arithmetic checker code supplied; independent verification should review those analytic inequalities and rerun the checker. It extends the inspected September 2026 theta-kernel/Stieltjes research snapshot in the private `jaredwilder/riemann-hypothesis` repository. Historical novelty has not been established.
