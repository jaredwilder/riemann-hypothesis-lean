# Rank-9 Stieltjes–Hankel positivity for the Riemann theta kernel

## Theorem A (finite, exact-rational computer-assisted)

For

\[
\Phi(u)=\sum_{n\ge1}(2\pi^2n^4e^{9u}-3\pi n^2e^{5u})e^{-\pi n^2e^{4u}},\quad u\ge0,
\]

let \(m_{2k}=\int_0^\infty u^{2k}\Phi(u)\,du\), \(F(y)=\sum_{k\ge0}m_{2k}y^k/((2k)!m_0)\), and \(G(y)=2F'(y)/F(y)=\sum_{k\ge0}(-1)^k\mu_ky^k\).

Then the two matrices

\[
H_9^{(0)}=(\mu_{i+j})_{0\le i,j\le8},\qquad H_9^{(1)}=(\mu_{i+j+1})_{0\le i,j\le8}
\]

are positive definite. Exact rational pivot products certify

\[
\boxed{\det H_9^{(0)}>10^{-285},\qquad \det H_9^{(1)}>10^{-320}.}
\]

## Proof of the finite certificate

Set \(x=4u\) and \(I_j=\int_0^\infty x^j\sum_{n\ge1}K_n(x)\,dx\), where

\[
K_n(x)=(2\pi^2n^4e^{9x/4}-3\pi n^2e^{5x/4})e^{-\pi n^2e^x}.
\]

Then \(m_j=I_j/4^{j+1}\). The checker encloses all nineteen even moments \(I_0,I_2,\ldots,I_{36}\).

**Exact rational 13-node quadrature.** On each rational panel \([a,a+h]\subset[0,4]\), the checker applies the 13-node closed Newton–Cotes rule with weights

\[
\frac1{63063000}(1364651,9903168,-7587864,35725120,-51491295,87516288,-87797136,
87516288,-51491295,35725120,-7587864,9903168,1364651).
\]

The code checks exactness on monomials of degrees 0 through 13. The Peano kernel of order 14 is

\[
P(t)=\frac1{13!}\left(\frac{(1-t)^{14}}{14}-\sum_{i/12>t}w_i(i/12-t)^{13}\right).
\]

On each of the twelve intervals \([i/12,(i+1)/12]\), its degree-14 Bernstein coefficients are verified to be nonpositive **by exact rational arithmetic**. Thus \(P(t)\le0\), and the absolute kernel integral is exactly

\[
\int_0^1|P(t)|\,dt=\frac{251}{1124552085136736256000}.
\]

Consequently the quadrature error is bounded by

\[
\frac{251}{1124552085136736256000}h^{15}\sup_{[a,a+h]}|f^{(14)}|.
\]

The derivative majorant follows from the complete Bell-polynomial recurrence for \(\exp(\alpha x-\beta e^x)\) and Leibniz's rule. The integration covers \(n=1,\ldots,6\); omitted \(n\ge7\) terms are bounded by twice the n=7 majorant using the exact inequality \((8/7)^4(3/8)^{15}<1/2\). The \(x\ge4\) tail uses \(e^4>50\), \(e^9<10000\), and a rational exponential envelope. Every approximation in these bounds uses outward rational intervals. Floating-point estimates only allocate panel counts and cannot affect soundness.

**Coefficient recurrence.** If \(a_k=m_{2k}/((2k)!m_0)\) and \(G(y)=\sum g_ny^n\), the identity \(FG=2F'\) gives

\[
g_n=2(n+1)a_{n+1}-\sum_{k=1}^na_kg_{n-k},\qquad\mu_n=(-1)^ng_n.
\]

Rational intervals for \(I_0,\ldots,I_{36}\) yield intervals for \(\mu_0,\ldots,\mu_{17}\). Outward-rational \(LDL^{\mathsf T}\) elimination certifies all 18 leading pivots positive. Multiplying the rational lower endpoints of the pivots yields the two strict determinant inequalities. The independent audit recomputes these bounds from the moment data, verifies overlap with the earlier 8×8 intervals, and rejects a corrupted highest moment.

## Theorem B (nine-atomic positive spectral representation)

Because \(H_0=H_9^{(0)}\) and \(H_1=H_9^{(1)}\) are positive definite, \(T=H_0^{-1}H_1\) is positive and self-adjoint in \(\langle v,w\rangle=v^{\mathsf T}H_0w\). The Hankel identity implies \(Te_j=e_{j+1}\) for \(j<8\), so \(e_0\) is cyclic. Thus \(T\) has nine distinct positive eigenvalues \(\lambda_r\), with nonzero projections \(P_re_0\). Let \(w_r=\|P_re_0\|_{H_0}^2>0\). For \(0\le k\le16\), \(\langle e_0,T^ke_0\rangle=\mu_k\) by the Hankel entries; for \(k=17\), use \(\langle T^8e_0,T^9e_0\rangle=e_8^{\mathsf T}H_1e_8=\mu_{17}\). The spectral theorem gives

\[
\boxed{\mu_k=\sum_{r=1}^9w_r\lambda_r^k\quad(0\le k\le17),\qquad w_r,\lambda_r>0.}
\]

This is a **finite** result. It does not imply the infinite Stieltjes property, RH, or historical novelty. It is an exact-rational computer-assisted certificate, not a Lean-kernel proof.
