# Exact rational 16×16 positivity theorem for Riemann theta Stieltjes moments

## 1. Exact statement

With `K(x)`, `m_{2k}`, `F(y)` and `mu_k` defined in `README.md`, both 16×16 Hankel matrices

`H0=(mu_{i+j})_{i,j=0}^{15}` and `H1=(mu_{i+j+1})_{i,j=0}^{15}`

are **strictly positive definite**, and `det(H0)>10^-972`, `det(H1)>10^-1038`.

## 2. Certified quadrature and Peano kernel

`theta_certificate_23node.py` computes exact rational closed Newton–Cotes weights at nodes `q/22` (`q=0..22`) and checks exactness for monomials of degree `0..23`. The 24th-order error functional has Peano kernel

`P(t)=[(1-t)^24/24 - sum_{q/22>t} w_q (q/22-t)^23]/23!`.

The script converts `P` to Bernstein form on every node-to-node segment, subdivides dyadically when needed, and **checks every Bernstein coefficient is nonpositive using Fraction arithmetic**. The exact integrated absolute kernel is `ERR_C`. Therefore a single-panel quadrature remainder is bounded in absolute value by `ERR_C*h^25*sup|f^(24)|`. Leibniz/Bell polynomial bounds for the full theta-kernel derivative and `x^j` are evaluated by outward integer arithmetic. Across 3,500 adaptively selected subpanels of `[0,4]`, this encloses the integral of the first six theta terms.

## 3. Omitted theta terms and x>=4 tail

The omitted terms `n>=7` are bounded above by a geometric sequence of integrated positive majorants. For `n>=7`, an adjacent-term ratio is bounded by

`r_n <= ((n+1)/n)^4 * (3/8)^(2n+1) <= (8/7)^4 * (3/8)^15 < 1/21`.

The integrated factor `[(pi*n^2)-(9/4)]^(-(j+1))` decreases as `n` increases, so this is a valid upper bound on the ratio of successive integrated majorants. Since `2*pi^2<20`, their sum is at most `20/(1-1/21)=21` times the leading `n=7` envelope. This is the exact origin of **21 replacing 40**, not a numerical guess. 

For `x>=4`, write `t=x-4`. We verify `pi exp(4)>171`, `exp(-1)<37/100`, `exp(t)>=1+t`, and `2*pi^2 exp(9)<200000`, all by rational enclosures. Therefore each n-th positive kernel term is bounded by

`200000*n^4*(37/100)^(171*n^2)*exp(-(171*n^2-9/4)*t)`.

The integral against `(4+t)^j` is the finite exact binomial/factorial sum in `tighten_tail_171_n7.py`. `tighten` reduces the frozen old upper moment endpoint **only by the integer floor** of the provable difference `old_tail - new_tail`, retaining rigorous outward rounding. Lower endpoints are untouched. Each moment bound remains an enclosure of the exact infinite-theta moment.

## 4. Interval coefficient recurrence and 16×16 positivity

Writing `F(y)=sum a_k y^k` and `G(y)=sum g_k y^k`, the coefficient identity `FG=2F'` gives

`g_n=2*(n+1)*a_(n+1)-sum_(k=1)^n a_k*g_(n-k)` and `mu_n=(-1)^n*g_n`.

`certify_hankel_fast.py` computes intervals for all `mu_0..mu_31` from the 33 rational enclosures `I_0,I_2,...,I_64` using fixed-point interval arithmetic at scale `10^240`. Its interval LDL decomposition yields strictly positive lower endpoints for **each of 16 pivots in each Hankel matrix**. The exact rational product of pivot lower endpoints has decimal floor exponent -971 for `H0` and -1037 for `H1`; therefore the conservatively stated strict determinant inequalities hold.

The audit independently recomputes every one of the 32 claims, verifies the exact rational determinant thresholds, checks all 33 current intervals intersect the independent earlier 21-node intervals, and rejects a corrupted `I_64`.

## 5. Positive 16-atom corollary

`H0` defines a positive-definite inner product on polynomials of degree at most 15 and `H1` the corresponding positive shifted moment form. The positive self-adjoint multiplication operator `T=H0^-1 H1` has positive eigenvalues; the constant polynomial is cyclic by the Hankel shift identities. Its spectral measure supplies sixteen distinct positive nodes and positive weights matching moments through degree 31 (the highest odd moment comes from H1). This is the finite truncated Stieltjes moment theorem.

## 6. Not a proof of RH

RH needs infinitely many moment/Hankel conditions; verifying the first sixteen is insufficient. A finite positive atomic representation is not a global representation of the Riemann xi logarithmic derivative. The proof depends on a computer implementation of exact analytic inequalities and has **not been replayed through the Lean kernel**. The policy improvement is deterministic, not learned by an LLM.
