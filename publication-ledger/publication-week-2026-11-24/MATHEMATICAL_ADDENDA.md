# RH publication week: three mathematical addenda

Research source: Jared Wilder's September–November 2026 RH estate. Prepared 24 November 2026 with AI assistance. Private referee drafts; no claim of firstness, Lean acceptance or proof of RH. These addenda use the canonical P04, P05 and P07 statements and are not substitutes for review of their other source claims.

## P04 — Fixed-radius Jensen transform as a Sobolev isomorphism

Source: `epoch31-horizontal-zero-tomography-2026-09-12/PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md` (Git blob `66fff0a7938af6abf77d6e1a73d1fd911929f0be`).

**Proposition.** For fixed r>0 let k_r(x)=log(r/|x|) for 0<|x|<r, zero elsewhere (the value at the origin is irrelevant as a distribution). Convolution by k_r defines a continuous linear automorphism of the tempered distributions and, for each real s, a bounded isomorphism H^s(R²) → H^{s+2}(R²). Both directions admit norm bounds depending only on r and the Fourier normalization. Here the automorphism assertion concerns S', not the individual H^s spaces.

**Proof.** With Fourier convention exp(-i ξ·x), integration in polar coordinates and integration by parts gives m(ξ)=2π(1-J₀(r|ξ|))/|ξ|², with m(0)=πr²/2. For t>0, the average of cos(t sin θ) is strictly less than one, so m>0. The standard large-argument asymptotic J₀(t)=O(t^(-1/2)) gives |ξ|²m(ξ)→2π. Continuity and positivity on a compact ball, combined with that limit, give constants 0<A_r≤B_r<∞ such that A_r≤(1+|ξ|²)m(ξ)≤B_r for every ξ. Applying this pointwise bound in the Fourier definition of the Sobolev norm proves A_r||u||_{H^s}≤||k_r*u||_{H^{s+2}}≤B_r||u||_{H^s}; division by m yields surjectivity and the inverse bound. For tempered distributions, every derivative of m is bounded, since x^α k_r is integrable with compact support. Every derivative of 1/m is a finite sum of products of these derivatives divided by powers of m, hence has at most polynomial growth by the lower bound. Thus multiplication by either m or 1/m is continuous on Schwartz space and on its dual. The two multipliers are mutual inverses, proving the S' assertion. QED.

**Scope.** The inverse loses exactly two derivatives in this scale. The distributional result applies to polynomially growing zero divisors, including the xi divisor if the usual zero-count estimate and Jensen hypotheses are invoked. It does not supply the global inequality required by RH. For finite point masses, the positivity-support statement in the source should use the extended value +∞ at atoms or be phrased modulo the singular points. Classical Fourier multiplier and Bessel theory underlie the result; historical novelty of the synthesis remains open.

## P05 — Boundary maximum principle, including the equality case

Source: `dynamic-desnanot-harmonicity-2026-09-12/README.md` (Git blob `eea159d762b69bbd8731a60d9eeb617a3ae0d975`).

**Proposition.** Let I be a finite interior lattice set, B its adjacent external boundary. Assume every interior vertex can reach B by a path of nearest-neighbor edges with all preterminal vertices in I. Let D be a positive C² determinant array on I∪B, and assume the source's normalized Desnanot identity R+A=1 at every interior vertex, with R,A>0. Let a time-independent positive comparison array satisfy the same identity, and set U=log(D/comparison), V=∂t U, W=∂t² U. At each fixed time, writing L=RΔ_k²+AΔ_r², the source's identities give LV=0 and LW=−RA(∂t log(A/R))²≤0. Then min_B V≤V≤max_B V on I, and W≥min_B W on I. If W attains its global minimum on I∪B at an interior vertex, every neighbor has that minimum and the Fisher source at that vertex vanishes. This propagates to the boundary along interior paths. The analogous propagation holds for either global extremum of V.

**Proof.** The equation R+A=1 implies Lf(x)=Σ_{y∼x}p_xy(f(y)−f(x)), where the two horizontal weights are R and the two vertical weights A, all strictly positive. If f has a global minimum at x∈I then every summand is nonnegative. Under Lf≤0 they must all vanish, so every neighbor has the same value and Lf(x)=0. Propagation to a boundary vertex proves the minimum principle. Apply it to V and −V for the harmonic case. For W, the source identity forces its nonnegative Fisher square to vanish at every interior minimum. To verify the identity directly, differentiating R+A=1 gives R'=RX, A'=AY and RX+AY=0, where X=Δ_k²V and Y=Δ_r²V. Differentiating again gives LW=−RX²−AY²; the weighted variance formula RX²+AY²=RA(X−Y)², with X−Y=−∂t log(A/R), proves the formula. QED.

**Scope.** This closes the finite-domain maximum principle, not an infinite-lattice boundary theorem, positivity persistence, or RH. The weighted maximum principle and log-sum-exp Hessian are classical; assess whether the determinant application merits a separate article.

## P07 — Exact innovations formula and mildly superlinear cutoff

Source: `publication-ledger/proofs/P07_LINEAR_PRIME_SPAN_SEPARATION_2026-11-21.md` (Git blob `18d36e59b8d90c6c258a81243b6802e83168c3d5`).

**Theorem.** Let c≥32, 0<a≤1/2, u=a+iγ with |u|=c, r=(c−u)/(c+u), and S_m(z)=exp[−c log(m)(1−z)/(1+z)]. Let k_r be the normalized H² reproducing kernel. For any strictly increasing integers m₁,…,m_N≥2, set q_j=(m_j/m_{j+1})^c and b_j=√(2a/(c+a)) m_j^(−u). Then the squared projection onto span{S_mj} is exactly

    |b₁|² + Σ_{j=1}^{N−1} |b_{j+1}−q_j b_j|²/(1−q_j²).

(With the opposite inner-product convention conjugate all b_j; the value is unchanged.) The empty span has projection zero.

Let n=⌊c/2⌋ and X≥n be an integer. Uniformly over a, both signs of γ, and any subset of integers 2≤m≤X (including prime powers), the projection squared is at most

    min(1, B(c) + [6/(e(1−e^(−6)))] log(X/n)/log n),

where B(c) is the bound in the source:

    δ=1−2/(e²−1),
    B(c)=(1/(eδ)) [1/(√(2c)log 2)+1/log(c/4)].

Consequently for X(c)≥n with log(X(c)/n)=o(log c), the projection tends to zero uniformly. In particular, for every fixed B≥0, X(c)=⌊c(log c)^B⌋ is admissible. This strengthens the previous linear-in-c cutoff in the full Hardy space; it is not a finite-polynomial result.

**Proof.** The source establishes G_ij=exp(−c|log(m_i/m_j)|) and the stated correlation vector, and projection squared equals b*G^(−1)b. Define the lower bidiagonal matrix T by (Tb)_1=b_1 and (Tb)_{j+1}=(b_{j+1}−q_j b_j)/√(1−q_j²). The multiplicative kernel property G_{i,j+1}=q_j G_{ij} for i≤j gives TGT*=I by direct multiplication; hence G^(−1)=T*T. This proves the exact formula. To bound any subset, enlarge to every integer from 2 through X, since projection norm cannot decrease under enlargement. The initial part of the innovations sum through n equals the projection onto all integer filters up to n. The Gershgorin proof from the source applies without any primality assumption, and gives at most B(c). For m≥n put d=log((m+1)/m), x=cd. Since c≥32, x≤c/n<3. The identity

    exp(−ud)−exp(−cd)=(c−u) ∫₀ᵈ exp(−u(d−t)) exp(−ct) dt

implies absolute value ≤|c−u|d≤√2 c d. Concavity of 1−exp(−2x) on [0,3] gives 1−exp(−2x)≥(1−exp(−6))x/3. Each tail term of the innovation sum is therefore at most

    [12a/(1−exp(−6))] m^(−2a) d.

Bounding m^(−2a) by n^(−2a), summing the telescoping logarithms and using 2a n^(−2a)≤1/(e log n) gives the stated upper bound. The asymptotic claim follows directly. QED.

**Scope and prior art.** The exponential covariance / Markov precision identity is standard; the contribution to assess is its application and uniform arithmetic Hardy cutoff. The argument does not assert historical novelty. The exact separator is still in the full H² space, not an admissible finite-degree arithmetic certificate. No unconditional RH conclusion.