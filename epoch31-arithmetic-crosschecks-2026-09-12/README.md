# Epoch 31 arithmetic crosschecks — prime side, explicit formula, and Li coefficients

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** recovered computational/crosscheck assets from the 100-round export. **No novelty claim for the underlying criteria; no RH proof or disproof.**

The strongest post-export theorem extraction is published separately under `epoch31-horizontal-zero-tomography-2026-09-12/`. This packet preserves another branch that should not remain buried: the campaign's attempt to connect its zero-side boundary coordinates to arithmetic data that can be evaluated without feeding zero locations into the computation.

## 1. Right-edge Littlewood term as a prime-power sum

For `b>1`, the absolutely convergent Euler/Dirichlet expansion gives

\[
\log\zeta(s)
=\sum_{n\ge2}\frac{\Lambda(n)}{\log n}n^{-s}.
\]

Therefore

\[
\boxed{
\int_0^T\log|\zeta(b+it)|\,dt
=\sum_{n\ge2}
\Lambda(n)n^{-b}
\frac{\sin(T\log n)}{(\log n)^2}.
}
\]

`branchM_arithmetic_edge.py` evaluates the prime-power sum independently of the quadrature side. At `b=2,T=30`, increasing the prime-power cutoff from `200` to `20000` shrinks the recorded discrepancy from about `4.5e-6` to `6.4e-9`; at `b=3,T=30` it reaches about `2.4e-13`.

This is a genuine independent trust-base crosscheck for the right boundary term, but it does not solve the domain mismatch: the moving edge that detects off-line zeros lives inside the critical strip, while this simple prime series requires `Re(s)>1`.

## 2. Explicit formula bridge

The next branch uses the classical Weil/Iwaniec–Kowalski explicit formula for an even rapidly decaying test function. With

\[
\gamma_\rho=\frac{\rho-1/2}{i},
\]

`gamma_rho` is real exactly on the critical line, while its imaginary part records horizontal displacement.

The code evaluates the zero side from a zero list and the arithmetic side independently from prime powers plus the archimedean/polar terms. Recorded residuals include

- Gaussian width `s=6`, 60 zeros: about `-1.38e-20`;
- `s=8`, 100 zeros: about `-2.20e-23`;
- `s=10`, 200 zeros: about `-1.29e-25`;
- `s=10`, 400 zeros: the same working-floor residual.

This validates the implementation and the arithmetic/zero-side bridge. It is not a new explicit formula and it does not supply a new sign inequality.

## 3. Li criterion without zero evaluation

`branchN_li_coefficients.py` computes

\[
\lambda_n
=\frac1{(n-1)!}
\left.\frac{d^n}{ds^n}
\bigl[s^{n-1}\log\xi(s)\bigr]\right|_{s=1}
\]

directly from Taylor/Cauchy data of the completed function at `s=1`, without evaluating a zero.

The exported deep run computed orders `1..60` at 120-digit working precision. Every recorded value is positive; the first is

\[
\lambda_1\approx0.0230957089661210338
\]

and the sixtieth is about

\[
\lambda_{60}\approx57.1330995748746938.
\]

This is a finite instrumentation result under the classical Li criterion. Positive values through any finite order do not prove RH; a rigorously negative coefficient would refute it.

## 4. Why publish this lower tier

These files record a useful failure boundary of the campaign:

- the analytic boundary reader can be crosschecked arithmetically on `Re(s)>1`;
- the classical explicit formula crosses from zeros to primes globally;
- classical sign criteria such as Li's are computable without feeding in zero locations;
- none of these standard bridges supplies the missing global inequality that forces the horizontal zero measure onto the critical line.

That negative conclusion is valuable because it prevents the post-export tomography result from being misread as though one more standard explicit-formula substitution completes RH. It does not.

The files are published for reproducibility and provenance, not as claims of new criteria.
