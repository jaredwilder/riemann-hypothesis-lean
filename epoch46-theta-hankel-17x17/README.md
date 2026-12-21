# Epoch 46 — Rank-17 theta-kernel exact certificates

**Finite, computer-assisted theorem. Not RH. Not a Lean-kernel proof. Not neural-model discovery.**

For the Riemann Xi theta-kernel Stieltjes coefficients μ_j, the two 17×17 Hankel matrices H^(s)=[μ_(i+j+s)] (s=0,1) are proved positive definite. All **34 leading principal minors** have strictly positive exact-rational interval certificates.

Determinant bounds: det H^(0)>10^(-1106), det H^(1)>10^(-1176).

## Mathematical repair

The 23-node, order-24 exact quadrature integrates the first six theta terms on [0,4] using 6,000 panels, and extends over [4,41/10] with 48 panels. The far tail is bounded using π exp(41/10)>189. The formerly omitted seventh theta-series term is integrated separately over [0,1/4] using 100 exact quadrature panels. Its remaining positive integral is bounded via 49π exp(1/4)>197. The global omitted-series bound now starts at n=8.

The original six-term rank-17 intervals left both new pivots inconclusive. This targeted low-moment repair closed them without changing the algebraic acceptance checker. It reduces the omitted-series zeroth-moment bound from about 4.65e-65 to 1.39e-83.

## Cold independent replay

The committed Python entrypoint rank17_ci_replay.py uses pinned exact-rational components in ../epoch45-theta-hankel-16x16/. Run with Python 3:

    python3 rank17_ci_replay.py --workers 4

This regenerates all 35 theta-moment bounds from the analytic source and certifies both matrices by exact integer LDL, checks strict determinant lower bounds and rejects a corrupted-moment negative control. No external model calls are used.

The standalone downloadable conversation package additionally includes a second, independent exact-integer congruence/Gershgorin certificate and frozen source/certificates.

**Evidence scope:** finite Stieltjes moment positivity. The infinite hierarchy required for RH is not proved. The analytic code has not yet been independently formalized in Lean or subjected to historical-novelty review. The proof strategy was selected by mathematical diagnosis, not autonomously by a trained MathLM policy.
