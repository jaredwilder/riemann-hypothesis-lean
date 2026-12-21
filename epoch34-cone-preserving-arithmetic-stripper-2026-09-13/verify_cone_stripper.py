#!/usr/bin/env python3
"""Deterministic numerical audit for Epoch 34 cone-preserving arithmetic stripper.

This is evidence, not a proof of RH.  It checks:
  1. the exact optimal-center 3x3 quartet defect formula;
  2. a finite cone-preserving (rank-one PSD) arithmetic-null experiment;
  3. sensitivity to enlarging the prime-power cutoff beyond the Laguerre turning scale;
  4. the exact common-radius dynamic prime-tail bound used in the Toeplitz theorem.

Dependencies: numpy, scipy.
"""
from __future__ import annotations
import math
import numpy as np
from scipy.optimize import minimize, NonlinearConstraint
from scipy.special import eval_laguerre, digamma


def prime_base_if_power(n: int):
    for p in range(2, n + 1):
        if all(p % d for d in range(2, int(math.isqrt(p)) + 1)):
            x = p
            while x < n:
                x *= p
            if x == n:
                return p
    return None


def von_mangoldt(n: int) -> float:
    p = prime_base_if_power(n)
    return math.log(p) if p is not None else 0.0


def laguerre_minus_one(n: int, x: float) -> float:
    if n == 0:
        return 1.0
    return float(eval_laguerre(n, x) - eval_laguerre(n - 1, x))


def prime_inner_coeffs(m: int, c: float, N: int) -> np.ndarray:
    x = 2.0 * c * math.log(m)
    return np.array([
        m ** (-c) * ((-1) ** n) * laguerre_minus_one(n, x)
        for n in range(N + 1)
    ], dtype=float)


def toeplitz_realpart_from_analytic_coeffs(b: np.ndarray) -> np.ndarray:
    """Toeplitz matrix for Re f on the circle if f(z)=sum b_n z^n."""
    N = len(b) - 1
    T = np.zeros((N + 1, N + 1), dtype=float)
    T[np.diag_indices(N + 1)] = float(np.real(b[0]))
    for n in range(1, N + 1):
        v = float(np.real(b[n])) / 2.0
        idx = np.arange(N + 1 - n)
        T[idx, idx + n] = v
        T[idx + n, idx] = v
    return T


def quartet_H_coeffs_optimal(c: float, a: float, N: int) -> np.ndarray:
    """Exact real Taylor coefficients of the conjugate off-line quartet contribution.

    At the optimal center c=sqrt(a^2+gamma^2), eta=a/gamma,
    chi=i eta and w=1+i eta.  If C_n is the Chebyshev trace moment,
    C_n = 2 Re[w T_n(chi)].  H(z)=C_0+2 sum_{n>=1} C_n z^n.
    """
    gamma = math.sqrt(c*c - a*a)
    eta = a / gamma
    chi = 1j * eta
    w = 1.0 + 1j * eta
    Tn = np.empty(N + 1, dtype=complex)
    Tn[0] = 1.0
    if N >= 1:
        Tn[1] = chi
    for n in range(1, N):
        Tn[n + 1] = 2.0 * chi * Tn[n] - Tn[n - 1]
    C = 2.0 * np.real(w * Tn)
    b = C.copy()
    if N >= 1:
        b[1:] *= 2.0
    return b


def H_arch(z: complex, c: float) -> complex:
    s = 0.5 + c * (1.0 - z) / (1.0 + z)
    return c * (
        1.0 / s
        + 1.0 / (s - 1.0)
        - 0.5 * math.log(math.pi)
        + 0.5 * digamma(s / 2.0)
    )


def taylor_fft(func, N: int, radius: float, M: int = 16384) -> np.ndarray:
    k = np.arange(M)
    theta = 2.0 * math.pi * k / M
    z = radius * np.exp(1j * theta)
    vals = np.array([func(zz) for zz in z], dtype=complex)
    coeff_on_circle = np.fft.fft(vals) / M
    return np.array([coeff_on_circle[n] / (radius ** n) for n in range(N + 1)])


def arch_toeplitz(c: float, N: int) -> np.ndarray:
    rplus = (c - 0.5) / (c + 0.5)
    b = taylor_fft(lambda z: H_arch(z, c), N, radius=0.90 * rplus)
    if np.max(np.abs(np.imag(b))) > 1e-6:
        raise RuntimeError("arch coefficient extraction lost reality")
    return toeplitz_realpart_from_analytic_coeffs(np.real(b))


def combined_arithmetic_matrix(c: float, N: int, X: int, Tarch: np.ndarray) -> tuple[np.ndarray, int]:
    A = Tarch.copy()
    count = 0
    for m in range(2, X + 1):
        lam = von_mangoldt(m)
        if lam == 0.0:
            continue
        Rm = toeplitz_realpart_from_analytic_coeffs(prime_inner_coeffs(m, c, N))
        A += -c * lam * (m ** -0.5) * Rm
        count += 1
    return A, count


def constrained_target_min(Ttarget: np.ndarray, A: np.ndarray) -> tuple[float, float, float, bool]:
    """Min x^T Ttarget x s.t. ||x||=1 and x^T A x=0."""
    As = A / max(np.linalg.norm(A, 2), 1e-300)
    Ts = Ttarget / max(np.linalg.norm(Ttarget, 2), 1e-300)
    _, vecs = np.linalg.eigh(Ttarget)
    x0 = vecs[:, 0]

    def con_fun(x):
        return np.array([x @ x - 1.0, x @ As @ x])

    def con_jac(x):
        return np.vstack([2.0 * x, 2.0 * (As @ x)])

    nlc = NonlinearConstraint(con_fun, [0.0, 0.0], [0.0, 0.0], jac=con_jac)
    res = minimize(
        lambda x: x @ Ts @ x,
        x0,
        jac=lambda x: 2.0 * (Ts @ x),
        constraints=[nlc],
        method="SLSQP",
        options={"maxiter": 4000, "ftol": 1e-12, "disp": False},
    )
    x = res.x
    return (
        float(x @ Ttarget @ x),
        float(abs(x @ A @ x)),
        float(abs(x @ x - 1.0)),
        bool(res.success),
    )


def dynamic_tail_parameters(c: float, N: int, Q: float):
    """Exact common Cauchy-radius parameters for every lag 0 <= n <= N."""
    tau = N / c
    if tau <= 0.0 or not (Q > 2.0 * tau):
        raise ValueError("need Q > 2N/c > 0")
    eta = math.acosh(Q / tau - 1.0)
    alpha = math.tanh(eta / 2.0)
    kappa = tau * (math.sinh(eta) - eta)
    return tau, eta, alpha, kappa


def prime_tail_toeplitz_bound(c: float, N: int, Q: float):
    """Rigorous elementary upper bound for the omitted-prime Toeplitz operator norm."""
    tau, eta, alpha, kappa = dynamic_tail_parameters(c, N, Q)
    pexp = c * alpha + 0.5
    if pexp <= 1.0:
        raise ValueError("need c*alpha > 1/2")
    M = math.ceil(math.exp(Q))
    rho = 2.0 ** (-(pexp - 1.0))
    bracket = (
        math.log(M) / (1.0 - rho)
        + math.log(2.0) / ((1.0 - rho) ** 2)
    )
    log_bound = (
        math.log(c)
        + math.log(N + 1.0)
        - c * kappa
        + 0.5 * math.log(M)
        + math.log(bracket)
    )
    return {
        "tau": tau,
        "eta": eta,
        "alpha": alpha,
        "kappa": kappa,
        "pexp": pexp,
        "M": M,
        "log_bound": log_bound,
    }


def cauchy_point_bound(n: int, c: float, q: float, N: int, Q: float) -> float:
    """Common exact bound for P_{n,c}(q) for 0<=n<=N and q>=Q."""
    tau, eta, alpha, kappa = dynamic_tail_parameters(c, N, Q)
    if n < 0 or n > N or q < Q:
        raise ValueError("outside common-tail regime")
    return math.exp(-c * kappa - c * alpha * (q - Q))


def main():
    c = 20.0
    a = 0.49
    N = 60
    gamma = math.sqrt(c*c - a*a)
    eta = a / gamma

    C0 = 2.0
    C1 = -2.0 * eta * eta
    C2 = -2.0 - 4.0 * eta * eta
    sym_sector_det = (C0 + C2) * C0 - 2.0 * C1 * C1
    closed = -8.0 * eta * eta * (1.0 + eta * eta)

    bq = quartet_H_coeffs_optimal(c, a, N)
    Ttarget = toeplitz_realpart_from_analytic_coeffs(bq)
    Tarch = arch_toeplitz(c, N)
    turning = int(math.exp(2.0 * N / c))

    print("EPOCH34_CONE_STRIPPER_AUDIT")
    print(f"c={c:.12g} a={a:.12g} gamma={gamma:.12g} eta={eta:.12g} N={N}")
    print("MICRO_CERTIFICATE")
    print(f"C0={C0:.15e}")
    print(f"C1={C1:.15e}")
    print(f"C2={C2:.15e}")
    print(f"symmetric_sector_det_numeric={sym_sector_det:.15e}")
    print(f"symmetric_sector_det_closed={closed:.15e}")
    print(f"det_formula_abs_error={abs(sym_sector_det-closed):.3e}")
    print(f"target_toeplitz_min_eig_N60={np.linalg.eigvalsh(Ttarget)[0]:.15e}")
    print(f"laguerre_turning_cutoff_floor={turning}")

    print("CUTOFF_SWEEP")
    for X in [turning, 600, 800, 1000, 1500]:
        A, count = combined_arithmetic_matrix(c, N, X, Tarch)
        amin = float(np.linalg.eigvalsh(A)[0])
        target, null_resid, norm_resid, ok = constrained_target_min(Ttarget, A)
        print(
            f"X={X} prime_powers={count} arithmetic_min_eig={amin:.15e} "
            f"target_at_arithmetic_null={target:.15e} "
            f"arith_null_residual={null_resid:.3e} norm_residual={norm_resid:.3e} success={int(ok)}"
        )

    print("DYNAMIC_TAIL_THEOREM")
    Q = 7.0
    tail = prime_tail_toeplitz_bound(c, N, Q)
    identity_error = abs(
        Q * tail["alpha"] - tail["tau"] * tail["eta"] - tail["kappa"]
    )
    exact_P = abs(
        math.exp(-c * Q)
        * ((-1) ** N)
        * laguerre_minus_one(N, 2.0 * c * Q)
    )
    common_P_bound = cauchy_point_bound(N, c, Q, N, Q)
    print(
        f"Q={Q:.12g} tau={tail['tau']:.12g} eta={tail['eta']:.12g} "
        f"alpha={tail['alpha']:.12g} kappa={tail['kappa']:.12g}"
    )
    print(f"saddle_identity_abs_error={identity_error:.3e}")
    print(f"endpoint_exact_P={exact_P:.15e}")
    print(f"endpoint_common_bound={common_P_bound:.15e}")
    print(f"endpoint_bound_ratio={exact_P/common_P_bound:.15e}")
    print(f"toeplitz_tail_log_bound_c20={tail['log_bound']:.15e}")

    for c2 in [50.0, 100.0, 200.0, 1000.0]:
        N2 = int(round(3.0 * c2))
        t2 = prime_tail_toeplitz_bound(c2, N2, 7.0)
        print(
            f"fixed_tau_tail c={c2:.0f} N={N2} "
            f"log_operator_bound={t2['log_bound']:.15e}"
        )

    B = 3.0
    Delta = 1.0
    print(f"SELF_CONSISTENT_TAIL B={B:.12g} Delta={Delta:.12g}")
    for c2 in [200.0, 1000.0, 10000.0, 1000000.0]:
        Q2 = B * math.log(math.log(c2))
        tau2 = 0.5 * (Q2 - Delta)
        N2 = int(math.floor(c2 * tau2))
        t2 = prime_tail_toeplitz_bound(c2, N2, Q2)
        print(
            f"c={c2:.0f} Q={Q2:.12g} tauN={N2/c2:.12g} "
            f"kappa={t2['kappa']:.12g} log_operator_bound={t2['log_bound']:.15e}"
        )

    print("STATUS=TAIL_THEOREM_EXACT_PLUS_NUMERICAL_CONE_SURVIVOR_NOT_RH_PROOF")
    print("OPEN=uniform_cone-null_target_retention_plus_legal/competing-zero_cluster_control")


if __name__ == "__main__":
    main()
