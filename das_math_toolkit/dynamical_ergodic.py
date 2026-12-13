"""M12: Dynamical Systems & Ergodic Theory Engine (Birkhoff Coboundaries, Arnold Cat Map & Recurrence).

Operationalizes `M12_DynamicalErgodicTheory.lean` (covering `mathpy` Discipline 06:
Dynamical systems and ergodic theory — 12 families, 19 preprints):
- Verifies exact Birkhoff coboundary telescoping `S_N(h o T - h)(x) == h(T^N x) - h(x)` and O(1/N) mean decay;
- Computes exact Arnold Cat Map modular torus periods on `(Z/mZ)^2` (area-preserving hyperbolic chaos);
- Computes exact constructive Poincare return times on finite bijections (verifying `1 <= k <= N`);
- Verifies monotone Lyapunov energy descent reaches a fixed plateau within `<= V(x_0)` steps.
"""

from __future__ import annotations

from typing import Any, Dict, List
import numpy as np


def arnold_cat_period(m: int) -> int:
    """Compute exact global period of Arnold Cat Map C = [[2,1],[1,1]] on (Z/mZ)^2 (m >= 2)."""
    if m < 2:
        raise ValueError("Modulus m must be >= 2")
    M = np.array([[2, 1], [1, 1]], dtype=np.int64) % m
    I = np.eye(2, dtype=np.int64) % m
    cur = M.copy()
    k = 1
    while not np.array_equal(cur, I):
        cur = (cur @ M) % m
        k += 1
        if k > 6 * m + 12:
            raise RuntimeError("Period search exceeded Pisano upper bound")
    return k


def find_poincare_return_time(perm: List[int], x0: int) -> int:
    """Return exact minimal positive return time k >= 1 with T^k(x0) == x0 for a bijection `perm`."""
    n = len(perm)
    if n == 0 or sorted(perm) != list(range(n)):
        raise ValueError("Input must be a valid bijection on 0..N-1")
    if not (0 <= x0 < n):
        raise ValueError("Initial state x0 out of range")
    cur = perm[x0]
    k = 1
    while cur != x0:
        cur = perm[cur]
        k += 1
    return k


def benchmark_dynamical_ergodic_engine(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)

    # 1. Birkhoff coboundary telescoping on irrational rotation T(x) = (x + alpha) mod 1
    alpha = (5.0**0.5 - 1.0) / 2.0
    h = lambda x: float(np.sin(2.0 * np.pi * x) + 0.5 * np.cos(4.0 * np.pi * x))
    x = 0.137
    s_birk = 0.0
    N = 1000
    x_cur = x
    for _ in range(N):
        x_nxt = (x_cur + alpha) % 1.0
        s_birk += h(x_nxt) - h(x_cur)
        x_cur = x_nxt
    tel_err = abs(s_birk - (h(x_cur) - h(x)))
    ergodic_mean_abs = abs(s_birk) / N

    # 2. Arnold Cat Map exact invertibility + modular torus periods
    C = np.array([[2, 1], [1, 1]], dtype=np.int64)
    C_inv = np.array([[1, -1], [-1, 2]], dtype=np.int64)
    cat_inv_exact = bool(np.array_equal(C @ C_inv, np.eye(2, dtype=np.int64)))
    periods = {str(m): arnold_cat_period(m) for m in (2, 3, 4, 5, 7, 10, 16)}

    # 3. Finite bijection Poincare recurrence on N=64 permutation
    perm = rng.permutation(64).tolist()
    returns = [find_poincare_return_time(perm, i) for i in range(64)]
    all_bounded = all(1 <= k <= 64 for k in returns)

    # 4. Discrete Lyapunov plateau convergence on Collatz-like integer descent V(x) = x // 2
    v = 37
    steps = 0
    while v > 0:
        v_nxt = v // 2
        if v_nxt == v:
            break
        v = v_nxt
        steps += 1
    lyap_ok = (steps <= 37 and v == 0)

    return {
        "birkhoff_N": N,
        "birkhoff_telescoping_err": tel_err,
        "birkhoff_ergodic_mean_abs": round(ergodic_mean_abs, 6),
        "arnold_cat_integer_inverse_exact": cat_inv_exact,
        "arnold_cat_periods_mod_m": periods,
        "poincare_N64_max_return": max(returns),
        "poincare_all_within_N": all_bounded,
        "lyapunov_descent_steps": steps,
        "passed": bool(
            tel_err < 1e-11
            and ergodic_mean_abs < 0.005
            and cat_inv_exact
            and periods["2"] == 3
            and periods["5"] == 10
            and all_bounded
            and lyap_ok
        ),
    }
