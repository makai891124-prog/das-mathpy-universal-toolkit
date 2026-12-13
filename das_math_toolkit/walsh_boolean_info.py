"""M03: Fast Walsh-Hadamard Spectral & Boolean Information Contraction Engine.

Operationalizes `M03_FourierBooleanInfo.lean` (fusing `mathpy` Families 119, 130, 159, 192 + TCOP k=0):
- Exact in-place Fast Walsh-Hadamard Transform (FWHT) with Parseval verification;
- Exact Boolean total influence, degree-1 Fourier energy (Courtade-Kumar dictator optimality check),
  and max sensitivity vs Fourier degree audit.
"""

from __future__ import annotations

from typing import Any, Dict
import numpy as np


def fwht(vec: np.ndarray) -> np.ndarray:
    """Unnormalized Fast Walsh-Hadamard Transform on length N = 2^n vector."""
    a = np.asarray(vec, dtype=np.float64).copy()
    n = a.shape[0]
    if n == 0 or (n & (n - 1)) != 0:
        raise ValueError("FWHT requires power-of-two length")
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            u = a[i : i + h].copy()
            v = a[i + h : i + 2 * h].copy()
            a[i : i + h] = u + v
            a[i + h : i + 2 * h] = u - v
        h *= 2
    return a


def analyze_boolean_function(n_bits: int, values_pm1: np.ndarray) -> Dict[str, Any]:
    """Compute exact normalized Walsh spectrum, Parseval check, total influence, degree-1 weight & max sensitivity."""
    N = 1 << n_bits
    f = np.asarray(values_pm1, dtype=np.float64)
    if f.shape != (N,):
        raise ValueError(f"Expected length {N}")
    fhat = fwht(f) / float(N)
    parseval_lhs = float(np.sum(fhat * fhat))
    parseval_rhs = float(np.mean(f * f))
    parseval_err = abs(parseval_lhs - parseval_rhs)

    deg1_weight = sum(float(fhat[1 << b] ** 2) for b in range(n_bits))
    total_influence = sum(float(bin(s).count("1") * (fhat[s] ** 2)) for s in range(N))

    max_sens = 0
    for x in range(N):
        s_x = sum(1 for b in range(n_bits) if f[x ^ (1 << b)] != f[x])
        if s_x > max_sens:
            max_sens = s_x

    fourier_degree = max((bin(s).count("1") for s in range(N) if abs(fhat[s]) > 1e-12), default=0)
    return {
        "n_bits": n_bits,
        "parseval_err": parseval_err,
        "degree1_energy_W1": round(deg1_weight, 6),
        "total_influence": round(total_influence, 6),
        "fourier_degree": int(fourier_degree),
        "max_sensitivity": int(max_sens),
    }


def benchmark_walsh_spectral_engine() -> Dict[str, Any]:
    n = 6
    N = 1 << n
    xs = np.arange(N)
    # Dictator x_0, Majority-like threshold, and full n-bit Parity
    dictator = np.where((xs & 1) == 1, -1.0, 1.0)
    parity = np.array([-1.0 if bin(int(x)).count("1") % 2 else 1.0 for x in xs])
    majority = np.array([-1.0 if bin(int(x)).count("1") >= (n // 2 + 1) else 1.0 for x in xs])

    r_dict = analyze_boolean_function(n, dictator)
    r_maj = analyze_boolean_function(n, majority)
    r_par = analyze_boolean_function(n, parity)
    return {
        "n_bits": n,
        "dictator": r_dict,
        "majority": r_maj,
        "parity": r_par,
        "dictator_maximizes_W1": (r_dict["degree1_energy_W1"] == 1.0 and r_par["degree1_energy_W1"] == 0.0),
        "passed": (
            max(r_dict["parseval_err"], r_maj["parseval_err"], r_par["parseval_err"]) < 1e-14
            and r_dict["degree1_energy_W1"] == 1.0
            and r_par["max_sensitivity"] == n
        ),
    }
