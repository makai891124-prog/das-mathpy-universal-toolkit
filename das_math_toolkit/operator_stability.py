"""M05: Operator Stability, Ulam-Hyers Drift Control, Crouzeix Ratio & Noncommutative Identity Tester.

Operationalizes `M05_OperatorStabilityUlam.lean` (fusing `mathpy` Families 116, 251, 288, 289, 325):
- Compares long-horizon perturbation drift under orthogonal/unitary `SO(4)` dynamics (`O(T · ε)` linear)
  vs unconstrained slightly expansive matrices (`O(ρ^T · ε)` exponential blowup);
- Evaluates the numerical radius `w(A)` and Crouzeix ratio `‖p(A)‖ / sup_{W(A)} |p|` on non-normal
  Jordan/recurrent blocks (verifying exact sharpness `2.0` on `J_2`);
- Verifies the Wagner 2x2 noncommutative polynomial identity `[[A, B]^2, C] = 0` vs `[A, B] ≠ 0` (Family 116).
"""

from __future__ import annotations

from typing import Any, Dict
import numpy as np


def numerical_radius(A: np.ndarray, n_angles: int = 360) -> float:
    """Compute tight numerical radius w(A) = max_{θ} λ_max( (e^{iθ} A + e^{-iθ} A^*)/2 )."""
    A = np.asarray(A, dtype=np.complex128)
    best = 0.0
    for k in range(n_angles):
        th = 2.0 * np.pi * k / n_angles
        H = 0.5 * (np.exp(1j * th) * A + np.exp(-1j * th) * A.conj().T)
        lam = float(np.max(np.linalg.eigvalsh(H)))
        if lam > best:
            best = lam
    return best


def benchmark_operator_stability(horizon: int = 256, eps: float = 1e-4, seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    # 1. Orthogonal vs mildly expansive (spectral radius 1.03) trajectory perturbation drift
    v_orth_clean = np.array([1.0, 0.0, 0.0, 0.0])
    v_orth_pert = v_orth_clean.copy()
    v_exp_clean = v_orth_clean.copy()
    v_exp_pert = v_orth_clean.copy()

    for _ in range(horizon):
        Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        if np.linalg.det(Q) < 0.0:
            Q[:, 0] = -Q[:, 0]  # Enforce det(Q) = +1 -> genuine SO(4) rotation
        noise = rng.normal(size=4)
        noise = noise / np.linalg.norm(noise) * eps

        v_orth_clean = Q @ v_orth_clean
        v_orth_pert = Q @ v_orth_pert + noise

        M_exp = 1.03 * Q
        v_exp_clean = M_exp @ v_exp_clean
        v_exp_pert = M_exp @ v_exp_pert + noise

    orth_drift = float(np.linalg.norm(v_orth_pert - v_orth_clean))
    orth_linear_cap = horizon * eps
    exp_drift = float(np.linalg.norm(v_exp_pert - v_exp_clean))

    # 2. Crouzeix ratio on Jordan block J_2 = [[0, 1], [0, 0]]: ‖J_2‖ / w(J_2) == 2.0
    J2 = np.array([[0.0, 1.0], [0.0, 0.0]])
    op_norm_j2 = float(np.linalg.norm(J2, ord=2))
    w_j2 = numerical_radius(J2)
    crouzeix_ratio_j2 = op_norm_j2 / max(w_j2, 1e-12)

    # 3. Noncommutative identity testing: [A, B] != 0 vs Wagner [[A, B]^2, C] == 0 on 100 random 2x2 matrices
    max_wagner_err = 0.0
    max_comm_norm = 0.0
    for _ in range(100):
        A, B, C = rng.normal(size=(2, 2)), rng.normal(size=(2, 2)), rng.normal(size=(2, 2))
        K = A @ B - B @ A
        max_comm_norm = max(max_comm_norm, float(np.linalg.norm(K)))
        W = (K @ K) @ C - C @ (K @ K)
        max_wagner_err = max(max_wagner_err, float(np.linalg.norm(W)))

    return {
        "horizon_T": horizon,
        "step_eps": eps,
        "orthogonal_drift": round(orth_drift, 8),
        "theoretical_linear_cap_T_eps": round(orth_linear_cap, 8),
        "orthogonal_within_linear_cap": bool(orth_drift <= orth_linear_cap + 1e-12),
        "expansive_1p03_drift": round(exp_drift, 4),
        "drift_suppression_ratio_x": round(exp_drift / max(orth_drift, 1e-12), 2),
        "jordan2_op_norm": round(op_norm_j2, 6),
        "jordan2_numerical_radius": round(w_j2, 6),
        "jordan2_crouzeix_ratio": round(crouzeix_ratio_j2, 6),
        "wagner_2x2_max_err_100_trials": max_wagner_err,
        "passed": (
            orth_drift <= orth_linear_cap + 1e-12
            and abs(crouzeix_ratio_j2 - 2.0) < 1e-4
            and max_wagner_err < 1e-12
            and max_comm_norm > 1.0
        ),
    }
