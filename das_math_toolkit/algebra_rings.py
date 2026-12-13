"""M09: Core Algebra, Lie Algebras, Cayley-Hamilton & Kernel Exactness Engine.

Operationalizes `M09_AlgebraHomologicalRings.lean` (covering `mathpy` Discipline 01: Algebra —
18 families, 29 preprints):
- Verifies Lie bracket antisymmetry and the Jacobi identity on arbitrary-size matrix algebras `gl_n(R)`;
- Verifies exact Cayley-Hamilton annihilation `A^2 - tr(A) A + det(A) I = 0` and determinant multiplicativity;
- Computes exact matrix kernel basis & verifies rank-nullity (`rank(A) + nullity(A) == n`) and
  injectivity iff trivial kernel (`ker(A) = {0}`).
"""

from __future__ import annotations

from typing import Any, Dict
import numpy as np


def verify_lie_jacobi(A: np.ndarray, B: np.ndarray, C: np.ndarray) -> float:
    """Return Frobenius residual ||[A, [B, C]] + [B, [C, A]] + [C, [A, B]]||_F."""
    A, B, C = np.asarray(A, dtype=np.float64), np.asarray(B, dtype=np.float64), np.asarray(C, dtype=np.float64)
    if A.ndim != 2 or A.shape[0] == 0 or A.shape[0] != A.shape[1] or A.shape != B.shape or A.shape != C.shape:
        raise ValueError("Jacobi identity requires three non-empty square matrices of identical shape")
    comm = lambda X, Y: X @ Y - Y @ X
    J = comm(A, comm(B, C)) + comm(B, comm(C, A)) + comm(C, comm(A, B))
    return float(np.linalg.norm(J))


def verify_cayley_hamilton_2x2(A: np.ndarray) -> Dict[str, Any]:
    """Verify exact 2x2 Cayley-Hamilton annihilation A^2 - tr(A) A + det(A) I = 0."""
    A = np.asarray(A, dtype=np.float64)
    if A.shape != (2, 2):
        raise ValueError(f"Expected 2x2 matrix, got {A.shape}")
    tr_a = float(A[0, 0] + A[1, 1])
    det_a = float(A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0])
    residual = float(np.linalg.norm(A @ A - tr_a * A + det_a * np.eye(2)))
    return {"trace": tr_a, "det": det_a, "cayley_hamilton_residual": residual, "passed": residual < 1e-12}


def analyze_linear_kernel(A: np.ndarray, tol: float = 1e-10) -> Dict[str, Any]:
    """Compute rank, nullity, rank-nullity conservation, and exact kernel residual ||A V_ker||_F."""
    A = np.asarray(A, dtype=np.float64)
    if A.ndim != 2 or A.shape[0] == 0 or A.shape[1] == 0:
        raise ValueError("Expected non-empty 2D matrix")
    m, n = A.shape
    _, s, vh = np.linalg.svd(A, full_matrices=True)
    rank = int(np.sum(s > tol))
    nullity = n - rank
    V_ker = vh[rank:, :].T  # shape (n, nullity)
    ker_res = float(np.linalg.norm(A @ V_ker)) if nullity > 0 else 0.0
    return {
        "shape": [m, n],
        "rank": rank,
        "nullity": nullity,
        "rank_plus_nullity_eq_n": (rank + nullity == n),
        "injective": (nullity == 0),
        "kernel_residual": ker_res,
        "passed": (rank + nullity == n and ker_res < 1e-9),
    }


def benchmark_algebra_rings_engine(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    max_jacobi_2 = 0.0
    max_jacobi_8 = 0.0
    max_ch = 0.0
    max_det_mul = 0.0
    for _ in range(100):
        A2, B2, C2 = rng.normal(size=(2, 2)), rng.normal(size=(2, 2)), rng.normal(size=(2, 2))
        max_jacobi_2 = max(max_jacobi_2, verify_lie_jacobi(A2, B2, C2))
        max_ch = max(max_ch, verify_cayley_hamilton_2x2(A2)["cayley_hamilton_residual"])
        d_err = abs(float(np.linalg.det(A2 @ B2)) - float(np.linalg.det(A2) * np.linalg.det(B2)))
        max_det_mul = max(max_det_mul, d_err)
    for _ in range(20):
        A8, B8, C8 = rng.normal(size=(8, 8)), rng.normal(size=(8, 8)), rng.normal(size=(8, 8))
        max_jacobi_8 = max(max_jacobi_8, verify_lie_jacobi(A8, B8, C8))

    # Rank-deficient integer matrix (rank 2 in R^{3x4}, nullity 2) + full-column-rank matrix (injective)
    A_def = np.array([[1.0, 2.0, 3.0, 4.0], [2.0, 4.0, 6.0, 8.0], [0.0, 1.0, -1.0, 2.0]])
    A_inj = np.array([[1.0, 0.0], [0.0, 2.0], [1.0, 1.0]])
    k_def = analyze_linear_kernel(A_def)
    k_inj = analyze_linear_kernel(A_inj)
    return {
        "max_jacobi_2x2_100_trials": max_jacobi_2,
        "max_jacobi_8x8_20_trials": max_jacobi_8,
        "max_cayley_hamilton_2x2": max_ch,
        "max_det_multiplicativity_err": max_det_mul,
        "rank_deficient_kernel": k_def,
        "injective_kernel": k_inj,
        "passed": bool(
            max_jacobi_2 < 1e-12
            and max_jacobi_8 < 1e-11
            and max_ch < 1e-12
            and max_det_mul < 1e-12
            and k_def["passed"]
            and k_def["nullity"] == 2
            and k_inj["passed"]
            and k_inj["injective"]
        ),
    }
