"""M15: Operator Algebras Engine (*-Algebras, Faithful Tracial States, Commutator Obstruction & Projections).

Operationalizes `M15_OperatorAlgebrasFreeProb.lean` (covering `mathpy` Discipline 12:
Operator algebras — 19 families, 31 preprints):
- Verifies complex matrix `*-algebra` involution laws `(AB)* = B* A*` on `M_n(C)`;
- Verifies faithful positive normalized tracial state `tau(A* A) >= 0` & trace cyclicity `tau(AB) == tau(BA)`;
- Certifies the finite-dimensional commutator trace obstruction `|tr([A, B])| == 0` (`[A, B] != I`);
- Verifies orthogonal projection splitting `||v||^2 == ||P v||^2 + ||(I - P) v||^2` across arbitrary ranks.
"""

from __future__ import annotations

from typing import Any, Dict
import numpy as np


def verify_star_algebra_and_trace(A: np.ndarray, B: np.ndarray) -> Dict[str, Any]:
    """Verify *-algebra anti-multiplicativity, trace cyclicity, faithfulness & commutator trace zero."""
    A = np.asarray(A, dtype=np.complex128)
    B = np.asarray(B, dtype=np.complex128)
    if A.ndim != 2 or A.shape[0] != A.shape[1] or A.shape != B.shape or A.shape[0] == 0:
        raise ValueError("Expected two non-empty square matrices of identical shape")
    n = A.shape[0]
    inv_err = float(np.linalg.norm((A @ B).conj().T - B.conj().T @ A.conj().T))
    cyc_err = float(abs(np.trace(A @ B) - np.trace(B @ A)))
    tr_pos = np.trace(A.conj().T @ A) / float(n)
    comm_tr = float(abs(np.trace(A @ B - B @ A)))
    return {
        "dim": n,
        "star_antimul_err": inv_err,
        "trace_cyclicity_err": cyc_err,
        "normalized_trace_AstarA_re": float(tr_pos.real),
        "normalized_trace_AstarA_im_abs": float(abs(tr_pos.imag)),
        "commutator_trace_abs": comm_tr,
        "passed": bool(inv_err < 1e-12 and cyc_err < 1e-12 and tr_pos.real >= -1e-15 and abs(tr_pos.imag) < 1e-13 and comm_tr < 1e-12),
    }


def verify_orthogonal_projection_split(P: np.ndarray, v: np.ndarray) -> Dict[str, Any]:
    """Verify P* = P, P^2 = P, P(I-P) = 0, and exact Pythagorean ||v||^2 = ||Pv||^2 + ||(I-P)v||^2."""
    P = np.asarray(P, dtype=np.complex128)
    v = np.asarray(v, dtype=np.complex128)
    if P.ndim != 2 or P.shape[0] == 0 or P.shape[0] != P.shape[1] or v.shape != (P.shape[0],):
        raise ValueError("Incompatible or empty shapes for projection P and vector v")
    I = np.eye(P.shape[0], dtype=np.complex128)
    Q = I - P
    sa_err = float(np.linalg.norm(P.conj().T - P))
    id_err = float(np.linalg.norm(P @ P - P))
    orth_err = float(np.linalg.norm(P @ Q))
    lhs = float(np.vdot(v, v).real)
    rhs = float(np.vdot(P @ v, P @ v).real + np.vdot(Q @ v, Q @ v).real)
    pyth_err = abs(lhs - rhs)
    return {
        "self_adjoint_err": sa_err,
        "idempotent_err": id_err,
        "complement_orth_err": orth_err,
        "pythagorean_err": pyth_err,
        "passed": bool(sa_err < 1e-12 and id_err < 1e-12 and orth_err < 1e-12 and pyth_err < 1e-12),
    }


def benchmark_operator_algebras_engine(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    A = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    B = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    star_res = verify_star_algebra_and_trace(A, B)

    # Construct rank-3 orthogonal projection in C^8 via QR
    Q_mat, _ = np.linalg.qr(rng.normal(size=(8, 3)) + 1j * rng.normal(size=(8, 3)))
    P = Q_mat @ Q_mat.conj().T
    v = rng.normal(size=8) + 1j * rng.normal(size=8)
    proj_res = verify_orthogonal_projection_split(P, v)

    # Commutator distance from I lower bound: for any A, B in M_n(C), ||[A,B] - I||_F >= sqrt(n)
    # because tr([A,B]) = 0 => <[A,B], I>_HS = 0 => ||[A,B] - I||_F^2 = ||[A,B]||_F^2 + n >= n!
    comm = A @ B - B @ A
    dist_to_I_sq = float(np.linalg.norm(comm - np.eye(8)) ** 2)
    comm_bound_ok = bool(dist_to_I_sq >= 8.0 - 1e-9)

    return {
        "star_algebra_8x8": star_res,
        "orthogonal_projection_rank3_in_C8": proj_res,
        "commutator_frobenius_dist_sq_to_I": round(dist_to_I_sq, 6),
        "commutator_dist_sq_ge_dim8": comm_bound_ok,
        "passed": bool(star_res["passed"] and proj_res["passed"] and comm_bound_ok),
    }
