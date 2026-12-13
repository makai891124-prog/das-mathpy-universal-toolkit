"""M04: Certified Primal-Dual Linear Programming & Farkas Infeasibility Verification Engine.

Operationalizes `M04_ConvexDualityPolytope.lean` (fusing `mathpy` Families 095, 102, 380 + DAS planner):
- Solves linear programs `max c^T x s.t. A x <= b, x >= 0` using `scipy.optimize.linprog` (HiGHS);
- Independently verifies primal-dual optimality certificates (`|c^T x* - b^T y*| <= tol`, primal & dual feasibility)
  matching `M04.primal_dual_zero_gap_optimal` using unrounded full-precision float64 vectors;
- Independently verifies **scale-invariant Farkas infeasibility certificates** (`y >= 0, A^T y >= 0, b^T y = -1`)
  matching `M04.farkas_certificate_refutes_feasibility` — giving zero-hallucination `INFEASIBLE` proofs;
- Retries with `presolve=False` if HiGHS presolve reports status=2 without a valid Farkas certificate.
"""

from __future__ import annotations

from typing import Any, Dict
import numpy as np
from scipy.optimize import linprog


def _clean_float_list(arr: np.ndarray) -> list[float]:
    return [0.0 if abs(float(v)) == 0.0 else float(v) for v in arr]


def _build_farkas_certificate(A: np.ndarray, b: np.ndarray, tol: float) -> Dict[str, Any] | None:
    """Solve scale-invariant Farkas LP using normalized (A/||A||, b/||b||), then verify on original (A, b)."""
    m, n = A.shape
    a_scale = float(np.max(np.abs(A))) if A.size else 1.0
    b_scale = float(np.max(np.abs(b))) if b.size else 1.0
    if b_scale == 0.0:
        return None
    A_norm = A / (a_scale if a_scale > 0.0 else 1.0)
    b_norm = b / b_scale

    farkas_res = linprog(
        c=np.ones(m, dtype=np.float64),
        A_ub=-A_norm.T,
        b_ub=np.zeros(n, dtype=np.float64),
        A_eq=b_norm.reshape(1, m),
        b_eq=np.array([-1.0], dtype=np.float64),
        bounds=(0.0, None),
        method="highs",
    )
    if not farkas_res.success or farkas_res.x is None:
        return None
    y = np.asarray(farkas_res.x, dtype=np.float64)
    y_min = float(np.min(y))
    aty_min = float(np.min(A.T @ y))
    by_val = float(b @ y)
    y_l1 = max(1e-30, float(np.sum(np.abs(y))))
    a_tol_scale = max(1e-30, a_scale * y_l1)
    certified = (
        y_min >= -tol * max(1.0, float(np.max(np.abs(y))))
        and aty_min >= -tol * a_tol_scale
        and by_val < -0.5 * b_scale
    )
    return {
        "status": "INFEASIBLE_FARKAS_CERTIFIED" if certified else "INFEASIBLE_UNCERTIFIED",
        "farkas_y": _clean_float_list(y),
        "min_AT_y": aty_min,
        "b_dot_y": by_val,
        "certified": certified,
    }


def solve_and_certify_lp(
    A: np.ndarray,
    b: np.ndarray,
    c: np.ndarray,
    tol: float = 1e-7,
) -> Dict[str, Any]:
    """Solve `max c^T x s.t. A x <= b, x >= 0` and return an independently verified primal-dual or Farkas certificate."""
    A = np.asarray(A, dtype=np.float64)
    b = np.asarray(b, dtype=np.float64)
    c = np.asarray(c, dtype=np.float64)

    res = linprog(c=-c, A_ub=A, b_ub=b, bounds=(0.0, None), method="highs")

    def _certify_optimal(opt_res) -> Dict[str, Any]:
        x = np.asarray(opt_res.x, dtype=np.float64)
        y = -np.asarray(opt_res.ineqlin.marginals, dtype=np.float64)
        y = np.maximum(y, 0.0)

        primal_viol = float(max(0.0, float(np.max(A @ x - b)), float(np.max(-x))))
        dual_viol = float(max(0.0, float(np.max(c - A.T @ y)), float(np.max(-y))))
        primal_obj = float(c @ x)
        dual_obj = float(b @ y)
        duality_gap = abs(primal_obj - dual_obj)
        obj_scale = max(1.0, abs(primal_obj), abs(dual_obj))
        certified = (
            primal_viol <= tol * max(1.0, float(np.max(np.abs(b))))
            and dual_viol <= tol * max(1.0, float(np.max(np.abs(c))))
            and duality_gap <= tol * obj_scale
        )
        return {
            "status": "OPTIMAL_CERTIFIED" if certified else "OPTIMAL_UNVERIFIED",
            "primal_x": _clean_float_list(x),
            "dual_y": _clean_float_list(y),
            "primal_obj": primal_obj,
            "dual_obj": dual_obj,
            "duality_gap": duality_gap,
            "primal_violation": primal_viol,
            "dual_violation": dual_viol,
            "certified": certified,
        }

    if res.success:
        return _certify_optimal(res)

    if res.status == 3:
        return {"status": "UNBOUNDED", "message": res.message, "certified": False}

    # Try scale-invariant Farkas certificate (b^T y = -1)
    farkas = _build_farkas_certificate(A, b, tol)
    if farkas is not None and farkas["certified"]:
        return farkas

    # Fallback: HiGHS presolve can occasionally misclassify feasible-unbounded LPs as status=2
    if res.status == 2:
        res_np = linprog(
            c=-c,
            A_ub=A,
            b_ub=b,
            bounds=(0.0, None),
            method="highs",
            options={"presolve": False},
        )
        if res_np.success:
            return _certify_optimal(res_np)
        if res_np.status == 3:
            return {"status": "UNBOUNDED", "message": res_np.message, "certified": False}

    if farkas is not None:
        return farkas
    return {"status": f"SOLVER_{res.status}", "message": res.message, "certified": False}


def benchmark_convex_duality_engine() -> Dict[str, Any]:
    # 1. Feasible resource-allocation LP (e.g., local GPU/CPU agent budget allocation)
    A_feas = np.array([[2.0, 1.0, 3.0], [1.0, 3.0, 1.0], [1.0, 1.0, 1.0]])
    b_feas = np.array([100.0, 90.0, 50.0])
    c_feas = np.array([5.0, 4.0, 6.0])
    cert_opt = solve_and_certify_lp(A_feas, b_feas, c_feas)

    # 2. Infeasible planning LP: x1 + x2 <= 20 and -x1 - x2 <= -30 (i.e. x1 + x2 >= 30)
    A_inf = np.array([[1.0, 1.0], [-1.0, -1.0]])
    b_inf = np.array([20.0, -30.0])
    c_inf = np.array([1.0, 1.0])
    cert_inf = solve_and_certify_lp(A_inf, b_inf, c_inf)

    return {
        "feasible_lp_certificate": cert_opt,
        "infeasible_farkas_certificate": cert_inf,
        "passed": bool(
            cert_opt["certified"]
            and cert_inf["certified"]
            and cert_inf["status"] == "INFEASIBLE_FARKAS_CERTIFIED"
        ),
    }
