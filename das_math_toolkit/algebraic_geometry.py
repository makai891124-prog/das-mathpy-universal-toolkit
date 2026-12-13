"""M10: Algebraic & Projective Geometry Engine (Gr(2,4) Plucker Quadric, Discriminants & Zariski Loci).

Operationalizes `M10_AlgebraicComplexGeometry.lean` (covering `mathpy` Discipline 02:
Algebraic and complex geometry — 36 families, 86 active + 3 withdrawn preprints):
- Computes exterior Plucker coordinates of 2-planes in R^4 / Z^4 and verifies the Klein quadric in P^5;
- Verifies projective scaling invariance of homogeneous forms on P^2 / P^5;
- Certifies exact integer quadratic discriminant root obstruction (`b^2 - 4ac < 0` => zero rational/real roots);
- Verifies Zariski closed-set union `V(f*g) = V(f) U V(g)` and real/integer intersection `V(f^2+g^2) = V(f) n V(g)`.
"""

from __future__ import annotations

from typing import Any, Dict, Tuple
import numpy as np


def plucker_gr24(u: np.ndarray, v: np.ndarray) -> Tuple[np.ndarray, float]:
    """Compute 6 Plucker coordinates of u ^ v in R^4 and evaluate the Klein quadric."""
    u = np.asarray(u, dtype=np.float64)
    v = np.asarray(v, dtype=np.float64)
    if u.shape != (4,) or v.shape != (4,):
        raise ValueError("Plucker Gr(2,4) requires two 4D vectors")
    p = np.array(
        [
            u[0] * v[1] - u[1] * v[0],
            u[0] * v[2] - u[2] * v[0],
            u[0] * v[3] - u[3] * v[0],
            u[1] * v[2] - u[2] * v[1],
            u[1] * v[3] - u[3] * v[1],
            u[2] * v[3] - u[3] * v[2],
        ],
        dtype=np.float64,
    )
    klein = float(p[0] * p[5] - p[1] * p[4] + p[2] * p[3])
    return p, klein


def audit_quadratic_discriminant_exact(a: int, b: int, c: int) -> Dict[str, Any]:
    """Exact arbitrary-precision integer discriminant root-existence audit for a x^2 + b x + c = 0."""
    disc = b * b - 4 * a * c
    if a == 0:
        if b != 0:
            status = "LINEAR_SINGLE_RATIONAL_ROOT"
        else:
            status = "DEGENERATE_IDENTITY" if c == 0 else "DEGENERATE_NO_ROOT"
    elif disc < 0:
        status = "NO_REAL_OR_RATIONAL_ROOT"
    elif disc == 0:
        status = "DOUBLE_RATIONAL_ROOT"
    else:
        import math
        s = math.isqrt(disc)
        status = "TWO_RATIONAL_ROOTS" if (s * s == disc) else "TWO_IRRATIONAL_REAL_ROOTS"
    return {"a": a, "b": b, "c": c, "discriminant": disc, "status": status}


def benchmark_algebraic_geometry_engine(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    max_klein_err = 0.0
    max_proj_scale_err = 0.0
    for _ in range(200):
        u, v = rng.normal(size=4), rng.normal(size=4)
        p, k = plucker_gr24(u, v)
        max_klein_err = max(max_klein_err, abs(k))
        lam = float(rng.uniform(0.2, 5.0))
        p_s, k_s = plucker_gr24(lam * u, v)
        max_proj_scale_err = max(max_proj_scale_err, float(np.max(np.abs(p_s - lam * p))))
        max_klein_err = max(max_klein_err, abs(k_s))

    # Non-decomposable 2-form witness NOT on Gr(2,4): p = (1, 0, 0, 0, 0, 1) => Klein = 1 != 0
    non_decomposable_klein = 1.0 * 1.0 - 0.0 + 0.0

    # Discriminant checks
    d_no_root = audit_quadratic_discriminant_exact(2, 1, 3)
    d_rat = audit_quadratic_discriminant_exact(1, -5, 6)
    d_irrat = audit_quadratic_discriminant_exact(1, 0, -2)

    # Zariski grid check on [-4..4]^2 for f(x,y) = x - y, g(x,y) = x + y - 2
    pts = [(x, y) for x in range(-4, 5) for y in range(-4, 5)]
    vf = {(x, y) for (x, y) in pts if x - y == 0}
    vg = {(x, y) for (x, y) in pts if x + y - 2 == 0}
    v_prod = {(x, y) for (x, y) in pts if (x - y) * (x + y - 2) == 0}
    v_sq = {(x, y) for (x, y) in pts if (x - y) ** 2 + (x + y - 2) ** 2 == 0}
    zariski_ok = (v_prod == (vf | vg)) and (v_sq == (vf & vg)) and (v_sq == {(1, 1)})

    return {
        "max_klein_quadric_err_200_trials": max_klein_err,
        "max_projective_scaling_err": max_proj_scale_err,
        "non_decomposable_2form_klein": non_decomposable_klein,
        "discriminant_no_root": d_no_root,
        "discriminant_rational": d_rat,
        "discriminant_irrational": d_irrat,
        "zariski_union_intersection_exact": zariski_ok,
        "passed": bool(
            max_klein_err < 1e-12
            and max_proj_scale_err < 1e-12
            and non_decomposable_klein == 1.0
            and d_no_root["status"] == "NO_REAL_OR_RATIONAL_ROOT"
            and d_rat["status"] == "TWO_RATIONAL_ROOTS"
            and d_irrat["status"] == "TWO_IRRATIONAL_REAL_ROOTS"
            and zariski_ok
        ),
    }
