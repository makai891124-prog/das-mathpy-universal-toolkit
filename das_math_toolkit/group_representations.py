"""M13: Group Theory, Normal Kernels, Haar Left-Invariant Averaging & Ulam Rectification Engine.

Operationalizes `M13_GroupTheoryRepresentations.lean` (covering `mathpy` Discipline 08:
Group theory — 14 families, 22 preprints, including Family 251 Dixmier/Ulam stability):
- Verifies exact non-abelian `S_3` group table, sign homomorphism & normal alternating kernel `A_3`;
- Certifies exact finite-group left-invariant Haar averaging `sum_{g in G} f(h*g) == sum_{g in G} f(g)`;
- Executes **Kazhdan / Grove-Karcher finite-group approximate unitary representation rectification** on `S_3`:
  given an epsilon-perturbed almost-homomorphism `rho_tilde : S_3 -> O(2)`, group-convolution Haar averaging
  `avg(g) = (1/|G|) sum_h rho_tilde(g*h) rho_tilde(h)^T` + polar projection quadratically recovers an exact irrep!
"""

from __future__ import annotations

from typing import Any, Dict, List
import numpy as np

# S_3 elements encoded as permutations of (0, 1, 2)
S3_ELEMS = [
    (0, 1, 2),  # id
    (1, 2, 0),  # r1 (3-cycle)
    (2, 0, 1),  # r2 (3-cycle)
    (0, 2, 1),  # s0
    (2, 1, 0),  # s1
    (1, 0, 2),  # s2
]


def s3_compose(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    return (a[b[0]], a[b[1]], a[b[2]])


def s3_sign(p: tuple[int, int, int]) -> int:
    inv = 0
    for i in range(3):
        for j in range(i + 1, 3):
            if p[i] > p[j]:
                inv += 1
    return -1 if (inv % 2) else 1


def s3_standard_2d_irrep() -> Dict[tuple[int, int, int], np.ndarray]:
    """Exact 2D orthogonal irreducible representation of S_3 (symmetries of equilateral triangle)."""
    c = -0.5
    s = np.sqrt(3.0) / 2.0
    R = np.array([[c, -s], [s, c]], dtype=np.float64)
    F = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.float64)
    I = np.eye(2, dtype=np.float64)
    return {
        (0, 1, 2): I,
        (1, 2, 0): R,
        (2, 0, 1): R @ R,
        (0, 2, 1): F,
        (1, 0, 2): R @ F,
        (2, 1, 0): R @ R @ F,
    }


def ulam_rectify_s3_rep(rho_tilde: Dict[tuple[int, int, int], np.ndarray], iters: int = 8) -> Dict[str, Any]:
    """Iteratively rectify an approximate representation of S_3 via Kazhdan/Haar averaging + polar projection."""
    cur = {g: M.copy() for g, M in rho_tilde.items()}

    def defect(rep: Dict[tuple[int, int, int], np.ndarray]) -> float:
        return max(float(np.linalg.norm(rep[s3_compose(a, b)] - rep[a] @ rep[b], ord=2)) for a in S3_ELEMS for b in S3_ELEMS)

    init_def = defect(cur)
    for _ in range(iters):
        nxt = {}
        for g in S3_ELEMS:
            # Exact finite-group Haar average: (1/|G|) sum_h cur(g*h) cur(h)^T
            avg = sum(cur[s3_compose(g, h)] @ cur[h].T for h in S3_ELEMS) / len(S3_ELEMS)
            U, _, Vt = np.linalg.svd(avg)
            nxt[g] = U @ Vt
        cur = nxt
    final_def = defect(cur)
    return {
        "initial_homomorphism_defect": round(init_def, 8),
        "rectified_homomorphism_defect": final_def,
        "defect_reduction_ratio_x": round(init_def / max(final_def, 1e-16), 2) if init_def > 0.0 else 1.0,
        "passed": (final_def < 1e-12),
    }


def benchmark_group_representations_engine(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)

    # 1. Verify S_3 sign homomorphism & normal kernel A_3
    sign_hom_ok = all(s3_sign(s3_compose(a, b)) == s3_sign(a) * s3_sign(b) for a in S3_ELEMS for b in S3_ELEMS)
    a3 = [g for g in S3_ELEMS if s3_sign(g) == 1]
    non_abelian = s3_compose(S3_ELEMS[3], S3_ELEMS[4]) != s3_compose(S3_ELEMS[4], S3_ELEMS[3])

    # 2. Exact Haar left-invariance check over S_3
    f_vals = {g: float(rng.normal()) for g in S3_ELEMS}
    base_sum = sum(f_vals.values())
    max_haar_err = max(abs(sum(f_vals[s3_compose(h, g)] for g in S3_ELEMS) - base_sum) for h in S3_ELEMS)

    # 3. Ulam approximate-representation rectification (Family 251)
    exact_rep = s3_standard_2d_irrep()
    noisy_rep = {}
    for g, M in exact_rep.items():
        pert = M + 0.05 * rng.normal(size=(2, 2))
        U, _, Vt = np.linalg.svd(pert)
        noisy_rep[g] = U @ Vt
    ulam_res = ulam_rectify_s3_rep(noisy_rep)

    return {
        "s3_order": len(S3_ELEMS),
        "a3_kernel_order": len(a3),
        "s3_non_abelian": non_abelian,
        "sign_homomorphism_exact": sign_hom_ok,
        "max_haar_left_invariance_err": max_haar_err,
        "ulam_s3_rectification": ulam_res,
        "passed": bool(
            sign_hom_ok
            and len(a3) == 3
            and non_abelian
            and max_haar_err < 1e-14
            and ulam_res["passed"]
            and ulam_res["initial_homomorphism_defect"] > 1e-3
        ),
    }
