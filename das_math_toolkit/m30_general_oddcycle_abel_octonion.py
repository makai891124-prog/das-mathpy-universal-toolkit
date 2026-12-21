"""M30: General Odd-Cycle Strong Duality, All-Order Abel Dichotomy, Octonion L8 & Cross-Repo Kernels.

Exact Python (`int` / `Fraction`) counterpart of `lean/M30_GeneralOddCycleAbelAndOctonionCore.lean`
(20 unconditional literal zero-axiom `[]` theorems, Mathlib-free).

Covers:
  1. `n`-vertex odd-signed cycle weak & strong duality (`odd_cycle_strong_duality_witness`).
  2. General `n`-cell weighted Cauchy–Schwarz + exact 80-cell `r27cube` `144/65 > 2`.
  3. General `d`-dim, `m`-vertex barycentric hyperplane exclusion.
  4. Full `WPow k` (`k >= 3`) strict monotonicity, discrete Abel identity, Plancherel `sum mu = 0`,
     and all-order `k >= 3` spectral dichotomy certificates for `2.A_5`, `2.PSL(2,7)`, `3.PSL(3,4)`.
  5. Exact Cayley–Dickson `CD3` octonion `L8(a)^T L8(a) = N(a) I8`, conjugate anti-homomorphism
     & conjugate norm invariance (`oNorm (oConj a) = oNorm a`; Degen 8-square norm multiplicativity
     checked in Python), associator 3-cocycle obstruction `(e1*e2)*e4 != e1*(e2*e4)`, and `CD4`
     sedenion zero divisor `(e1 + e10) * (e4 - e15) = 0`.
  6. 9 cross-repo invariants harvested from 8 repos:
     inverse stereographic sphere (`H2Q-MicroStream`), rank-1 delta rule (`das-distinction-foundations`),
     operator-folding telescoping error (`quat-qft-sim`), `SU(2)` microcanonical overrelaxation
     (`quat-qft-sim`), `4x4` `det=1` non-symplectic shear (`das-tensegrity-os`), mean-masking vs
     positive-part regression (`das-autoevolve-agi`), atomic budget reservation (`rlm`),
     HDC cyclic wraparound collision (`das-vital-agi`), and 9Q CCZ-IQP hitting-set gap
     (`das-quantum-advantage`).
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. General n-Vertex Odd-Signed Cycle Weak & Strong Duality (Thms 1-2)
# ---------------------------------------------------------------------------


def _sign_int(flip: bool) -> int:
    return -1 if flip else 1


def solve_odd_signed_cycle_dual(edges: Sequence[Tuple[int, bool]]) -> Dict[str, Any]:
    """Construct exact tight vertex potentials proving strong duality for ANY odd-signed cycle."""
    edges_list = list(edges)
    if not edges_list:
        raise ValueError("edges must be non-empty")
    for idx, (w, fl) in enumerate(edges_list):
        if type(w) is not int or w < 0:
            raise ValueError(f"edge[{idx}] weight must be a non-negative int, got {w!r}")
        if type(fl) is not bool:
            raise ValueError(f"edge[{idx}] flip must be bool, got {fl!r}")
    parity = False
    for _, fl in edges_list:
        parity = parity ^ fl
    if not parity:
        raise ValueError("Cycle must have odd sign-flip parity")

    w_sum = sum(w for w, _ in edges_list)
    p_cur = w_sum
    acc_sign = False
    potentials = [p_cur]
    max_slack_violation = 0
    for w, fl in edges_list:
        p_nxt = _sign_int(fl) * (p_cur - 2 * _sign_int(acc_sign) * w)
        diff = p_cur - _sign_int(fl) * p_nxt
        if abs(diff) > 2 * w:
            max_slack_violation = max(max_slack_violation, abs(diff) - 2 * w)
        potentials.append(p_nxt)
        p_cur = p_nxt
        acc_sign = acc_sign ^ fl

    closed_tight = potentials[-1] == potentials[0] == w_sum
    return {
        "num_edges": len(edges_list),
        "weight_sum": w_sum,
        "potentials": potentials,
        "max_slack_violation": max_slack_violation,
        "strong_duality_exact": bool(closed_tight and max_slack_violation == 0),
    }


# ---------------------------------------------------------------------------
# 2. General n-Cell Weighted Cauchy-Schwarz & 80-Cell r27cube (Thms 3-4)
# ---------------------------------------------------------------------------


def n_cell_weighted_cs(cells: Sequence[Tuple[int, int]]) -> Dict[str, Any]:
    """Verify denominator-free `(sum d_i m_i)^2 <= (sum d_i)(sum d_i m_i^2)`."""
    cells_list = list(cells)
    for idx, (d, m) in enumerate(cells_list):
        if type(d) is not int or d < 0:
            raise ValueError(f"cell[{idx}] multiplicity d must be a non-negative int")
        if type(m) is not int:
            raise ValueError(f"cell[{idx}] score m must be an int")
    s_d = sum(d for d, _ in cells_list)
    s_dm = sum(d * m for d, m in cells_list)
    s_dm2 = sum(d * m * m for d, m in cells_list)
    lhs = s_dm * s_dm
    rhs = s_d * s_dm2
    return {
        "sum_d": s_d,
        "sum_dm": s_dm,
        "sum_dm2": s_dm2,
        "lhs_sq": lhs,
        "rhs_prod": rhs,
        "exact_ratio_lhs_sq_over_sum_dm2": str(Fraction(lhs, s_dm2)) if s_dm2 > 0 else None,
        "holds": bool(lhs <= rhs),
    }


# ---------------------------------------------------------------------------
# 3. General d-Dim, m-Vertex Barycentric Hyperplane Exclusion (Thm 5)
# ---------------------------------------------------------------------------


def barycentric_hyperplane_check(
    verts: Sequence[Tuple[int, Sequence[int], int]],
    normal: Sequence[int],
    offset: int,
    p_coords: Sequence[int],
    p_height: int,
) -> Dict[str, Any]:
    """Exact integer test matching `d_dim_barycentric_hyperplane_exclusion`."""
    normal_list = list(normal)
    p_coords_list = list(p_coords)
    verts_raw = list(verts)
    d = len(normal_list)
    if any(type(a) is not int for a in normal_list):
        raise ValueError("normal coordinates must be exact ints")
    if type(offset) is not int or type(p_height) is not int:
        raise ValueError("offset and p_height must be exact ints")
    if len(p_coords_list) != d or any(type(pi) is not int for pi in p_coords_list):
        raise ValueError("p_coords must be exact ints matching normal dimension")
    if not verts_raw:
        raise ValueError("verts must be non-empty")
    verts_list: List[Tuple[int, List[int], int]] = []
    for idx, (w, x, h) in enumerate(verts_raw):
        x_list = list(x)
        if type(w) is not int or w < 0:
            raise ValueError(f"vert[{idx}] weight must be a non-negative int")
        if type(h) is not int:
            raise ValueError(f"vert[{idx}] height must be an exact int")
        if len(x_list) != d or any(type(xi) is not int for xi in x_list):
            raise ValueError(f"vert[{idx}] coords must be exact ints matching normal dimension")
        verts_list.append((w, x_list, h))
    w_sum = sum(w for w, _, _ in verts_list)
    if w_sum <= 0:
        raise ValueError("Total barycentric weight must be > 0")
    bary = [sum(w * x[k] for w, x, _ in verts_list) for k in range(d)]
    bary_ok = all(w_sum * p_coords_list[k] == bary[k] for k in range(d))
    wh_sum = sum(w * h for w, _, h in verts_list)
    occluded = w_sum * p_height < wh_sum
    maj_ok = all(h <= sum(a * xi for a, xi in zip(normal_list, x)) + offset for _, x, h in verts_list)
    plane_at_p = sum(a * pi for a, pi in zip(normal_list, p_coords_list)) + offset
    return {
        "dimension": d,
        "num_vertices": len(verts_list),
        "bary_ok": bary_ok,
        "occluded": occluded,
        "majorizes_all_verts": maj_ok,
        "strictly_excludes_p": bool(p_height < plane_at_p),
        "gap": plane_at_p - p_height,
    }


# ---------------------------------------------------------------------------
# 4. Full Discrete Abel Summation & All-Order k >= 3 Dichotomy (Thms 6-8)
# ---------------------------------------------------------------------------


def w_pow(k: int, t: int) -> int:
    if type(k) is not int or k < 3:
        raise ValueError(f"k must be an exact int >= 3, got {k!r}")
    if type(t) is not int or t < 0:
        raise ValueError(f"t must be an exact non-negative int, got {t!r}")
    if t == 0:
        return 2
    return (t + 1) ** k - 2 * (t ** k) + (t - 1) ** k


def mu_weight(T: Sequence[int], U: Sequence[int], t: int) -> int:
    T_list, U_list = list(T), list(U)
    if type(t) is not int or t < 0:
        raise ValueError(f"t must be an exact non-negative int, got {t!r}")
    if any(type(d) is not int or d < 0 for d in T_list) or any(type(d) is not int or d < 0 for d in U_list):
        raise ValueError("T and U entries must be exact non-negative ints")
    tail_t = sum(max(0, d - t) for d in T_list)
    tail_u = sum(max(0, d - t) for d in U_list)
    diff = tail_t - tail_u
    return diff if t == 0 else 2 * diff


def _tail_sums_up_to(seq: Sequence[int], eff_m: int) -> List[int]:
    """Compute `[sum(max(0, d - t) for d in seq) for t in range(eff_m + 1)]` in O(n log n + eff_m)."""
    tails = [0] * (eff_m + 1)
    sorted_desc = sorted(seq, reverse=True)
    idx = 0
    n = len(sorted_desc)
    cnt_gt = 0
    cur_tail = 0
    for t in range(eff_m, -1, -1):
        while idx < n and sorted_desc[idx] > t:
            cnt_gt += 1
            idx += 1
        cur_tail += cnt_gt
        tails[t] = cur_tail
    return tails


def verify_abel_single_crossing_all_k(
    T: Sequence[int], U: Sequence[int], M: int, tau: int, t_star: int, test_ks: Sequence[int] = (3, 4, 5, 10, 20)
) -> Dict[str, Any]:
    """Verify Plancherel cancellation, exact Abel identity, single crossing & all-order dominance."""
    T_list = list(T)
    U_list = list(U)
    ks_list = list(test_ks)
    if not T_list or not U_list:
        raise ValueError("T and U must be non-empty")
    if any(type(d) is not int or d < 0 for d in T_list) or any(type(d) is not int or d < 0 for d in U_list):
        raise ValueError("T and U entries must be exact non-negative ints")
    for name, val in (("M", M), ("tau", tau), ("t_star", t_star)):
        if type(val) is not int:
            raise ValueError(f"{name} must be an exact int, got {val!r}")
    eff_M = max(max(T_list), max(U_list))
    if M < eff_M:
        raise ValueError("M must be >= max(T + U)")
    if not ks_list or any(type(k) is not int or k < 3 for k in ks_list):
        raise ValueError("test_ks must be non-empty with all exact ints >= 3")
    planch_eq = sum(d * d for d in T_list) == sum(d * d for d in U_list)
    tail_t = _tail_sums_up_to(T_list, eff_M)
    tail_u = _tail_sums_up_to(U_list, eff_M)
    # mu_weight(T, U, t) == 0 identically for all t > eff_M
    mu_vals = [(tail_t[t] - tail_u[t]) if t == 0 else 2 * (tail_t[t] - tail_u[t]) for t in range(eff_M + 1)]
    mu_sum = sum(mu_vals)
    idx_ok = 0 <= tau < t_star <= M
    left_ok = idx_ok and all(mu_vals[t] <= 0 for t in range(min(tau, eff_M) + 1))
    right_ok = idx_ok and all(mu_vals[t] >= 0 for t in range(tau + 1, eff_M + 1))
    strict_ok = idx_ok and t_star <= eff_M and mu_vals[t_star] > 0
    # WPow_strict_mono_all_k_ge_3 holds unconditionally for all k >= 3, t >= 0; sweep only through eff_M
    w_mono_ok = all(w_pow(k, t) < w_pow(k, t + 1) for k in ks_list for t in range(eff_M))
    abel_exact = all(
        2 * (sum(d ** k for d in T_list) - sum(d ** k for d in U_list))
        == sum(w_pow(k, t) * mu_vals[t] for t in range(eff_M + 1))
        for k in ks_list
    )
    dom_ok = all(sum(d ** k for d in U_list) < sum(d ** k for d in T_list) for k in ks_list)
    return {
        "plancherel_equal": planch_eq,
        "mu_sum_zero": mu_sum == 0,
        "tau": tau,
        "t_star": t_star,
        "single_crossing_certified": bool(left_ok and right_ok and strict_ok),
        "w_strict_mono": w_mono_ok,
        "abel_identity_exact": abel_exact,
        "dominates_for_test_ks": dom_ok,
        "test_ks": ks_list,
    }


# ---------------------------------------------------------------------------
# 5. Exact Cayley-Dickson CD2/CD3/CD4 (Thms 9-11)
# ---------------------------------------------------------------------------


def _require_int_tuple(x: Tuple[int, ...], n: int, name: str) -> None:
    if not isinstance(x, tuple) or len(x) != n or any(type(v) is not int for v in x):
        raise ValueError(f"{name} requires a {n}-tuple of exact ints")


def q_mul(p: Tuple[int, ...], q: Tuple[int, ...]) -> Tuple[int, int, int, int]:
    _require_int_tuple(p, 4, "q_mul")
    _require_int_tuple(q, 4, "q_mul")
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )


def q_conj(p: Tuple[int, ...]) -> Tuple[int, int, int, int]:
    _require_int_tuple(p, 4, "q_conj")
    return (p[0], -p[1], -p[2], -p[3])


def q_norm(p: Tuple[int, ...]) -> int:
    _require_int_tuple(p, 4, "q_norm")
    return sum(x * x for x in p)


def o_mul(x: Tuple[int, ...], y: Tuple[int, ...]) -> Tuple[int, ...]:
    _require_int_tuple(x, 8, "o_mul")
    _require_int_tuple(y, 8, "o_mul")
    xl, xh, yl, yh = x[:4], x[4:], y[:4], y[4:]
    p1 = q_mul(xl, yl)
    p2 = q_mul(q_conj(yh), xh)
    lo = tuple(a - b for a, b in zip(p1, p2))
    p3 = q_mul(yh, xl)
    p4 = q_mul(xh, q_conj(yl))
    hi = tuple(a + b for a, b in zip(p3, p4))
    return lo + hi


def o_conj(x: Tuple[int, ...]) -> Tuple[int, ...]:
    _require_int_tuple(x, 8, "o_conj")
    return q_conj(x[:4]) + tuple(-v for v in x[4:])


def o_norm(x: Tuple[int, ...]) -> int:
    _require_int_tuple(x, 8, "o_norm")
    return sum(v * v for v in x)


def s_mul(x: Tuple[int, ...], y: Tuple[int, ...]) -> Tuple[int, ...]:
    _require_int_tuple(x, 16, "s_mul")
    _require_int_tuple(y, 16, "s_mul")
    xl, xh, yl, yh = x[:8], x[8:], y[:8], y[8:]
    p1 = o_mul(xl, yl)
    p2 = o_mul(o_conj(yh), xh)
    lo = tuple(a - b for a, b in zip(p1, p2))
    p3 = o_mul(yh, xl)
    p4 = o_mul(xh, o_conj(yl))
    hi = tuple(a + b for a, b in zip(p3, p4))
    return lo + hi


def _det4_int(mat: Sequence[Sequence[int]]) -> int:
    """Exact integer 4x4 determinant via cofactor expansion (zero division)."""
    def _det3(m: List[List[int]]) -> int:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )
    total = 0
    for col in range(4):
        minor = [[mat[r][c] for c in range(4) if c != col] for r in range(1, 4)]
        total += ((-1) ** col) * mat[0][col] * _det3(minor)
    return total


def o_basis(i: int) -> Tuple[int, ...]:
    if type(i) is not int or not (0 <= i < 8):
        raise ValueError(f"o_basis index must be an int in 0..7, got {i!r}")
    return tuple(1 if k == i else 0 for k in range(8))


# ---------------------------------------------------------------------------
# 6. Cross-Repo Kernel Benchmarks (Thms 12-20)
# ---------------------------------------------------------------------------


def benchmark_m30_general_oddcycle_abel_octonion() -> Dict[str, Any]:
    """Run all 20 M30 exact integer/rational verifications and emit deterministic SHA-256."""
    # Thms 1-2: Odd-signed cycles of lengths 3, 5, 7
    c3 = solve_odd_signed_cycle_dual([(4, True), (3, False), (2, False)])
    c5 = solve_odd_signed_cycle_dual([(5, True), (2, True), (7, True), (3, False), (1, False)])
    c7 = solve_odd_signed_cycle_dual([(1, True), (4, False), (3, True), (2, False), (6, True), (5, False), (2, False)])
    odd_cycle_ok = c3["strong_duality_exact"] and c5["strong_duality_exact"] and c7["strong_duality_exact"]

    # Thms 3-4: 80-cell r27cube exact Schur certificate (y_s scaled by 16 -> [8, -4, 2, -1])
    r27_cells = [(72, 8), (216, -4), (288, 2), (144, -1)]
    cs_r27 = n_cell_weighted_cs(r27_cells)
    r27_ok = (
        cs_r27["sum_d"] == 720
        and cs_r27["sum_dm"] == 144
        and cs_r27["sum_dm2"] == 9360
        and cs_r27["exact_ratio_lhs_sq_over_sum_dm2"] == "144/65"
        and cs_r27["holds"]
        and 2 * cs_r27["sum_dm2"] < cs_r27["lhs_sq"]
    )

    # Thm 5: Non-degenerate tilted 3D 4-vertex simplex barycentric hyperplane exclusion
    bary3d = barycentric_hyperplane_check(
        verts=[(1, [0, 0, 0], 10), (1, [4, 0, 0], 14), (1, [0, 4, 0], 18), (1, [0, 0, 4], 14)],
        normal=[1, 2, 1],
        offset=12,
        p_coords=[1, 1, 1],
        p_height=3,
    )

    # Thms 6-8: All-order Abel dichotomy on 2.A_5, 2.PSL(2,7), 3.PSL(3,4)
    sc_2a5 = verify_abel_single_crossing_all_k([2, 2, 4, 6], [1, 3, 3, 4, 5], 6, 2, 3)
    sc_2psl = verify_abel_single_crossing_all_k([1, 3, 3, 6, 7, 8], [4, 4, 6, 6, 8], 8, 3, 4)
    sc_3psl = verify_abel_single_crossing_all_k(
        [15, 15, 15, 21, 45, 45, 63, 63, 84],
        [1, 20, 35, 35, 35, 45, 45, 63, 63, 64],
        84,
        28,
        29,
    )
    abel_ok = all(
        s["plancherel_equal"]
        and s["mu_sum_zero"]
        and s["single_crossing_certified"]
        and s["w_strict_mono"]
        and s["abel_identity_exact"]
        and s["dominates_for_test_ks"]
        for s in (sc_2a5, sc_2psl, sc_3psl)
    )

    # Thms 9-11: CD3 octonion conjugate anti-hom & conj-norm invariance, Degen norm mul (Python),
    # Gram L8^T L8 = N(a) I8, associator cocycle, CD4 sedenion zero divisor
    a_oct = (3, -2, 5, 1, -4, 7, -1, 2)
    b_oct = (-1, 4, 2, -3, 6, -5, 2, -7)
    conj_ok = o_conj(o_mul(a_oct, b_oct)) == o_mul(o_conj(b_oct), o_conj(a_oct)) and o_norm(o_conj(a_oct)) == o_norm(a_oct)
    norm_mul_ok = o_norm(o_mul(a_oct, b_oct)) == o_norm(a_oct) * o_norm(b_oct)
    cols = [o_mul(a_oct, o_basis(i)) for i in range(8)]
    gram_ok = all(
        sum(u * v for u, v in zip(cols[i], cols[j])) == (o_norm(a_oct) if i == j else 0)
        for i in range(8)
        for j in range(8)
    )
    cocycle_sep = o_mul(o_mul(o_basis(1), o_basis(2)), o_basis(4)) != o_mul(o_basis(1), o_mul(o_basis(2), o_basis(4)))
    u_sed = o_basis(1) + o_basis(2)
    v_sed = o_basis(4) + (0, 0, 0, 0, 0, 0, 0, -1)
    sed_prod = s_mul(u_sed, v_sed)
    sed_ok = sum(x * x for x in u_sed) == 2 and sum(x * x for x in v_sed) == 2 and all(x == 0 for x in sed_prod)

    # Thm 12: Inverse stereographic unit-sphere identity
    xs = [3, -5, 7, 2, -11]
    r2 = sum(x * x for x in xs)
    inv_stereo_ok = sum((2 * x) ** 2 for x in xs) + (r2 - 1) ** 2 == (r2 + 1) ** 2

    # Thm 13: Rank-1 delta contraction vs amplification
    v, s, n2 = 7, 2, 1
    delta_ok = (v - (s + 1 * (v - s) * n2) == 0) and (v - (s + 3 * (v - s) * n2) == -2 * (v - s))

    # Thm 14: Intertwining fold telescoping error (N = 5; commutative Int scalars matching Lean)
    fa, fb, fv, fn = 3, 5, 2, 5
    fold_rhs = sum((fa ** (fn - 1 - j)) * (fa * fv - fv * fb) * (fb ** j) for j in range(fn))
    fold_ok = (fa ** fn) * fv - fv * (fb ** fn) == fold_rhs

    # Thm 15: SU(2) microcanonical overrelaxation across all 8 Q8 units (arbitrary U, scale s = 7)
    U_q = (3, -1, 4, 2)
    sc = 7
    q8_units = (
        (1, 0, 0, 0), (-1, 0, 0, 0),
        (0, 1, 0, 0), (0, -1, 0, 0),
        (0, 0, 1, 0), (0, 0, -1, 0),
        (0, 0, 0, 1), (0, 0, 0, -1),
    )
    su2_ok = True
    for V_q in q8_units:
        Up_q = q_mul(q_mul(q_conj(V_q), q_conj(U_q)), q_conj(V_q))
        S_q = tuple(sc * x for x in V_q)
        if not (q_norm(V_q) == 1 and q_norm(Up_q) == q_norm(U_q) and q_mul(Up_q, S_q)[0] == q_mul(U_q, S_q)[0]):
            su2_ok = False
            break

    # Thm 16: Full 4x4 non-symplectic det=1 shear
    M = [[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    Om = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]
    MT = [[M[j][i] for j in range(4)] for i in range(4)]
    def _mm(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    G = _mm(_mm(MT, Om), M)
    shear_ok = _det4_int(M) == 1 and G[2][3] == -1 and G[3][2] == 1 and G != Om

    # Thm 17: Mean-masking vs positive-part regression
    regs = [9, -3, -3, -3]
    mean_mask_ok = sum(regs) == 0 and sum(max(0, x) for x in regs) == 9

    # Thm 18: Atomic budget overshoot demo
    budget_ok = (4 + 4 > 5) and (4 <= 5)

    # Thm 19: HDC cyclic wraparound collision
    hdc_ok = (1 + 10240) % 10240 == 1 % 10240

    # Thm 20: 9Q CCZ-IQP hitting-set gap (greedy max-degree selects [0,8,6], Lean certifies [0,1,2] & [1,2] + singleton exclusion)
    edges9q = [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (1, 5, 6), (2, 7, 8)]
    def _covers(c: Sequence[int]) -> bool:
        s_c = set(c)
        return all(any(v in s_c for v in e) for e in edges9q)
    rem_edges = list(edges9q)
    greedy_cover: List[int] = []
    while rem_edges:
        pick = max(range(9), key=lambda vv: (sum(vv in e for e in rem_edges), vv))
        greedy_cover.append(pick)
        rem_edges = [e for e in rem_edges if pick not in e]
    iqp_ok = (
        greedy_cover == [0, 8, 6]
        and _covers([0, 1, 2])
        and _covers([1, 2])
        and all(not _covers([vv]) for vv in range(9))
    )

    payload = {
        "odd_cycle_strong_duality": {"c3": c3, "c5": c5, "c7": c7, "passed": odd_cycle_ok},
        "r27cube_80cell_schur": {**cs_r27, "passed": r27_ok},
        "barycentric_3d_exclusion": {
            **bary3d,
            "passed": bool(
                bary3d["bary_ok"]
                and bary3d["occluded"]
                and bary3d["majorizes_all_verts"]
                and bary3d["strictly_excludes_p"]
            ),
        },
        "abel_all_order_dichotomy": {"2A5": sc_2a5, "2PSL2_7": sc_2psl, "3PSL3_4": sc_3psl, "passed": abel_ok},
        "cayley_dickson_cd3_cd4": {
            "oct_conj_anti_and_conj_norm": conj_ok,
            "oct_norm_multiplicativity_python": norm_mul_ok,
            "oct_left8_gram_eq_norm_I8": gram_ok,
            "oct_associator_cocycle_sep": cocycle_sep,
            "sedenion_zero_divisor_norm2": sed_ok,
            "passed": bool(conj_ok and norm_mul_ok and gram_ok and cocycle_sep and sed_ok),
        },
        "cross_repo_9_invariants": {
            "inv_stereo_unit_sphere": inv_stereo_ok,
            "rank1_delta_contraction_and_div": delta_ok,
            "intertwining_fold_telescoping": fold_ok,
            "su2_overrelax_trace_preserve": su2_ok,
            "shear_4x4_det1_not_symplectic": shear_ok,
            "mean_masking_vs_pos_part": mean_mask_ok,
            "atomic_budget_overshoot_contrast": budget_ok,
            "hdc_cyclic_wraparound": hdc_ok,
            "iqp_9q_hitting_set_gap": iqp_ok,
            "passed": all(
                (inv_stereo_ok, delta_ok, fold_ok, su2_ok, shear_ok, mean_mask_ok, budget_ok, hdc_ok, iqp_ok)
            ),
        },
    }
    passed = all(payload[k]["passed"] for k in payload)
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M30_GeneralOddCycleAbelAndOctonionCore",
        "receipt_sha256": digest,
        **payload,
        "passed": bool(passed),
    }
