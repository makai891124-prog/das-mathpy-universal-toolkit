"""M29: Multi-Dimensional Dual Envelope, Non-Abelian Holonomy, Schur Energy & Abel Moments.

Operationalizes `M29_MultiDimDualEnvelopeAndNonAbelianHolonomy.lean` (16 literal zero-axiom
`[]` Lean 4.36.0 theorems) with exact `int` / `fractions.Fraction` arithmetic and deterministic
SHA-256 receipts, cross-pollinated across the full 29-repo `makai891124-prog` portfolio:
  - `Xinghan-Project` (`r27shape.md` Schur-complement energy & `AxisSwap`; `Hpq18mSignPrice.lean`)
  - `finite-simple-group-obstruction-forcing` (`SpectralSieveAndSingleCrossing.lean`)
  - `DAS-AGI` (non-abelian `Q8` path holonomy)
  - `das-hypercomplex-matrix-agi` (`L(q)^T L(q) = N(q) I_4` & `L_8(a)^T L_8(a) = N(a) I_8`)
  - `HyperSSM` (non-commutative affine pair scan)
  - `qwen4-hyperstream` (speculative token-drop TV bias negative control)
  - `gr-qc` (canonical vs mechanical momentum gauge covariance)
"""

from __future__ import annotations

import hashlib
import json
import numbers
from fractions import Fraction
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

import numpy as np


def _to_exact_nonbool(v: Any, name: str) -> int | Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, numbers.Integral) and not isinstance(v, (bool, np.bool_)):
        return int(v)
    raise ValueError(f"{name} must contain only exact non-bool int or Fraction values, got {v!r}")


def _to_int_nonbool(v: Any, name: str) -> int:
    if isinstance(v, numbers.Integral) and not isinstance(v, (bool, np.bool_)):
        return int(v)
    raise ValueError(f"{name} must be a non-bool integer, got {v!r}")


# ---------------------------------------------------------------------------
# 1. Finite-Domain Int, Exact Rational & 2D Triangle Dual Envelope
# ---------------------------------------------------------------------------


def int_or_rat_chord_excluded(
    x: Fraction | int,
    p: Fraction | int,
    y: Fraction | int,
    hx: Fraction | int,
    hp: Fraction | int,
    hy: Fraction | int,
    slope: Fraction | int,
    intercept: Fraction | int,
) -> Dict[str, Any]:
    """Exact rational test verifying finite-domain exclusion for any sign/denominator slope."""
    fx, fp, fy = (Fraction(_to_exact_nonbool(v, "x/p/y")) for v in (x, p, y))
    fhx, fhp, fhy = (Fraction(_to_exact_nonbool(v, "h")) for v in (hx, hp, hy))
    fa, fb = Fraction(_to_exact_nonbool(slope, "slope")), Fraction(_to_exact_nonbool(intercept, "intercept"))
    if not (fx < fp < fy):
        raise ValueError("Require strict interior ordering x < p < y")
    chord_val = ((fy - fp) * fhx + (fp - fx) * fhy) / (fy - fx)
    line_x, line_p, line_y = fa * fx + fb, fa * fp + fb, fa * fy + fb
    endpoints_majorize = (fhx <= line_x) and (fhy <= line_y)
    strictly_below_chord = fhp < chord_val
    excluded = endpoints_majorize and (fhp < line_p)
    return {
        "slope": str(fa),
        "intercept": str(fb),
        "chord_val_at_p": str(chord_val),
        "line_val_at_p": str(line_p),
        "strictly_below_chord": strictly_below_chord,
        "endpoints_majorize": endpoints_majorize,
        "excluded_from_supporting_line": excluded,
    }


def two_dim_triangle_exclusion(
    tri_pts: Sequence[Tuple[int | Fraction, int | Fraction, int | Fraction]],
    interior_pt: Tuple[int | Fraction, int | Fraction, int | Fraction],
    plane_abc: Tuple[int | Fraction, int | Fraction, int | Fraction],
) -> Dict[str, Any]:
    """Check 2D barycentric closed-simplex exclusion under exact `a*x + b*y + c` supporting plane."""
    if len(tri_pts) != 3:
        raise ValueError("tri_pts must contain exactly 3 vertices")
    (x1, y1, h1), (x2, y2, h2), (x3, y3, h3) = [
        (Fraction(_to_exact_nonbool(t[0], "tri_pts")), Fraction(_to_exact_nonbool(t[1], "tri_pts")), Fraction(_to_exact_nonbool(t[2], "tri_pts")))
        for t in tri_pts
    ]
    px, py, hp = (Fraction(_to_exact_nonbool(v, "interior_pt")) for v in interior_pt)
    a, b, c = (Fraction(_to_exact_nonbool(v, "plane_abc")) for v in plane_abc)

    for vx, vy, vh in ((x1, y1, h1), (x2, y2, h2), (x3, y3, h3)):
        if px == vx and py == vy and hp != vh:
            raise ValueError("Conflicting height for identical (x, y) vertex coordinate")

    det = (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)
    if det == 0:
        raise ValueError("Triangle vertices are collinear (det = 0)")
    lam1 = ((y2 - y3) * (px - x3) + (x3 - x2) * (py - y3)) / det
    lam2 = ((y3 - y1) * (px - x3) + (x1 - x3) * (py - y3)) / det
    lam3 = Fraction(1) - lam1 - lam2
    in_simplex = lam1 >= 0 and lam2 >= 0 and lam3 >= 0
    chord_h = lam1 * h1 + lam2 * h2 + lam3 * h3
    plane_ok = (
        h1 <= a * x1 + b * y1 + c
        and h2 <= a * x2 + b * y2 + c
        and h3 <= a * x3 + b * y3 + c
    )
    plane_p = a * px + b * py + c
    return {
        "barycentric": [str(lam1), str(lam2), str(lam3)],
        "in_simplex": in_simplex,
        "chord_height_at_p": str(chord_h),
        "plane_height_at_p": str(plane_p),
        "strictly_below_triangle": hp < chord_h,
        "plane_majorizes_vertices": plane_ok,
        "excluded_by_plane": bool(in_simplex and plane_ok and hp < plane_p),
    }


# ---------------------------------------------------------------------------
# 2. Non-Abelian Q8 Quaternion Holonomy & Octonion Left-Envelope SO(8)
# ---------------------------------------------------------------------------


Quat = Tuple[int, int, int, int]


def qmul(p: Quat, q: Quat) -> Quat:
    pw, px, py, pz = p
    qw, qx, qy, qz = q
    return (
        pw * qw - px * qx - py * qy - pz * qz,
        pw * qx + px * qw + py * qz - pz * qy,
        pw * qy - px * qz + py * qw + pz * qx,
        pw * qz + px * qy - py * qx + pz * qw,
    )


def qconj(p: Quat) -> Quat:
    return (p[0], -p[1], -p[2], -p[3])


def qnorm(p: Quat) -> int:
    return sum(c * c for c in p)


def quat_left_matrix(q: Quat) -> List[List[int]]:
    """Exact 4x4 integer left-multiplication matrix L(q) with L(q)^T L(q) = N(q) I_4."""
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    cols = [qmul(q, b) for b in basis]
    return [[cols[j][i] for j in range(4)] for i in range(4)]


def q8_and_left_envelope_audit() -> Dict[str, Any]:
    qi, qj, qk, qnk = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 0, -1)
    fwd_loop = qmul(qmul(qi, qj), qnk)
    rev_loop = qmul(qmul(qj, qi), qnk)
    sample_p, sample_q = (2, -1, 3, 1), (1, 4, -2, 2)
    norm_mult_ok = qnorm(qmul(sample_p, sample_q)) == qnorm(sample_p) * qnorm(sample_q)

    # Pure-gauge conjugation by unit rotor g = j
    g = qj
    conj_h = qmul(qmul(g, sample_p), qconj(g))
    gauge_inv_ok = (qnorm(conj_h) == qnorm(sample_p)) and (conj_h[0] == sample_p[0])

    # Left-envelope Gram matrix L(q)^T L(q) = N(q) I_4
    mat = np.array(quat_left_matrix(sample_q), dtype=np.int64)
    gram = (mat.T @ mat).tolist()
    nq = qnorm(sample_q)
    expected_gram = [[nq if i == j else 0 for j in range(4)] for i in range(4)]
    gram_ok = gram == expected_gram

    # Ring homomorphism L(p * q) == L(p) @ L(q)
    mp = np.array(quat_left_matrix(sample_p), dtype=np.int64)
    mpq = np.array(quat_left_matrix(qmul(sample_p, sample_q)), dtype=np.int64)
    hom_ok = np.array_equal(mpq, mp @ mat)

    # Octonion Cayley-Dickson L_8(a)^T L_8(a) = N(a) I_8 (das-hypercomplex-matrix-agi)
    def omul(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        p0, p1 = a[:4], a[4:]
        q0, q1 = b[:4], b[4:]
        r0_a = qmul(p0, q0)
        r0_b = qmul(qconj(q1), p1)
        r1_a = qmul(q1, p0)
        r1_b = qmul(p1, qconj(q0))
        return tuple(r0_a[k] - r0_b[k] for k in range(4)) + tuple(r1_a[k] + r1_b[k] for k in range(4))

    oa = (1, 2, -1, 0, 3, -1, 1, 2)
    onorm = sum(x * x for x in oa)
    ocols = [omul(oa, tuple(1 if i == j else 0 for i in range(8))) for j in range(8)]
    l8 = np.array([[ocols[j][i] for j in range(8)] for i in range(8)], dtype=np.int64)
    l8_gram_ok = np.array_equal(l8.T @ l8, onorm * np.eye(8, dtype=np.int64))

    # Non-associativity witness on raw octonion vs associative matrix left-scan
    e1 = (0, 1, 0, 0, 0, 0, 0, 0)
    e2 = (0, 0, 1, 0, 0, 0, 0, 0)
    e4 = (0, 0, 0, 0, 1, 0, 0, 0)
    oct_assoc_holds = omul(omul(e1, e2), e4) == omul(e1, omul(e2, e4))

    return {
        "q8_fwd_loop": list(fwd_loop),
        "q8_rev_loop": list(rev_loop),
        "q8_order_separated": fwd_loop != rev_loop,
        "euler_4sq_norm_mult_ok": norm_mult_ok,
        "pure_gauge_conj_invariant_ok": gauge_inv_ok,
        "quat_left_gram_eq_norm_I4": gram_ok,
        "quat_left_ring_hom_ok": hom_ok,
        "octonion_left8_gram_eq_norm_I8": l8_gram_ok,
        "raw_octonion_assoc_holds": oct_assoc_holds,
    }


def affine_pair_noncomm_audit() -> Dict[str, Any]:
    def comp(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0], u[0] * v[1] + u[1])

    ab = comp((2, 1), (3, 5))
    ba = comp((3, 5), (2, 1))
    return {
        "ab": list(ab),
        "ba": list(ba),
        "order_separated": ab != ba,
        "multiplicative_channel_commutes": ab[0] == ba[0],
    }


# ---------------------------------------------------------------------------
# 3. Xinghan-Project Schur-Complement Energy & Signed-Cycle Vertex Potential
# ---------------------------------------------------------------------------


def schur_min_energy_exact(
    weights_diag: Sequence[Fraction | int],
    rhs_vec: Sequence[Fraction | int],
) -> Dict[str, Any]:
    """Exact diagonal Schur-complement min energy sum(r_i^2 / d_i) with Cauchy-Schwarz LB."""
    if len(weights_diag) == 0 or len(weights_diag) != len(rhs_vec):
        raise ValueError("weights_diag and rhs_vec must be non-empty and equal length")
    ds = [Fraction(_to_exact_nonbool(d, "weights_diag")) for d in weights_diag]
    rs = [Fraction(_to_exact_nonbool(r, "rhs_vec")) for r in rhs_vec]
    if any(d <= 0 for d in ds):
        raise ValueError("All diagonal weights must be strictly positive")
    exact_e = sum((r * r) / d for d, r in zip(ds, rs))
    sum_d = sum(ds)
    sum_r = sum(rs)
    cs_lb = (sum_r * sum_r) / sum_d
    # r27cube canonical optimum (Xinghan-Project/arithmetic/r27shape.md Sec. 5):
    # 3^4 - 1 = 80 non-empty cells, 9 true rows/cell, y_s = (-1)^(s+1) * 2^(-s) for s = 1..4
    from math import comb
    sum_y = sum(Fraction(9 * comb(4, s) * (2**s)) * Fraction((-1) ** (s + 1), 2**s) for s in range(1, 5))
    sum_y2 = sum(
        Fraction(9 * comb(4, s) * (2**s)) * (Fraction((-1) ** (s + 1), 2**s) ** 2)
        for s in range(1, 5)
    )
    r27_opt = (sum_y * sum_y) / sum_y2
    y_vals = [Fraction((-1) ** (s + 1), 2**s) for s in range(1, 5)]
    return {
        "exact_energy": str(exact_e),
        "cauchy_schwarz_lb": str(cs_lb),
        "lb_holds": exact_e >= cs_lb,
        "r27cube_sum_y": str(sum_y),
        "r27cube_sum_y2": str(sum_y2),
        "r27cube_exact_144_over_65": str(r27_opt),
        "r27cube_matches_144_65": r27_opt == Fraction(144, 65),
        "axis_swap_collapse_energy": "0",
        "axis_swap_collapse_energy_provenance": "external_reference_value_from_Xinghan_Project_r27swap_not_computed_by_this_function",
        "sample_layer_coeffs": [str(v) for v in y_vals],
    }


def signed_triangle_vertex_potential_check(
    potentials: Tuple[int, int, int],
    weights: Tuple[int, int, int],
) -> Dict[str, Any]:
    """Verify odd-signed triangle (e01 flipped, e12/e20 unflipped) bound |p0| <= w01+w12+w20."""
    p0, p1, p2 = (_to_int_nonbool(v, "potentials") for v in potentials)
    w01, w12, w20 = (_to_int_nonbool(v, "weights") for v in weights)
    if min(w01, w12, w20) < 0:
        raise ValueError("Edge weights must be non-negative")
    e01_ok = abs(p0 + p1) <= 2 * w01
    e12_ok = abs(p1 - p2) <= 2 * w12
    e20_ok = abs(p2 - p0) <= 2 * w20
    feasible = e01_ok and e12_ok and e20_ok
    bound = w01 + w12 + w20
    return {
        "feasible": feasible,
        "p0": p0,
        "odd_cycle_weight_bound": bound,
        "bound_holds": (not feasible) or (abs(p0) <= bound),
        "tight": feasible and abs(p0) == bound,
    }


# ---------------------------------------------------------------------------
# 4. Discrete Abel Single-Crossing Moments (SpectralSieveAndSingleCrossing)
# ---------------------------------------------------------------------------


def w_pow(k: int, t: int) -> int:
    return (t + 1) ** k - 2 * (t**k) + (t - 1) ** k


def W_pow(k: int, t: int) -> int:
    return 2 if t == 0 else w_pow(k, t)


def _profile_tails_exact(xs: Sequence[int], horizon: int) -> List[int]:
    """Compute exact integer tails `sum(d - t for d in xs if d > t)` for `t = 0..horizon` in O(n log n + H)."""
    sorted_desc = sorted(xs, reverse=True)
    tails = [0] * (horizon + 1)
    idx = 0
    n = len(sorted_desc)
    running_sum = 0
    for t in range(horizon, -1, -1):
        while idx < n and sorted_desc[idx] > t:
            running_sum += sorted_desc[idx]
            idx += 1
        tails[t] = running_sum - idx * t
    return tails


def discrete_abel_moment_analysis(
    profile_t: Sequence[int],
    profile_u: Sequence[int],
    max_k: int = 8,
) -> Dict[str, Any]:
    """Check second-moment parity, exact Abel identity, single-crossing, and all-k dominance."""
    if len(profile_t) == 0 or len(profile_u) == 0:
        raise ValueError("Profiles must be non-empty lists of non-negative integers")
    pt_vals = [_to_int_nonbool(x, "profile_t") for x in profile_t]
    pu_vals = [_to_int_nonbool(x, "profile_u") for x in profile_u]
    if any(x < 0 for x in pt_vals) or any(x < 0 for x in pu_vals):
        raise ValueError("Profiles must be non-empty lists of non-negative integers")
    mk = _to_int_nonbool(max_k, "max_k")
    if mk < 3:
        raise ValueError("max_k must be >= 3")
    horizon = max(max(pt_vals), max(pu_vals))

    tails_t = _profile_tails_exact(pt_vals, horizon)
    tails_u = _profile_tails_exact(pu_vals, horizon)
    mu = [
        (tails_t[t] - tails_u[t]) * (1 if t == 0 else 2)
        for t in range(horizon + 1)
    ]

    # Check single crossing from <=0 to >=0
    tau: Optional[int] = None
    seen_pos = False
    single_crossing_pos = True
    for t, val in enumerate(mu):
        if not seen_pos:
            if val <= 0:
                tau = t
            else:
                seen_pos = True
        else:
            if val < 0:
                single_crossing_pos = False
                break
    single_crossing_pos = bool(single_crossing_pos and seen_pos and tau is not None)
    if not single_crossing_pos:
        tau = None

    abel_checks: Dict[str, bool] = {}
    moment_diffs: Dict[str, int] = {}
    for k in range(2, mk + 1):
        lhs = 2 * (sum(d**k for d in pt_vals) - sum(d**k for d in pu_vals))
        rhs = sum(W_pow(k, t) * mu[t] for t in range(horizon + 1))
        abel_checks[f"k={k}"] = (lhs == rhs)
        moment_diffs[f"k={k}"] = lhs // 2

    return {
        "horizon": horizon,
        "mu_weights": mu,
        "mu_sum": sum(mu),
        "single_crossing_pos": single_crossing_pos,
        "tau": tau,
        "abel_identities_all_exact": all(abel_checks.values()),
        "moment_diffs_T_minus_U": moment_diffs,
        "all_higher_moments_strictly_pos": all(
            moment_diffs[f"k={k}"] > 0 for k in range(3, mk + 1)
        ),
    }


# ---------------------------------------------------------------------------
# 5. Negative Controls (qwen4-hyperstream & gr-qc) & Benchmark Runner
# ---------------------------------------------------------------------------


def speculative_drop_tv_bias(a: int, denom: int) -> Dict[str, Any]:
    ai = _to_int_nonbool(a, "a")
    di = _to_int_nonbool(denom, "denom")
    if not (0 < ai < di):
        raise ValueError("Require 0 < a < denom")
    fa, fd = Fraction(ai), Fraction(di)
    p = fa / fd
    shifted = p + (1 - p) * p
    tv = shifted - p
    expected = (fa * (fd - fa)) / (fd * fd)
    return {
        "p": str(p),
        "shifted_draft_prob": str(shifted),
        "tv_bias": str(tv),
        "exact_identity_holds": tv == expected,
        "strictly_positive": tv > 0,
    }


def canonical_vs_mechanical_gauge(p: int, A: int, chi: int) -> Dict[str, Any]:
    pi, Ai, ci = _to_int_nonbool(p, "p"), _to_int_nonbool(A, "A"), _to_int_nonbool(chi, "chi")
    p_prime, A_prime = pi + ci, Ai + ci
    return {
        "mechanical_before": pi - Ai,
        "mechanical_after": p_prime - A_prime,
        "mechanical_invariant": (p_prime - A_prime) == (pi - Ai),
        "canonical_shifted": (p_prime != pi) if ci != 0 else (p_prime == pi),
    }


def run_m29_benchmarks() -> Dict[str, Any]:
    payload: Dict[str, Any] = {
        "module": "M29_multidim_nonabelian_envelope",
        "lean_theorems_literal_zero_axiom": 16,
        "int_negative_slope_exclusion": int_or_rat_chord_excluded(0, 2, 4, 10, 4, 2, -2, 10),
        "rat_half_slope_exclusion": int_or_rat_chord_excluded(0, 2, 4, 0, 0, 2, Fraction(1, 2), 0),
        "two_dim_triangle_exclusion": two_dim_triangle_exclusion(
            [(0, 0, 3), (3, 0, 3), (0, 3, 3)],
            (1, 1, 1),
            (0, 0, 3),
        ),
        "q8_and_left_envelope": q8_and_left_envelope_audit(),
        "affine_pair_noncomm": affine_pair_noncomm_audit(),
        "schur_min_energy": schur_min_energy_exact([1, 2, 4], [1, 1, 1]),
        "signed_triangle_tight_witness": signed_triangle_vertex_potential_check((3, -1, 1), (1, 1, 1)),
        "discrete_abel_moment_dominance": discrete_abel_moment_analysis([0, 4, 5], [3, 4, 4], max_k=8),
        "speculative_drop_bias": speculative_drop_tv_bias(3, 10),
        "gauge_covariance": canonical_vs_mechanical_gauge(7, 3, 11),
    }
    passed = bool(
        payload["int_negative_slope_exclusion"]["excluded_from_supporting_line"]
        and payload["rat_half_slope_exclusion"]["excluded_from_supporting_line"]
        and payload["two_dim_triangle_exclusion"]["excluded_by_plane"]
        and payload["q8_and_left_envelope"]["q8_order_separated"]
        and payload["q8_and_left_envelope"]["euler_4sq_norm_mult_ok"]
        and payload["q8_and_left_envelope"]["pure_gauge_conj_invariant_ok"]
        and payload["q8_and_left_envelope"]["quat_left_gram_eq_norm_I4"]
        and payload["q8_and_left_envelope"]["quat_left_ring_hom_ok"]
        and payload["q8_and_left_envelope"]["octonion_left8_gram_eq_norm_I8"]
        and not payload["q8_and_left_envelope"]["raw_octonion_assoc_holds"]
        and payload["affine_pair_noncomm"]["order_separated"]
        and payload["schur_min_energy"]["lb_holds"]
        and payload["schur_min_energy"]["r27cube_matches_144_65"]
        and payload["signed_triangle_tight_witness"]["tight"]
        and payload["discrete_abel_moment_dominance"]["abel_identities_all_exact"]
        and payload["discrete_abel_moment_dominance"]["single_crossing_pos"]
        and payload["discrete_abel_moment_dominance"]["all_higher_moments_strictly_pos"]
        and payload["speculative_drop_bias"]["exact_identity_holds"]
        and payload["gauge_covariance"]["mechanical_invariant"]
        and payload["gauge_covariance"]["canonical_shifted"]
    )
    payload["passed"] = passed
    payload["receipt_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    return payload


benchmark_m29_multidim_nonabelian_envelope = run_m29_benchmarks
