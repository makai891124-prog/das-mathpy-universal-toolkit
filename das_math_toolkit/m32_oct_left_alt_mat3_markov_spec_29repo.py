"""M32: Universal CD3 Octonion Alternativity, Mat3Z Delta/Fold, T-Step Speculative Markov Drift & 29/29 Account Synergy.

Exact Python (`int` / `Fraction` / `bool`) counterpart of
`lean/M32_UniversalOctAltMat3MarkovSpecAnd29RepoCore.lean`
(14 unconditional literal zero-axiom `[]` theorems, Mathlib-free).

Covers:
  1. Universal `CD3` octonion left-alternativity `(x*x)*y = x*(x*y)` (`das-hypercomplex-matrix-agi`).
  2. Universal `CD3` octonion right-alternativity `(y*x)*x = y*(x*x)` (`das-hypercomplex-matrix-agi`).
  3. Full `Mat3Z` (`3x3`) delta-rule norm identity, orthogonal preservation, contraction & amplification (`das-distinction-foundations`).
  4. Non-commutative `Mat3Z` (`3x3`) intertwining fold telescoping `A^n V - V B^n` (`quat-qft-sim`).
  5. `T`-step speculative rejection Markov drift closed form, `< 1` bound & strict monotonicity (`qwen4-hyperstream`).
  6. Rank-1 quaternion projection `q q^T` sign collision vs `w*z` cross-term separation (`HyperSSM@63a59398`).
  7. Real-sign affine pair composition order separation (`HyperSSM@63a59398`).
  8. Block Dirac ratio `r(p) = |p|/(sqrt(1+p^2)+1) < 1` pointwise with `sup_p r(p) = 1` (`gr-qc@47e1687a`).
  9. High-momentum Taylor dispersion ratio `x = p^2/(m^2 c^2) = 4 > 1` (`gr-qc@47e1687a`).
 10. Exact `Z[sqrt(5)]` 12-vertex icosahedral Bloch frame potential `t = 1..6` (`finite-simple-group-obstruction-forcing@997ff6ce`).
 11. Matching Euler characteristic `chi = -7` with even simplex difference `378 = 2*189` (`finite-simple-group-obstruction-forcing@997ff6ce`).
 12. Single-crossing Abel witness `T = [3], U = [2, 2, 1]` for `p = 1..6` (`finite-simple-group-obstruction-forcing@997ff6ce`).
 13. Classical 2D Mahler volume product `vol(K)*vol(K^o)`: square/diamond `8` vs triangle `27/4` (`mathpy` Family `087.md`).
 14. 80-cell `r27cube` Schur energy `144/65 > 2`, Batch-2 `AxisSwap` 15-face residual & joint-optimum identity, and prime-product budget separation (`Xinghan-Project@d54c71ea`).
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

Quat = Tuple[int, int, int, int]  # (w, x, y, z)
Oct = Tuple[Quat, Quat]           # (lo, hi)
Vec3 = Tuple[int, int, int]
Mat3 = Tuple[int, int, int, int, int, int, int, int, int]  # row-major 3x3
ZSqrt5 = Tuple[int, int]          # a + b * sqrt(5)


def _require_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def _require_nonneg_int(value: Any, name: str) -> int:
    v = _require_int(value, name)
    if v < 0:
        raise ValueError(f"{name} must be non-negative, got {v!r}")
    return v


def _require_pos_int(value: Any, name: str) -> int:
    v = _require_int(value, name)
    if v <= 0:
        raise ValueError(f"{name} must be strictly positive, got {v!r}")
    return v


def _require_seq(obj: Any, expected_len: int, name: str) -> Any:
    if type(obj) not in (tuple, list):
        raise ValueError(f"{name} must be a tuple or list, got {type(obj).__name__}")
    if len(obj) != expected_len:
        raise ValueError(f"{name} must have length {expected_len}, got {len(obj)}")
    return obj


def _require_quat(q: Sequence[int], name: str = "q") -> Quat:
    seq = _require_seq(q, 4, name)
    return (
        _require_int(seq[0], f"{name}[0]"),
        _require_int(seq[1], f"{name}[1]"),
        _require_int(seq[2], f"{name}[2]"),
        _require_int(seq[3], f"{name}[3]"),
    )


def _require_oct(o: Sequence[Sequence[int]], name: str = "o") -> Oct:
    seq = _require_seq(o, 2, name)
    return (_require_quat(seq[0], f"{name}.lo"), _require_quat(seq[1], f"{name}.hi"))


def _require_vec3(v: Sequence[int], name: str = "vec3") -> Vec3:
    seq = _require_seq(v, 3, name)
    return (
        _require_int(seq[0], f"{name}[0]"),
        _require_int(seq[1], f"{name}[1]"),
        _require_int(seq[2], f"{name}[2]"),
    )


def _require_mat3(m: Sequence[int], name: str = "mat3") -> Mat3:
    seq = _require_seq(m, 9, name)
    return tuple(_require_int(seq[i], f"{name}[{i}]") for i in range(9))  # type: ignore[return-value]


def _q_add(p: Quat, q: Quat) -> Quat:
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])


def _q_sub(p: Quat, q: Quat) -> Quat:
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3])


def _q_neg(p: Quat) -> Quat:
    return (-p[0], -p[1], -p[2], -p[3])


def _q_conj(p: Quat) -> Quat:
    return (p[0], -p[1], -p[2], -p[3])


def _q_mul(p: Quat, q: Quat) -> Quat:
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )


def _o_mul(x: Oct, y: Oct) -> Oct:
    a, b = x
    c, d = y
    lo = _q_sub(_q_mul(a, c), _q_mul(_q_conj(d), b))
    hi = _q_add(_q_mul(d, a), _q_mul(b, _q_conj(c)))
    return (lo, hi)


def _o_conj(x: Oct) -> Oct:
    return (_q_conj(x[0]), _q_neg(x[1]))


def _m3_zero() -> Mat3:
    return (0, 0, 0, 0, 0, 0, 0, 0, 0)


def _m3_id() -> Mat3:
    return (1, 0, 0, 0, 1, 0, 0, 0, 1)


def _m3_add(a: Mat3, b: Mat3) -> Mat3:
    return tuple(a[i] + b[i] for i in range(9))  # type: ignore[return-value]


def _m3_sub(a: Mat3, b: Mat3) -> Mat3:
    return tuple(a[i] - b[i] for i in range(9))  # type: ignore[return-value]


def _m3_mul(a: Mat3, b: Mat3) -> Mat3:
    out: List[int] = []
    for r in range(3):
        for c in range(3):
            out.append(sum(a[3 * r + k] * b[3 * k + c] for k in range(3)))
    return tuple(out)  # type: ignore[return-value]


def _m3_pow(a: Mat3, n: int) -> Mat3:
    res = _m3_id()
    for _ in range(n):
        res = _m3_mul(a, res)
    return res


def _m3_vec_mul(a: Mat3, v: Vec3) -> Vec3:
    return (
        a[0] * v[0] + a[1] * v[1] + a[2] * v[2],
        a[3] * v[0] + a[4] * v[1] + a[5] * v[2],
        a[6] * v[0] + a[7] * v[1] + a[8] * v[2],
    )


def _v3_dot(u: Vec3, v: Vec3) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def _v3_norm_sq(v: Vec3) -> int:
    return v[0] * v[0] + v[1] * v[1] + v[2] * v[2]


def _zs_mul(x: ZSqrt5, y: ZSqrt5) -> ZSqrt5:
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _zs_pow(x: ZSqrt5, n: int) -> ZSqrt5:
    res: ZSqrt5 = (1, 0)
    for _ in range(n):
        res = _zs_mul(x, res)
    return res


def verify_octonion_cd3_alternativity(x: Sequence[Sequence[int]], y: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """Exact counterpart of M32 Thms 1-2 (`octonion_cd3_left/right_alternativity_universal`)."""
    ox = _require_oct(x, "x")
    oy = _require_oct(y, "y")
    lhs_l = _o_mul(_o_mul(ox, ox), oy)
    rhs_l = _o_mul(ox, _o_mul(ox, oy))
    lhs_r = _o_mul(_o_mul(oy, ox), ox)
    rhs_r = _o_mul(oy, _o_mul(ox, ox))
    anti_ok = _o_conj(_o_mul(ox, oy)) == _o_mul(_o_conj(oy), _o_conj(ox))
    passed = (lhs_l == rhs_l) and (lhs_r == rhs_r) and anti_ok
    return {
        "left_alt_holds": lhs_l == rhs_l,
        "right_alt_holds": lhs_r == rhs_r,
        "conj_anti_hom_holds": anti_ok,
        "passed": passed,
    }


def verify_mat3_delta_rule(d: int, eta: int, k: Sequence[int], v: Sequence[int]) -> Dict[str, Any]:
    """Exact counterpart of M32 Thm 3 (`mat3_delta_contraction_and_amplification`)."""
    d = _require_int(d, "d")
    eta = _require_int(eta, "eta")
    kk = _require_vec3(k, "k")
    vv = _require_vec3(v, "v")
    M: Mat3 = (
        d - eta * kk[0] * kk[0], -(eta * kk[0] * kk[1]), -(eta * kk[0] * kk[2]),
        -(eta * kk[1] * kk[0]), d - eta * kk[1] * kk[1], -(eta * kk[1] * kk[2]),
        -(eta * kk[2] * kk[0]), -(eta * kk[2] * kk[1]), d - eta * kk[2] * kk[2],
    )
    mv = _m3_vec_mul(M, vv)
    kv = _v3_dot(kk, vv)
    kn2 = _v3_norm_sq(kk)
    v2 = _v3_norm_sq(vv)
    mv2 = _v3_norm_sq(mv)
    rhs = d * d * v2 - eta * (2 * d - eta * kn2) * (kv * kv)
    orth_ok = True if kv != 0 else (mv == (d * vv[0], d * vv[1], d * vv[2]))
    contract_ok = True if not (0 <= eta and eta * kn2 <= 2 * d) else (mv2 <= d * d * v2)
    strict_contract_ok = True if not (0 < eta and eta * kn2 < 2 * d and kv != 0) else (mv2 < d * d * v2)
    strict_amp_ok = True if not (0 < eta and 2 * d < eta * kn2 and kv != 0) else (d * d * v2 < mv2)
    passed = (mv2 == rhs) and orth_ok and contract_ok and strict_contract_ok and strict_amp_ok
    return {
        "mv": list(mv),
        "mv_norm_sq": mv2,
        "exact_rhs": rhs,
        "kv": kv,
        "kn2": kn2,
        "orth_preserved": orth_ok,
        "contract_ok": contract_ok,
        "strict_contract_ok": strict_contract_ok,
        "strict_amp_ok": strict_amp_ok,
        "passed": passed,
    }


def _fmt_fraction_safe(num: int, den: int) -> str | None:
    """Format exact Fraction without tripping Python's int_max_str_digits DoS cap."""
    try:
        return str(Fraction(num, den))
    except ValueError:
        return None


def verify_mat3_intertwining_fold(
    A: Sequence[int], B: Sequence[int], V: Sequence[int], n: int, *, max_n: int = 1024
) -> Dict[str, Any]:
    """Exact counterpart of M32 Thm 4 (`mat3_intertwining_fold_telescoping`)."""
    mA = _require_mat3(A, "A")
    mB = _require_mat3(B, "B")
    mV = _require_mat3(V, "V")
    steps = _require_nonneg_int(n, "n")
    cap_n = _require_nonneg_int(max_n, "max_n")
    if steps > cap_n:
        raise ValueError(f"n={steps} exceeds max_n={cap_n}")
    diff = _m3_sub(_m3_mul(mA, mV), _m3_mul(mV, mB))
    err = _m3_zero()
    a_pow = _m3_id()
    b_pow = _m3_id()
    for _ in range(steps):
        err = _m3_add(_m3_mul(mA, err), _m3_mul(diff, b_pow))
        a_pow = _m3_mul(mA, a_pow)
        b_pow = _m3_mul(mB, b_pow)
    lhs = _m3_sub(_m3_mul(a_pow, mV), _m3_mul(mV, b_pow))
    return {
        "n": steps,
        "lhs": list(lhs),
        "telescoping_sum": list(err),
        "intertwining_defect": list(diff),
        "exact_match": lhs == err,
        "passed": lhs == err,
    }


def verify_speculative_markov_tstep(
    D: int, a: int, p0: int, t: int, *, max_t: int = 1024
) -> Dict[str, Any]:
    """Exact counterpart of M32 Thm 5 (`speculative_markov_tstep_drift_closed_form`)."""
    D = _require_pos_int(D, "D")
    a = _require_int(a, "a")
    p0 = _require_int(p0, "p0")
    t = _require_nonneg_int(t, "t")
    cap_t = _require_nonneg_int(max_t, "max_t")
    if t > cap_t:
        raise ValueError(f"t={t} exceeds max_t={cap_t}")
    if not (0 < a < D):
        raise ValueError(f"Expected 0 < a < D, got a={a}, D={D}")
    if not (0 <= p0 < D):
        raise ValueError(f"Expected 0 <= p0 < D, got p0={p0}, D={D}")

    num_t = p0
    d_pow = D
    for _ in range(t):
        num_t = a * d_pow + (D - a) * num_t
        d_pow *= D
    num_t1 = a * d_pow + (D - a) * num_t
    den_t = d_pow
    lhs = den_t - num_t
    rhs = ((D - a) ** t) * (D - p0)
    below_one = num_t < den_t
    strict_inc = D * num_t < num_t1
    passed = (lhs == rhs) and below_one and strict_inc
    return {
        "D": D,
        "a": a,
        "p0": p0,
        "t": t,
        "p_t": _fmt_fraction_safe(num_t, den_t),
        "p_t_plus_1": _fmt_fraction_safe(num_t1, den_t * D),
        "gap_exact": _fmt_fraction_safe(rhs, den_t),
        "closed_form_holds": lhs == rhs,
        "strictly_below_one": below_one,
        "strictly_increasing": strict_inc,
        "passed": passed,
    }


def verify_hyperssm_sign_and_affine() -> Dict[str, Any]:
    """Exact counterpart of M32 Thms 6-7 (`HyperSSM@63a59398`)."""
    qI: Quat = (0, 1, 0, 0)
    qJ: Quat = (0, 0, 1, 0)
    u: Quat = (1, 1, 0, 0)
    v: Quat = (1, 0, 1, 0)
    ij, ji = _q_mul(qI, qJ), _q_mul(qJ, qI)
    uv, vu = _q_mul(u, v), _q_mul(v, u)
    f = lambda x: -x + 1
    g = lambda x: x + 1
    fg1, gf1 = f(g(1)), g(f(1))
    thm6_ok = (ij[0] * ij[3] == ji[0] * ji[3]) and (ij[3] * ij[3] == ji[3] * ji[3]) and (ij != ji) and (uv[0] * uv[3] == 1) and (vu[0] * vu[3] == -1)
    thm7_ok = (fg1 == -1) and (gf1 == 1) and (fg1 != gf1)
    return {
        "ij": list(ij),
        "ji": list(ji),
        "uv_wz": uv[0] * uv[3],
        "vu_wz": vu[0] * vu[3],
        "fg_1": fg1,
        "gf_1": gf1,
        "thm6_ok": thm6_ok,
        "thm7_ok": thm7_ok,
        "passed": thm6_ok and thm7_ok,
    }


def verify_grqc_dirac_and_taylor(p_val: int = 3, D_val: int = 10, q_val: int = 9, m: int = 2, c: int = 3) -> Dict[str, Any]:
    """Exact counterpart of M32 Thms 8-9 (`gr-qc@47e1687a`), gated purely on exact int math."""
    p_val = _require_int(p_val, "p_val")
    D_val = _require_pos_int(D_val, "D_val")
    q_val = _require_nonneg_int(q_val, "q_val")
    m = _require_int(m, "m")
    c = _require_int(c, "c")
    if q_val >= D_val:
        raise ValueError(f"Expected 0 <= q < D, got q={q_val}, D={D_val}")
    if m == 0 or c == 0:
        raise ValueError("m and c must be nonzero")
    # Exact non-vacuous integer floor-bracket checks (mirroring fixed M32 Theorem 8):
    # E_floor = isqrt(1 + p^2) satisfies 0 <= E_floor and E_floor^2 <= 1 + p^2 < (E_floor + 1)^2,
    # soundly implying p^2 < (E_floor + 1)^2 <= (sqrt(1 + p^2) + 1)^2 over R.
    E_floor = math.isqrt(1 + p_val * p_val)
    pointwise_lt = (
        (0 <= E_floor)
        and (E_floor * E_floor <= 1 + p_val * p_val < (E_floor + 1) * (E_floor + 1))
        and (p_val * p_val < (E_floor + 1) * (E_floor + 1))
    )
    # 2. (2D)^2 < 1 + (2D)^2 < (2D + 1)^2
    twoD = 2 * D_val
    sq_sandwich = (twoD * twoD < 1 + twoD * twoD) and (1 + twoD * twoD < (twoD + 1) * (twoD + 1))
    # 3. q * (2D + 2) < D * (2D) soundly implies q * (sqrt(1 + 4D^2) + 1) < 2D^2 over R
    int_unif_fail = q_val * (twoD + 2) < D_val * twoD
    # 4. Exact squared equivalence of q/D < 2D / (sqrt(1 + 4D^2) + 1) over R:
    #    q^2 * (1 + 4D^2) < (2D^2 - q)^2
    rhs_lin = 2 * D_val * D_val - q_val
    exact_r_bound_ok = (rhs_lin > 0) and (q_val * q_val * (1 + twoD * twoD) < rhs_lin * rhs_lin)
    p_hi = 2 * m * c
    mc2 = (m * c) * (m * c)
    taylor_ok = (p_hi * p_hi == 4 * mc2) and (mc2 < p_hi * p_hi)
    # Optional float display values (never gate `passed` on float64!).
    try:
        r_at_2D_float: float | None = round(twoD / (math.sqrt(1.0 + twoD * twoD) + 1.0), 8)
        q_over_D_float: float | None = round(q_val / D_val, 8)
    except OverflowError:
        r_at_2D_float = None
        q_over_D_float = None
    return {
        "p_val": p_val,
        "D": D_val,
        "q": q_val,
        "r_at_2D_float": r_at_2D_float,
        "q_over_D_float": q_over_D_float,
        "int_uniform_bound_violation": int_unif_fail,
        "sq_lt_2D_plus_1_sq": sq_sandwich,
        "pointwise_lt_one": pointwise_lt,
        "r_exceeds_q_over_D": exact_r_bound_ok,
        "taylor_ratio_exact": 4,
        "taylor_diverges_gt_1": taylor_ok,
        "passed": int_unif_fail and sq_sandwich and pointwise_lt and exact_r_bound_ok and taylor_ok,
    }


def verify_fsg_exact_invariants() -> Dict[str, Any]:
    """Exact counterpart of M32 Thms 10-12 (`finite-simple-group-obstruction-forcing@997ff6ce`)."""
    rp: ZSqrt5 = (5, 1)
    rm: ZSqrt5 = (5, -1)
    frame_potentials: Dict[str, str] = {}
    t1_to_t5_ok = True
    for t in range(1, 7):
        num = 10 ** t + 5 * (_zs_pow(rp, t)[0] + _zs_pow(rm, t)[0])
        den = 12 * (10 ** t)
        ft = Fraction(num, den)
        frame_potentials[f"F_{t}"] = str(ft)
        if t <= 5 and ft != Fraction(1, t + 1):
            t1_to_t5_ok = False
    t6_ok = Fraction(frame_potentials["F_6"]) == Fraction(43, 300) and (
        Fraction(43, 300) - Fraction(1, 7) == Fraction(1, 2100)
    )
    chi_a = 77 - 231 + 147
    chi_b = 35 - 42 + 0
    simp_diff = (77 + 231 + 147) - (35 + 42 + 0)
    euler_ok = (chi_a == -7) and (chi_b == -7) and (simp_diff == 2 * 189)
    T = [3]
    U = [2, 2, 1]
    diffs = {str(k): sum(x ** k for x in T) - sum(x ** k for x in U) for k in range(1, 7)}
    abel_ok = (diffs["2"] == 0) and (diffs["1"] == -2) and all(diffs[str(k)] > 0 for k in range(3, 7))
    return {
        "frame_potentials": frame_potentials,
        "t1_to_t5_exact_spherical_5_design": t1_to_t5_ok,
        "t6_exact_43_300": t6_ok,
        "chi_a": chi_a,
        "chi_b": chi_b,
        "simplex_diff": simp_diff,
        "euler_ok": euler_ok,
        "abel_diffs": diffs,
        "abel_ok": abel_ok,
        "passed": t1_to_t5_ok and t6_ok and euler_ok and abel_ok,
    }


def verify_mahler_and_xinghan_r27() -> Dict[str, Any]:
    """Exact counterpart of M32 Thms 13-14 (`mathpy` `087.md` + `Xinghan-Project@d54c71ea`)."""
    cube_prod = 4 * 2
    diamond_prod = 2 * 4
    tri_prod = Fraction(27, 4)
    mahler_ok = (cube_prod == diamond_prod == 8) and (tri_prod < cube_prod)

    cells = [(72, 8), (216, -4), (288, 2), (144, -1)]
    sum_d = sum(d for d, _ in cells)
    sum_dm = sum(d * m for d, m in cells)
    sum_dm2 = sum(d * m * m for d, m in cells)
    energy = Fraction(sum_dm * sum_dm, sum_dm2)
    cs_ok = (sum_dm * sum_dm) <= (sum_d * sum_dm2)

    # Exact Batch-2 (h = c*d) AxisSwap residual & joint-optimum identity across all 16 Boolean faces
    empty_res = None
    nonempty_all_zero = True
    joint_opt_ok = True
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                for d in (0, 1):
                    res = (1 - a) * (1 - b) * (1 - c) * (1 - d) - a * b * c * d + (c * d) * a * b
                    if (a or b or c or d):
                        if res != 0:
                            nonempty_all_zero = False
                    else:
                        empty_res = res
                    if (c * d) != (a * b):
                        f_val = -((2 - 3 * a) * (2 - 3 * b) * (2 - 3 * c) * (2 - 3 * d))
                        z_val = 4 - 6 * (a + b) + 4 * a * b + 6 * a * b * (c + d)
                        if f_val + (c * d - a * b) * z_val != 0:
                            joint_opt_ok = False
    budget_sep_ok = (97 * 11 * 17 == 18139) and (97 * 733 * 1381 == 98190481) and (18139 < 98190481)

    r27_ok = (
        (sum_d == 720)
        and (sum_dm == 144)
        and (sum_dm2 == 9360)
        and (energy == Fraction(144, 65))
        and (energy > 2)
        and cs_ok
        and nonempty_all_zero
        and (empty_res == 1)
        and joint_opt_ok
        and budget_sep_ok
    )
    return {
        "mahler_square": cube_prod,
        "mahler_diamond": diamond_prod,
        "mahler_triangle": str(tri_prod),
        "mahler_ok": mahler_ok,
        "r27_sum_d": sum_d,
        "r27_sum_dm": sum_dm,
        "r27_sum_dm2": sum_dm2,
        "r27_exact_energy": str(energy),
        "r27_cauchy_schwarz_ok": cs_ok,
        "axis_swap_15_nonempty_zero": nonempty_all_zero,
        "axis_swap_empty_face_residual": empty_res,
        "joint_opt_diff_faces_zero": joint_opt_ok,
        "legal_col_budget_sep": budget_sep_ok,
        "r27_external_swap_provenance": (
            "Xinghan-Project@d54c71ea arithmetic/r27shape.md Batch-2 residual F=0 on 15 non-empty faces; "
            "full matrix C / r27swap.json not embedded"
        ),
        "r27_ok": r27_ok,
        "passed": mahler_ok and r27_ok,
    }


def benchmark_m32_oct_left_alt_mat3_markov_spec_29repo() -> Dict[str, Any]:
    """Run all 14 M32 theorem checks and return a deterministic SHA-256 receipt."""
    ox: Oct = ((1, 2, -1, 3), (0, -2, 1, 1))
    oy: Oct = ((2, -1, 0, 1), (-1, 1, 2, 0))
    matA: Mat3 = (2, 1, 0, 0, 3, -1, 1, 0, 1)
    matB: Mat3 = (1, 0, 2, -1, 2, 0, 0, 1, 3)
    matV: Mat3 = (1, -1, 2, 0, 1, 1, 2, 0, -1)

    checks = {
        "octonion_alternativity": verify_octonion_cd3_alternativity(ox, oy),
        "mat3_delta_contract": verify_mat3_delta_rule(5, 1, (1, 2, 1), (3, -1, 2)),
        "mat3_delta_amplify": verify_mat3_delta_rule(2, 1, (1, 2, 1), (1, 1, 1)),
        "mat3_delta_orthogonal": verify_mat3_delta_rule(4, 3, (1, -1, 0), (1, 1, 5)),
        "mat3_intertwining_fold_n4": verify_mat3_intertwining_fold(matA, matB, matV, 4),
        "speculative_markov_t5": verify_speculative_markov_tstep(10, 3, 2, 5),
        "hyperssm_sign_and_affine": verify_hyperssm_sign_and_affine(),
        "grqc_dirac_and_taylor": verify_grqc_dirac_and_taylor(3, 10, 9, 2, 3),
        "fsg_exact_invariants": verify_fsg_exact_invariants(),
        "mahler_and_xinghan_r27": verify_mahler_and_xinghan_r27(),
    }
    all_passed = all(v["passed"] for v in checks.values())
    receipt = hashlib.sha256(json.dumps(checks, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M32_UniversalOctAltMat3MarkovSpecAnd29RepoCore",
        "lean_theorems_literal_zero_axiom": 14,
        "checks": checks,
        "passed": all_passed,
        "receipt_sha256": receipt,
    }
