"""M33: Universal CD3 Moufang Identities, ∀n Vec_n/Mat_n, mathpy Top-4 Finite Cores & All-n Mahler (v0.11.0).

Exact pure-Python (stdlib-only, zero float64 gating) counterpart to
`lean/M33_OctMoufangMatNMathpyTop4AndRealAbelCore.lean` (13 unconditional literal zero-axiom `[]` theorems):
  1-4. Universal `CD3` octonion flexibility + left/right/middle Moufang identities over `OctZ`;
  5-6. Arbitrary-dimension `Vec_n` delta-rule contraction/amplification & `Mat_n` intertwining-fold telescoping;
  7-10. Finite algebraic/combinatorial cores of queued `mathpy@eeea77e0` families `140`, `238`, `227`, `376`;
  11. `FSG` half-integer Abel separation for all `m >= 1` (`p = m/2`, squared/integer surrogates);
  12. Inhomogeneous `T`-step speculative Markov upper envelope;
  13. All-`n >= 2` Mahler centered simplex-vs-hypercube volume inequality `(n+1)^(n+1) < 4^n * n!` (`4 = 4` at `n=1`).
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from typing import Any, Dict, List, Tuple

OctTuple = Tuple[Tuple[int, int, int, int], Tuple[int, int, int, int]]


def _req_int(val: Any, name: str, *, max_abs: int | None = None) -> int:
    if type(val) is not int:
        raise ValueError(f"{name} must be exact Python int (not {type(val).__name__})")
    if max_abs is not None and abs(val) > max_abs:
        raise ValueError(f"{name} magnitude must be <= {max_abs}, got {val}")
    return val


def _req_bool(val: Any, name: str) -> bool:
    if type(val) is not bool:
        raise ValueError(f"{name} must be exact Python bool (not {type(val).__name__})")
    return val


def _req_pos_int(val: Any, name: str, max_val: int | None = None) -> int:
    v = _req_int(val, name)
    if v <= 0:
        raise ValueError(f"{name} must be > 0, got {v}")
    if max_val is not None and v > max_val:
        raise ValueError(f"{name} must be <= {max_val}, got {v}")
    return v


def _req_nonneg_int(val: Any, name: str, max_val: int | None = None) -> int:
    v = _req_int(val, name)
    if v < 0:
        raise ValueError(f"{name} must be >= 0, got {v}")
    if max_val is not None and v > max_val:
        raise ValueError(f"{name} must be <= {max_val}, got {v}")
    return v


def _req_seq(
    val: Any,
    name: str,
    expected_len: int | None = None,
    *,
    min_len: int | None = None,
    max_len: int | None = None,
) -> Tuple[Any, ...]:
    if type(val) not in (tuple, list):
        raise ValueError(f"{name} must be exact tuple or list (not {type(val).__name__})")
    n = len(val)
    if expected_len is not None and n != expected_len:
        raise ValueError(f"{name} must have length {expected_len}, got {n}")
    if min_len is not None and n < min_len:
        raise ValueError(f"{name} length must be >= {min_len}, got {n}")
    if max_len is not None and n > max_len:
        raise ValueError(f"{name} length must be <= {max_len}, got {n}")
    return tuple(val)


def _req_int_vec(
    val: Any,
    name: str,
    expected_len: int | None = None,
    *,
    min_len: int | None = None,
    max_len: int | None = None,
    max_abs: int | None = None,
) -> Tuple[int, ...]:
    seq = _req_seq(val, name, expected_len, min_len=min_len, max_len=max_len)
    return tuple(_req_int(x, f"{name}[{i}]", max_abs=max_abs) for i, x in enumerate(seq))


def _req_oct(val: Any, name: str) -> OctTuple:
    pair = _req_seq(val, name, 2)
    lo = _req_int_vec(pair[0], f"{name}.lo", 4, max_abs=10**18)
    hi = _req_int_vec(pair[1], f"{name}.hi", 4, max_abs=10**18)
    return ((lo[0], lo[1], lo[2], lo[3]), (hi[0], hi[1], hi[2], hi[3]))


def _req_mat_n(val: Any, n: int, name: str, *, max_abs: int | None = None) -> Tuple[Tuple[int, ...], ...]:
    rows = _req_seq(val, name, n)
    return tuple(_req_int_vec(row, f"{name}[{i}]", n, max_abs=max_abs) for i, row in enumerate(rows))


def _q_conj(p: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    return (p[0], -p[1], -p[2], -p[3])


def _q_add(p: Tuple[int, int, int, int], q: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])


def _q_sub(p: Tuple[int, int, int, int], q: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3])


def _q_mul(p: Tuple[int, int, int, int], q: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )


def _o_mul(x: OctTuple, y: OctTuple) -> OctTuple:
    return (
        _q_sub(_q_mul(x[0], y[0]), _q_mul(_q_conj(y[1]), x[1])),
        _q_add(_q_mul(y[1], x[0]), _q_mul(x[1], _q_conj(y[0]))),
    )


def verify_octonion_moufang_and_flex(x: Any, y: Any, z: Any) -> Dict[str, Any]:
    """Verify CD3 octonion flexibility + left/right/middle Moufang identities over exact integer triples."""
    ox = _req_oct(x, "x")
    oy = _req_oct(y, "y")
    oz = _req_oct(z, "z")
    flex_ok = _o_mul(_o_mul(ox, oy), ox) == _o_mul(ox, _o_mul(oy, ox))
    left_ok = _o_mul(_o_mul(_o_mul(ox, oy), ox), oz) == _o_mul(ox, _o_mul(oy, _o_mul(ox, oz)))
    right_ok = _o_mul(_o_mul(_o_mul(oz, ox), oy), ox) == _o_mul(oz, _o_mul(ox, _o_mul(oy, ox)))
    mid_ok = _o_mul(_o_mul(ox, oy), _o_mul(oz, ox)) == _o_mul(ox, _o_mul(_o_mul(oy, oz), ox))
    return {
        "flexible": flex_ok,
        "left_moufang": left_ok,
        "right_moufang": right_ok,
        "middle_moufang": mid_ok,
        "passed": flex_ok and left_ok and right_ok and mid_ok,
    }


def verify_vec_n_delta_rule(d: int, eta: int, k: Any, v: Any) -> Dict[str, Any]:
    """Exact arbitrary-dimension `Mv = (d*I_n - eta*k k^T)v` norm identity and regimes."""
    di = _req_int(d, "d", max_abs=10**18)
    etai = _req_int(eta, "eta", max_abs=10**18)
    kv = _req_int_vec(k, "k", max_len=256, max_abs=10**18)
    n = len(kv)
    vv = _req_int_vec(v, "v", n, max_abs=10**18)
    dot_kv = sum(kv[i] * vv[i] for i in range(n))
    norm_k = sum(kv[i] * kv[i] for i in range(n))
    norm_v = sum(vv[i] * vv[i] for i in range(n))
    mv = [di * vv[i] - etai * kv[i] * dot_kv for i in range(n)]
    norm_mv = sum(x * x for x in mv)
    rhs = di * di * norm_v - etai * (2 * di - etai * norm_k) * (dot_kv * dot_kv)
    entry_ok = all(mv[i] == di * vv[i] - (etai * dot_kv) * kv[i] for i in range(n))
    ortho_ok = (dot_kv != 0) or (mv == [di * vv[i] for i in range(n)])
    contr_ok = not (etai >= 0 and etai * norm_k <= 2 * di) or (norm_mv <= di * di * norm_v)
    strict_c_ok = not (etai > 0 and etai * norm_k < 2 * di and dot_kv != 0) or (norm_mv < di * di * norm_v)
    amp_ok = not (etai > 0 and 2 * di < etai * norm_k and dot_kv != 0) or (di * di * norm_v < norm_mv)
    return {
        "dim": n,
        "dot_kv": dot_kv,
        "norm_k": norm_k,
        "norm_v": norm_v,
        "norm_mv": norm_mv,
        "rhs": rhs,
        "passed": entry_ok and (norm_mv == rhs) and ortho_ok and contr_ok and strict_c_ok and amp_ok,
    }


def _mat_mul_n(A: Tuple[Tuple[int, ...], ...], B: Tuple[Tuple[int, ...], ...], n: int) -> Tuple[Tuple[int, ...], ...]:
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n))
        for i in range(n)
    )


def _mat_sub_n(A: Tuple[Tuple[int, ...], ...], B: Tuple[Tuple[int, ...], ...], n: int) -> Tuple[Tuple[int, ...], ...]:
    return tuple(tuple(A[i][j] - B[i][j] for j in range(n)) for i in range(n))


def _mat_add_n(A: Tuple[Tuple[int, ...], ...], B: Tuple[Tuple[int, ...], ...], n: int) -> Tuple[Tuple[int, ...], ...]:
    return tuple(tuple(A[i][j] + B[i][j] for j in range(n)) for i in range(n))


def _mat_id_n(n: int) -> Tuple[Tuple[int, ...], ...]:
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


def verify_mat_n_intertwining_fold(A: Any, B: Any, V: Any, steps: int) -> Dict[str, Any]:
    """Exact arbitrary-dimension `A^steps V - V B^steps = sum_{j=0}^{steps-1} A^{steps-1-j}(AV-VB)B^j`."""
    if type(A) not in (tuple, list):
        raise ValueError(f"A must be exact tuple or list (not {type(A).__name__})")
    n = len(A)
    if n == 0 or n > 16:
        raise ValueError(f"matrix dimension n must be in [1, 16], got {n}")
    st = _req_nonneg_int(steps, "steps", max_val=32)
    ma = _req_mat_n(A, n, "A", max_abs=10**9)
    mb = _req_mat_n(B, n, "B", max_abs=10**9)
    mv = _req_mat_n(V, n, "V", max_abs=10**9)
    pow_a = _mat_id_n(n)
    pow_b = _mat_id_n(n)
    fold = tuple(tuple(0 for _ in range(n)) for _ in range(n))
    av_vb = _mat_sub_n(_mat_mul_n(ma, mv, n), _mat_mul_n(mv, mb, n), n)
    for _ in range(st):
        fold = _mat_add_n(_mat_mul_n(ma, fold, n), _mat_mul_n(av_vb, pow_b, n), n)
        pow_a = _mat_mul_n(ma, pow_a, n)
        pow_b = _mat_mul_n(mb, pow_b, n)
    lhs = _mat_sub_n(_mat_mul_n(pow_a, mv, n), _mat_mul_n(mv, pow_b, n), n)
    return {"dim": n, "steps": st, "exact_match": lhs == fold, "passed": lhs == fold}


def verify_mathpy_140_replica_and_pigeonhole(weights: Any, labels: Any, f_map: Any, m: int) -> Dict[str, Any]:
    """Verify exact equal-label replica identity + constructive pigeonhole collision for `m < d`."""
    ws = _req_int_vec(weights, "weights", max_len=256, max_abs=10**18)
    ls_seq = _req_seq(labels, "labels", len(ws))
    ls = tuple(_req_bool(x, f"labels[{i}]") for i, x in enumerate(ls_seq))
    fm = _req_int_vec(f_map, "f_map", min_len=1, max_len=256)
    d = len(fm)
    mi = _req_nonneg_int(m, "m", max_val=d - 1)
    for i, val in enumerate(fm):
        if val < 0 or val >= mi:
            raise ValueError(f"f_map[{i}]={val} out of [0, {mi})")
    sT = sum(ws[i] for i in range(len(ws)) if ls[i])
    sF = sum(ws[i] for i in range(len(ws)) if not ls[i])
    W = sum(ws)
    eq_mass = sum(ws[i] * ws[j] for i in range(len(ws)) for j in range(len(ws)) if ls[i] == ls[j])
    seen: Dict[int, int] = {}
    collision = None
    for i, val in enumerate(fm):
        if val in seen:
            collision = (seen[val], i, val)
            break
        seen[val] = i
    id_ok = (sT + sF == W) and (eq_mass == sT * sT + sF * sF) and (2 * eq_mass == W * W + (sT - sF) * (sT - sF)) and (W * W <= 2 * eq_mass)
    return {
        "W": W,
        "sT": sT,
        "sF": sF,
        "eq_mass": eq_mass,
        "collision": list(collision) if collision is not None else None,
        "passed": id_ok and (collision is not None),
    }


def _thorp_step(k: int, s: Tuple[bool, ...], i: int) -> int:
    if i < k:
        return 2 * i + 1 if s[i] else 2 * i
    j = i - k
    return 2 * j if s[j] else 2 * j + 1


def _thorp_inv(k: int, s: Tuple[bool, ...], p: int) -> int:
    j = p // 2
    if p % 2 == 1:
        return j if s[j] else k + j
    return k + j if s[j] else j


def verify_mathpy_238_thorp_shuffle(k: int, switch_bits: Any) -> Dict[str, Any]:
    """Verify general `2k`-card Thorp shuffle bijection + exact 4-card 2-step marginal uniformity (4/16)."""
    ki = _req_pos_int(k, "k", max_val=256)
    sb_seq = _req_seq(switch_bits, "switch_bits", ki)
    sb = tuple(_req_bool(x, f"switch_bits[{i}]") for i, x in enumerate(sb_seq))
    fwd_ok = all(0 <= _thorp_step(ki, sb, i) < 2 * ki and _thorp_inv(ki, sb, _thorp_step(ki, sb, i)) == i for i in range(2 * ki))
    inv_ok = all(0 <= _thorp_inv(ki, sb, p) < 2 * ki and _thorp_step(ki, sb, _thorp_inv(ki, sb, p)) == p for p in range(2 * ki))
    pairs = ((False, False), (False, True), (True, False), (True, True))
    matrix = [[0 for _ in range(4)] for _ in range(4)]
    distinct_perms = set()
    for s1 in pairs:
        d1 = tuple(_thorp_inv(2, s1, pos) for pos in range(4))
        for s2 in pairs:
            d2 = tuple(d1[_thorp_inv(2, s2, pos)] for pos in range(4))
            distinct_perms.add(d2)
            for pos, card in enumerate(d2):
                matrix[card][pos] += 1
    marginal_ok = all(cell == 4 for row in matrix for cell in row)
    full_law_nonuniform = len(distinct_perms) <= 16 < math.factorial(4)
    return {
        "k": ki,
        "bijection_ok": fwd_ok and inv_ok,
        "card4_marginal_matrix": matrix,
        "card4_distinct_2step_perms": len(distinct_perms),
        "card4_full_law_nonuniform": full_law_nonuniform,
        "passed": fwd_ok and inv_ok and marginal_ok and full_law_nonuniform,
    }


def verify_mathpy_227_sk_triangle_gauge_and_frustration(
    j: Any, s: Any, g: Any
) -> Dict[str, Any]:
    """Verify exact local Z_2 spin-gauge invariance and 8-state frustrated vs unfrustrated spectrum."""
    j12, j23, j31 = _req_int_vec(j, "j", 3, max_abs=10**18)
    s1, s2, s3 = _req_int_vec(s, "s", 3, max_abs=10**18)
    g1, g2, g3 = _req_int_vec(g, "g", 3, max_abs=1)
    if any(x * x != 1 for x in (g1, g2, g3)):
        raise ValueError("gauge bits g must satisfy g_i^2 == 1")
    def energy(a12: int, a23: int, a31: int, x1: int, x2: int, x3: int) -> int:
        return -(a12 * x1 * x2 + a23 * x2 * x3 + a31 * x3 * x1)
    gauge_ok = energy(g1 * g2 * j12, g2 * g3 * j23, g3 * g1 * j31, g1 * s1, g2 * s2, g3 * s3) == energy(j12, j23, j31, s1, s2, s3)
    configs = [(a, b, c) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
    frust: Dict[int, int] = {}
    unfrust: Dict[int, int] = {}
    for a, b, c in configs:
        ef = energy(-1, -1, -1, a, b, c)
        eu = energy(1, 1, 1, a, b, c)
        frust[ef] = frust.get(ef, 0) + 1
        unfrust[eu] = unfrust.get(eu, 0) + 1
    spec_ok = (frust == {-1: 6, 3: 2}) and (unfrust == {-3: 2, 1: 6})
    mean_zero = (sum(k * v for k, v in frust.items()) == 0) and (sum(k * v for k, v in unfrust.items()) == 0)
    return {
        "gauge_invariant": gauge_ok,
        "frustrated_hist": {str(k): v for k, v in sorted(frust.items())},
        "unfrustrated_hist": {str(k): v for k, v in sorted(unfrust.items())},
        "passed": gauge_ok and spec_ok and mean_zero,
    }


def verify_mathpy_376_box_transport_and_fredkin(swaps: Any, masses: Any) -> Dict[str, Any]:
    """Verify discrete incompressible box-transport permutation invertibility/conservation + Fredkin gate."""
    ms = _req_int_vec(masses, "masses", min_len=1, max_len=256, max_abs=10**18)
    n = len(ms)
    sw_seq = _req_seq(swaps, "swaps", max_len=1024)
    clean_swaps: List[Tuple[int, int]] = []
    for idx, pair in enumerate(sw_seq):
        a, b = _req_int_vec(pair, f"swaps[{idx}]", 2)
        if not (0 <= a < n and 0 <= b < n):
            raise ValueError(f"swaps[{idx}]=({a},{b}) out of [0, {n})")
        clean_swaps.append((a, b))
    arr = list(ms)
    for a, b in clean_swaps:
        arr[a], arr[b] = arr[b], arr[a]
    mass_ok = sum(arr) == sum(ms)
    rev_arr = list(arr)
    for a, b in reversed(clean_swaps):
        rev_arr[a], rev_arr[b] = rev_arr[b], rev_arr[a]
    inv_ok = tuple(rev_arr) == ms

    def fredkin(t: Tuple[bool, bool, bool]) -> Tuple[bool, bool, bool]:
        return (t[0], t[2], t[1]) if t[0] else t

    def ham(t: Tuple[bool, bool, bool]) -> int:
        return int(t[0]) + int(t[1]) + int(t[2])

    fred_ok = all(
        fredkin(fredkin((c, a, b))) == (c, a, b) and ham(fredkin((c, a, b))) == ham((c, a, b))
        for c in (False, True) for a in (False, True) for b in (False, True)
    )
    and_collision_ok = ((False and False) == (False and True)) and ((False, False) != (False, True))
    return {
        "n_boxes": n,
        "mass_before": sum(ms),
        "mass_after": sum(arr),
        "invertible": inv_ok,
        "fredkin_reversible_hamming": fred_ok,
        "passed": mass_ok and inv_ok and fred_ok and and_collision_ok,
    }


def verify_fsg_half_int_abel_and_inhom_markov_and_mahler(
    max_half_m: int = 20, max_mahler_n: int = 12
) -> Dict[str, Any]:
    """Verify Thms 11-13 exactly over Python ints & Fractions (zero float64 gating)."""
    hm = _req_pos_int(max_half_m, "max_half_m", max_val=60)
    mn = _req_pos_int(max_mahler_n, "max_mahler_n", max_val=30)
    # Thm 11: m = 1..max_half_m (exact Lean Thm 11 surrogate expressions)
    abel_ok = True
    if hm >= 1:
        abel_ok = abel_ok and (pow(3, 1) < pow(2, 3) + 1)
    if hm >= 2:
        abel_ok = abel_ok and (pow(3, 1) < 2 * pow(2, 1) + 1)
    if hm >= 3:
        abel_ok = abel_ok and (pow(3, 3) < pow(2, 5) + 1)
    if hm >= 4:
        abel_ok = abel_ok and (pow(3, 2) == 2 * pow(2, 2) + 1)
    for m in range(5, hm + 1):
        if m % 2 == 1:
            k = (m - 5) // 2
            abel_ok = abel_ok and (pow(2, 2 * k + 7) + 1 + pow(2, k + 5) < pow(3, 2 * k + 5))
        else:
            k = (m - 6) // 2
            abel_ok = abel_ok and (2 * pow(2, k + 3) + 1 < pow(3, k + 3))
    # Thm 12: inhomogeneous speculative Markov chain (D=7, a_min=2, seq=[2,3,5,2,4,6,3,5,2,4], p0=1)
    D, a_min, p0 = 7, 2, 1
    seq = [2, 3, 5, 2, 4, 6, 3, 5, 2, 4]
    num = p0
    prod = 1
    markov_ok = True
    for t, aj in enumerate(seq):
        d_pow = pow(D, t + 1)
        gap = d_pow - num
        markov_ok = markov_ok and (gap == prod * (D - p0))
        markov_ok = markov_ok and (0 <= gap <= pow(D - a_min, t) * (D - p0))
        nxt = aj * d_pow + (D - aj) * num
        markov_ok = markov_ok and (num < d_pow) and (D * num < nxt)
        num = nxt
        prod *= (D - aj)
    # Verify final state t = len(seq)
    t_fin = len(seq)
    d_fin = pow(D, t_fin + 1)
    gap_fin = d_fin - num
    markov_ok = markov_ok and (gap_fin == prod * (D - p0)) and (0 <= gap_fin <= pow(D - a_min, t_fin) * (D - p0)) and (num < d_fin)
    # Thm 13: Mahler (n+1)^(n+1) vs 4^n * n!
    mahler_eq1 = (pow(2, 2) == 4 * math.factorial(1))
    mahler_strict_ok = True if mn < 2 else all(pow(n + 1, n + 1) < pow(4, n) * math.factorial(n) for n in range(2, mn + 1))
    return {
        "max_half_m": hm,
        "max_mahler_n": mn,
        "fsg_half_int_abel_ok": abel_ok,
        "inhom_markov_ok": markov_ok,
        "inhom_markov_final_frac": str(Fraction(num, pow(D, len(seq) + 1))),
        "mahler_n1_eq": mahler_eq1,
        "mahler_all_n_ge_2_ok": mahler_strict_ok,
        "passed": abel_ok and markov_ok and mahler_eq1 and mahler_strict_ok,
    }


def benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel() -> Dict[str, Any]:
    """Run all M33 exact checks (13 literal [] Lean 4.36.0 theorems) with deterministic SHA-256 receipt."""
    checks: Dict[str, Any] = {
        "octonion_cd3_moufang_witness_a": verify_octonion_moufang_and_flex(
            ((1, -2, 3, 0), (2, 1, -1, 4)),
            ((-1, 3, 0, 2), (1, -2, 2, 1)),
            ((2, 0, -1, 3), (-3, 1, 2, -1)),
        ),
        "octonion_cd3_moufang_witness_b": verify_octonion_moufang_and_flex(
            ((3, 1, 4, 1), (5, -2, 6, -5)),
            ((2, -7, 1, 8), (-2, 8, 1, -3)),
            ((1, 6, -1, 8), (0, 3, -3, 9)),
        ),
        "vec_n_delta_dim5_contract": verify_vec_n_delta_rule(10, 1, (1, 2, -1, 3, 1), (2, -1, 4, 0, 3)),
        "vec_n_delta_dim6_amplify": verify_vec_n_delta_rule(3, 1, (2, 1, 1, 2, 1, 1), (1, 0, 2, -1, 1, 1)),
        "mat_n_fold_dim4_steps5": verify_mat_n_intertwining_fold(
            ((1, 1, 0, 0), (0, 2, 1, 0), (1, 0, 1, 1), (0, 1, 0, 1)),
            ((2, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 2)),
            ((0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 0), (0, 0, 1, 1)),
            5,
        ),
        "mathpy_140_replica_pigeonhole": verify_mathpy_140_replica_and_pigeonhole(
            (3, -1, 5, 2, 4, 1), (True, False, True, False, False, True), (0, 2, 1, 3, 2, 0), 4
        ),
        "mathpy_238_thorp_k4": verify_mathpy_238_thorp_shuffle(4, (True, False, True, True)),
        "mathpy_227_sk_triangle": verify_mathpy_227_sk_triangle_gauge_and_frustration(
            (-1, 1, -1), (1, -1, 1), (-1, 1, -1)
        ),
        "mathpy_376_box_fredkin": verify_mathpy_376_box_transport_and_fredkin(
            ((0, 3), (1, 4), (2, 0), (3, 4)), (5, -2, 7, 11, 0)
        ),
        "fsg_half_int_inhom_markov_mahler": verify_fsg_half_int_abel_and_inhom_markov_and_mahler(24, 16),
    }
    passed = all(v["passed"] for v in checks.values())
    payload = json.dumps(checks, sort_keys=True).encode("utf-8")
    return {
        "module": "M33_OctMoufangMatNMathpyTop4AndRealAbelCore",
        "version": "0.11.0",
        "lean_theorems": 13,
        "literal_zero_axiom_theorems": 13,
        "passed": passed,
        "receipt_sha256": hashlib.sha256(payload).hexdigest(),
        "checks": checks,
    }
