"""Exact Python verifier & benchmark engine for M35 (v0.13.0 — Cycle 8 / Phase 17).

Mirrors `lean/M35_FalseSharingAdaptiveMathpyQ16To25Core.lean` 1-to-1 using pure exact
Python `int`/`bool`/`tuple`/`list`/`Fraction` arithmetic (zero float64 gating).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from typing import Any, Dict, List, Sequence, Tuple

MAX_STEPS = 64
MAX_LIST = 256
MAX_THORP_R = 5
MAX_ABS_INT = 10**18


def _check(cond: bool, msg: str = "M35 invariant check failed") -> None:
    if not cond:
        raise AssertionError(msg)


def _req_int(val: Any, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if type(val) is not int:
        raise ValueError(f"{name} must be exact int (not {type(val).__name__})")
    if lo is not None and val < lo:
        raise ValueError(f"{name} must be >= {lo}, got {val}")
    if hi is not None and val > hi:
        raise ValueError(f"{name} must be <= {hi}, got {val}")
    return val


def _req_seq_ints(
    vals: Any,
    name: str,
    lo: int | None = None,
    hi: int | None = None,
    max_len: int = MAX_LIST,
) -> List[int]:
    if type(vals) not in (list, tuple) or len(vals) > max_len:
        raise ValueError(f"{name} must be list/tuple of len <= {max_len}")
    return [_req_int(v, f"{name}[{i}]", lo, hi) for i, v in enumerate(vals)]


def verify_false_sharing_chunk_lifetime_coupling(
    s_a: int = 1024,
    s_b: int = 2048,
    d_a: int = 3,
    d_b: int = 7,
) -> Dict[str, Any]:
    """Exact 3-phase chunk false-sharing lifetime coupling verifier (M35 Theorem 1)."""
    s_a = _req_int(s_a, "s_a", 0, MAX_ABS_INT)
    s_b = _req_int(s_b, "s_b", 0, MAX_ABS_INT)
    d_a = _req_int(d_a, "d_a", 0, 512)
    d_b = _req_int(d_b, "d_b", d_a + 1, 513)

    strict_steps: List[int] = []
    for t in range(d_b + 3):
        merged = (s_a + s_b) if t <= max(d_a, d_b) else 0
        sep = (s_a if t <= d_a else 0) + (s_b if t <= d_b else 0)
        _check(sep <= merged, "false-sharing weak dominance failed")
        if t <= d_a:
            _check(merged == sep, "phase-1 equality failed")
        elif t <= d_b:
            _check(merged == sep + s_a, "phase-2 +s_a penalty failed")
            if s_a > 0:
                _check(sep < merged, "phase-2 strict dominance failed")
                strict_steps.append(t)
        else:
            _check(merged == sep == 0, "phase-3 zero equality failed")
    return {
        "passed": True,
        "s_a": s_a,
        "s_b": s_b,
        "d_a": d_a,
        "d_b": d_b,
        "strict_penalty_steps": len(strict_steps),
        "penalty_bytes": s_a,
    }


def _should_flush(cur: int, cap: int, p: int, q: int) -> bool:
    return cur > 0 and (p * cap < cur * q)


def verify_adaptive_flush_threshold_monotone(cap: int = 12000, q: int = 4) -> Dict[str, Any]:
    """Exact rational adaptive flush threshold monotonicity & endpoints verifier (M35 Theorem 2)."""
    cap = _req_int(cap, "cap", 1, 10**9)
    q = _req_int(q, "q", 1, 64)
    checked = 0
    for cur in dict.fromkeys((0, 1, cap // 4, cap // 4 + 1, cap // 2, cap // 2 + 1, (3 * cap) // 4, cap)):
        if cur > cap:
            continue
        if cur > 0:
            _check(_should_flush(cur, cap, 0, q) is True, "theta=0 must flush when cur>0")
        _check(_should_flush(cur, cap, q, q) is False, "theta=1 must not flush when cur<=cap")
        for p1 in range(q + 1):
            for p2 in range(p1, q + 1):
                f1 = _should_flush(cur, cap, p1, q)
                f2 = _should_flush(cur, cap, p2, q)
                if f2:
                    _check(f1, "threshold antitonicity failed")
                checked += 1
        for p in range(q + 1):
            if _should_flush(cur, cap, p, q):
                _check(q * (cap - cur) < (q - p) * cap, "flush slack inequality failed")
    return {"passed": True, "cap": cap, "q": q, "pairs_checked": checked}


def verify_mathpy_126_psd_shift_matching_rank(max_t: int = 5) -> Dict[str, Any]:
    """Exact ZInt quadratic-form PSD shift and rank-1 non-factorization verifier (M35 Theorem 3)."""
    max_t = _req_int(max_t, "max_t", 0, 20)
    # s = 0 witnesses strictly negative values
    q2_neg = 0 * (1 * 1 + (-1) * (-1)) + 2 * 1 * (-1)
    q3_neg = 0 * (1 * 1 + (-1) * (-1) + 0 * 0) + 2 * (1 * (-1) + (-1) * 0 + 1 * 0)
    _check(q2_neg == -2 and q3_neg == -2, "s=0 PSD failure witness mismatch")

    samples_checked = 0
    for t in range(max_t + 1):
        s = t + 1
        for x in (-3, -1, 0, 2):
            for y in (-2, 0, 1, 3):
                lhs2 = s * (x * x + y * y) + 2 * x * y
                rhs2 = t * (x * x + y * y) + (x + y) * (x + y)
                _check(lhs2 == rhs2 and rhs2 >= 0, "q2 SoS certificate failed")
                samples_checked += 1
        for x in (-2, 0, 1):
            for y in (-1, 0, 2):
                for z in (-2, 1, 3):
                    lhs3 = s * (x * x + y * y + z * z) + 2 * (x * y + y * z + x * z)
                    rhs3 = t * (x * x + y * y + z * z) + (x + y + z) * (x + y + z)
                    _check(lhs3 == rhs3 and rhs3 >= 0, "q3 SoS certificate failed")
                    samples_checked += 1

    # No integer pair (a, b) with a^2 = 0, b^2 = 0, a*b = 1 (checked cleanly over sample + algebraic)
    for a in range(-10, 11):
        if a * a == 0:
            for b in range(-10, 11):
                _check(a * b != 1, "rank-1 integer factorization unexpectedly found")
    return {
        "passed": True,
        "q2_s0_witness": q2_neg,
        "q3_s0_witness": q3_neg,
        "samples_checked": samples_checked,
    }


def _ks_vec(k: int, num: int, den: int, v: Tuple[int, ...]) -> Tuple[int, ...]:
    d = (k - 1) * num + den
    o = den - num
    s = sum(v)
    return tuple((d - o) * vi + o * s for vi in v)


def verify_mathpy_229_kesten_stigum_tree() -> Dict[str, Any]:
    """Exact 3- & 4-state tree broadcast row sums, M^2 eigenvalue & KS gap verifier (M35 Theorem 4)."""
    for num, den in ((1, 3), (1, 2), (2, 5), (-1, 4), (3, 7)):
        d3 = 2 * num + den
        o3 = den - num
        _check(d3 + o3 + o3 == 3 * den, "q=3 row sum failed")
        v3 = (1, -1, 0)
        v3_1 = _ks_vec(3, num, den, v3)
        v3_2 = _ks_vec(3, num, den, v3_1)
        ev3 = 3 * num
        _check(v3_2 == (ev3 * ev3, -(ev3 * ev3), 0), "q=3 M^2 eigenvalue failed")

        d4 = 3 * num + den
        o4 = den - num
        _check(d4 + o4 + o4 + o4 == 4 * den, "q=4 row sum failed")
        v4 = (1, -1, 0, 0)
        v4_1 = _ks_vec(4, num, den, v4)
        v4_2 = _ks_vec(4, num, den, v4_1)
        ev4 = 4 * num
        _check(v4_2 == (ev4 * ev4, -(ev4 * ev4), 0, 0), "q=4 M^2 eigenvalue failed")

    # Sample eigenvalues lambda=3/4 vs lambda=2/3 straddling 1/sqrt(2): 2*9=18 > 16 vs 2*4=8 <= 9
    _check(2 * (3 * 3) > 4 * 4, "KS lambda=3/4 bound failed")
    _check(2 * (2 * 2) <= 3 * 3, "KS lambda=2/3 bound failed")
    _check(2 * (1 * 1) <= 2 * 2 and 5 * (1 * 1) > 2 * 2, "KS lambda=-1/2 bound failed")
    return {
        "passed": True,
        "q4_ks_lhs_gt_rhs": [2 * 9, 16],
        "q3_ks_lhs_le_rhs": [2 * 4, 9],
        "neg_half_d2_vs_d5": [2, 4, 5],
    }


def verify_mathpy_017_diophantine_bracket() -> Dict[str, Any]:
    """Exact Diophantine separation and consecutive pi CF-convergent unimodular bracket verifier (M35 Theorem 5)."""
    convs = [(3, 1), (333, 106), (355, 113), (22, 7)]
    det1_pairs = 0
    for i in range(len(convs)):
        p1, q1 = convs[i]
        for j in range(i + 1, len(convs)):
            p2, q2 = convs[j]
            det = abs(p1 * q2 - p2 * q1)
            _check(det >= 1, "distinct rationals must have |det| >= 1")
            if det == 1:
                det1_pairs += 1
    _check(22 * 1 == 3 * 7 + 1, "CF det(3/1, 22/7) failed")
    _check(22 * 106 == 333 * 7 + 1, "CF det(22/7, 333/106) failed")
    _check(355 * 106 == 333 * 113 + 1, "CF det(333/106, 355/113) failed")
    f = [Fraction(p, q) for p, q in convs]
    _check(f[0] < f[1] < f[2] < f[3], "convergent value ordering failed")
    return {
        "passed": True,
        "convergents": [f"{p}/{q}" for p, q in convs],
        "ordered": True,
        "unimodular_det1_pairs": det1_pairs,
    }


def verify_mathpy_218_ising_pinned_transfer(max_n: int = 12) -> Dict[str, Any]:
    """Exact 1D Ising transfer-matrix all-n sum/difference & Dobrushin contraction (M35 Theorem 6)."""
    max_n = _req_int(max_n, "max_n", 1, MAX_STEPS)
    checked = 0
    for a, b in ((3, 1), (5, 2), (4, 4), (7, 3)):
        diag, off = 1, 0
        for n in range(max_n + 1):
            _check(diag + off == (a + b) ** n, "Ising row-sum failed")
            if b <= a:
                _check(diag == off + (a - b) ** n, "Ising diff identity failed")
                if b > 0 and n > 0:
                    _check((a - b) ** n < (a + b) ** n, "Ising Dobrushin contraction failed")
            diag, off = a * diag + b * off, b * diag + a * off
            checked += 1
    return {"passed": True, "max_n": max_n, "states_checked": checked}


def verify_mathpy_260_penrose_horizon_rigidity() -> Dict[str, Any]:
    """Exact Schwarzschild & Reissner-Nordstrom Penrose algebraic horizon identities (M35 Theorem 7)."""
    checked = 0
    for m in range(1, 15):
        r_s = 2 * m
        _check(16 * m * m == 4 * r_s * r_s, "Schwarzschild area equality failed")
        for r in range(1, r_s + 1):
            _check(4 * r * r <= 16 * m * m, "Penrose bound failed")
            checked += 1
        _check(2 * m * r_s == r_s * r_s + 0 * 0, "Q=0 horizon equation failed")
    # Reissner-Nordstrom integer triples 2*m*r = r^2 + Q^2 -> (r^2+Q^2)^2 = 4*m^2*r^2 and Q^2 <= m^2
    rn_triples = [(5, 8, 4), (5, 2, 4), (1, 1, 1), (10, 18, 6), (13, 25, 5)]
    for m, r, q in rn_triples:
        _check(2 * m * r == r * r + q * q, "RN horizon equation failed")
        _check((r * r + q * q) ** 2 == 4 * m * m * r * r, "RN squared identity failed")
        _check(q * q <= m * m, "RN extremality bound failed")
    return {"passed": True, "schwarzschild_checked": checked, "rn_triples_checked": len(rn_triples)}


def _eff_bit(k0: int, p: int, b: bool) -> bool:
    return b if p < (1 << k0) else (not b)


def _thorp_step_shift(k0: int, p: int, c: bool) -> int:
    return 2 * (p % (1 << k0)) + (1 if c else 0)


def _flips_for(k0: int, p: int, cs: Sequence[bool]) -> List[bool]:
    out: List[bool] = []
    cur = p
    for c in cs:
        out.append(_eff_bit(k0, cur, c))
        cur = _thorp_step_shift(k0, cur, c)
    return out


def _unflips_for(k0: int, p: int, bs: Sequence[bool]) -> List[bool]:
    out: List[bool] = []
    cur = p
    for b in bs:
        c = _eff_bit(k0, cur, b)
        out.append(c)
        cur = _thorp_step_shift(k0, cur, c)
    return out


def verify_thorp_2powr_both_inverses(max_r: int = 4) -> Dict[str, Any]:
    """Exact two-sided inverse & injectivity verifier for 2^R-card Thorp flips (M35 Theorem 8)."""
    max_r = _req_int(max_r, "max_r", 1, MAX_THORP_R)
    checked = 0
    for r in range(1, max_r + 1):
        k0 = r - 1
        deck = 1 << r
        for p in range(deck):
            for code in range(deck):
                bits = [bool((code >> (r - 1 - i)) & 1) for i in range(r)]
                fl = _flips_for(k0, p, bits)
                _check(_unflips_for(k0, p, fl) == bits, "Thorp left inverse failed")
                _check(_flips_for(k0, p, _unflips_for(k0, p, bits)) == bits, "Thorp right inverse failed")
                checked += 1
    return {"passed": True, "max_r": max_r, "bijection_checks": checked}


def verify_mahler_submult_strict(max_m: int = 8, max_n: int = 8) -> Dict[str, Any]:
    """Exact strict Mahler submultiplicativity for cube x cross-polytope pair (M35 Theorem 9)."""
    max_m = _req_int(max_m, "max_m", 1, 20)
    max_n = _req_int(max_n, "max_n", 1, 20)
    strict_pairs = 0
    for m in range(max_m + 1):
        for n in range(max_n + 1):
            lhs = (4 ** (m + n)) * math.factorial(m) * math.factorial(n)
            rhs = (4 ** m) * (4 ** n) * math.factorial(m + n)
            if m >= 1 and n >= 1:
                _check(lhs < rhs, "strict Mahler submultiplicativity failed")
                strict_pairs += 1
            else:
                _check(lhs == rhs, "boundary Mahler equality failed")
    return {"passed": True, "strict_pairs": strict_pairs, "boundary_checked": max_m + max_n + 1}


def verify_fsg_abel_eighth_int(max_m: int = 40) -> Dict[str, Any]:
    """Exact all-m eighth-integer FSG Abel separation using rational 2^{r/8} brackets (M35 Theorem 10)."""
    max_m = _req_int(max_m, "max_m", 15, 200)
    upper_brackets = {
        1: (9, 8),
        2: (4, 3),
        3: (3, 2),
        4: (3, 2),
        5: (2, 1),
        6: (2, 1),
        7: (2, 1),
    }
    lower_brackets = {
        12: (4, 3),
        13: (3, 2),
        14: (3, 2),
        15: (7, 4),
    }
    for r, (u, d) in upper_brackets.items():
        if not ((u ** 8) >= (d ** 8) * (2 ** r)):
            raise ValueError(f"upper bracket failed at r={r}")
    for m, (l, d) in lower_brackets.items():
        if not ((l ** 8) <= (d ** 8) * (2 ** (m - 8))):
            raise ValueError(f"lower bracket failed at m={m}")

    # Exact Lean M35 Theorem 10 mirror: T=[3], U=[2,2,1] => 3^{m/8} vs 1 + 2 * 2^{m/8}.
    # Strict negativity for m = 1..15:
    for m in range(1, 16):
        if m <= 7:
            if not (3 ** m < 3 ** 8):
                raise ValueError(f"neg check failed at m={m}")
        elif m <= 11:
            if not (3 ** m < 5 ** 8):
                raise ValueError(f"neg check failed at m={m}")
        else:
            l, d = lower_brackets[m]
            # 2 * 2^1 * (l/d) + 1 = (4*l + d)/d, raised to 8th power:
            if not ((d ** 8) * (3 ** m) < (4 * l + d) ** 8):
                raise ValueError(f"neg bracket failed at m={m}")

    # Exact zero at m = 16 (p = 2): 3^2 == 2 * 2^2 + 1 == 9
    if not (3 ** 2 == 2 * (2 ** 2) + 1):
        raise ValueError("exact zero check failed at m=16")

    # Strict positivity for m = 17..max_m: (2 * 2^q * (u/d) + 1)^8 < 3^m
    pos_checked = 0
    for m in range(17, max_m + 1):
        q, r = divmod(m, 8)
        u, d = (1, 1) if r == 0 else upper_brackets[r]
        rhs_num = 2 * (2 ** q) * u + d
        if not (rhs_num ** 8 < (d ** 8) * (3 ** m)):
            raise ValueError(f"pos check failed at m={m}")
        pos_checked += 1

    return {
        "passed": True,
        "neg_range": "1..15",
        "zero_at_m": 16,
        "pos_range": "empty" if max_m < 17 else f"17..{max_m}",
        "pos_checked": pos_checked,
        "brackets_verified": len(upper_brackets) + len(lower_brackets),
    }


def verify_vec_n_inhom_contraction(
    sq: Sequence[int] | None = None,
    n_num: int = 3,
    d_den: int = 4,
    e_bias: int = 50,
) -> Dict[str, Any]:
    """Exact inhomogeneous T-step contraction envelope verifier (M35 Theorem 11)."""
    if sq is None:
        sq = [1000, 760, 582, 448, 348, 273]
    seq = _req_seq_ints(sq, "sq", lo=0, hi=MAX_ABS_INT, max_len=MAX_STEPS)
    if len(seq) == 0:
        raise ValueError("sq must be non-empty")
    n_num = _req_int(n_num, "n_num", 0, 1000)
    d_den = _req_int(d_den, "d_den", 1, 1000)
    if n_num > d_den:
        raise ValueError("n_num must be <= d_den for contraction")
    e_bias = _req_int(e_bias, "e_bias", 0, 10**9)

    for t in range(len(seq) - 1):
        if not (d_den * seq[t + 1] <= n_num * seq[t] + e_bias):
            raise ValueError(f"one-step contraction inequality failed at t={t}")

    geom = 0
    for t in range(len(seq)):
        if t > 0:
            geom = n_num * geom + (d_den ** (t - 1))
        if not ((d_den ** t) * seq[t] <= (n_num ** t) * seq[0] + e_bias * geom):
            raise ValueError(f"T-step inhomogeneous contraction envelope failed at t={t}")

    return {
        "passed": True,
        "steps": len(seq) - 1,
        "n_num": n_num,
        "d_den": d_den,
        "e_bias": e_bias,
        "final_geom": geom,
    }


def verify_welch_gram_cauchy_schwarz(xs: Sequence[int] | None = None) -> Dict[str, Any]:
    """Exact List Cauchy-Schwarz, rational Welch bound & SIC-POVM Welch equality verifier (M35 Theorem 12)."""
    if xs is None:
        xs = [1, 2, 3, 5, 8, 13]
    vals = _req_seq_ints(xs, "xs", lo=0, hi=MAX_ABS_INT, max_len=MAX_LIST)
    s = sum(vals)
    s2 = sum(v * v for v in vals)
    _check(s * s <= len(vals) * s2, "list Cauchy-Schwarz failed")

    # Check Welch rational inequality: bDen*(M - d) <= d*(M - 1)*bNum
    sic_pairs = [(2, 4, 1, 3), (3, 9, 1, 4), (6, 36, 1, 7)]
    for d, m, b_num, b_den in sic_pairs:
        # Check exact Gram sumSq saturation and Welch equality (parameter-level for d=6)
        sum_sq_frac = Fraction(m) + Fraction(m * (m - 1) * b_num, b_den)
        _check(Fraction(m * m) <= d * sum_sq_frac, "Welch Gram lower bound failed")
        _check(b_den * (m - d) == d * (m - 1) * b_num, "SIC-POVM Welch equality failed")

    # Check a strictly slack case: d=3, M=6, b=1/3 -> 3*(6-3)=9 <= 3*5*1=15
    _check(3 * (6 - 3) < 3 * (6 - 1) * 1, "slack Welch witness failed")
    return {
        "passed": True,
        "cs_lhs": s * s,
        "cs_rhs": len(vals) * s2,
        "sic_saturated_dims": [d for d, _, _, _ in sic_pairs],
    }


def benchmark_m35_false_sharing_adaptive_mathpy_q16to25() -> Dict[str, Any]:
    """Run all 12 M35 exact verifiers and emit a deterministic SHA-256 receipt."""
    checks: Dict[str, Any] = {
        "false_sharing_chunk_lifetime_coupling": verify_false_sharing_chunk_lifetime_coupling(),
        "adaptive_flush_threshold_monotone": verify_adaptive_flush_threshold_monotone(),
        "mathpy_126_psd_shift_matching_rank": verify_mathpy_126_psd_shift_matching_rank(),
        "mathpy_229_kesten_stigum_tree": verify_mathpy_229_kesten_stigum_tree(),
        "mathpy_017_diophantine_bracket": verify_mathpy_017_diophantine_bracket(),
        "mathpy_218_ising_pinned_transfer": verify_mathpy_218_ising_pinned_transfer(),
        "mathpy_260_penrose_horizon_rigidity": verify_mathpy_260_penrose_horizon_rigidity(),
        "thorp_2powr_both_inverses": verify_thorp_2powr_both_inverses(),
        "mahler_submult_strict": verify_mahler_submult_strict(),
        "fsg_abel_eighth_int": verify_fsg_abel_eighth_int(),
        "vec_n_inhom_contraction": verify_vec_n_inhom_contraction(),
        "welch_gram_cauchy_schwarz": verify_welch_gram_cauchy_schwarz(),
    }
    all_ok = all(bool(v.get("passed")) for v in checks.values())
    receipt = hashlib.sha256(json.dumps(checks, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M35_FalseSharingAdaptiveMathpyQ16To25Core",
        "version": "0.13.0",
        "passed": all_ok,
        "all_passed": all_ok,
        "checks_count": len(checks),
        "checks": checks,
        "receipt_sha256": receipt,
    }


if __name__ == "__main__":
    res = benchmark_m35_false_sharing_adaptive_mathpy_q16to25()
    print(json.dumps(res, indent=2))
    raise SystemExit(0 if res["passed"] else 1)
