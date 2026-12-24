"""Exact Python verifier & benchmark engine for M37 (v0.15.0 — Cycle 10 / Phase 19).

Mirrors `lean/M37_AdaptiveScaleMathpyQ31To40Core.lean` 1-to-1 using pure exact
Python `int`/`bool`/`tuple`/`list` arithmetic (zero float64 gating, `-O`-safe
`ValueError` guards with zero bare `assert` statements).
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List, Sequence, Tuple

MAX_LIST = 256
MAX_BINOM_N = 32
MAX_ABEL_M = 160
MAX_THORP_R = 6
GAP_INF = 1000000


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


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


def _select_theta4(n: int) -> Tuple[int, int]:
    if n <= 150:
        return (1, 1)
    if n <= 350:
        return (1, 1)
    if n <= 750:
        return (1, 4)
    return (3, 20)


def _select_joint(n: int) -> Tuple[int, int, int]:
    if n <= 150:
        return (1, 1, GAP_INF)
    if n <= 350:
        return (1, 1, 2)
    return (1, 4, 0)


def _should_flush(cur: int, cap: int, p: int, q: int) -> bool:
    return cur > 0 and (p * cap < cur * q)


def _joint_flush(cur: int, cap: int, p: int, q: int, gap: int, span: int) -> bool:
    return _should_flush(cur, cap, p, q) or (gap < span)


def verify_adaptive_scale_selector_monotone(cap: int = 12000) -> Dict[str, Any]:
    """Verify monotonicity of selectTheta4 (θ-slice of sel_fitted_4tier) and selectJoint in N (M37 Theorem 1; GAP_INF=1000000 is a finite sentinel, and sel_mono_theta is tested in Phase 19)."""
    cap = _req_int(cap, "cap", 1, 10**9)
    ns = (0, 100, 150, 151, 200, 350, 351, 500, 750, 751, 1000, 2000)
    curs = tuple(sorted({0, 1, (3 * cap) // 20, (3 * cap) // 20 + 1, cap // 4, cap // 4 + 1, cap // 2, cap}))
    spans = (0, 1, 2, 3, 5, GAP_INF, GAP_INF + 1)
    checked = 0
    for i in range(len(ns)):
        p1, q1 = _select_theta4(ns[i])
        jp1, jq1, jg1 = _select_joint(ns[i])
        for j in range(i, len(ns)):
            p2, q2 = _select_theta4(ns[j])
            jp2, jq2, jg2 = _select_joint(ns[j])
            _require(p2 * q1 <= p1 * q2, "selectTheta4 not weakly decreasing")
            _require(jp2 * jq1 <= jp1 * jq2 and jg2 <= jg1, "selectJoint not weakly decreasing")
            for cur in curs:
                if cur > cap:
                    continue
                if _should_flush(cur, cap, p1, q1):
                    _require(_should_flush(cur, cap, p2, q2), "shouldFlush monotonicity violated")
                for span in spans:
                    if _joint_flush(cur, cap, jp1, jq1, jg1, span):
                        _require(_joint_flush(cur, cap, jp2, jq2, jg2, span), "jointFlush monotonicity violated")
                    checked += 1
            # Verify cur = cap + 1 boundary preserves monotonicity without changing checked count.
            if _should_flush(cap + 1, cap, p1, q1):
                _require(_should_flush(cap + 1, cap, p2, q2), "shouldFlush monotonicity violated at cap + 1")
            for span in spans:
                if _joint_flush(cap + 1, cap, jp1, jq1, jg1, span):
                    _require(_joint_flush(cap + 1, cap, jp2, jq2, jg2, span), "jointFlush monotonicity violated at cap + 1")
    return {"passed": True, "cap": cap, "pairs_checked": checked}


def verify_held_out_split_disjoint(train_end: int = 10, total: int = 20) -> Dict[str, Any]:
    """Verify index-split disjointness [1..train_end] vs [train_end+1..total] (M37 Theorem 2)."""
    train_end = _req_int(train_end, "train_end", 1, 1000)
    total = _req_int(total, "total", train_end + 1, 2000)
    train = set(range(1, train_end + 1))
    heldout = set(range(train_end + 1, total + 1))
    _require(train.isdisjoint(heldout), "splits overlap")
    _require(train | heldout == set(range(1, total + 1)), "splits do not cover 1..total")
    _require(len(train) + len(heldout) == total, "split sizes mismatch")
    return {"passed": True, "train_count": len(train), "heldout_count": len(heldout), "total": total}


def verify_mathpy_020_quartic_local_squarefree_core(max_n: int = 200) -> Dict[str, Any]:
    """Verify local non-divisibility 4∤n⁴+1, 9∤n⁴+1, 25∤n⁴+2 & contrast over 0..max_n (by mod 4, 9, 25 periodicity, max_n >= 25 covers all residue classes; M37 Theorem 3)."""
    max_n = _req_int(max_n, "max_n", 25, 2000)
    for n in range(max_n + 1):
        n4 = n * n * n * n
        _require((n4 + 1) % 4 != 0, f"4 divides n^4+1 at n={n}")
        _require((n4 + 1) % 9 != 0, f"9 divides n^4+1 at n={n}")
        _require((n4 + 2) % 25 != 0, f"25 divides n^4+2 at n={n}")
        _require((4 * (n4 + 1)) % 4 == 0, f"4 failed to divide 4*(n^4+1) at n={n}")
    return {"passed": True, "checked_up_to": max_n}


def verify_mathpy_137_onetape_crossing_exponent_core(max_t: int = 32) -> Dict[str, Any]:
    """Verify t⁴ < t⁵ (t^{2/5} < t^{1/2}) & crossing-sequence sum bound (M37 Theorem 4)."""
    max_t = _req_int(max_t, "max_t", 2, 1000)
    for t in range(2, max_t + 1):
        _require(t ** 4 < t ** 5, f"t^4 < t^5 failed at t={t}")
    samples = [([5, 7, 6, 9], 5, 27), ([10, 10, 12], 10, 32), ([], 4, 0)]
    for xs, B, T in samples:
        _require(all(x >= B for x in xs) and sum(xs) <= T, "invalid sample")
        _require(len(xs) * B <= T, "crossing bound violated")
    return {"passed": True, "max_t": max_t, "samples_checked": len(samples)}


def verify_mathpy_173_seymour_oriented_graph_core() -> Dict[str, Any]:
    """Verify all 27 3-vertex oriented graphs & 5-vertex C5² tournament witness (M37 Theorem 5)."""
    def has_seymour(adj: List[List[bool]]) -> bool:
        n = len(adj)
        for u in range(n):
            n1 = {w for w in range(n) if adj[u][w]}
            n2 = {
                w for w in range(n)
                if w != u and not adj[u][w] and any(adj[u][v] and adj[v][w] for v in range(n))
            }
            if len(n2) >= len(n1):
                return True
        return False

    count3 = 0
    for e01 in (0, 1, 2):
        for e02 in (0, 1, 2):
            for e12 in (0, 1, 2):
                adj = [[False] * 3 for _ in range(3)]
                for (u, v, e) in ((0, 1, e01), (0, 2, e02), (1, 2, e12)):
                    if e == 1:
                        adj[u][v] = True
                    elif e == 2:
                        adj[v][u] = True
                _require(all(not adj[i][i] for i in range(3)), "loop in adj3")
                _require(has_seymour(adj), f"Seymour failed on {(e01, e02, e12)}")
                count3 += 1

    adj5 = [[((v - u) % 5) in (1, 2) for v in range(5)] for u in range(5)]
    for u in range(5):
        _require(not adj5[u][u], "loop in C5^2")
        for v in range(5):
            if adj5[u][v]:
                _require(not adj5[v][u], "asymmetry violated in C5^2")
        n1 = sum(1 for w in range(5) if adj5[u][w])
        n2 = sum(
            1 for w in range(5)
            if w != u and not adj5[u][w] and any(adj5[u][v] and adj5[v][w] for v in range(5))
        )
        _require(n1 == 2 and n2 == 2, f"C5^2 degree mismatch at {u}: {n1}, {n2}")
    return {"passed": True, "oriented_3vertex_checked": count3, "c5sq_n1_n2": [2, 2]}


def verify_mathpy_003_dirichlet_euler_factor_core(max_n: int = 20) -> Dict[str, Any]:
    """Verify geometric Euler-factor identity, n⁴<n⁷<n⁸ & denominator positivity (M37 Theorem 6)."""
    max_n = _req_int(max_n, "max_n", 2, 100)
    geom_checked = 0
    for x in (-3, -1, 0, 1, 2, 5):
        for N in range(0, 8):
            g = sum(x ** k for k in range(N + 1))
            _require((1 - x) * g == 1 - x ** (N + 1), "Euler factor identity failed")
            geom_checked += 1
    for n in range(2, max_n + 1):
        _require(n ** 4 < n ** 7 < n ** 8, f"strip ordering failed at n={n}")
    primes = [2, 3, 5, 7, 11]
    for k in range(1, 5):
        prod = 1
        for p in primes:
            prod *= (p ** k - 1)
        _require(prod > 0, "Euler denominator non-positive")
    return {"passed": True, "geom_identities_checked": geom_checked, "max_n": max_n}


def verify_mathpy_049_stable_coord_triangular_jacobian_core() -> Dict[str, Any]:
    """Verify triangular invertibility, stable extension & unitriangular det=1 (M37 Theorem 7)."""
    polys = [lambda x: x * x + 1, lambda x: x ** 3 - 2 * x + 5, lambda x: -3 * x]
    checked = 0
    for f in polys:
        for x in (-3, -1, 0, 2, 4):
            for y in (-2, 0, 3):
                fx, fy = x, y + f(x)
                ix, iy = fx, fy - f(fx)
                _require((ix, iy) == (x, y), "triInv(triFwd) failed")
                bx, by = x, y - f(x)
                _require((bx, by + f(bx)) == (x, y), "triFwd(triInv) failed")
                for w in (-1, 2):
                    sx, sy, sw = x, y + f(x), w
                    _require((sx, sy - f(sx), sw) == (x, y, w), "stabInv(stabFwd) failed")
                    bsx, bsy, bsw = x, y - f(x), w
                    _require((bsx, bsy + f(bsx), bsw) == (x, y, w), "stabFwd(stabInv) failed")
                checked += 1
    for a in (-2, 0, 3):
        _require(1 * 1 - a * 0 == 1, "2x2 unitri det != 1")
        for b in (-1, 2):
            for c in (-3, 4):
                det3 = 1 * (1 * 1 - c * 0) - a * (0 * 1 - c * 0) + b * (0 * 0 - 1 * 0)
                _require(det3 == 1, "3x3 unitri det != 1")
    return {"passed": True, "triangular_cases_checked": checked}


def verify_fsg_abel_thirtysecond_int_exponent_sep(max_m: int = 128) -> Dict[str, Any]:
    """Exact rational-bracket verifier for FSG Abel separation at p = m/32 (M37 Theorem 8)."""
    max_m = _req_int(max_m, "max_m", 96, MAX_ABEL_M)
    neg_brackets: Dict[int, Tuple[int, int]] = {
        47: (4, 3), 48: (4, 3), 49: (4, 3), 50: (4, 3),
        51: (3, 2), 52: (3, 2), 53: (3, 2), 54: (3, 2),
        55: (3, 2), 56: (3, 2),
        57: (5, 3), 58: (5, 3), 59: (5, 3),
        60: (7, 4), 61: (9, 5), 62: (13, 7), 63: (27, 14),
    }
    pos_brackets: Dict[int, Tuple[int, int]] = {
        1: (27, 26), 2: (14, 13), 3: (10, 9), 4: (8, 7), 5: (6, 5),
        6: (5, 4), 7: (5, 4),
        8: (4, 3), 9: (4, 3), 10: (4, 3),
        11: (3, 2), 12: (3, 2), 13: (3, 2), 14: (3, 2),
        15: (3, 2), 16: (3, 2), 17: (3, 2), 18: (3, 2),
        **{r: (2, 1) for r in range(19, 32)},
    }
    for m in range(1, 32):
        _require(3 ** m < 3 ** 32, f"m={m} bound failed")
    for m in range(32, 47):
        _require(3 ** m < 5 ** 32, f"m={m} bound failed")
    _require(3 ** 47 > 5 ** 32, "sharp cutoff check failed")
    for m, (l, d) in neg_brackets.items():
        r = m - 32
        _require(d > 0 and (l ** 32) <= (d ** 32) * (2 ** r), f"neg bracket lower failed m={m}")
        _require((d ** 32) * (3 ** m) < (4 * l + d) ** 32, f"neg bracket sep failed m={m}")
    _require(3 ** 2 == 2 * (2 ** 2) + 1, "m=64 exact zero failed")
    pos_checked = 0
    for m in range(65, max_m + 1):
        k, r = divmod(m - 64, 32)
        if r == 0:
            _require(k >= 1 and 2 * (2 ** (3 + k - 1)) + 1 < 3 ** (3 + k - 1), f"r=0 failed m={m}")
        else:
            u, d = pos_brackets[r]
            _require(d > 0 and (d ** 32) * (2 ** r) <= (u ** 32), f"pos bracket upper failed r={r}")
            _require((8 * (2 ** k) * u + d) ** 32 < (d ** 32) * (3 ** m), f"pos sep failed m={m}")
        pos_checked += 1
    return {
        "passed": True,
        "neg_range": "1..63",
        "zero_at_m": 64,
        "pos_range": f"65..{max_m}",
        "pos_checked": pos_checked,
        "neg_brackets": len(neg_brackets),
        "pos_brackets": len(pos_brackets),
    }


def verify_mahler_central_binom_sharp_sqrt_sandwich(max_n: int = 20) -> Dict[str, Any]:
    """Verify sharp (2n+1)C(2n,n)² ≤ 4^{2n} ≤ (4n+1)C(2n,n)² (M37 Theorem 9)."""
    max_n = _req_int(max_n, "max_n", 0, MAX_BINOM_N)
    for n in range(max_n + 1):
        c = math.comb(2 * n, n)
        p4_2n = 4 ** (2 * n)
        _require((2 * n + 1) * c * c <= p4_2n <= (4 * n + 1) * c * c, f"sharp sandwich failed at n={n}")
    return {"passed": True, "max_n": max_n}


def _thorp_apply_pairs(cs: Sequence[bool], xs: Sequence[int], ys: Sequence[int]) -> List[int]:
    out: List[int] = []
    for c, x, y in zip(cs, xs, ys):
        out.extend((y, x) if c else (x, y))
    return out


def verify_thorp_2powr_deck_orbit_count_identity(r: int = 4) -> Dict[str, Any]:
    """Verify Burnside orbit count & deck-level round-trip involution (M37 Theorem 10)."""
    r = _req_int(r, "r", 0, MAX_THORP_R)
    n = 1 << r
    cs = [bool(((j * 7 + 3) ^ r) & 1) for j in range(n)]
    fixed = sum(0 if c else 2 for c in cs)
    swaps = sum(1 if c else 0 for c in cs)
    orbits = fixed + swaps
    _require(fixed + 2 * swaps == 2 * n, "Burnside partition violated")
    _require(orbits + swaps == 2 * n and n <= orbits <= 2 * n, "orbit bounds violated")
    xs = list(range(n))
    ys = list(range(n, 2 * n))
    once = _thorp_apply_pairs(cs, xs, ys)
    once_fixed = 0
    for j in range(n):
        exp_pair = [ys[j], xs[j]] if cs[j] else [xs[j], ys[j]]
        _require(once[2 * j : 2 * j + 2] == exp_pair, f"Thorp pair action mismatch at j={j}")
        if not cs[j]:
            once_fixed += 2
    _require(once_fixed == fixed and sorted(once) == list(range(2 * n)), "Thorp fixed/perm mismatch")
    twice = _thorp_apply_pairs(cs, once[0::2], once[1::2])
    interleaved = [val for pair in zip(xs, ys) for val in pair]
    _require(twice == interleaved, "deck round-trip involution failed")
    for bmask in ([False] * n, [True] * n):
        b_once = _thorp_apply_pairs(bmask, xs, ys)
        for j in range(n):
            exp_b = [ys[j], xs[j]] if bmask[j] else [xs[j], ys[j]]
            _require(b_once[2 * j : 2 * j + 2] == exp_b, "boundary Thorp mask action mismatch")
        b_twice = _thorp_apply_pairs(bmask, b_once[0::2], b_once[1::2])
        _require(b_twice == interleaved, "boundary Thorp mask round-trip failed")
    return {"passed": True, "r": r, "deck_size": 2 * n, "fixed": fixed, "swaps": swaps, "orbits": orbits}


def verify_vec_n_lyapunov_inhom_seq_and_budget_mono(
    vec: Sequence[int] | None = None,
    cs: Sequence[int] | None = None,
    ds: Sequence[int] | None = None,
    init_budget: int = 100,
) -> Dict[str, Any]:
    """Verify inhomogeneous VecN comparison envelope & BudgetOp monotonicity (M37 Theorem 11).

    Note: default `cs=[1, -2, 1, 3], ds=[1, 2, 1, 4]` tests an *expanding* envelope
    (`prod_c_sq=36 <= prod_d_sq=64`), not contraction; empty `vec=[]`/`cs=ds=[]` are
    accepted vacuously matching the Lean induction.
    """
    if vec is None:
        vec = [3, -4, 5, -2]
    if cs is None:
        cs = [1, -2, 1, 3]
    if ds is None:
        ds = [1, 2, 1, 4]
    v = _req_seq_ints(vec, "vec", lo=-10**6, hi=10**6, max_len=MAX_LIST)
    c_seq = _req_seq_ints(cs, "cs", lo=-1000, hi=1000, max_len=32)
    d_seq = _req_seq_ints(ds, "ds", lo=-1000, hi=1000, max_len=32)
    init_budget = _req_int(init_budget, "init_budget", 0, 10**9)
    _require(len(c_seq) == len(d_seq), "cs and ds must have equal length")
    for i, (ci, di) in enumerate(zip(c_seq, d_seq)):
        _require(ci * ci <= di * di, f"c^2 <= d^2 failed at index {i}")

    norm0 = sum(x * x for x in v)
    cur = list(v)
    prod_c = 1
    prod_d = 1
    for ci, di in zip(c_seq, d_seq):
        cur = [ci * x for x in cur]
        prod_c *= ci * ci
        prod_d *= di * di
    norm_end = sum(x * x for x in cur)
    _require(norm_end == prod_c * norm0 and norm_end <= prod_d * norm0, "inhom envelope violated")

    def run_ops(st: Tuple[int, int, int], ops: Sequence[Tuple[str, int]]) -> Tuple[int, int, int]:
        bal, spent, ref = st
        for kind, k in ops:
            if kind == "spend":
                if k <= bal:
                    bal -= k
                    spent += k
            else:
                bal += k
                ref += k
            _require(bal + spent == st[0] + st[1] + (ref - st[2]), "budget invariant broken")
        return (bal, spent, ref)

    ops1 = [("spend", 30), ("refund", 15)]
    ops2 = [("spend", 120), ("spend", 40), ("refund", 10)]
    st0 = (init_budget, 0, 0)
    st1 = run_ops(st0, ops1)
    st12_seq = run_ops(st1, ops2)
    st12_cat = run_ops(st0, ops1 + ops2)
    _require(st12_seq == st12_cat, "runBudget append composition failed")
    _require(st0[1] <= st1[1] <= st12_seq[1] and st0[2] <= st1[2] <= st12_seq[2], "budget monotonicity failed")
    return {
        "passed": True,
        "dim": len(v),
        "norm0": norm0,
        "prod_c_sq": prod_c,
        "prod_d_sq": prod_d,
        "final_state": list(st12_seq),
    }


def verify_welch_mercedes_zsqrt3_exact_tight_frame() -> Dict[str, Any]:
    """Verify exact Z[√3] Mercedes-Benz Welch ETF (N=3, d=2) & Parseval identity (M37 Theorem 12)."""
    def s3_add(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] + v[0], u[1] + v[1])

    def s3_mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def dot2(u: Tuple[Tuple[int, int], Tuple[int, int]], v: Tuple[Tuple[int, int], Tuple[int, int]]) -> Tuple[int, int]:
        return s3_add(s3_mul(u[0], v[0]), s3_mul(u[1], v[1]))

    verts = [
        ((2, 0), (0, 0)),
        ((-1, 0), (0, 1)),
        ((-1, 0), (0, -1)),
    ]
    gram_sq = (0, 0)
    for i, vi in enumerate(verts):
        _require(dot2(vi, vi) == (4, 0), f"norm failed i={i}")
        for j, vj in enumerate(verts):
            ip = dot2(vi, vj)
            if i != j:
                _require(ip == (-2, 0), f"off-diag ip failed i={i},j={j}")
            gram_sq = s3_add(gram_sq, s3_mul(ip, ip))
    n0 = dot2(verts[0], verts[0])
    off = dot2(verts[0], verts[1])
    _require(s3_mul((2, 0), gram_sq) == s3_mul((9, 0), s3_mul(n0, n0)), "Welch equality failed")
    _require(s3_mul((4, 0), s3_mul(off, off)) == s3_mul(n0, n0), "off-diag bound failed")

    checked = 0
    for a0 in (-2, 0, 3):
        for b0 in (-1, 2):
            for a1 in (-1, 1, 2):
                for b1 in (-2, 0, 1):
                    x = ((a0, b0), (a1, b1))
                    lhs = (0, 0)
                    for v in verts:
                        ip = dot2(v, x)
                        lhs = s3_add(lhs, s3_mul(ip, ip))
                    rhs = s3_mul((6, 0), dot2(x, x))
                    _require(lhs == rhs, "Parseval tight-frame identity failed")
                    checked += 1
    return {"passed": True, "N": 3, "d": 2, "gram_sum_sq": list(gram_sq), "parseval_points_checked": checked}


def benchmark_m37_adaptive_scale_mathpy_q31to40() -> Dict[str, Any]:
    """Run all 12 M37 exact verifiers and emit a deterministic SHA-256 receipt."""
    checks: Dict[str, Any] = {
        "adaptive_scale_selector_monotone": verify_adaptive_scale_selector_monotone(),
        "held_out_split_disjoint": verify_held_out_split_disjoint(),
        "mathpy_020_quartic_local_squarefree_core": verify_mathpy_020_quartic_local_squarefree_core(),
        "mathpy_137_onetape_crossing_exponent_core": verify_mathpy_137_onetape_crossing_exponent_core(),
        "mathpy_173_seymour_oriented_graph_core": verify_mathpy_173_seymour_oriented_graph_core(),
        "mathpy_003_dirichlet_euler_factor_core": verify_mathpy_003_dirichlet_euler_factor_core(),
        "mathpy_049_stable_coord_triangular_jacobian_core": verify_mathpy_049_stable_coord_triangular_jacobian_core(),
        "fsg_abel_thirtysecond_int_exponent_sep": verify_fsg_abel_thirtysecond_int_exponent_sep(),
        "mahler_central_binom_sharp_sqrt_sandwich": verify_mahler_central_binom_sharp_sqrt_sandwich(),
        "thorp_2powr_deck_orbit_count_identity": verify_thorp_2powr_deck_orbit_count_identity(),
        "vec_n_lyapunov_inhom_seq_and_budget_mono": verify_vec_n_lyapunov_inhom_seq_and_budget_mono(),
        "welch_mercedes_zsqrt3_exact_tight_frame": verify_welch_mercedes_zsqrt3_exact_tight_frame(),
    }
    all_ok = all(bool(v.get("passed")) for v in checks.values())
    receipt = hashlib.sha256(json.dumps(checks, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M37_AdaptiveScaleMathpyQ31To40Core",
        "version": "0.15.0",
        "passed": all_ok,
        "all_passed": all_ok,
        "checks_count": len(checks),
        "checks": checks,
        "receipt_sha256": receipt,
    }


if __name__ == "__main__":
    res = benchmark_m37_adaptive_scale_mathpy_q31to40()
    print(json.dumps(res, indent=2))
    raise SystemExit(0 if res["passed"] else 1)
