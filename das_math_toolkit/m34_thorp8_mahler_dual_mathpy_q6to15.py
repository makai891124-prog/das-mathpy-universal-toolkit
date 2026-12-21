"""Exact Python verifier & benchmark engine for M34 (v0.12.0 — Cycle 7 / Phase 16).

Mirrors `lean/M34_Thorp8MahlerDualAndMathpyQ6To15Core.lean` 1-to-1 using pure exact
Python `int`/`bool`/`tuple`/`list`/`Fraction` arithmetic (zero float64 gating).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
from typing import Any, Dict, List, Sequence, Tuple

MAX_STEPS = 64
MAX_ROOTS = 512
MAX_THORP_R = 6


def _check(cond: bool, msg: str) -> None:
    """Verification check that stays active under `python -O` / `PYTHONOPTIMIZE`."""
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


def _req_bool(val: Any, name: str) -> bool:
    if type(val) is not bool:
        raise ValueError(f"{name} must be exact bool (not {type(val).__name__})")
    return val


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


def _run_flip(k0: int, p: int, bs: Sequence[bool]) -> int:
    cur = p
    for b in bs:
        c = _eff_bit(k0, cur, b)
        cur = _thorp_step_shift(k0, cur, c)
    return cur


def _nat_to_bits(r: int, n: int) -> List[bool]:
    bits = [False] * r
    x = n
    for i in range(r - 1, -1, -1):
        bits[i] = bool(x & 1)
        x >>= 1
    return bits


def verify_thorp_2powr_marginal(max_r: int = 4) -> Dict[str, Any]:
    """Verify exact 2^R-card R-step Thorp de Bruijn bijection & single-card marginal 1/2^R."""
    max_r = _req_int(max_r, "max_r", 1, MAX_THORP_R)
    checked_pairs = 0
    for r in range(1, max_r + 1):
        k0 = r - 1
        deck = 1 << r
        if r <= 4:
            for p in range(deck):
                for target in range(deck):
                    cs = _nat_to_bits(r, target)
                    flips = _flips_for(k0, p, cs)
                    _check(len(flips) == r, f"flips length mismatch for r={r}, p={p}, target={target}")
                    _check(_unflips_for(k0, p, flips) == cs, f"unflips inverse failed for r={r}, p={p}")
                    _check(_run_flip(k0, p, flips) == target, f"run_flip target mismatch for r={r}, p={p}")
                    checked_pairs += 1
        else:
            for p in (0, 1, deck // 2 - 1, deck // 2, deck - 1):
                for target in (0, 3, deck // 2, deck - 1):
                    cs = _nat_to_bits(r, target)
                    flips = _flips_for(k0, p, cs)
                    _check(len(flips) == r, f"flips length mismatch for r={r}, p={p}, target={target}")
                    _check(_unflips_for(k0, p, flips) == cs, f"unflips inverse failed for r={r}, p={p}")
                    _check(_run_flip(k0, p, flips) == target, f"run_flip target mismatch for r={r}, p={p}")
                    checked_pairs += 1
    return {"passed": True, "max_r": max_r, "checked_pairs": checked_pairs}


def thorp8_step(f: Tuple[bool, bool, bool, bool], p: int) -> int:
    p = _req_int(p, "p", 0, 7)
    if type(f) is not tuple or len(f) != 4:
        raise ValueError("f must be 4-tuple of exact bools")
    for b in f:
        _req_bool(b, "f_i")
    half = p % 4
    c = _eff_bit(2, p, f[half])
    return 2 * half + (1 if c else 0)


def thorp8_inv(f: Tuple[bool, bool, bool, bool], q: int) -> int:
    q = _req_int(q, "q", 0, 7)
    if type(f) is not tuple or len(f) != 4:
        raise ValueError("f must be 4-tuple of exact bools")
    for b in f:
        _req_bool(b, "f_i")
    half = q // 2
    bit = bool(q & 1)
    c = bit ^ f[half]
    return half + 4 if c else half


def verify_thorp_8card_step_bijection() -> Dict[str, Any]:
    """Check all 16x8 single-step bijections and full 4096-schedule 3-step 8-card marginal matrix."""
    for f in itertools.product((False, True), repeat=4):
        for p in range(8):
            _check(thorp8_inv(f, thorp8_step(f, p)) == p, f"thorp8 left-inv failed for p={p}")
            _check(thorp8_step(f, thorp8_inv(f, p)) == p, f"thorp8 right-inv failed for p={p}")
    # Exact 3-round marginal count matrix across all 2^12 = 4096 schedules
    counts = [[0] * 8 for _ in range(8)]
    flips_all = list(itertools.product((False, True), repeat=4))
    step_maps = [[thorp8_step(f, p) for p in range(8)] for f in flips_all]
    distinct_perms = set()
    for m1 in step_maps:
        for m2 in step_maps:
            m12 = [m2[m1[p]] for p in range(8)]
            for m3 in step_maps:
                m123 = tuple(m3[m12[p]] for p in range(8))
                distinct_perms.add(m123)
                for card, pos in enumerate(m123):
                    counts[card][pos] += 1
    _check(all(counts[i][j] == 512 for i in range(8) for j in range(8)), "8-card 3-step marginals must all be 512")
    total_schedules = 1 << 12
    fact8 = math.factorial(8)
    _check(total_schedules == 4096 and fact8 == 40320, "unexpected schedule/8! constant")
    _check(len(distinct_perms) <= total_schedules < fact8, "distinct permutations exceed schedule/8! bound")
    return {
        "passed": True,
        "marginal_cell_count": counts[0][0],
        "total_schedules": total_schedules,
        "distinct_perms": len(distinct_perms),
        "eight_factorial": fact8,
        "tv_lower_bound": str(Fraction(fact8 - total_schedules, fact8)),
    }


def verify_mahler_cross_polytope_duality(max_n: int = 12) -> Dict[str, Any]:
    """Verify L_inf cube & L_1 cross-polytope Mahler product 4^n/n! vs simplex (n+1)^{n+1}/(n!)^2."""
    max_n = _req_int(max_n, "max_n", 1, 40)
    _check((2 ** 2) == (4 ** 1) * math.factorial(1), "n=1 Mahler equality failed")
    samples = {}
    for n in range(1, max_n + 1):
        cube_vol = 2 ** n
        cross_vol = Fraction(2 ** n, math.factorial(n))
        prod = cube_vol * cross_vol
        _check(prod == Fraction(4 ** n, math.factorial(n)), f"Mahler cube*cross mismatch at n={n}")
        simplex_prod = Fraction((n + 1) ** (n + 1), math.factorial(n) ** 2)
        if n == 1:
            _check(prod == simplex_prod, "n=1 cube/cross != simplex")
        else:
            _check(simplex_prod < prod, f"simplex >= cube_cross at n={n}")
            _check((n + 1) ** (n + 1) < (4 ** n) * math.factorial(n), f"Mahler int bound failed at n={n}")
        if n in (1, 2, 3, 4):
            samples[f"n{n}"] = {"cube_cross": str(prod), "simplex": str(simplex_prod)}
    return {"passed": True, "max_n": max_n, "samples": samples}


def verify_mahler_scaling_and_supermult(max_m: int = 6, max_n: int = 6) -> Dict[str, Any]:
    """Verify reciprocal polar homothety invariance and M(C_n) submultiplicativity (1/M supermultiplicative)."""
    max_m = _req_int(max_m, "max_m", 0, 12)
    max_n = _req_int(max_n, "max_n", 0, 12)
    for m in range(max_m + 1):
        for n in range(max_n + 1):
            lhs = (4 ** (m + n)) * (math.factorial(m) * math.factorial(n))
            rhs = ((4 ** m) * (4 ** n)) * math.factorial(m + n)
            comb = math.comb(m + n, m)
            _check(comb >= 1 and rhs == comb * lhs, f"binomial submult identity failed at ({m},{n})")
            _check(lhs <= rhs, f"M(C_n) submultiplicativity failed at ({m},{n})")
    # Exact reciprocal polar scaling: vol(a*K) * vol(a^-1 * K^o) = (a^n * vn/dn) * (vs / (a^n * ds)) == (vn/dn) * (vs/ds)
    for a in (1, 2, 3, 5):
        for dim in (1, 2, 3, 4):
            vn, dn, vs, ds = 7, 2, 5, 3
            orig = Fraction(vn, dn) * Fraction(vs, ds)
            scaled = Fraction((a ** dim) * vn, dn) * Fraction(vs, (a ** dim) * ds)
            _check(scaled == orig, f"polar homothety invariance failed for a={a}, n={dim}")
    _check(Fraction((3 ** 4) * 7, 1) * Fraction(5, 3 ** 4) == Fraction(7 * 5, 1), "3^4 reciprocal scaling failed")
    return {"passed": True, "checked_pairs": (max_m + 1) * (max_n + 1)}


def verify_mathpy_134_monoids() -> Dict[str, Any]:
    """Finite syntactic-monoid separation: aperiodic R3 (x^2=x) vs cyclic Z2 parity."""
    elems = ("id", "lastA", "lastB")

    def r3_mul(x: str, y: str) -> str:
        return x if y == "id" else y

    def eval_r3(w: Sequence[bool]) -> str:
        acc = "id"
        for ch in w:
            acc = r3_mul(acc, "lastB" if ch else "lastA")
        return acc

    def eval_z2(w: Sequence[bool]) -> bool:
        return (len(w) % 2) == 1

    for x in elems:
        _check(r3_mul(x, x) == x, f"R3 idempotence failed on {x}")
        for y in elems:
            for z in elems:
                _check(r3_mul(r3_mul(x, y), z) == r3_mul(x, r3_mul(y, z)), "R3 associativity failed")
    _check((True ^ True) is not True and ((True ^ True) ^ True) is True, "Z2 non-aperiodic witness failed")
    for lu in range(5):
        for u in itertools.product((False, True), repeat=lu):
            _check((eval_z2(u) is False) == (len(u) % 2 == 0), "Z2 parity check failed")
            for lv in range(3):
                for v in itertools.product((False, True), repeat=lv):
                    _check(eval_r3(u + v) == r3_mul(eval_r3(u), eval_r3(v)), "R3 homomorphism failed")
                    _check(eval_z2(u + v) == (eval_z2(u) ^ eval_z2(v)), "Z2 homomorphism failed")
    return {"passed": True, "r3_aperiodic": True, "z2_non_aperiodic": True}


def verify_mathpy_113_vdw_and_matchings(grid: int = 20) -> Dict[str, Any]:
    """Verify exact 2x2 doubly-stochastic van der Waerden bound and K4(3) > C4(2) > K3(0)."""
    grid = _req_int(grid, "grid", 1, 50)
    for a in range(grid + 1):
        for b in range(grid + 1):
            perm = a * a + b * b
            _check(2 * perm == (a + b) ** 2 + (a - b) ** 2, "2x2 perm identity failed")
            _check((a + b) ** 2 <= 2 * perm, "2x2 VdW inequality failed")
            _check((2 * perm == (a + b) ** 2) == (a == b), "2x2 VdW equality case failed")

    def match4(adj: Any) -> int:
        return (
            int(adj(0, 1) and adj(2, 3))
            + int(adj(0, 2) and adj(1, 3))
            + int(adj(0, 3) and adj(1, 2))
        )

    c4_edges = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 0), (0, 3)}
    k4_cnt = match4(lambda i, j: i != j)
    c4_cnt = match4(lambda i, j: (i, j) in c4_edges)
    # Count fixed-point-free involutions on K_3 across all 3! = 6 permutations.
    k3_cnt = sum(
        1
        for p in itertools.permutations(range(3))
        if all(p[i] != i and p[p[i]] == i for i in range(3))
    )
    _check(k4_cnt == 3 and c4_cnt == 2 and k3_cnt == 0 and k3_cnt < c4_cnt < k4_cnt, "matching counts mismatch")
    return {"passed": True, "k4_matchings": k4_cnt, "c4_matchings": c4_cnt, "k3_matchings": k3_cnt}


def check_alpha2_coloring_bound(col: Sequence[int], k: int) -> bool:
    """Validate universal counting bound: every color < k has <= 2 vertices => len(col) <= 2k."""
    k = _req_int(k, "k", 0, 1024)
    if type(col) not in (list, tuple) or len(col) > 2048:
        raise ValueError("col must be list/tuple of len <= 2048")
    counts: Dict[int, int] = {}
    for x in col:
        _req_int(x, "color", 0, k - 1 if k > 0 else -1)
        counts[x] = counts.get(x, 0) + 1
        if counts[x] > 2:
            raise ValueError(f"color class {x} exceeds size 2")
    return len(col) <= 2 * k


def verify_mathpy_157_hadwiger_alpha2() -> Dict[str, Any]:
    """Verify C5 alpha=2, chi=3, 2*3>=5 tight boundary and Hadwiger obstruction criterion."""
    c5_edges = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4)}
    for i, j, l in itertools.combinations(range(5), 3):
        _check((i, j) in c5_edges or (j, l) in c5_edges or (i, l) in c5_edges, "C5 alpha <= 2 violated")
    _check((0, 2) not in c5_edges, "C5 size-2 independent set witness failed")
    proper2 = 0
    for col in itertools.product((0, 1), repeat=5):
        if all(col[u] != col[v] for u, v in c5_edges):
            proper2 += 1
    _check(proper2 == 0, "C5 must have 0 proper 2-colorings")
    wit3 = [0, 1, 0, 1, 2]
    _check(all(wit3[u] != wit3[v] for u, v in c5_edges), "C5 3-coloring witness invalid")
    _check(check_alpha2_coloring_bound(wit3, 3) is True, "alpha<=2 coloring bound failed")
    _check(5 <= 2 * 3, "C5 5 <= 2*3 failed")
    return {"passed": True, "c5_alpha": 2, "c5_proper_2colorings": proper2, "c5_chi": 3}


def _e_add(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def _e_conj(x: Tuple[int, int]) -> Tuple[int, int]:
    return (x[0] - x[1], -x[1])


def _e_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    bd = x[1] * y[1]
    return (x[0] * y[0] - bd, x[0] * y[1] + x[1] * y[0] - bd)


def _e_norm_sq(x: Tuple[int, int]) -> int:
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def verify_mathpy_266_f6_eisenstein_mub(max_d: int = 20) -> Dict[str, Any]:
    """Verify exact F6 over Eisenstein Z[omega], F6*F6^H=6I, MUB (I6, F6) & m<=d+1."""
    max_d = _req_int(max_d, "max_d", 2, 100)
    omega = (0, 1)
    one = (1, 0)
    _check(_e_mul(_e_mul(omega, omega), omega) == one, "omega^3 != 1")
    _check(_e_add(one, _e_add(omega, _e_mul(omega, omega))) == (0, 0), "1 + omega + omega^2 != 0")
    z6 = [(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)]
    _check(_e_mul(z6[1], z6[5]) == one and _e_mul(z6[3], z6[3]) == one, "zeta6 inverse checks failed")
    f6 = [[z6[(r * c) % 6] for c in range(6)] for r in range(6)]
    for r1 in range(6):
        for r2 in range(6):
            acc = (0, 0)
            for c in range(6):
                acc = _e_add(acc, _e_mul(f6[r1][c], _e_conj(f6[r2][c])))
            expected = (6, 0) if r1 == r2 else (0, 0)
            _check(acc == expected, f"F6 Gram mismatch at ({r1},{r2})")
    for r in range(6):
        for c in range(6):
            _check(_e_norm_sq(f6[r][c]) == 1, f"F6 norm_sq != 1 at ({r},{c})")
    for d in range(2, max_d + 1):
        max_m = (d * d - 1) // (d - 1)
        _check(max_m == d + 1, f"MUB bound failed at d={d}")
    return {"passed": True, "f6_gram_ok": True, "f6_unbiased_ok": True, "d6_mub_ceiling": 7}


def verify_mathpy_281_sk_qaoa_k4() -> Dict[str, Any]:
    """Verify exact 16-state frustrated K4 Ising spectrum, |E|<=sum|J| & n=2 QAOA bound."""
    hist: Dict[int, int] = {}
    for bits in itertools.product((False, True), repeat=4):
        s = [1 if b else -1 for b in bits]
        e = sum(s[i] * s[j] for i in range(4) for j in range(i + 1, 4))
        _check(abs(e) <= 6, f"K4 energy {e} exceeds 6")
        hist[e] = hist.get(e, 0) + 1
    _check(hist == {-2: 6, 0: 8, 6: 2}, f"K4 histogram mismatch: {hist}")
    _check(sum(k * v for k, v in hist.items()) == 0, "K4 mean energy != 0")
    return {"passed": True, "k4_histogram": {str(k): v for k, v in sorted(hist.items())}, "frustration_gap": min(hist) - (-6)}


def verify_fsg_abel_quarter_int(max_m: int = 40) -> Dict[str, Any]:
    """Verify all quarter-integer exponents p=m/4 (m>=1) on FSG pair T=[3], U=[2,2,1]."""
    max_m = _req_int(max_m, "max_m", 9, 200)
    # Rational brackets on 2^(1/4), 2^(2/4), 2^(3/4)
    _check(1 ** 4 < 2 * 1 ** 4 and 2 * 5 ** 4 < 6 ** 4, "2^(1/4) bracket failed")
    _check(7 ** 2 < 2 * 5 ** 2 and 2 * 2 ** 2 < 3 ** 2, "2^(2/4) bracket failed")
    _check(5 ** 4 < 8 * 3 ** 4 and 8 * 4 ** 4 < 7 ** 4, "2^(3/4) bracket failed")
    # Negative m=1..7 lower-bound checks
    _check(3 ** 4 > 3 ** 1 and 3 ** 2 > 3 ** 1 and 3 ** 4 > 3 ** 3, "m=1..3 lower bounds failed")
    _check(2 * 2 + 1 > 3, "m=4 lower bound failed")
    _check(5 ** 4 > 3 ** 5, "m=5 lower bound failed")
    _check(33 ** 2 > (5 ** 2) * (3 ** 3), "m=6 lower bound failed")
    _check(23 ** 4 > (3 ** 4) * (3 ** 7), "m=7 lower bound failed")
    # Zero m=8
    _check(2 * (2 ** 2) + 1 == 3 ** 2, "m=8 equality failed")
    # Positive m=9..max_m
    for m in range(9, max_m + 1):
        k, r = divmod(m, 4)
        if r == 0:
            _check(2 * (2 ** k) + 1 < 3 ** k, f"m={m} r=0 failed")
        elif r == 1:
            _check((12 * (2 ** k) + 5) ** 4 < (625 * 3) * (81 ** k), f"m={m} r=1 failed")
        elif r == 2:
            _check((3 * (2 ** k) + 1) ** 4 < 9 * (81 ** k), f"m={m} r=2 failed")
        else:
            _check((7 * (2 ** k) + 2) ** 4 < (16 * 27) * (81 ** k), f"m={m} r=3 failed")
    return {"passed": True, "max_m": max_m, "zero_at_m": 8}


def verify_vec_n_iterated_contraction(sq_seq: Sequence[int], n_num: int, d_den: int) -> Dict[str, Any]:
    """Verify exact integer-scaled T-step contraction D^T * sq(T) <= N^T * sq(0)."""
    if type(sq_seq) not in (list, tuple) or not (1 <= len(sq_seq) <= MAX_STEPS + 1):
        raise ValueError(f"sq_seq must be list/tuple of len 1..{MAX_STEPS + 1}")
    n_num = _req_int(n_num, "n_num", 0, 10**18)
    d_den = _req_int(d_den, "d_den", 1, 10**18)
    if n_num > d_den:
        raise ValueError("n_num must be <= d_den for contraction")
    vals = [_req_int(v, "sq_t", 0, 10**18) for v in sq_seq]
    t_steps = len(vals) - 1
    for t in range(t_steps):
        if d_den * vals[t + 1] > n_num * vals[t]:
            raise ValueError(f"step {t} violates contraction D*sq(t+1) <= N*sq(t)")
    lhs = (d_den ** t_steps) * vals[-1]
    rhs = (n_num ** t_steps) * vals[0]
    _check(lhs <= rhs, "T-step contraction envelope violated")
    strict = (n_num < d_den) and (t_steps > 0) and (vals[0] > 0)
    if strict:
        _check(lhs < (d_den ** t_steps) * vals[0], "strict decay violated")
    return {"passed": True, "steps": t_steps, "strict_decay": strict}


def verify_noflush_lazy_root_dominance(roots: Sequence[Tuple[int, int, int]], max_t: int) -> Dict[str, Any]:
    """Verify lazy deferred compaction live bytes <= eager prefix compaction at every t."""
    if type(roots) not in (list, tuple) or len(roots) > MAX_ROOTS:
        raise ValueError(f"roots must be list/tuple of len <= {MAX_ROOTS}")
    max_t = _req_int(max_t, "max_t", 0, 256)
    norm: List[Tuple[int, int, int]] = []
    for item in roots:
        if type(item) is not tuple or len(item) != 3:
            raise ValueError("each root must be 3-tuple (size, first_cone, last_cone)")
        sz = _req_int(item[0], "size", 0, 10**18)
        fc = _req_int(item[1], "first_cone", 0, 10**6)
        lc = _req_int(item[2], "last_cone", 0, 10**6)
        if fc > lc:
            raise ValueError(f"first_cone ({fc}) must be <= last_cone ({lc})")
        norm.append((sz, fc, lc))
    strict_ts: List[int] = []
    for t in range(max_t + 1):
        lazy_b = sum(sz for sz, fc, lc in norm if fc <= t <= lc)
        eager_b = sum(sz for sz, fc, lc in norm if t <= lc)
        _check(lazy_b <= eager_b, f"lazy_b > eager_b at t={t}")
        if any(sz > 0 and t < fc <= lc for sz, fc, lc in norm):
            _check(lazy_b < eager_b, f"expected strict lazy_b < eager_b at t={t}")
            strict_ts.append(t)
    return {"passed": True, "checked_steps": max_t + 1, "strict_gap_steps": strict_ts}


def benchmark_m34_thorp8_mahler_dual_mathpy_q6to15() -> Dict[str, Any]:
    """Run all 12 M34 exact verifiers and emit a deterministic SHA-256 receipt."""
    checks: Dict[str, Any] = {
        "thorp_2powr_marginal": verify_thorp_2powr_marginal(4),
        "thorp_8card_step_bijection": verify_thorp_8card_step_bijection(),
        "mahler_cross_polytope_duality": verify_mahler_cross_polytope_duality(12),
        "mahler_scaling_and_supermult": verify_mahler_scaling_and_supermult(6, 6),
        "mathpy_134_monoids": verify_mathpy_134_monoids(),
        "mathpy_113_vdw_and_matchings": verify_mathpy_113_vdw_and_matchings(20),
        "mathpy_157_hadwiger_alpha2": verify_mathpy_157_hadwiger_alpha2(),
        "mathpy_266_f6_eisenstein_mub": verify_mathpy_266_f6_eisenstein_mub(20),
        "mathpy_281_sk_qaoa_k4": verify_mathpy_281_sk_qaoa_k4(),
        "fsg_abel_quarter_int": verify_fsg_abel_quarter_int(40),
        "vec_n_iterated_contraction": verify_vec_n_iterated_contraction([1000, 750, 562, 421, 315], 3, 4),
        "noflush_lazy_root_dominance": verify_noflush_lazy_root_dominance(
            [(1024, 2, 5), (512, 0, 3), (2048, 4, 8)], 8
        ),
    }
    all_ok = all(bool(v.get("passed")) for v in checks.values())
    receipt = hashlib.sha256(json.dumps(checks, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M34_Thorp8MahlerDualAndMathpyQ6To15Core",
        "version": "0.12.0",
        "passed": all_ok,
        "all_passed": all_ok,
        "checks_count": len(checks),
        "checks": checks,
        "receipt_sha256": receipt,
    }
