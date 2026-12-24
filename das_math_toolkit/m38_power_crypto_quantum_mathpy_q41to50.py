"""Exact Python verifier & benchmark engine for M38 (v0.16.0 — Cycle 11 / Phase 20).

Mirrors `lean/M38_PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core.lean` 1-to-1
using pure exact Python `int`/`bool`/`tuple`/`list` arithmetic (zero float64 gating,
`-O`-safe `ValueError` guards, AST-verified zero bare `assert` statements).

Note: Cryptographic and quantum verifiers here are strictly foundational, constructive,
open algebraic cores (finite modulus N=55 CRT, unsigned Pauli symplectic frame algebra,
2-qubit IQP Z/4Z Parseval), NOT real-world cryptanalysis or hardness claims.
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

MAX_LIST = 256
MAX_THORP_R = 6
HASH_CONVENTION = "sha256(json.dumps(checks, sort_keys=True))"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _fmt_int(val: int) -> str:
    return f"<int:{val.bit_length()}b>" if val.bit_length() > 128 else str(val)


def _req_int(val: Any, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if type(val) is not int:
        raise ValueError(f"{name} must be exact int (not {type(val).__name__})")
    if lo is not None and val < lo:
        raise ValueError(f"{name} must be >= {lo}, got {_fmt_int(val)}")
    if hi is not None and val > hi:
        raise ValueError(f"{name} must be <= {hi}, got {_fmt_int(val)}")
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


def verify_three_split_disjoint_and_paired_sign_mono(
    split1_end: int = 10,
    split2_end: int = 20,
    total: int = 70,
) -> Dict[str, Any]:
    """Verify 3-way disjoint index splits and paired-difference sum monotonicity (M38 Theorem 1)."""
    s1_end = _req_int(split1_end, "split1_end", 1, 500)
    s2_end = _req_int(split2_end, "split2_end", s1_end + 1, 1000)
    tot = _req_int(total, "total", s2_end + 1, 5000)
    s1 = set(range(1, s1_end + 1))
    s2 = set(range(s1_end + 1, s2_end + 1))
    s3 = set(range(s2_end + 1, tot + 1))
    _require(s1.isdisjoint(s2) and s2.isdisjoint(s3) and s1.isdisjoint(s3), "splits overlap")
    _require(s1 | s2 | s3 == set(range(1, tot + 1)), "splits do not partition 1..total")
    _require(len(s1) + len(s2) + len(s3) == tot, "split cardinality mismatch")

    # Non-contiguous 3-interval partition matching Lean Theorem 1 (b1 < a2 <= b2 < a3)
    nc1, nc2, nc3 = set(range(1, 5)), set(range(8, 12)), set(range(15, 20))
    _require(nc1.isdisjoint(nc2) and nc2.isdisjoint(nc3) and nc1.isdisjoint(nc3), "non-contiguous overlap")

    ps = [(10, 12), (20, 20), (5, 9), (0, 3)]
    _require(all(a <= b for a, b in ps) and any(a < b for a, b in ps), "pairs not strictly monotone")
    _require(sum(a for a, _ in ps) < sum(b for _, b in ps), "strict paired sum violated")
    _require(all(a <= b for a, b in [(7, 7)]) and sum(a for a, _ in [(7, 7)]) == sum(b for _, b in [(7, 7)]), "weak tie failed")
    _require(sum(a for a, _ in []) == sum(b for _, b in []), "empty list sum failed")
    qs = [(1, 1), (2, 4)]
    _require(sum(a for a, _ in (ps + qs)) == sum(a for a, _ in ps) + sum(a for a, _ in qs), "append fst failed")
    _require(sum(b for _, b in (ps + qs)) == sum(b for _, b in ps) + sum(b for _, b in qs), "append snd failed")
    return {"passed": True, "sizes": [len(s1), len(s2), len(s3)], "total": tot}


def verify_consumer_zero_eviction_peak_drop(
    live: int = 1000,
    chunk_bytes: int = 250,
    hold: int = 400,
) -> Dict[str, Any]:
    """Verify exact consumer-zero eviction drop vs positive-consumer retention (M38 Theorem 2)."""
    live = _req_int(live, "live", 0, 10**9)
    chunk_bytes = _req_int(chunk_bytes, "chunk_bytes", 1, 10**9)
    hold = _req_int(hold, "hold", 0, 10**9)
    def live_after_step(cur_live: int, s: int, rem: int) -> int:
        return cur_live if rem == 0 else cur_live + s

    evicted = live_after_step(live, chunk_bytes, 0)
    retained = live_after_step(live, chunk_bytes, 1)
    _require(evicted < retained, "consumer-zero eviction must strictly drop live bytes")
    _require(retained <= retained + hold, "pinned chunk retention violated")
    counts = [0, 3, 2, 0]
    dec = list(counts)
    for i, c in enumerate(dec):
        if c > 0:
            dec[i] = c - 1
            break
    _require(dec == [0, 2, 2, 0] and sum(dec) < sum(counts), "consumer decrement failed")
    return {"passed": True, "evicted": evicted, "retained": retained, "dec_sum": sum(dec)}


def verify_mathpy_383_diophantine_mod4_mod8_obstruction_core(max_coord: int = 25) -> Dict[str, Any]:
    """Verify mod-4 (x^2+y^2 != 4k+3) and mod-8 (x^2+y^2+z^2 != 8k+7) obstructions (M38 Theorem 3)."""
    max_coord = _req_int(max_coord, "max_coord", 8, 64)
    checked2 = 0
    for x in range(max_coord + 1):
        for y in range(max_coord + 1):
            _require((x * x + y * y) % 4 != 3, f"mod4 counterexample ({x},{y})")
            checked2 += 1
    checked3 = 0
    for x in range(12):
        for y in range(12):
            for z in range(12):
                _require((x * x + y * y + z * z) % 8 != 7, f"mod8 counterexample ({x},{y},{z})")
                checked3 += 1
    _require(1 * 1 + 1 * 1 + 1 * 1 == 3 and 2 * 2 + 1 * 1 + 1 * 1 == 6 and 2 * 2 + 2 * 2 + 1 * 1 == 9, "witness failed")
    return {"passed": True, "max_coord_2d": max_coord, "max_coord_3d": 11, "pairs_checked": checked2, "triples_checked": checked3}


def verify_mathpy_005_catalan_alternating_rational_bracket_core() -> Dict[str, Any]:
    """Verify exact rational Catalan partial sums G_0..G_5 nesting (M38 Theorem 4; NOT irrationality)."""
    gs: List[Fraction] = []
    acc = Fraction(0)
    for k in range(6):
        acc += Fraction((-1) ** k, (2 * k + 1) ** 2)
        gs.append(acc)
    _require(gs[0] == Fraction(1, 1) and gs[1] == Fraction(8, 9) and gs[2] == Fraction(209, 225), "G0..2 mismatch")
    _require(
        gs[3] == Fraction(10016, 11025)
        and gs[4] == Fraction(91369, 99225)
        and gs[5] == Fraction(10956424, 12006225),
        "G3..5 mismatch",
    )
    _require(gs[1] < gs[3] < gs[5] < gs[4] < gs[2] < gs[0], "alternating nesting failed")
    _require(Fraction(912, 1000) < gs[5] < gs[4] < Fraction(921, 1000), "decimal bracket failed")
    # Generic Nat alternating-step inequality mirroring Lean Theorem 4
    s0, d1, d2, d3 = 100, 36, 16, 4
    _require(d1 <= s0 and d2 <= d1 and d3 <= d2 and (s0 - d1 + d2 - d3) <= s0 - d1 + d2, "generic alternating failed")
    return {
        "passed": True,
        "G4": f"{gs[4].numerator}/{gs[4].denominator}",
        "G5": f"{gs[5].numerator}/{gs[5].denominator}",
    }


def verify_mathpy_013_ostmann_finite_non_sumset_core() -> Dict[str, Any]:
    """Verify finite {2,3,5,7} 2+2 non-sumset obstruction & positive contrast (M38 Theorem 5)."""
    primes = {2, 3, 5, 7}
    checked = 0
    for a1 in range(8):
        for a2 in range(a1 + 1, 8):
            for b1 in range(8):
                for b2 in range(b1 + 1, 8):
                    if a1 + b1 == 2 and a2 + b2 == 7:
                        _require(not ((a1 + b2) in primes and (a2 + b1) in primes), "Ostmann core counterexample")
                        checked += 1
    _require({a + b for a in (1, 4) for b in (1, 2)} == {2, 3, 5, 6}, "positive contrast failed")
    return {"passed": True, "ordered_pairs_checked": checked}


def verify_mathpy_021_jacobsthal_primorial_gap_core(max_m: int = 120) -> Dict[str, Any]:
    """Verify exact primorial Jacobsthal bounds g(2)=2, g(6)=4, g(30)=6 (M38 Theorem 6)."""
    max_m = _req_int(max_m, "max_m", 30, 1000)
    for prim, g in ((2, 2), (6, 4), (30, 6)):
        for m in range(max_m + 1):
            _require(any(math.gcd(m + k, prim) == 1 for k in range(g)), f"g({prim})={g} failed at m={m}")
        # Sharp lower-bound run of length g-1 starting at 2
        _require(all(math.gcd(2 + k, prim) > 1 for k in range(g - 1)), f"lower bound run failed for {prim}")
    return {"passed": True, "exact_primorial_g": {"2": 2, "6": 4, "30": 6}, "max_m": max_m}


def verify_mathpy_024_totient_and_crypto_dh_rsa_core(max_dh: int = 6) -> Dict[str, Any]:
    """Verify DH commutativity, universal RSA round-trip mod 55 (e=3,d=27), and totient facts (M38 Theorem 7)."""
    max_dh = _req_int(max_dh, "max_dh", 2, 10)
    dh_checked = 0
    for g in range(1, max_dh + 1):
        for a in range(1, 5):
            for b in range(1, 5):
                _require((g ** a) ** b == (g ** b) ** a == g ** (a * b), "DH commutativity failed")
                dh_checked += 1
    _require((0 ** 1) ** 2 == (0 ** 2) ** 1 == 0 ** 2, "DH zero base boundary failed")
    for m in range(55):
        _require(pow(pow(m, 3, 55), 27, 55) == m, f"RSA mod 55 failed at m={m}")

    def phi(n: int) -> int:
        return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)

    phi55 = phi(55)
    _require(phi55 == 40, "phi(55) != 40")
    eq4 = [m for m in range(1, 31) if phi(m) == 4]
    eq14 = [m for m in range(1, 61) if phi(m) == 14]
    _require(eq4 == [5, 8, 10, 12] and eq14 == [], "totient multiplicity mismatch")
    return {"passed": True, "dh_checked": dh_checked, "rsa_mod55_checked": 55, "phi55": phi55, "phi_eq4": eq4, "phi_eq14_count": len(eq14)}


def _pauli_symp1(p: Tuple[bool, bool], q: Tuple[bool, bool]) -> bool:
    return (p[0] and q[1]) ^ (p[1] and q[0])


def _pauli_symp_n(ps: Sequence[Tuple[bool, bool]], qs: Sequence[Tuple[bool, bool]]) -> bool:
    acc = False
    for p, q in zip(ps, qs):
        acc ^= _pauli_symp1(p, q)
    return acc


def _pauli_gate_h(p: Tuple[bool, bool]) -> Tuple[bool, bool]:
    return (p[1], p[0])


def _pauli_gate_s(p: Tuple[bool, bool]) -> Tuple[bool, bool]:
    return (p[0], p[1] ^ p[0])


def _pauli_gate_cnot(p: Tuple[bool, bool], q: Tuple[bool, bool]) -> Tuple[Tuple[bool, bool], Tuple[bool, bool]]:
    return ((p[0], p[1] ^ q[1]), (q[0] ^ p[0], q[1]))


def _pauli_gate_cz(p: Tuple[bool, bool], q: Tuple[bool, bool]) -> Tuple[Tuple[bool, bool], Tuple[bool, bool]]:
    return ((p[0], p[1] ^ q[0]), (q[0], q[1] ^ p[0]))


def verify_quantum_pauli_symplectic_clifford_invariance_core() -> Dict[str, Any]:
    """Verify unsigned Pauli symplectic inner product invariance under H, S, CNOT, CZ (M38 Theorem 8)."""
    I, X, Z, Y = (False, False), (True, False), (False, True), (True, True)
    _require(
        _pauli_symp1(X, Z) and _pauli_symp1(X, Y) and _pauli_symp1(Y, Z) and not _pauli_symp1(I, X),
        "symp1 non-degeneracy failed",
    )
    _require(_pauli_gate_h(X) == Z and _pauli_gate_h(Z) == X and _pauli_gate_h(Y) == Y, "H action failed")
    _require(_pauli_gate_s(X) == Y and _pauli_gate_s(Y) == X and _pauli_gate_s(Z) == Z, "S action failed")
    _require(
        _pauli_gate_cnot(X, I) == (X, X) and _pauli_gate_cnot(I, Z) == (Z, Z)
        and _pauli_gate_cnot(Z, I) == (Z, I) and _pauli_gate_cnot(I, X) == (I, X),
        "CNOT action failed",
    )
    _require(
        _pauli_gate_cz(X, I) == (X, Z) and _pauli_gate_cz(I, X) == (Z, X)
        and _pauli_gate_cz(Z, I) == (Z, I) and _pauli_gate_cz(I, Z) == (I, Z),
        "CZ action failed",
    )
    ps3, qs3 = [X, Y, Z], [Z, X, I]
    h_ps3, h_qs3 = [_pauli_gate_h(p) for p in ps3], [_pauli_gate_h(q) for q in qs3]
    s_ps3, s_qs3 = [_pauli_gate_s(p) for p in ps3], [_pauli_gate_s(q) for q in qs3]
    _require([_pauli_gate_h(p) for p in h_ps3] == ps3 and [_pauli_gate_s(p) for p in s_ps3] == ps3, "3Q layer involution failed")
    _require(
        _pauli_symp_n(h_ps3, h_qs3) == _pauli_symp_n(ps3, qs3) and _pauli_symp_n(s_ps3, s_qs3) == _pauli_symp_n(ps3, qs3),
        "3Q layer invariance failed",
    )

    paulis1 = [I, X, Z, Y]
    pairs2 = [(p, q) for p in paulis1 for q in paulis1]
    for p in paulis1:
        _require(_pauli_gate_h(_pauli_gate_h(p)) == p and _pauli_gate_s(_pauli_gate_s(p)) == p, "1Q involution failed")
        _require(not _pauli_symp1(p, p), "alternating failed")
        for q in paulis1:
            _require(_pauli_symp1(p, q) == _pauli_symp1(q, p), "symmetry failed")
            _require(_pauli_symp1(_pauli_gate_h(p), _pauli_gate_h(q)) == _pauli_symp1(p, q), "H invariance failed")
            _require(_pauli_symp1(_pauli_gate_s(p), _pauli_gate_s(q)) == _pauli_symp1(p, q), "S invariance failed")

    checked_2q = 0
    for p1, q1 in pairs2:
        c1 = _pauli_gate_cnot(p1, q1)
        z1 = _pauli_gate_cz(p1, q1)
        _require(_pauli_gate_cnot(*c1) == (p1, q1) and _pauli_gate_cz(*z1) == (p1, q1), "2Q involution failed")
        for p2, q2 in pairs2:
            c2 = _pauli_gate_cnot(p2, q2)
            z2 = _pauli_gate_cz(p2, q2)
            orig = _pauli_symp_n([p1, q1], [p2, q2])
            _require(_pauli_symp_n(c1, c2) == orig and _pauli_symp_n(z1, z2) == orig, "2Q symplectic invariance failed")
            checked_2q += 1
    return {"passed": True, "pairs_2q_checked": checked_2q}


def _iqp_norm_sq(p0: int, p1: int, p2: int, p3: int) -> int:
    hist = [0, 0, 0, 0]
    for ph in (p0, p1, p2, p3):
        hist[ph] += 1
    re = hist[0] - hist[2]
    im = hist[1] - hist[3]
    return re * re + im * im


def verify_quantum_iqp_z4_histogram_and_vertex_cover_sep_core() -> Dict[str, Any]:
    """Verify all 256 2-qubit IQP Z/4Z Parseval tables & 9-vertex hypergraph cover (M38 Theorem 9)."""
    def flip(v: int) -> int:
        return (v + 2) & 3

    _require(
        _iqp_norm_sq(0, 0, 0, 0) == 16
        and _iqp_norm_sq(0, 2, 0, 2) == 0
        and _iqp_norm_sq(0, 1, 0, 1) == 8
        and _iqp_norm_sq(0, 1, 2, 3) == 0,
        "norm_sq witness failed",
    )

    tables = 0
    for p0 in range(4):
        for p1 in range(4):
            for p2 in range(4):
                for p3 in range(4):
                    tot = (
                        _iqp_norm_sq(p0, p1, p2, p3)
                        + _iqp_norm_sq(p0, flip(p1), p2, flip(p3))
                        + _iqp_norm_sq(p0, p1, flip(p2), flip(p3))
                        + _iqp_norm_sq(p0, flip(p1), flip(p2), p3)
                    )
                    _require(tot == 16, f"IQP Parseval != 16 for {(p0,p1,p2,p3)}: {tot}")
                    tables += 1

    edges = [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (1, 5, 6), (2, 7, 8)]
    greedy = {0, 6, 8}
    optimal = {1, 2}
    _require(all(greedy.intersection(e) for e in edges), "greedy cover invalid")
    _require(all(optimal.intersection(e) for e in edges), "optimal cover invalid")
    _require(not any(all(v in e for e in edges) for v in range(9)), "1-vertex cover unexpectedly exists")
    _require(len(optimal) < len(greedy), "separation failed")
    return {"passed": True, "iqp_tables_checked": tables, "greedy_size": len(greedy), "optimal_size": len(optimal)}


def verify_fsg_abel_general_rational_bracket_soundness_and_64th_core() -> Dict[str, Any]:
    """Verify k-th-power rational bracket soundness & 1/64-grid witnesses m=127, m=129 (M38 Theorem 10)."""
    # Parameterized k-th-power lower- and upper-bracket soundness checks over exact integer roots x^k = b
    for k, x, l, u, d, c, a_lo, a_hi in (
        (2, 3, 2, 4, 1, 4, 100, 300),
        (3, 2, 3, 5, 2, 4, 50, 2000),
        (5, 2, 7, 9, 4, 4, 1000, 200000),
        (64, 2, 5, 9, 3, 4, 1, 10**65),
    ):
        b = x ** k
        if (l ** k <= (d ** k) * b) and ((d ** k) * a_lo < (c * l + d) ** k):
            _require(a_lo < (c * x + 1) ** k, f"lower bracket soundness failed k={k}")
        if ((d ** k) * b <= u ** k) and ((c * u + d) ** k < (d ** k) * a_hi):
            _require((c * x + 1) ** k < a_hi, f"upper bracket soundness failed k={k}")
    # m=127: p=2-1/64, (l=53, d=27)
    _require(53 ** 64 <= (27 ** 64) * (2 ** 63), "m=127 lower bracket failed")
    _require((27 ** 64) * (3 ** 127) < (4 * 53 + 27) ** 64, "m=127 separation failed")
    # m=129: p=2+1/64, (u=53, d=52)
    _require((52 ** 64) * 2 <= 53 ** 64, "m=129 upper bracket failed")
    _require((8 * 53 + 52) ** 64 < (52 ** 64) * (3 ** 129), "m=129 separation failed")
    return {"passed": True, "m127_bracket": [53, 27], "m129_bracket": [53, 52]}


_UNSET: Any = object()


def _thorp_round(deck_in: List[int], mask_in: List[bool]) -> List[int]:
    out: List[int] = []
    idx = 0
    for sw in mask_in:
        if idx + 1 < len(deck_in):
            a, b = deck_in[idx], deck_in[idx + 1]
            out.extend((b, a) if sw else (a, b))
            idx += 2
        else:
            break
    if idx < len(deck_in):
        out.extend(deck_in[idx:])
    return out


def verify_vec_n_contractive_lyapunov_and_thorp_kround_core(
    vec: Sequence[int] | None = _UNSET,
    cs: Sequence[int] | None = _UNSET,
    ds: Sequence[int] | None = _UNSET,
    rounds: int = 3,
    n_pairs: int = 8,
    scale_k: int = 1,
    scale_s: int = 1,
) -> Dict[str, Any]:
    """Verify contractive/scaled VecN envelope (k*prod_d_sq <= s) & k-round Thorp/Burnside masks (M38 Theorem 11)."""
    if vec is _UNSET:
        vec = [3, -4, 5, -2]
    if cs is _UNSET:
        cs = [1, -1, 1]
    if ds is _UNSET:
        ds = [1, 1, 1]
    v = _req_seq_ints(vec, "vec", lo=-10**6, hi=10**6, max_len=MAX_LIST)
    c_seq = _req_seq_ints(cs, "cs", lo=-1000, hi=1000, max_len=32)
    d_seq = _req_seq_ints(ds, "ds", lo=-1000, hi=1000, max_len=32)
    rounds = _req_int(rounds, "rounds", 0, 16)
    n_pairs = _req_int(n_pairs, "n_pairs", 0, 1 << MAX_THORP_R)
    scale_k = _req_int(scale_k, "scale_k", 1, 10**6)
    scale_s = _req_int(scale_s, "scale_s", 1, 10**12)
    _require(len(c_seq) == len(d_seq), "cs and ds must have equal length")

    def _run_bound(v_in: Sequence[int], c_in: Sequence[int], d_in: Sequence[int], k_val: int, s_val: int) -> Tuple[int, int, int]:
        for i, (ci, di) in enumerate(zip(c_in, d_in)):
            _require(ci * ci <= di * di, f"c^2 <= d^2 failed at {i}")
        n0 = sum(x * x for x in v_in)
        pc = 1
        pd = 1
        cur = list(v_in)
        for ci, di in zip(c_in, d_in):
            cur = [ci * x for x in cur]
            pc *= ci * ci
            pd *= di * di
        n_end = sum(x * x for x in cur)
        _require(n_end == pc * n0, "exact scaled norm identity failed")
        _require(k_val * pd <= s_val, "scaled bound k * prod(d^2) <= s violated")
        _require(k_val * n_end <= s_val * n0, "scaled contraction k * norm_end <= s * norm0 failed")
        return n0, n_end, pd

    norm0, norm_end, prod_d = _run_bound(v, c_seq, d_seq, scale_k, scale_s)
    # Non-trivial scaled-envelope instances mirroring Lean Theorem 11 (k * prod(d^2) <= s).
    sc_n0, sc_nend, sc_pd = _run_bound(v, [1, 2], [2, 3], 1, 36)
    _require(sc_pd == 36 and sc_nend == 4 * sc_n0 and sc_nend <= 36 * sc_n0, "non-trivial scaled instance failed")
    _run_bound(v, [1, 2], [2, 3], 3, 108)
    _run_bound(v, [0, 1], [0, 1], 1, 1)

    # Concrete non-empty Thorp swap/tail witnesses (active even at n_pairs=0 or rounds=0)
    _require(_thorp_round([0, 1, 2, 3], [True, False]) == [1, 0, 2, 3], "Thorp swap semantics failed")
    _require(_thorp_round([0, 1, 2], [True, True]) == [1, 0, 2], "Thorp odd/long-mask tail failed")
    _require(_thorp_round([0, 1, 2, 3], [True]) == [1, 0, 2, 3], "Thorp short-mask tail failed")

    # k-round Thorp deck permutation, single-round involution & length invariance
    deck = list(range(2 * n_pairs))
    for r in range(rounds):
        mask = [((j + r) & 1) == 1 for j in range(n_pairs)]
        prev = list(deck)
        deck = _thorp_round(prev, mask)
        _require(_thorp_round(deck, mask) == prev, "Thorp single-round involution failed")
        _require(sorted(deck) == list(range(2 * n_pairs)), "Thorp even permutation corrupted")
    _require(len(deck) == 2 * n_pairs, "k-round Thorp changed even deck length")
    odd_deck = list(range(2 * n_pairs + 1))
    odd_deck = _thorp_round(odd_deck, [(j & 1) == 1 for j in range(n_pairs + 2)])
    _require(
        len(odd_deck) == 2 * n_pairs + 1
        and sorted(odd_deck) == list(range(2 * n_pairs + 1))
        and odd_deck[-1] == 2 * n_pairs,
        "Thorp odd/mismatched deck corrupted",
    )

    # Boundary Burnside counts coupled directly to _thorp_round permutation
    all_false = [False] * n_pairs
    all_true = [True] * n_pairs

    def _burnside_counts(mask_in: List[bool]) -> Tuple[int, int, int]:
        fixed = sum(2 for sw in mask_in if not sw)
        swaps = sum(1 for sw in mask_in if sw)
        orbits = fixed + swaps
        _require(fixed + 2 * swaps == 2 * len(mask_in), "Burnside orbit-sum mismatch")
        perm = _thorp_round(list(range(2 * len(mask_in))), mask_in)
        _require(all(perm[perm[i]] == i for i in range(len(perm))), "Thorp mask perm not involution")
        emp_fixed = sum(1 for i, x in enumerate(perm) if x == i)
        emp_swaps = sum(1 for i, x in enumerate(perm) if x > i and perm[x] == i)
        _require(emp_fixed == fixed and emp_swaps == swaps, "Burnside empirical perm mismatch")
        return fixed, swaps, orbits

    f0, s0, o0 = _burnside_counts(all_false)
    f1, s1, o1 = _burnside_counts(all_true)
    _require((f0, s0, o0) == (2 * n_pairs, 0, 2 * n_pairs), "all_false Burnside counts mismatch")
    _require((f1, s1, o1) == (0, n_pairs, n_pairs), "all_true Burnside counts mismatch")
    return {
        "passed": True,
        "norm0": norm0,
        "norm_end": norm_end,
        "prod_d_sq": prod_d,
        "scaled_check_prod_d_sq": sc_pd,
        "deck_len": len(deck),
        "all_false_orbits": o0,
        "all_true_orbits": o1,
    }


def verify_welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core() -> Dict[str, Any]:
    """Verify universal 2D Welch 4-frame SOS identity & Pythagorean tight vs gap (M38 Theorem 12)."""
    def stats(vs: Sequence[Tuple[int, int]]) -> Tuple[int, int, int, int, int]:
        _require(len(vs) == 4, "2D Welch 4-frame verifier requires exactly 4 vectors")
        tr0 = sum(x * x for x, _ in vs)
        tr1 = sum(y * y for _, y in vs)
        off = sum(x * y for x, y in vs)
        gsum = sum((x1 * x2 + y1 * y2) ** 2 for x1, y1 in vs for x2, y2 in vs)
        excess = (tr0 - tr1) ** 2 + 4 * off * off
        _require(2 * gsum == (tr0 + tr1) ** 2 + excess, "2D Welch SOS identity failed")
        _require(2 * gsum >= (tr0 + tr1) ** 2, "2D Welch lower bound violated")
        return (tr0, tr1, off, 2 * gsum, excess)

    tight = [(5, 0), (0, 5), (3, 4), (-4, 3)]
    unbal = [(5, 0), (5, 0), (3, 4), (4, 3)]
    t_res = stats(tight)
    u_res = stats(unbal)
    _require(t_res[3] == 10000 and t_res[4] == 0, "Pythagorean tight frame failed")
    _require(u_res[4] == 4804 and u_res[4] > 0, "unbalanced frame gap failed")
    for sample in ([(1, 2), (-3, 1), (2, -1), (0, 4)], [(2, 3), (1, -5), (-2, -2), (4, 0)]):
        stats(sample)
    return {"passed": True, "tight_2gsum": t_res[3], "tight_excess": t_res[4], "unbal_excess": u_res[4]}


def benchmark_m38_power_crypto_quantum_mathpy_q41to50() -> Dict[str, Any]:
    """Run all 12 M38 exact verifiers and emit a deterministic SHA-256 receipt."""
    checks: Dict[str, Any] = {
        "three_split_disjoint_and_paired_sign_mono": verify_three_split_disjoint_and_paired_sign_mono(),
        "consumer_zero_eviction_peak_drop": verify_consumer_zero_eviction_peak_drop(),
        "mathpy_383_diophantine_mod4_mod8_obstruction_core": verify_mathpy_383_diophantine_mod4_mod8_obstruction_core(),
        "mathpy_005_catalan_alternating_rational_bracket_core": verify_mathpy_005_catalan_alternating_rational_bracket_core(),
        "mathpy_013_ostmann_finite_non_sumset_core": verify_mathpy_013_ostmann_finite_non_sumset_core(),
        "mathpy_021_jacobsthal_primorial_gap_core": verify_mathpy_021_jacobsthal_primorial_gap_core(),
        "mathpy_024_totient_and_crypto_dh_rsa_core": verify_mathpy_024_totient_and_crypto_dh_rsa_core(),
        "quantum_pauli_symplectic_clifford_invariance_core": verify_quantum_pauli_symplectic_clifford_invariance_core(),
        "quantum_iqp_z4_histogram_and_vertex_cover_sep_core": verify_quantum_iqp_z4_histogram_and_vertex_cover_sep_core(),
        "fsg_abel_general_rational_bracket_soundness_and_64th_core": verify_fsg_abel_general_rational_bracket_soundness_and_64th_core(),
        "vec_n_contractive_lyapunov_and_thorp_kround_core": verify_vec_n_contractive_lyapunov_and_thorp_kround_core(),
        "welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core": verify_welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core(),
    }
    all_passed = all(bool(v.get("passed")) for v in checks.values())
    digest = hashlib.sha256(json.dumps(checks, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M38_PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core",
        "version": "0.16.0",
        "hash_convention": HASH_CONVENTION,
        "checks_count": len(checks),
        "all_passed": all_passed,
        "passed": all_passed,
        "checks": checks,
        "receipt_sha256": digest,
    }


if __name__ == "__main__":
    res = benchmark_m38_power_crypto_quantum_mathpy_q41to50()
    print(json.dumps(res, indent=2, sort_keys=True))
    raise SystemExit(0 if res["passed"] else 1)
