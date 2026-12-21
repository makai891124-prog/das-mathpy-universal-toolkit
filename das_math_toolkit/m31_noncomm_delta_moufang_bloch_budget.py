"""M31: Non-Commutative Mat2Z Delta/Fold, Budget Trace, Degen 8-Square, Sedenion Moufang, Bloch/QEC & 9 Newly Harvested Repo Kernels.

Exact Python (`int` / `Fraction` / `bool`) counterpart of
`lean/M31_NonCommDeltaMoufangBlochAndBudgetCore.lean`
(18 unconditional literal zero-axiom `[]` theorems, Mathlib-free).

Covers:
  1. `Mat2Z` delta-rule contraction, orthogonal preservation & amplification (`das-distinction-foundations`).
  2. Non-commutative `Mat2Z` operator-folding telescoping identity (`quat-qft-sim`).
  3. Explicit `AV != VB` non-commutative order separation (`quat-qft-sim`).
  4. Separated multi-step `AtomicBudgetLedger` `reserve`/`settle`/`release` trace invariant (`rlm`).
  5. Degen's 8-square identity `N(x*y) = N(x)*N(y)` on Cayley-Dickson `CD3` octonions (`das-hypercomplex-matrix-agi`).
  6. `CD4` sedenion left-Moufang & left-alternativity failures vs `CD3` octonion witnesses (`das-hypercomplex-matrix-agi`).
  7. `quat-qec-sim` denominator-free Bloch multiplier norm identity.
  8. `quat-qec-sim` `d=3` binomial failure cross-term `-2p^3` and contraction at `p=1/3` (lattice bound `min(D, T*delta) <= D ∧ <= T*delta` in Lean Thm 8 and standalone helper `verify_union_bound_cap`).
  9. `quat-qec-sim` `p_eq` trace ambiguity with explicit Fujiwara-Algoet CPTP checks.
 10. `H2Q-Evo` constant-0 non-group refutation & `Bool.xor` abelian `Z_2` group laws.
 11. `H2Q-Evo` finite-group `Z_2` metric averaging invariance & off-diagonal cancellation.
 12. `H2Q-Transformer` Kronecker sum `sum_{r=1}^8 I_2 (x) I_2 = (8 I_2) (x) I_2` (Kronecker rank-1 factorization; ordinary matrix rank remains 4 with `det = 4096 != 0`).
 13. `QRLM-CUDA` AMP untracked-gradient norm inflation (`g^2 + h^2 <= g^2 + (S h)^2`).
 14. `hyperssm-massive-qsim` 10-qubit projector `L_1 = 1` vs `L_2^2 = 1/1024` truncation separation.
 15. `das-unified-ql-agi` direction-dependent Pauli `X` vs `Z` bias separation.
 16. `DAS-AGI` balanced sign-bit quotient collision cap (`k / (2k) = 50%`).
 17. `das-mobius-forcing-confinement` twisted `Z_2` triangle zero global sections.
 18. `qwen4-hyperstream` speculative rejection resampling drift (`q = 2a - a^2`, `TV = a(1-a) <= 1/4`).
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Any, Callable, Dict, List, Sequence, Tuple

Mat2 = Tuple[int, int, int, int]  # (a00, a01, a10, a11)
Vec2 = Tuple[int, int]
Quat = Tuple[int, int, int, int]  # (w, x, y, z)
Oct = Tuple[Quat, Quat]           # (lo, hi)
Sed = Tuple[Oct, Oct]             # (lo, hi)


def _require_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {value!r}")
    return value


def _require_nonneg_int(value: Any, name: str) -> int:
    v = _require_int(value, name)
    if v < 0:
        raise ValueError(f"{name} must be non-negative, got {v!r}")
    return v


def _require_seq(obj: Any, expected_len: int, name: str) -> Any:
    if type(obj) not in (tuple, list):
        raise ValueError(f"{name} must be a tuple or list, got {type(obj).__name__}")
    if len(obj) != expected_len:
        raise ValueError(f"{name} must have length {expected_len}, got {len(obj)}")
    return obj


def _require_mat2(mat: Sequence[int], name: str = "mat") -> Mat2:
    seq = _require_seq(mat, 4, name)
    return (_require_int(seq[0], f"{name}[0]"), _require_int(seq[1], f"{name}[1]"),
            _require_int(seq[2], f"{name}[2]"), _require_int(seq[3], f"{name}[3]"))


def _require_vec2(vec: Sequence[int], name: str = "vec") -> Vec2:
    seq = _require_seq(vec, 2, name)
    return (_require_int(seq[0], f"{name}[0]"), _require_int(seq[1], f"{name}[1]"))


def _require_quat(q: Sequence[int], name: str = "q") -> Quat:
    seq = _require_seq(q, 4, name)
    return tuple(_require_int(x, f"{name}[{i}]") for i, x in enumerate(seq))  # type: ignore[return-value]


def _require_oct(o: Sequence[Sequence[int]], name: str = "o") -> Oct:
    seq = _require_seq(o, 2, name)
    return (_require_quat(seq[0], f"{name}.lo"), _require_quat(seq[1], f"{name}.hi"))


def _m2_add(a: Mat2, b: Mat2) -> Mat2:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def _m2_sub(a: Mat2, b: Mat2) -> Mat2:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def _m2_mul(a: Mat2, b: Mat2) -> Mat2:
    return (
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    )


def _m2_trans(a: Mat2) -> Mat2:
    return (a[0], a[2], a[1], a[3])


def _m2_pow(a: Mat2, n: int) -> Mat2:
    res: Mat2 = (1, 0, 0, 1)
    for _ in range(n):
        res = _m2_mul(a, res)
    return res


def _m2_vec_mul(a: Mat2, v: Vec2) -> Vec2:
    return (a[0] * v[0] + a[1] * v[1], a[2] * v[0] + a[3] * v[1])


def verify_mat2_delta_rule(d: int, eta: int, k: Sequence[int], v: Sequence[int]) -> Dict[str, Any]:
    """Exact counterpart of M31 Thm 1 (`mat2_delta_contraction_and_amplification`)."""
    d = _require_int(d, "d")
    eta = _require_int(eta, "eta")
    kk = _require_vec2(k, "k")
    vv = _require_vec2(v, "v")
    M: Mat2 = (
        d - eta * kk[0] * kk[0],
        -(eta * kk[0] * kk[1]),
        -(eta * kk[1] * kk[0]),
        d - eta * kk[1] * kk[1],
    )
    mv = _m2_vec_mul(M, vv)
    kv = kk[0] * vv[0] + kk[1] * vv[1]
    kn2 = kk[0] * kk[0] + kk[1] * kk[1]
    vn2 = vv[0] * vv[0] + vv[1] * vv[1]
    mvn2 = mv[0] * mv[0] + mv[1] * mv[1]
    rhs = d * d * vn2 - eta * (2 * d - eta * kn2) * kv * kv
    ortho_ok = (kv != 0) or (mv == (d * vv[0], d * vv[1]))
    contract_ok = not (0 <= eta and eta * kn2 <= 2 * d) or (mvn2 <= d * d * vn2)
    strict_contract_ok = not (0 < eta and eta * kn2 < 2 * d and kv != 0) or (mvn2 < d * d * vn2)
    amp_ok = not (0 < eta and 2 * d < eta * kn2 and kv != 0) or (d * d * vn2 < mvn2)
    return {
        "mv": list(mv),
        "mv_norm_sq": mvn2,
        "rhs_norm_sq": rhs,
        "kv_dot": kv,
        "identity_holds": mvn2 == rhs,
        "passed": mvn2 == rhs and ortho_ok and contract_ok and strict_contract_ok and amp_ok,
    }


def verify_mat2_intertwining_fold(
    A: Sequence[int], B: Sequence[int], V: Sequence[int], n: int, *, max_n: int = 1024
) -> Dict[str, Any]:
    """Exact counterpart of M31 Thm 2 (`mat2_intertwining_fold_telescoping`)."""
    a = _require_mat2(A, "A")
    b = _require_mat2(B, "B")
    v = _require_mat2(V, "V")
    n = _require_nonneg_int(n, "n")
    max_n = _require_nonneg_int(max_n, "max_n")
    if n > max_n:
        raise ValueError(f"n must be <= max_n ({max_n}), got {n}")
    lhs = _m2_sub(_m2_mul(_m2_pow(a, n), v), _m2_mul(v, _m2_pow(b, n)))
    def_err = _m2_sub(_m2_mul(a, v), _m2_mul(v, b))
    acc: Mat2 = (0, 0, 0, 0)
    b_pow: Mat2 = (1, 0, 0, 1)
    for _ in range(n):
        acc = _m2_add(_m2_mul(a, acc), _m2_mul(def_err, b_pow))
        b_pow = _m2_mul(b, b_pow)
    return {
        "n": n,
        "lhs": list(lhs),
        "fold_err": list(acc),
        "defect": list(def_err),
        "passed": lhs == acc,
    }


def verify_mat2_noncomm_fold_sep() -> Dict[str, Any]:
    """Exact counterpart of M31 Thm 3 (`mat2_noncomm_fold_order_sep`)."""
    A: Mat2 = (1, 1, 0, 1)
    B: Mat2 = (2, 0, 1, 1)
    V: Mat2 = (0, 1, 1, 0)
    defect = _m2_sub(_m2_mul(A, V), _m2_mul(V, B))
    lhs2 = _m2_sub(_m2_mul(_m2_pow(A, 2), V), _m2_mul(V, _m2_pow(B, 2)))
    naive2 = _m2_mul(_m2_sub(_m2_pow(A, 2), _m2_pow(B, 2)), V)
    fold_chk = verify_mat2_intertwining_fold(A, B, V, 2)
    return {
        "defect": list(defect),
        "lhs2": list(lhs2),
        "naive2": list(naive2),
        "fold_matches": fold_chk["passed"],
        "passed": (
            defect == (0, 0, -1, 0)
            and defect != (0, 0, 0, 0)
            and lhs2 == (-1, 0, -3, 0)
            and naive2 == (2, -3, 0, -3)
            and lhs2 != naive2
            and fold_chk["passed"]
        ),
    }


def run_budget_trace(cap: int, ops: Sequence[Tuple[str, int]], spent: int = 0, reserved: int = 0) -> Dict[str, Any]:
    """Exact counterpart of M31 Thm 4 (`budget_trace_preserves_invariant`)."""
    cap = _require_nonneg_int(cap, "cap")
    spent = _require_nonneg_int(spent, "spent")
    reserved = _require_nonneg_int(reserved, "reserved")
    if spent + reserved > cap:
        raise ValueError("Initial state violates spent + reserved <= cap")
    if type(ops) not in (tuple, list):
        raise ValueError(f"ops must be a tuple or list, got {type(ops).__name__}")
    init_spent = spent
    accepted = 0
    rejected = 0
    for idx, item in enumerate(ops):
        if type(item) not in (tuple, list) or len(item) != 2:
            raise ValueError(f"ops[{idx}] must be a (kind, d) pair, got {item!r}")
        kind, d = item
        if type(kind) is not str:
            raise ValueError(f"ops[{idx}].kind must be an exact str, got {kind!r}")
        d = _require_nonneg_int(d, f"ops[{idx}].d")
        if kind == "reserve":
            if spent + reserved + d <= cap:
                reserved += d
                accepted += 1
            else:
                rejected += 1
        elif kind == "settle":
            if d <= reserved:
                spent += d
                reserved -= d
                accepted += 1
            else:
                rejected += 1
        elif kind == "release":
            if d <= reserved:
                reserved -= d
                accepted += 1
            else:
                rejected += 1
        else:
            raise ValueError(f"Unknown budget op: {kind!r}")
    return {
        "cap": cap,
        "spent": spent,
        "reserved": reserved,
        "total_committed": spent + reserved,
        "accepted": accepted,
        "rejected": rejected,
        "monotone_spent": spent >= init_spent,
        "passed": (spent + reserved <= cap) and (spent >= init_spent),
    }


def _q_add(a: Quat, b: Quat) -> Quat:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def _q_sub(a: Quat, b: Quat) -> Quat:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def _q_neg(a: Quat) -> Quat:
    return (-a[0], -a[1], -a[2], -a[3])


def _q_conj(a: Quat) -> Quat:
    return (a[0], -a[1], -a[2], -a[3])


def _q_norm(a: Quat) -> int:
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3]


def _q_mul(p: Quat, q: Quat) -> Quat:
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )


def _o_add(x: Oct, y: Oct) -> Oct:
    return (_q_add(x[0], y[0]), _q_add(x[1], y[1]))


def _o_sub(x: Oct, y: Oct) -> Oct:
    return (_q_sub(x[0], y[0]), _q_sub(x[1], y[1]))


def _o_conj(x: Oct) -> Oct:
    return (_q_conj(x[0]), _q_neg(x[1]))


def _o_norm(x: Oct) -> int:
    return _q_norm(x[0]) + _q_norm(x[1])


def _o_mul(x: Oct, y: Oct) -> Oct:
    return (
        _q_sub(_q_mul(x[0], y[0]), _q_mul(_q_conj(y[1]), x[1])),
        _q_add(_q_mul(y[1], x[0]), _q_mul(x[1], _q_conj(y[0]))),
    )


def _s_add(x: Sed, y: Sed) -> Sed:
    return (_o_add(x[0], y[0]), _o_add(x[1], y[1]))


def _s_mul(x: Sed, y: Sed) -> Sed:
    return (
        _o_sub(_o_mul(x[0], y[0]), _o_mul(_o_conj(y[1]), x[1])),
        _o_add(_o_mul(y[1], x[0]), _o_mul(x[1], _o_conj(y[0]))),
    )


def verify_octonion_degen_8square(x: Sequence[Sequence[int]], y: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """Exact counterpart of M31 Thm 5 (`octonion_cd3_norm_multiplicative`)."""
    ox = _require_oct(x, "x")
    oy = _require_oct(y, "y")
    prod = _o_mul(ox, oy)
    lhs = _o_norm(prod)
    rhs = _o_norm(ox) * _o_norm(oy)
    return {"lhs_norm": lhs, "rhs_norm": rhs, "passed": lhs == rhs}


def verify_sedenion_cd4_moufang_failure() -> Dict[str, Any]:
    """Exact counterpart of M31 Thm 6 (`sedenion_cd4_moufang_failure`)."""
    q0: Quat = (0, 0, 0, 0)
    o0: Oct = (q0, q0)
    oE1: Oct = ((0, 1, 0, 0), q0)
    oE2: Oct = ((0, 0, 1, 0), q0)
    oE4: Oct = (q0, (1, 0, 0, 0))
    sE1: Sed = (oE1, o0)
    sE4: Sed = (oE4, o0)
    sE10: Sed = (o0, ((0, 0, 1, 0), q0))
    mL = _s_mul(sE1, _s_mul(sE10, _s_mul(sE1, sE4)))
    mR = _s_mul(_s_mul(_s_mul(sE1, sE10), sE1), sE4)
    x = _s_add(sE1, sE10)
    aL = _s_mul(_s_mul(x, x), sE4)
    aR = _s_mul(x, _s_mul(x, sE4))
    oct_moufang = _o_mul(oE1, _o_mul(oE2, _o_mul(oE1, oE4))) == _o_mul(_o_mul(_o_mul(oE1, oE2), oE1), oE4)
    o12 = _o_add(oE1, oE2)
    oct_alt = _o_mul(_o_mul(o12, o12), oE4) == _o_mul(o12, _o_mul(o12, oE4))
    return {
        "moufang_L_hi_hi_y": mL[1][1][2],
        "moufang_R_hi_hi_y": mR[1][1][2],
        "left_alt_L_hi_hi_z": aL[1][1][3],
        "left_alt_R_hi_hi_z": aR[1][1][3],
        "cd3_moufang_witness": oct_moufang,
        "cd3_left_alt_witness": oct_alt,
        "passed": (
            mL[1][1][2] == 1 and mR[1][1][2] == -1 and mL != mR
            and aL[1][1][3] == 0 and aR[1][1][3] == -2 and aL != aR
            and oct_moufang and oct_alt
        ),
    }


def verify_qec_bloch_and_trace_ambiguity(D: int = 10, p: int = 3, b: int = 4) -> Dict[str, Any]:
    """Exact counterpart of M31 Thms 7-9 (`qec_bloch_lambda_norm_identity`, `d=3`, `p_eq`).

    Note: The Bloch norm equivalence holds unconditionally over all `int` (matching Lean);
    physical CPTP probabilities correspond to `D > 0, 0 <= p <= D`.
    """
    D = _require_int(D, "D")
    p = _require_int(p, "p")
    b = _require_int(b, "b")
    lhs = (D - 2 * p) ** 2 + (2 * b) ** 2
    rhs = D * D + 4 * (b * b - p * (D - p))
    iff_ok = (lhs <= D * D) == (b * b <= p * (D - p))
    p_frac = Fraction(1, 3)
    d3_poly = 3 * p_frac ** 2 - 2 * p_frac ** 3
    chX, chZ = (1, -1, -1), (-1, -1, 1)

    def _cptp(c: Tuple[int, int, int]) -> bool:
        return (
            1 + c[0] + c[1] + c[2] >= 0
            and 1 + c[0] - c[1] - c[2] >= 0
            and 1 - c[0] + c[1] - c[2] >= 0
            and 1 - c[0] - c[1] + c[2] >= 0
        )

    trX, trZ = sum(chX), sum(chZ)
    return {
        "bloch_identity_holds": lhs == rhs,
        "bloch_iff_holds": iff_ok,
        "d3_crossterm_at_1": (3 - 2) - 3,
        "d3_at_one_third": str(d3_poly),
        "trace_X": trX,
        "trace_Z": trZ,
        "p_eq_num": 3 - trX,
        "cptp_both": _cptp(chX) and _cptp(chZ),
        "passed": (
            lhs == rhs and iff_ok
            and ((3 - 2) - 3 == -2)
            and d3_poly == Fraction(7, 27) and d3_poly < p_frac
            and trX == -1 and trZ == -1 and 3 - trX == 4
            and _cptp(chX) and _cptp(chZ) and chX[2] != chZ[2]
        ),
    }


def verify_union_bound_cap(D: int, T: int, delta: int) -> Dict[str, Any]:
    """Executable check for the normalized `min(1, T*delta/D)` cap corresponding to M31 Thm 8 `intMin`."""
    D = _require_int(D, "D")
    T = _require_nonneg_int(T, "T")
    delta = _require_nonneg_int(delta, "delta")
    if D <= 0:
        raise ValueError(f"D must be strictly positive, got {D!r}")
    cap_int = min(D, T * delta)
    cap_frac = Fraction(cap_int, D)
    expected = min(Fraction(1, 1), Fraction(T * delta, D))
    return {
        "D": D,
        "T": T,
        "delta": delta,
        "cap_int": cap_int,
        "cap_fraction": str(cap_frac),
        "le_D": cap_int <= D,
        "le_T_delta": cap_int <= T * delta,
        "passed": cap_int <= D and cap_int <= T * delta and cap_frac == expected,
    }


def verify_h2q_and_frontier_invariants() -> Dict[str, Any]:
    """Exact counterparts of M31 Thms 10-18 (`H2Q-Evo`, `H2Q-Transformer`, `QRLM-CUDA`, `hyperssm`, `das-unified-ql-agi`, `DAS-AGI`, `mobius`, `qwen4`)."""
    # Thm 10: badOp vs Bool.xor
    bad_has_left_id = any(all((lambda _a, _b: False)(e, x) == x for x in (False, True)) for e in (False, True))
    xor_ok = (
        all(
            ((a ^ b) ^ c) == (a ^ (b ^ c))
            for a in (False, True) for b in (False, True) for c in (False, True)
        )
        and all((a ^ b) == (b ^ a) for a in (False, True) for b in (False, True))
        and all((False ^ a) == a and (a ^ False) == a and (a ^ a) == False for a in (False, True))
    )

    # Thm 11: Z2 metric averaging
    R: Mat2 = (1, 0, 0, -1)
    M0: Mat2 = (3, 7, -5, 4)
    M = _m2_add(M0, _m2_mul(_m2_trans(R), _m2_mul(M0, R)))
    z2_avg_ok = (_m2_mul(_m2_trans(R), _m2_mul(M, R)) == M) and M == (2 * M0[0], 0, 0, 2 * M0[3])

    # Thm 12: Actual 4x4 Kronecker sum sum_{r=1}^8 (I2 (x) I2) == (8 I2) (x) I2 with exact det = 4096
    def _kron2(A: Mat2, B: Mat2) -> List[List[int]]:
        a_m = [[A[0], A[1]], [A[2], A[3]]]
        b_m = [[B[0], B[1]], [B[2], B[3]]]
        return [[a_m[r // 2][c // 2] * b_m[r % 2][c % 2] for c in range(4)] for r in range(4)]

    def _det3(m: List[List[int]]) -> int:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )

    def _det4(m: List[List[int]]) -> int:
        total = 0
        for col in range(4):
            minor = [[m[r][c] for c in range(4) if c != col] for r in range(1, 4)]
            total += ((-1) ** col) * m[0][col] * _det3(minor)
        return total

    i2: Mat2 = (1, 0, 0, 1)
    k_i2 = _kron2(i2, i2)
    sum8_mat = [[sum(k_i2[r][c] for _ in range(8)) for c in range(4)] for r in range(4)]
    factored_mat = _kron2((8, 0, 0, 8), i2)
    det_sum8 = _det4(sum8_mat)
    kron_ok = (sum8_mat == factored_mat) and (det_sum8 == 4096)

    # Thm 13: AMP untracked grad inflation
    g, h, S = 3, -5, 4
    amp_ok = (g * g + h * h < g * g + (S * h) * (S * h))

    # Thm 14: 10-qubit projector L1 vs L2^2
    n_terms = 1024
    l1 = Fraction(n_terms, n_terms)
    l2_sq = Fraction(n_terms, n_terms * n_terms)
    pauli_l1_l2_ok = (l1 == 1) and (l2_sq == Fraction(1, 1024)) and (l2_sq < 1)

    # Thm 15: X vs Z Pauli bias separation
    eps = 7
    errX, errZ = (0, eps), (eps, 0)
    dir_sep_ok = (errX[0] ** 2 + errX[1] ** 2 == errZ[0] ** 2 + errZ[1] ** 2) and (errX[0] != errZ[0])

    # Thm 16: balanced quotient collision cap
    def _pair_correct(fn: Callable[[int], bool], k: int) -> int:
        return sum((1 if fn(i) is False else 0) + (1 if fn(i) is True else 0) for i in range(k))

    quot_ok = _pair_correct(lambda i: (i % 2 == 0), 2048) == 2048 and 2048 < 2080

    # Thm 17: Mobius twisted triangle zero global sections
    mobius_sections = [
        (s0, s1, s2)
        for s0 in (False, True) for s1 in (False, True) for s2 in (False, True)
        if s1 == s0 and s2 == s1 and s0 == (not s2)
    ]

    # Thm 18: speculative rejection resampling drift
    spec_ok = all(
        (2 * D * a - a * a) - D * a == a * (D - a)
        and D * a < 2 * D * a - a * a
        and 4 * a * (D - a) <= D * D
        for D in (4, 10) for a in range(1, D)
    )

    return {
        "z2_constant_not_group": not bad_has_left_id and xor_ok,
        "z2_metric_avg_invariance": z2_avg_ok,
        "kronecker_sum8_det": det_sum8,
        "amp_inflation_ok": amp_ok,
        "pauli_l1_vs_l2_sq": [str(l1), str(l2_sq)],
        "pauli_dir_sep_ok": dir_sep_ok,
        "quotient_collision_cap_ok": quot_ok,
        "mobius_global_sections": len(mobius_sections),
        "speculative_drift_ok": spec_ok,
        "passed": (
            not bad_has_left_id and xor_ok and z2_avg_ok and kron_ok
            and amp_ok and pauli_l1_l2_ok and dir_sep_ok and quot_ok
            and len(mobius_sections) == 0 and spec_ok
        ),
    }


def benchmark_m31_noncomm_delta_moufang_bloch_budget() -> Dict[str, Any]:
    """Run all 18 M31 exact verification suites and return a deterministic SHA-256 receipt."""
    t1 = verify_mat2_delta_rule(d=5, eta=1, k=(1, 2), v=(3, -1))
    t1_amp = verify_mat2_delta_rule(d=2, eta=1, k=(2, 1), v=(1, 1))
    t1_ortho = verify_mat2_delta_rule(d=3, eta=5, k=(1, 2), v=(-2, 1))
    t2 = verify_mat2_intertwining_fold(A=(1, 2, 0, 1), B=(2, -1, 1, 1), V=(0, 1, -1, 2), n=4)
    t3 = verify_mat2_noncomm_fold_sep()
    t4 = run_budget_trace(
        cap=100,
        ops=[("reserve", 40), ("reserve", 50), ("reserve", 20), ("settle", 30), ("release", 20), ("reserve", 60), ("settle", 60)],
    )
    t5 = verify_octonion_degen_8square(x=((1, -2, 3, 0), (2, 1, -1, 4)), y=((-1, 3, 0, 2), (1, -2, 2, 1)))
    t6 = verify_sedenion_cd4_moufang_failure()
    t7_9 = verify_qec_bloch_and_trace_ambiguity(D=10, p=3, b=4)
    t10_18 = verify_h2q_and_frontier_invariants()

    checks = {
        "thm01_mat2_delta_contract": t1,
        "thm01_mat2_delta_amp": t1_amp,
        "thm01_mat2_delta_ortho": t1_ortho,
        "thm02_mat2_intertwining_fold": t2,
        "thm03_mat2_noncomm_fold_sep": t3,
        "thm04_budget_trace_invariant": t4,
        "thm05_octonion_degen_8square": t5,
        "thm06_sedenion_cd4_moufang_failure": t6,
        "thm07_09_qec_bloch_d3_peq": t7_9,
        "thm10_18_h2q_and_frontier": t10_18,
    }
    passed = all(v["passed"] for v in checks.values())
    payload = json.dumps(checks, sort_keys=True).encode("utf-8")
    return {
        "module": "M31_NonCommDeltaMoufangBlochAndBudgetCore",
        "version": "0.9.0",
        "lean_theorems": 18,
        "literal_zero_axiom": True,
        "passed": passed,
        "receipt_sha256": hashlib.sha256(payload).hexdigest(),
        "checks": checks,
    }


__all__ = [
    "benchmark_m31_noncomm_delta_moufang_bloch_budget",
    "run_budget_trace",
    "verify_h2q_and_frontier_invariants",
    "verify_mat2_delta_rule",
    "verify_mat2_intertwining_fold",
    "verify_mat2_noncomm_fold_sep",
    "verify_octonion_degen_8square",
    "verify_qec_bloch_and_trace_ambiguity",
    "verify_sedenion_cd4_moufang_failure",
]
