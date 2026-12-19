"""M26: Cohomological Obstruction & Forcing Bridge (COTG-Core) Executable Engine.

Operationalizes `M26_COTG_ObstructionForcingBridge.lean` (literal zero-axiom `[]`
Lean 4.36.0 core) and bridges `finite-simple-group-obstruction-forcing`,
`das-unified-ql-agi` (TCOP), and `M23` (`red_blue_obstruction_gate`):

1. Exact `Z_2` / `H^2(G, mu_m)` / `H^3(G, mu_m)` Slant-Product Flux Detector:
   - Cyclic `Z_2`-torsor holonomy `w_1 = prod t_i`, gauge invariance & descent check;
   - Exact normalized 2-cocycle law, commuting-pair Schur flux `omega_alpha(g, h)`,
     coboundary gauge invariance & forced projective degree divisor `m_flux`;
   - Exact 3-cocycle law (`d omega = 0`) and Dijkgraaf-Witten slant product
     `(i_g omega)(x, y) = omega(g, x, y) - omega(x, g, y) + omega(x, y, g) mod m`
     on centralizers `C_G(g)`, detecting non-trivial type-III anomalies in `H^3`;
2. Bidirectional Spectral Forcing Chisel (`L1 <= L2 <= S4 <= U4`) & `M_k` Lorentzian Inertia:
   - Exact rational & integer verification of class-count ceiling `r m^2 <= G`,
     Cauchy-Schwarz hierarchy `L1 <= L2 <= S4 <= U4`, Holder `p=3` pinch `G^3 <= r S_3^2`,
     equidimensional rigidity, zero-1D leakage, and `Q(M_k) = 4k(k - 2) > 0` for `k >= 3`;
3. Combinatorial LP-Dual / Farkas Lower-Bound Certifier for Graph 2-Domination:
   - Pure-Python exact integer dual weight synthesizer & independent integer verifier
     producing certificates `(n, adj, y, C)` directly checkable by
     `M26.cotg_farkas_two_domination_lower_bound` (`2 * sum y_v <= C * |D|`);
4. Enhanced Phase-0 Obstruction Gate (extending `M23`):
   - Classifies ZFC `Sigma^1_2` independence barriers, CI closure cap (`> 1024`) barriers,
     and literature frontier barriers before allocating synthesis or kernel compute.

Zero secrets, 100% deterministic, emits canonical SHA-256 receipts via `run_benchmark()`.
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from .red_blue_obstruction_gate import audit_conjecture_preflight, search_counterexample_in_domain


# ---------------------------------------------------------------------------
# 1. Exact Z_2 / H^2 / H^3 Slant-Product Flux Detector
# ---------------------------------------------------------------------------


def detect_z2_torsor_holonomy(
    transitions: Sequence[int],
    gauge: Optional[Sequence[int]] = None,
) -> Dict[str, Any]:
    """Compute exact `w_1 = prod t_i in {-1, +1}`, verify gauge invariance, and test global descent."""
    if not transitions:
        raise ValueError("Transitions list must be non-empty")
    t_list = [int(t) for t in transitions]
    if any(t not in (-1, 1) for t in t_list):
        raise ValueError("All Z_2 transition cocycles must lie in {-1, +1}")
    n = len(t_list)

    w1 = 1
    for t in t_list:
        w1 *= t

    if gauge is None:
        g_list = [(-1 if i % 2 == 1 else 1) for i in range(n)]
    else:
        g_list = [int(g) for g in gauge]
        if len(g_list) != n or any(g not in (-1, 1) for g in g_list):
            raise ValueError("Gauge must match length of transitions with entries in {-1, +1}")

    transformed = [g_list[(i + 1) % n] * t_list[i] * g_list[i] for i in range(n)]
    w1_gauge = 1
    for t in transformed:
        w1_gauge *= t
    gauge_invariant = (w1_gauge == w1)

    section: Optional[List[int]] = None
    if w1 == 1:
        section = [1]
        for i in range(n - 1):
            section.append(t_list[i] * section[-1])
        section_ok = all(section[(i + 1) % n] == t_list[i] * section[i] for i in range(n))
    else:
        section_ok = False

    return {
        "cycle_length": n,
        "transitions": t_list,
        "holonomy_w1": w1,
        "gauge_transformed_transitions": transformed,
        "gauge_invariant": gauge_invariant,
        "has_global_section": (w1 == 1),
        "explicit_section": section,
        "section_verified": section_ok if w1 == 1 else True,
        "topologically_obstructed": (w1 == -1),
        "passed": bool(gauge_invariant and (section_ok if w1 == 1 else section is None)),
    }


def _gcd(a: int, b: int) -> int:
    return math.gcd(abs(a), abs(b))


def _lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // math.gcd(a, b)


def detect_h2_commuting_flux(
    mul_table: Sequence[Sequence[int]],
    cocycle: Sequence[Sequence[int]],
    modulus: int,
    identity: int = 0,
) -> Dict[str, Any]:
    """Verify normalized 2-cocycle in `Z^2(G, Z/mZ)`, compute Schur commuting-pair flux,
    certify coboundary gauge invariance, and infer minimal forced projective degree divisor.
    """
    n = len(mul_table)
    m = int(modulus)
    if n == 0 or m <= 0:
        raise ValueError("Group order and modulus must be positive")

    norm_ok = all(
        cocycle[identity][g] % m == 0 and cocycle[g][identity] % m == 0 for g in range(n)
    )
    cocycle_law_ok = True
    for g in range(n):
        for h in range(n):
            gh = mul_table[g][h]
            for k in range(n):
                hk = mul_table[h][k]
                lhs = (cocycle[g][h] + cocycle[gh][k]) % m
                rhs = (cocycle[g][hk] + cocycle[h][k]) % m
                if lhs != rhs:
                    cocycle_law_ok = False
                    break
            if not cocycle_law_ok:
                break
        if not cocycle_law_ok:
            break

    # Deterministic normalized 1-cochain lambda for gauge-invariance check
    lam = [0 if g == identity else ((2 * g + 1) % m) for g in range(n)]
    twisted = [
        [(cocycle[g][h] + lam[g] + lam[h] - lam[mul_table[g][h]]) % m for h in range(n)]
        for g in range(n)
    ]

    nontrivial_flux_pairs: List[Dict[str, int]] = []
    gauge_invariant = True
    forced_divisor = 1
    for g in range(n):
        for h in range(n):
            if mul_table[g][h] == mul_table[h][g]:
                flux = (cocycle[g][h] - cocycle[h][g]) % m
                flux_tw = (twisted[g][h] - twisted[h][g]) % m
                if flux != flux_tw:
                    gauge_invariant = False
                if flux != 0:
                    order = m // _gcd(flux, m)
                    forced_divisor = _lcm(forced_divisor, order)
                    if g < h:
                        nontrivial_flux_pairs.append(
                            {"g": g, "h": h, "flux_mod_m": flux, "flux_order": order}
                        )

    return {
        "group_order": n,
        "modulus": m,
        "normalized": norm_ok,
        "cocycle_law_exact": cocycle_law_ok,
        "flux_gauge_invariant": gauge_invariant,
        "nontrivial_commuting_flux_count": len(nontrivial_flux_pairs),
        "nontrivial_flux_witnesses": nontrivial_flux_pairs[:8],
        "forced_degree_divisor_m": forced_divisor,
        "nontrivial_in_h2": len(nontrivial_flux_pairs) > 0,
        "passed": bool(norm_ok and cocycle_law_ok and gauge_invariant),
    }


def detect_h3_slant_product_flux(
    mul_table: Sequence[Sequence[int]],
    cocycle3: Sequence[Sequence[Sequence[int]]],
    modulus: int,
    identity: int = 0,
) -> Dict[str, Any]:
    """Verify 3-cocycle `omega in Z^3(G, Z/mZ)` and compute Dijkgraaf-Witten slant products
    `i_g(omega) in Z^2(C_G(g), Z/mZ)` + their commuting-pair Schur fluxes (type-III detector).
    """
    n = len(mul_table)
    m = int(modulus)
    if n == 0 or m <= 0:
        raise ValueError("Group order and modulus must be positive")

    # Verify normalized 3-cocycle condition d(omega)(a, b, c, d) = 0 mod m
    cocycle3_ok = True
    for a in range(n):
        for b in range(n):
            ab = mul_table[a][b]
            for c in range(n):
                bc = mul_table[b][c]
                for d in range(n):
                    cd = mul_table[c][d]
                    delta = (
                        cocycle3[b][c][d]
                        - cocycle3[ab][c][d]
                        + cocycle3[a][bc][d]
                        - cocycle3[a][b][cd]
                        + cocycle3[a][b][c]
                    ) % m
                    if delta != 0:
                        cocycle3_ok = False
                        break
                if not cocycle3_ok:
                    break
            if not cocycle3_ok:
                break
        if not cocycle3_ok:
            break

    slant_witnesses: List[Dict[str, Any]] = []
    all_slants_valid_2cocycles = True

    for g in range(n):
        cent = [x for x in range(n) if mul_table[g][x] == mul_table[x][g]]
        idx_map = {elem: i for i, elem in enumerate(cent)}
        c_size = len(cent)
        c_mul = [[idx_map[mul_table[x][y]] for y in cent] for x in cent]
        i_g_omega = [
            [
                (cocycle3[g][x][y] - cocycle3[x][g][y] + cocycle3[x][y][g]) % m
                for y in cent
            ]
            for x in cent
        ]
        sub = detect_h2_commuting_flux(c_mul, i_g_omega, modulus=m, identity=idx_map[identity])
        if not sub["passed"]:
            all_slants_valid_2cocycles = False
        if sub["nontrivial_in_h2"]:
            w0 = sub["nontrivial_flux_witnesses"][0]
            slant_witnesses.append(
                {
                    "twist_g": g,
                    "centralizer_order": c_size,
                    "x": cent[w0["g"]],
                    "y": cent[w0["h"]],
                    "slant_flux_mod_m": w0["flux_mod_m"],
                    "forced_divisor": sub["forced_degree_divisor_m"],
                }
            )

    return {
        "group_order": n,
        "modulus": m,
        "cocycle3_law_exact": cocycle3_ok,
        "all_slant_products_valid_h2": all_slants_valid_2cocycles,
        "nontrivial_slant_twist_count": len(slant_witnesses),
        "slant_flux_witnesses": slant_witnesses[:8],
        "nontrivial_type3_anomaly_in_h3": len(slant_witnesses) > 0,
        "passed": bool(cocycle3_ok and all_slants_valid_2cocycles),
    }


def build_elementary_abelian_2_group(dim_k: int) -> List[List[int]]:
    """Cayley table of `(Z_2)^k` via bitwise XOR on `{0, ..., 2^k - 1}`."""
    n = 1 << dim_k
    return [[a ^ b for b in range(n)] for a in range(n)]


# ---------------------------------------------------------------------------
# 2. Bidirectional Spectral Forcing Chisel & M_k Lorentzian Inertia
# ---------------------------------------------------------------------------


def evaluate_spectral_forcing_chisel(
    degrees: Sequence[int],
    local_floor_m: int,
    label: str = "spectrum",
) -> Dict[str, Any]:
    """Exact integer & rational evaluation of `M26.cotg_forcing_chisel_sandwich` (`L1 <= L2 <= S4 <= U4`)."""
    ds = [int(d) for d in degrees]
    m = int(local_floor_m)
    if not ds or any(d <= 0 for d in ds) or m <= 0:
        raise ValueError("Degrees must be a non-empty list of positive ints and m > 0")
    floor_holds = all(d >= m for d in ds)
    r = len(ds)
    G = sum(d**2 for d in ds)
    S3 = sum(d**3 for d in ds)
    S4 = sum(d**4 for d in ds)

    L1 = G * (m**2)
    L2_frac = Fraction(G * G, r)
    U4 = (G - (r - 1) * (m**2)) ** 2 + (r - 1) * (m**4)

    class_ceiling_ok = (r * (m**2) <= G)
    local_floor_ok = (L1 <= S4)
    l1_le_l2_ok = (r * L1 <= G * G)
    l2_le_s4_ok = (G * G <= r * S4)
    s4_le_u4_ok = (S4 <= U4)
    holder_p3_ok = (G**3 <= r * (S3**2))
    all_equal = len(set(ds)) == 1
    rigidity_iff_ok = ((G * G == r * S4) == all_equal)
    divisible_by_m = all(d % m == 0 for d in ds)
    no_1d_leakage = (1 not in ds) if (m >= 2 and divisible_by_m) else True

    sandwich_ok = (
        floor_holds
        and class_ceiling_ok
        and local_floor_ok
        and l1_le_l2_ok
        and l2_le_s4_ok
        and s4_le_u4_ok
        and holder_p3_ok
        and rigidity_iff_ok
        and no_1d_leakage
    )
    return {
        "label": label,
        "degrees": ds,
        "class_count_r": r,
        "local_floor_m": m,
        "plancherel_G": G,
        "S3": S3,
        "L1_local_floor": L1,
        "L2_class_compression_exact": f"{L2_frac.numerator}/{L2_frac.denominator}",
        "L2_float": round(float(L2_frac), 4),
        "S4_actual": S4,
        "U4_simplex_upper": U4,
        "pinch_ratio_U4_over_L2": round(float(Fraction(U4, 1) / L2_frac), 6),
        "class_ceiling_ok": class_ceiling_ok,
        "sandwich_L1_le_L2_le_S4_le_U4": (l1_le_l2_ok and l2_le_s4_ok and s4_le_u4_ok),
        "holder_p3_ok": holder_p3_ok,
        "equidimensional_rigidity_ok": rigidity_iff_ok,
        "no_1d_leakage_ok": no_1d_leakage,
        "passed": bool(sandwich_ok),
    }


def evaluate_mk_lorentzian_inertia(k: int) -> Dict[str, Any]:
    """Certify `M26.cotg_mk_lorentzian_inertia_obstruction`: exact `Q(M_k) = 4*k*(k - 2)`."""
    if k < 0:
        raise ValueError("k must be non-negative")
    # Elements ordered [bot, top, atom_0, ..., atom_{k-1}]
    weights = [-k, -k] + [2] * k
    n = k + 2
    D = [[0] * n for _ in range(n)]
    D[0][1] = D[1][0] = 2
    for i in range(2, n):
        D[0][i] = D[i][0] = 1
        D[1][i] = D[i][1] = 1
        for j in range(2, n):
            D[i][j] = 0 if i == j else 2

    weight_sum = sum(weights)
    Q = sum(weights[i] * weights[j] * D[i][j] for i in range(n) for j in range(n))
    expected = 4 * k * (k - 2)
    formula_exact = (weight_sum == 0 and Q == expected)
    lorentzian_obstructed = (Q > 0)
    expected_obstructed = (k >= 3)
    return {
        "k_atoms": k,
        "lattice_size": n,
        "weight_sum": weight_sum,
        "schoenberg_Q": Q,
        "formula_4k_k_minus_2": expected,
        "formula_exact": formula_exact,
        "lorentzian_obstructed": lorentzian_obstructed,
        "euclidean_embedding_forbidden": lorentzian_obstructed,
        "passed": bool(formula_exact and (lorentzian_obstructed == expected_obstructed)),
    }


# ---------------------------------------------------------------------------
# 3. LP-Dual / Farkas Lower-Bound Certifier for Graph 2-Domination (M26 Bridge)
# ---------------------------------------------------------------------------


def _build_adj_lists(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    if n <= 0:
        raise ValueError("Number of vertices n must be positive")
    adj_sets = [set() for _ in range(n)]
    for u, v in edges:
        ui, vi = int(u), int(v)
        if not (0 <= ui < n and 0 <= vi < n):
            raise ValueError(f"Edge ({ui}, {vi}) out of range for n={n}")
        if ui != vi:
            adj_sets[ui].add(vi)
            adj_sets[vi].add(ui)
    return [sorted(s) for s in adj_sets]


def synthesize_two_domination_farkas_weights(
    n: int,
    edges: Sequence[Tuple[int, int]],
    iterations: int = 80,
    max_denom: int = 60,
) -> Tuple[List[int], int]:
    """Deterministic pure-Python LP-dual weight synthesizer for `M26.cotg_farkas_two_domination_lower_bound`.

    Solves `max sum y_v` subject to `2*y_u + sum_{w~u} y_w <= 1`, `y >= 0`, by trying:
      1. Uniform weights `y = [1,...,1]` (exact optimal on every regular graph);
      2. Exact linear equilibrium `(2I + A) y = 1` (solved via exact rational Gaussian elimination
         whenever strictly nonnegative — exact optimal on paths `P_4`, stars-free irregulars, etc.);
      3. Multiplicative-weights dual ascent rounded via `Fraction.limit_denominator` to exact
         integers `(y, C)`.
    Returns the integer pair `(y, C)` achieving the highest exact certified ratio `2 * sum(y) / C`.
    """
    adj = _build_adj_lists(n, edges)

    def normalize_int_cert(raw_y: Sequence[int]) -> Tuple[List[int], int]:
        y_int = [max(0, int(v)) for v in raw_y]
        if all(v == 0 for v in y_int):
            y_int = [1] * n
        g = 0
        for v in y_int:
            g = math.gcd(g, v)
        if g > 1:
            y_int = [v // g for v in y_int]
        loads = [2 * y_int[u] + sum(y_int[w] for w in adj[u]) for u in range(n)]
        C = max(loads)
        return y_int, C

    candidates: List[Tuple[List[int], int]] = []
    # Candidate 1: Uniform weights (exact optimal on regular graphs)
    candidates.append(normalize_int_cert([1] * n))

    # Candidate 2: Exact rational solution to (2I + A) y = 1 (if nonsingular and y >= 0)
    try:
        mat = [
            [Fraction(2 if i == j else (1 if j in adj[i] else 0)) for j in range(n)] + [Fraction(1)]
            for i in range(n)
        ]
        ok_solve = True
        for col in range(n):
            piv = next((r for r in range(col, n) if mat[r][col] != 0), None)
            if piv is None:
                ok_solve = False
                break
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            mat[col] = [v / pv for v in mat[col]]
            for r in range(n):
                if r != col and mat[r][col] != 0:
                    f = mat[r][col]
                    mat[r] = [mat[r][c] - f * mat[col][c] for c in range(n + 1)]
        if ok_solve:
            sol = [mat[i][n] for i in range(n)]
            if all(v >= 0 for v in sol) and any(v > 0 for v in sol):
                lcm_d = 1
                for v in sol:
                    lcm_d = _lcm(lcm_d, v.denominator)
                y_exact = [int(v * lcm_d) for v in sol]
                candidates.append(normalize_int_cert(y_exact))
    except ZeroDivisionError:
        pass

    # Candidate 3: Deterministic multiplicative-weights balancing + rational quantization
    y_flt = [1.0 / (2 + len(adj[u])) for u in range(n)]
    for _ in range(iterations):
        loads = [2.0 * y_flt[u] + sum(y_flt[w] for w in adj[u]) for u in range(n)]
        max_load = max(loads)
        if max_load <= 0:
            break
        # Gently boost under-loaded vertices and dampen saturated ones
        next_y = []
        for u in range(n):
            ratio = max_load / max(loads[u], 1e-12)
            step = min(1.15, max(0.85, ratio**0.25))
            next_y.append(y_flt[u] * step)
        scale = max(next_y)
        y_flt = [v / scale for v in next_y]
    fracs = [Fraction(v).limit_denominator(max_denom) for v in y_flt]
    lcm_d = 1
    for f in fracs:
        lcm_d = _lcm(lcm_d, f.denominator)
    y_mw = [int(f * lcm_d) for f in fracs]
    candidates.append(normalize_int_cert(y_mw))

    best_y, best_C = max(candidates, key=lambda pair: Fraction(2 * sum(pair[0]), pair[1]))
    return best_y, best_C


def certify_two_domination_farkas_bound(
    n: int,
    edges: Sequence[Tuple[int, int]],
    weights: Optional[Sequence[int]] = None,
    capacity: Optional[int] = None,
    witness_dominating_set: Optional[Sequence[int]] = None,
    graph_name: str = "graph",
) -> Dict[str, Any]:
    """Independently verify an exact integer Farkas 2-domination lower-bound certificate
    matching `M26.cotg_farkas_two_domination_lower_bound`: `forall u, 2*y_u + sum_{w~u} y_w <= C => 2*sum(y) <= C*|D|`.
    """
    adj = _build_adj_lists(n, edges)
    if weights is None:
        y, C = synthesize_two_domination_farkas_weights(n, edges)
    else:
        y = [int(v) for v in weights]
        if len(y) != n or any(v < 0 for v in y):
            raise ValueError("Dual weights y must have length n and be non-negative integers")
        loads_tmp = [2 * y[u] + sum(y[w] for w in adj[u]) for u in range(n)]
        C = int(capacity) if capacity is not None else max(loads_tmp)

    if C <= 0:
        raise ValueError("Capacity C must be positive")

    vertex_loads = [2 * y[u] + sum(y[w] for w in adj[u]) for u in range(n)]
    dual_feasible = all(load <= C for load in vertex_loads)
    sum_y = sum(y)
    twice_sum_y = 2 * sum_y
    exact_frac = Fraction(twice_sum_y, C)
    certified_lb = (twice_sum_y + C - 1) // C

    witness_valid: Optional[bool] = None
    witness_size: Optional[int] = None
    tight_optimal: Optional[bool] = None
    if witness_dominating_set is not None:
        D = set(int(v) for v in witness_dominating_set)
        if any(not (0 <= v < n) for v in D):
            raise ValueError("Witness dominating set contains out-of-range vertex")
        witness_valid = all(
            (v in D) or (sum(1 for w in adj[v] if w in D) >= 2) for v in range(n)
        )
        witness_size = len(D)
        tight_optimal = bool(
            witness_valid
            and (twice_sum_y <= C * witness_size)
            and (witness_size == certified_lb)
        )

    passed = dual_feasible and (witness_valid is None or witness_valid)
    return {
        "graph_name": graph_name,
        "n": n,
        "edge_count": sum(len(nbrs) for nbrs in adj) // 2,
        "dual_weights_y": y,
        "capacity_C": C,
        "max_vertex_load": max(vertex_loads),
        "dual_feasible_exact": dual_feasible,
        "twice_sum_y": twice_sum_y,
        "exact_rational_lower_bound": f"{exact_frac.numerator}/{exact_frac.denominator}",
        "certified_gamma2_lower_bound": certified_lb,
        "witness_dominating_set": sorted(int(v) for v in witness_dominating_set) if witness_dominating_set is not None else None,
        "witness_valid_2_dominating": witness_valid,
        "witness_size": witness_size,
        "exact_optimal_gap_zero": tight_optimal,
        "m26_lean_certificate": {
            "theorem": "DAS.MathToolkit.M26.cotg_farkas_two_domination_lower_bound",
            "n": n,
            "y": y,
            "C": C,
            "twice_sum_y": twice_sum_y,
            "lower_bound_ceil": certified_lb,
        },
        "passed": bool(passed),
    }


# ---------------------------------------------------------------------------
# 4. Enhanced Phase-0 Obstruction Gate (ZFC Sigma^1_2, CI > 1024, Frontier)
# ---------------------------------------------------------------------------


_ZFC_SIGMA12_KEYWORDS = (
    "sigma^1_2",
    "sigma12",
    "projective determinacy",
    "martin's axiom",
    "continuum hypothesis",
    "suslin hypothesis",
    "diamond principle",
    "v=l",
    "large cardinal",
    "forcing axiom",
    "woodin cardinal",
)

_LITERATURE_FRONTIER_KEYWORDS = (
    "grh",
    "generalized riemann hypothesis",
    "riemann hypothesis",
    "schanuel",
    "abc conjecture",
    "birch and swinnerton-dyer",
    "bsd conjecture",
    "yang-mills",
    "navier-stokes",
    "p vs np",
    "hodge conjecture",
    "collatz",
)


@dataclass(frozen=True)
class Phase0ObstructionVerdict:
    problem_id: str
    verdict: str
    barrier_category: str
    reasons: List[str]
    ci_closure_modules: Optional[int] = None
    ci_closure_cap: int = 1024
    counterexample_witness: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def phase0_enhanced_obstruction_gate(
    problem_id: str,
    required_conditional_hypotheses: Sequence[str] = (),
    frozen_hypotheses: Sequence[str] = (),
    implied_unavailable_theorems: Sequence[str] = (),
    known_counterexample_quantifiers: Optional[Dict[str, Any]] = None,
    frozen_quantifiers: Optional[Dict[str, Any]] = None,
    finite_witness_search: Optional[Callable[[], Optional[Dict[str, Any]]]] = None,
    zfc_independence_signals: Sequence[str] = (),
    transitive_closure_modules: Optional[int] = None,
    ci_closure_cap: int = 1024,
    literature_frontier_dependencies: Sequence[str] = (),
) -> Phase0ObstructionVerdict:
    """Enhanced Phase-0 Obstruction Gate wrapping `M23` with three frontier barrier detectors:
      1. ZFC `Sigma^1_2` / set-theoretic independence barrier;
      2. CI transitive closure cap barrier (`transitive_closure_modules > 1024`);
      3. Literature frontier / open-conjecture barrier;
      4. Full `M23` Red-Blue hypothesis, quantifier & exact finite-counterexample gate.
    """
    # Barrier 1: ZFC Sigma^1_2 / forcing-axiom independence
    zfc_hits: List[str] = []
    for sig in list(zfc_independence_signals) + list(required_conditional_hypotheses):
        low = sig.strip().lower()
        if any(kw in low for kw in _ZFC_SIGMA12_KEYWORDS):
            zfc_hits.append(sig)
    if zfc_hits:
        return Phase0ObstructionVerdict(
            problem_id=problem_id,
            verdict="HARD_NO_GO_ZFC_SIGMA12_INDEPENDENCE",
            barrier_category="ZFC_SIGMA12_INDEPENDENCE",
            reasons=[
                f"Target depends on set-theoretic / Sigma^1_2 principles independent of ZFC: {zfc_hits}"
            ],
            ci_closure_modules=transitive_closure_modules,
            ci_closure_cap=ci_closure_cap,
        )

    # Barrier 2: CI transitive module closure cap (> 1024)
    if transitive_closure_modules is not None and transitive_closure_modules > ci_closure_cap:
        return Phase0ObstructionVerdict(
            problem_id=problem_id,
            verdict="HARD_NO_GO_CI_CLOSURE_CAP_EXCEEDED",
            barrier_category="CI_CLOSURE_CAP_GT_1024",
            reasons=[
                f"Transitive dependency closure ({transitive_closure_modules} modules) exceeds CI cap ({ci_closure_cap}). "
                "Refactor via zero-import ATG/COTG core-ification or Hasse transitive reduction."
            ],
            ci_closure_modules=transitive_closure_modules,
            ci_closure_cap=ci_closure_cap,
        )

    # Barrier 3: Literature frontier / open conjecture dependency
    frozen_low = {h.strip().lower() for h in frozen_hypotheses}
    frontier_hits: List[str] = []
    for dep in list(literature_frontier_dependencies) + list(implied_unavailable_theorems):
        low = dep.strip().lower()
        if dep.strip().lower() not in frozen_low and (
            dep in literature_frontier_dependencies
            or any(kw in low for kw in _LITERATURE_FRONTIER_KEYWORDS)
        ):
            frontier_hits.append(dep)
    if frontier_hits:
        return Phase0ObstructionVerdict(
            problem_id=problem_id,
            verdict="HARD_NO_GO_LITERATURE_FRONTIER_BARRIER",
            barrier_category="LITERATURE_FRONTIER_BARRIER",
            reasons=[
                f"Target hits an unresolved literature frontier barrier absent from frozen hypotheses: {frontier_hits}"
            ],
            ci_closure_modules=transitive_closure_modules,
            ci_closure_cap=ci_closure_cap,
        )

    # Fallback: Full M23 Red-Blue Pre-Flight Gate
    m23 = audit_conjecture_preflight(
        problem_id=problem_id,
        required_conditional_hypotheses=required_conditional_hypotheses,
        frozen_hypotheses=frozen_hypotheses,
        implied_unavailable_theorems=implied_unavailable_theorems,
        known_counterexample_quantifiers=known_counterexample_quantifiers,
        frozen_quantifiers=frozen_quantifiers,
        finite_witness_search=finite_witness_search,
    )
    return Phase0ObstructionVerdict(
        problem_id=m23.problem_id,
        verdict=m23.verdict,
        barrier_category=m23.obstruction_class,
        reasons=m23.reasons,
        ci_closure_modules=transitive_closure_modules,
        ci_closure_cap=ci_closure_cap,
        counterexample_witness=m23.counterexample_witness,
    )


# ---------------------------------------------------------------------------
# 5. Unified Deterministic Benchmark & SHA-256 Receipt
# ---------------------------------------------------------------------------


def run_benchmark() -> Dict[str, Any]:
    """Run all COTG-Core verification suites and emit a deterministic SHA-256 receipt."""
    # 1. Z_2 / H^2 / H^3 Slant-Product Flux Suite
    z2_twisted = detect_z2_torsor_holonomy([1, 1, -1], gauge=[-1, 1, -1])
    z2_trivial = detect_z2_torsor_holonomy([-1, 1, -1], gauge=[-1, -1, 1])

    # H^2(V_4, Z/2Z): Pauli / Hamilton quaternion 2-cocycle alpha((a1,a2), (b1,b2)) = a1*b2 mod 2
    v4_mul = build_elementary_abelian_2_group(2)
    v4_alpha = [[((g & 1) * ((h >> 1) & 1)) % 2 for h in range(4)] for g in range(4)]
    h2_v4 = detect_h2_commuting_flux(v4_mul, v4_alpha, modulus=2)

    # H^3(Z_2^3, Z/2Z): canonical type-III Dijkgraaf-Witten / Borromean 3-cocycle omega(a,b,c) = a0*b1*c2 mod 2
    z2_3_mul = build_elementary_abelian_2_group(3)
    omega3 = [
        [
            [((a & 1) * ((b >> 1) & 1) * ((c >> 2) & 1)) % 2 for c in range(8)]
            for b in range(8)
        ]
        for a in range(8)
    ]
    h3_z2_3 = detect_h3_slant_product_flux(z2_3_mul, omega3, modulus=2)

    flux_suite_ok = (
        z2_twisted["passed"]
        and z2_twisted["topologically_obstructed"]
        and z2_trivial["passed"]
        and z2_trivial["has_global_section"]
        and h2_v4["passed"]
        and h2_v4["nontrivial_in_h2"]
        and h2_v4["forced_degree_divisor_m"] == 2
        and h3_z2_3["passed"]
        and h3_z2_3["nontrivial_type3_anomaly_in_h3"]
    )

    # 2. Bidirectional Spectral Forcing Chisel + M_k Lorentzian Inertia Suite
    chisel_2a5 = evaluate_spectral_forcing_chisel([2, 2, 4, 6], local_floor_m=2, label="2.A_5=SL(2,5)")
    chisel_2a6 = evaluate_spectral_forcing_chisel([4, 4, 8, 8, 10, 10], local_floor_m=2, label="2.A_6")
    chisel_r1 = evaluate_spectral_forcing_chisel([8], local_floor_m=8, label="central_type_r1")
    mk_flat_2 = evaluate_mk_lorentzian_inertia(2)
    mk_lorentz_3 = evaluate_mk_lorentzian_inertia(3)
    mk_lorentz_6 = evaluate_mk_lorentzian_inertia(6)

    spectral_geom_ok = (
        chisel_2a5["passed"]
        and chisel_2a6["passed"]
        and chisel_r1["passed"]
        and chisel_r1["pinch_ratio_U4_over_L2"] == 1.0
        and mk_flat_2["passed"]
        and (not mk_flat_2["lorentzian_obstructed"])
        and mk_lorentz_3["passed"]
        and mk_lorentz_3["schoenberg_Q"] == 12
        and mk_lorentz_6["passed"]
        and mk_lorentz_6["schoenberg_Q"] == 96
    )

    # 3. LP-Dual Farkas Graph 2-Domination Certifier Suite (producing M26 certificates)
    # 3a. 5-cycle C_5: gamma_2(C_5) = 3, certified by y = [1,1,1,1,1], C = 4 => 4|D| >= 10 => |D| >= 3
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    farkas_c5 = certify_two_domination_farkas_bound(
        5, c5_edges, witness_dominating_set=[0, 2, 3], graph_name="C_5"
    )
    # 3b. Path P_4: irregular graph! Non-uniform y = [2,1,1,2], C = 5 => 5|D| >= 12 => |D| >= 3 = gamma_2(P_4)!
    p4_edges = [(0, 1), (1, 2), (2, 3)]
    farkas_p4 = certify_two_domination_farkas_bound(
        4, p4_edges, witness_dominating_set=[0, 1, 3], graph_name="P_4_irregular"
    )
    # 3c. Petersen graph (n=10, 3-regular): y = [1]*10, C = 5 => 5|D| >= 20 => |D| >= 4 = gamma_2(Petersen)!
    petersen_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    farkas_petersen = certify_two_domination_farkas_bound(
        10, petersen_edges, witness_dominating_set=[0, 2, 8, 9], graph_name="Petersen_10"
    )
    farkas_suite_ok = (
        farkas_c5["passed"]
        and farkas_c5["exact_optimal_gap_zero"]
        and farkas_c5["certified_gamma2_lower_bound"] == 3
        and farkas_p4["passed"]
        and farkas_p4["exact_optimal_gap_zero"]
        and farkas_p4["certified_gamma2_lower_bound"] == 3
        and farkas_petersen["passed"]
        and farkas_petersen["exact_optimal_gap_zero"]
        and farkas_petersen["certified_gamma2_lower_bound"] == 4
    )

    # 4. Enhanced Phase-0 Obstruction Gate Suite
    g_zfc = phase0_enhanced_obstruction_gate(
        problem_id="case_zfc_sigma12",
        zfc_independence_signals=["Sigma^1_2 Lebesgue measurability (Projective Determinacy)"],
    )
    g_ci = phase0_enhanced_obstruction_gate(
        problem_id="case_ci_closure_1480",
        transitive_closure_modules=1480,
        ci_closure_cap=1024,
    )
    g_frontier = phase0_enhanced_obstruction_gate(
        problem_id="case_frontier_schanuel",
        literature_frontier_dependencies=["Schanuel Conjecture"],
        frozen_hypotheses=["ComplexExponentialField"],
    )
    g_refute = phase0_enhanced_obstruction_gate(
        problem_id="case_finite_refute_mk",
        transitive_closure_modules=12,
        finite_witness_search=lambda: search_counterexample_in_domain(
            range(1, 10),
            predicate=lambda k: 4 * k * (k - 2) <= 0,
            serializer=lambda k: {"k": k, "Q_Mk": 4 * k * (k - 2)},
        ),
    )
    g_go = phase0_enhanced_obstruction_gate(
        problem_id="case_clean_cotg_go",
        required_conditional_hypotheses=["FiniteGroup"],
        frozen_hypotheses=["FiniteGroup", "TwoCocycle"],
        transitive_closure_modules=2,
    )
    gate_suite_ok = (
        g_zfc.verdict == "HARD_NO_GO_ZFC_SIGMA12_INDEPENDENCE"
        and g_ci.verdict == "HARD_NO_GO_CI_CLOSURE_CAP_EXCEEDED"
        and g_frontier.verdict == "HARD_NO_GO_LITERATURE_FRONTIER_BARRIER"
        and g_refute.verdict == "STRONG_GO_REFUTE"
        and g_refute.counterexample_witness == {"k": 3, "Q_Mk": 12}
        and g_go.verdict == "STRONG_GO_PROVE"
    )

    passed = bool(flux_suite_ok and spectral_geom_ok and farkas_suite_ok and gate_suite_ok)
    core_payload = {
        "module": "M26_COTG_ObstructionForcingBridge",
        "cohomology_flux_suite": {
            "z2_twisted": z2_twisted,
            "z2_trivial": z2_trivial,
            "h2_v4_pauli": h2_v4,
            "h3_z2_3_borromean_slant": h3_z2_3,
            "passed": flux_suite_ok,
        },
        "spectral_chisel_and_lorentzian_suite": {
            "chisel_2A5": chisel_2a5,
            "chisel_2A6": chisel_2a6,
            "chisel_central_r1": chisel_r1,
            "mk_flat_k2": mk_flat_2,
            "mk_lorentzian_k3": mk_lorentz_3,
            "mk_lorentzian_k6": mk_lorentz_6,
            "passed": spectral_geom_ok,
        },
        "farkas_two_domination_suite": {
            "C_5": farkas_c5,
            "P_4_irregular": farkas_p4,
            "Petersen_10": farkas_petersen,
            "passed": farkas_suite_ok,
        },
        "phase0_enhanced_obstruction_gate_suite": {
            "zfc_sigma12": g_zfc.to_dict(),
            "ci_closure_cap": g_ci.to_dict(),
            "literature_frontier": g_frontier.to_dict(),
            "finite_refute": g_refute.to_dict(),
            "clean_go": g_go.to_dict(),
            "passed": gate_suite_ok,
        },
        "passed": passed,
    }
    receipt = hashlib.sha256(
        json.dumps(core_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {**core_payload, "sha256": receipt}


def benchmark_cotg_obstruction_forcing_bridge() -> Dict[str, Any]:
    """Alias matching the `benchmark_*` naming convention in `agi_meta_orchestrator.py`."""
    return run_benchmark()


if __name__ == "__main__":
    result = run_benchmark()
    print(json.dumps(result, indent=2, sort_keys=True))
    raise SystemExit(0 if result["passed"] else 1)
