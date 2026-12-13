"""M07: Exact Unit-Propagation SAT Solver, Memory-Sample Barrier Auditor & Adelic Valuation Checker.

Operationalizes `M07_LogicSearchMemoryBarriers.lean` (fusing `mathpy` Families 004, 140, 235, 378, 382-383):
- Exact DPLL + Unit-Propagation CNF SAT solver returning independently verified satisfying models or UNSAT;
- Streaming Memory-Sample Trade-off Auditor (operationalizing Family 140 `o(d^2)` memory vs sample
  barriers & exact pigeonhole collision lower bounds);
- Exact prime-factorization adelic product-formula verifier `|q|_∞ · ∏_p |q|_p = 1` using overflow-free
  exact integer prime reconstruction + relative log balance (`math.log(n) - math.log(d)`).
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence


def solve_cnf_dpll(num_vars: int, clauses: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """Exact DPLL + unit-propagation CNF SAT solver with input validation and external model check."""
    if num_vars < 0:
        raise ValueError("num_vars must be non-negative")
    cnf: List[List[int]] = []
    for cl in clauses:
        row: List[int] = []
        for lit in cl:
            lit_i = int(lit)
            if lit_i == 0 or abs(lit_i) > num_vars:
                raise ValueError(f"Invalid literal {lit_i} for num_vars={num_vars}")
            row.append(lit_i)
        cnf.append(row)

    def simplify(formula: List[List[int]], lit: int) -> Optional[List[List[int]]]:
        nxt = []
        for cl in formula:
            if lit in cl:
                continue
            rem = [x for x in cl if x != -lit]
            if not rem:
                return None
            nxt.append(rem)
        return nxt

    def dpll(formula: List[List[int]], assign: Dict[int, bool]) -> Optional[Dict[int, bool]]:
        if any(len(cl) == 0 for cl in formula):
            return None
        # Unit propagation loop (proved sound & equisatisfiable in M07.unit_propagation_cnf_sound)
        while True:
            unit = next((cl[0] for cl in formula if len(cl) == 1), None)
            if unit is None:
                break
            var = abs(unit)
            val = unit > 0
            if var in assign and assign[var] != val:
                return None
            assign = dict(assign)
            assign[var] = val
            reduced = simplify(formula, unit)
            if reduced is None:
                return None
            formula = reduced

        if not formula:
            return assign

        lit = formula[0][0]
        for branch_lit in (lit, -lit):
            var = abs(branch_lit)
            val = branch_lit > 0
            reduced = simplify(formula, branch_lit)
            if reduced is not None:
                nxt_assign = dict(assign)
                nxt_assign[var] = val
                sol = dpll(reduced, nxt_assign)
                if sol is not None:
                    return sol
        return None

    sol = dpll(cnf, {})
    if sol is None:
        return {
            "satisfiable": False,
            "assignment": None,
            "verification_mode": "exhaustive_dpll_search",
            "verified": True,
        }

    full_assign = {str(v): sol.get(v, False) for v in range(1, num_vars + 1)}
    all_sat = all(
        any((full_assign[str(abs(lit))] if lit > 0 else not full_assign[str(abs(lit))]) for lit in cl)
        for cl in cnf
    )
    return {
        "satisfiable": True,
        "assignment": full_assign,
        "verification_mode": "external_clause_check",
        "verified": all_sat,
    }


def verify_adelic_product_formula(num: int, den: int) -> Dict[str, Any]:
    """Verify the exact Ostrowski/adelic product formula: |q|_∞ · ∏_p |q|_p = 1.

    Uses both exact arbitrary-precision integer cleared-denominator check
    (`n * ∏ p^{max(-v_p, 0)} == d * ∏ p^{max(v_p, 0)}`, matching `M07.adelic_product_formula_exact`)
    and overflow-free logarithmic residual (`math.log(n) - math.log(d) - ∑ v_p log p`).
    """
    if num == 0 or den == 0:
        raise ValueError("Adelic valuation requires nonzero rational num/den")
    q = Fraction(num, den)
    n_abs, d_abs = abs(q.numerator), abs(q.denominator)

    def factorize(m: int) -> Dict[int, int]:
        fac: Dict[int, int] = {}
        p = 2
        while p * p <= m:
            while m % p == 0:
                fac[p] = fac.get(p, 0) + 1
                m //= p
            p += 1 if p == 2 else 2
        if m > 1:
            fac[m] = fac.get(m, 0) + 1
        return fac

    fn, fd = factorize(n_abs), factorize(d_abs)
    primes = sorted(set(fn.keys()) | set(fd.keys()))
    vp_int = {p: fn.get(p, 0) - fd.get(p, 0) for p in primes}

    # Exact arbitrary-precision integer product formula: n * ∏ p^{max(-v_p,0)} == d * ∏ p^{max(v_p,0)}
    fin_num = 1
    fin_den = 1
    for p, v in vp_int.items():
        if v > 0:
            fin_den *= p**v
        elif v < 0:
            fin_num *= p ** (-v)
    exact_integer_balance = (n_abs * fin_num == d_abs * fin_den)

    # Overflow-free logarithmic check (math.log accepts arbitrary Python ints!)
    log_n = math.log(n_abs)
    log_d = math.log(d_abs)
    log_arch = log_n - log_d
    log_finite = sum(-v * math.log(p) for p, v in vp_int.items())
    residual = abs(log_arch + log_finite)
    rel_tol = 1e-12 * max(1.0, abs(log_n) + abs(log_d) + abs(log_finite))
    return {
        "rational": f"{q.numerator}/{q.denominator}",
        "finite_valuations_vp": {str(p): v for p, v in vp_int.items()},
        "exact_integer_balance": exact_integer_balance,
        "log_archimedean": round(log_arch, 12),
        "log_finite_sum": round(log_finite, 12),
        "product_formula_residual": residual,
        "passed": bool(exact_integer_balance and residual <= rel_tol),
    }


def audit_memory_sample_regime(dim_d: int, available_memory_floats: int) -> Dict[str, Any]:
    """Diagnostic guardrail informed by mathpy Family 140 (`o(d^2)` memory vs sample lower bounds)
    and `M07.memory_compression_forces_collision`: flags when streaming memory drops below quadratic covariance scale."""
    quad_scale = dim_d * dim_d
    ratio = available_memory_floats / max(float(quad_scale), 1.0)
    regime = "QUADRATIC_FULL_COVARIANCE_OK" if ratio >= 0.25 else "SUBQUADRATIC_MEMORY_CONSTRAINED"
    return {
        "dimension_d": dim_d,
        "available_memory_floats": available_memory_floats,
        "d_squared": quad_scale,
        "memory_to_d2_ratio": round(ratio, 6),
        "regime": regime,
        "guidance": (
            "Sufficient memory for full covariance / dense LoRA."
            if regime == "QUADRATIC_FULL_COVARIANCE_OK"
            else "Sub-quadratic memory regime (Family 140): expect higher sample complexity unless exploiting low-rank / structured H-LoRA/O-LoRA + wake-sleep replay."
        ),
    }


def benchmark_logic_memory_barriers() -> Dict[str, Any]:
    sat_res = solve_cnf_dpll(4, [[1, 2, -3], [-1, 3], [-2, 4], [3, -4], [1, 4]])
    php32_clauses = [
        [1, 2], [3, 4], [5, 6],
        [-1, -3], [-1, -5], [-3, -5],
        [-2, -4], [-2, -6], [-4, -6],
    ]
    unsat_res = solve_cnf_dpll(6, php32_clauses)
    adelic_res = verify_adelic_product_formula(2 * 2 * 3 * 5 * 5 * 7, 11 * 13 * 13)
    mem_audit_7b = audit_memory_sample_regime(dim_d=3584, available_memory_floats=2_523_136)

    return {
        "sat_instance": sat_res,
        "php32_unsat_instance": unsat_res,
        "adelic_product_formula": adelic_res,
        "qwen7b_hlora_memory_regime": mem_audit_7b,
        "passed": bool(
            sat_res["satisfiable"]
            and sat_res["verified"]
            and (not unsat_res["satisfiable"])
            and adelic_res["passed"]
        ),
    }
