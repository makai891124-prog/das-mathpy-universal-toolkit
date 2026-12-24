"""Unified AGI Mathematical Meta-Orchestrator & CLI Entrypoint (v0.16.0 — Cognitive Core).

Orchestrates ALL 37 unconditionally Lean 4.36.0 / first-principles mathematical, holographic,
adelic, obstruction-forcing, arithmetic-LTE, dual-envelope skyline, multi-dim non-abelian Q8
holonomy, general odd-cycle strong duality, all-order Abel dichotomy, octonion Degen 8-square,
universal CD3 alternativity/flexibility/Moufang identities, sedenion Moufang failure,
non-commutative Mat2Z/Mat3Z/∀n Vec_n/Mat_n delta/fold, T-step homogeneous/inhomogeneous
speculative Markov drift, 29 finite cores from mathpy top-50 queue (140/238/227/376,
134/113/157/266/281, 126/229/017/218/260, 261/280/287/295/317, 020/137/173/003/049 &
383/005/013/021/024), lifetime-aware chunk pinning, fine rational θ chain, adaptive scale-aware
selector & disjoint held-out split, power-sweep 3-split & dynamic consumer proxy, constructive
finite DH/RSA (N=55), unsigned Pauli symplectic & 2-qubit IQP Parseval, general FSG rational
bracket soundness & 1/64, universal two-sided 2^R Thorp bijection, deck-level 2^{r+1} involution,
orbit count & k-round Thorp, Mahler polar-dual, strict submultiplicativity, central-binomial &
sharp sqrt sandwiches, half-/quarter-/eighth-/sixteenth-/thirty-second-int FSG Abel, tetrahedral,
Z[√3] Mercedes-Benz & Pythagorean 2D Welch ETF/SOS, inhom/contractive VecN Lyapunov + BudgetOp
mono, Bloch/QEC, 29/29 GitHub account synergy invariants, and cognitive-core structural mapping
engines (`M01`–`M07`, `M09`–`M18`, `M20`–`M38` + `StructuralMorphismMapper`) with deterministic
SHA-256 receipts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict

from .algebra_rings import benchmark_algebra_rings_engine
from .algebraic_geometry import benchmark_algebraic_geometry_engine
from .arithmetic_invariant_lte_certifier import benchmark_arithmetic_invariant_lte_certifier
from .atg_adelic_tensor_core import benchmark_atg_adelic_tensor_core
from .coboundary_expander import build_paley_or_cayley_expander, compute_kn_coboundary_expansion
from .convex_diff_geometry import benchmark_convex_diff_geometry_engine
from .convex_duality import benchmark_convex_duality_engine
from .cotg_obstruction_forcing_bridge import benchmark_cotg_obstruction_forcing_bridge
from .dual_envelope_potential_connection import benchmark_dual_envelope_potential_connection
from .dynamical_ergodic import benchmark_dynamical_ergodic_engine
from .explicit_arith_descent import benchmark_explicit_arith_descent_engine
from .grobner_free_normal_form import benchmark_grobner_free_normal_form_engine
from .group_representations import benchmark_group_representations_engine
from .holographic_cut_project_monotile import benchmark_holographic_cut_project_monotile_engine
from .logic_memory_barriers import benchmark_logic_memory_barriers
from .m29_multidim_nonabelian_envelope import benchmark_m29_multidim_nonabelian_envelope
from .m30_general_oddcycle_abel_octonion import benchmark_m30_general_oddcycle_abel_octonion
from .m31_noncomm_delta_moufang_bloch_budget import benchmark_m31_noncomm_delta_moufang_bloch_budget
from .m32_oct_left_alt_mat3_markov_spec_29repo import benchmark_m32_oct_left_alt_mat3_markov_spec_29repo
from .m33_oct_moufang_matn_mathpy_top4_real_abel import benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel
from .m34_thorp8_mahler_dual_mathpy_q6to15 import benchmark_m34_thorp8_mahler_dual_mathpy_q6to15
from .m35_false_sharing_adaptive_mathpy_q16to25 import benchmark_m35_false_sharing_adaptive_mathpy_q16to25
from .m36_lifetime_pinning_mathpy_q26to30 import benchmark_m36_lifetime_pinning_mathpy_q26to30
from .m37_adaptive_scale_mathpy_q31to40 import benchmark_m37_adaptive_scale_mathpy_q31to40
from .m38_power_crypto_quantum_mathpy_q41to50 import benchmark_m38_power_crypto_quantum_mathpy_q41to50
from .meta_unification import benchmark_meta_unification_engine
from .number_theory import benchmark_number_theory_engine
from .operator_algebras import benchmark_operator_algebras_engine
from .operator_stability import benchmark_operator_stability
from .pde_harmonic_analysis import benchmark_pde_harmonic_engine
from .prob_statmech_topology import benchmark_prob_statmech_topology_engine
from .red_blue_obstruction_gate import benchmark_red_blue_obstruction_gate_engine
from .spinglass_quantum import benchmark_spinglass_quantum_engine
from .structural_morphism_mapper import (
    benchmark_structural_morphism_mapper,
    map_problem_to_core_modules,
)
from .tensor_rank import benchmark_tensor_rank_engine
from .walsh_boolean_info import benchmark_walsh_spectral_engine
from .wavefront_ci_dag import benchmark_wavefront_ci_engine


def run_all_toolkit_verifications() -> Dict[str, Any]:
    """Execute all 37 cognitive-core mathematical structure engines and emit a deterministic SHA-256 receipt."""
    t0 = time.perf_counter()
    results: Dict[str, Any] = {
        "M01_tensor_bilinear_rank": benchmark_tensor_rank_engine(),
        "M02_coboundary_and_ramanujan": {
            "k4_coboundary_expansion": compute_kn_coboundary_expansion(4),
            "k5_coboundary_expansion": compute_kn_coboundary_expansion(5),
            "paley13_ramanujan": build_paley_or_cayley_expander(13),
            "paley29_ramanujan": build_paley_or_cayley_expander(29),
        },
        "M03_walsh_boolean_info": benchmark_walsh_spectral_engine(),
        "M04_convex_duality_polytope": benchmark_convex_duality_engine(),
        "M05_operator_stability_ulam": benchmark_operator_stability(),
        "M06_spinglass_quantum_bounds": benchmark_spinglass_quantum_engine(),
        "M07_logic_memory_barriers": benchmark_logic_memory_barriers(),
        "M09_algebra_homological_rings": benchmark_algebra_rings_engine(),
        "M10_algebraic_complex_geometry": benchmark_algebraic_geometry_engine(),
        "M11_convex_metric_diff_geometry": benchmark_convex_diff_geometry_engine(),
        "M12_dynamical_ergodic_theory": benchmark_dynamical_ergodic_engine(),
        "M13_group_theory_representations": benchmark_group_representations_engine(),
        "M14_number_theory_arithmetic": benchmark_number_theory_engine(),
        "M15_operator_algebras_tracial": benchmark_operator_algebras_engine(),
        "M16_pde_harmonic_analysis": benchmark_pde_harmonic_engine(),
        "M17_prob_statmech_topology": benchmark_prob_statmech_topology_engine(),
        "M18_unified_meta_unification": benchmark_meta_unification_engine(),
        "M20_wavefront_ci_dag": benchmark_wavefront_ci_engine(),
        "M21_grobner_free_normal_form": benchmark_grobner_free_normal_form_engine(),
        "M22_explicit_arith_descent": benchmark_explicit_arith_descent_engine(),
        "M23_red_blue_obstruction_gate": benchmark_red_blue_obstruction_gate_engine(),
        "M24_holographic_cut_project_monotile": benchmark_holographic_cut_project_monotile_engine(),
        "M25_atg_adelic_tensor_core": benchmark_atg_adelic_tensor_core(),
        "M26_cotg_obstruction_forcing_bridge": benchmark_cotg_obstruction_forcing_bridge(),
        "M27_arithmetic_invariant_lte_certifier": benchmark_arithmetic_invariant_lte_certifier(),
        "M27_cognitive_structural_morphism_mapper": benchmark_structural_morphism_mapper(),
        "M28_dual_envelope_potential_connection": benchmark_dual_envelope_potential_connection(),
        "M29_multidim_nonabelian_envelope": benchmark_m29_multidim_nonabelian_envelope(),
        "M30_general_oddcycle_abel_octonion": benchmark_m30_general_oddcycle_abel_octonion(),
        "M31_noncomm_delta_moufang_bloch_budget": benchmark_m31_noncomm_delta_moufang_bloch_budget(),
        "M32_oct_left_alt_mat3_markov_spec_29repo": benchmark_m32_oct_left_alt_mat3_markov_spec_29repo(),
        "M33_oct_moufang_matn_mathpy_top4_real_abel": benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel(),
        "M34_thorp8_mahler_dual_mathpy_q6to15": benchmark_m34_thorp8_mahler_dual_mathpy_q6to15(),
        "M35_false_sharing_adaptive_mathpy_q16to25": benchmark_m35_false_sharing_adaptive_mathpy_q16to25(),
        "M36_lifetime_pinning_mathpy_q26to30": benchmark_m36_lifetime_pinning_mathpy_q26to30(),
        "M37_adaptive_scale_mathpy_q31to40": benchmark_m37_adaptive_scale_mathpy_q31to40(),
        "M38_power_sweep_dynamic_proxy_crypto_quantum_mathpy_q41to50": benchmark_m38_power_crypto_quantum_mathpy_q41to50(),
    }
    m2 = results["M02_coboundary_and_ramanujan"]
    m2["passed"] = all(
        m2[k]["passed"]
        for k in ("k4_coboundary_expansion", "k5_coboundary_expansion", "paley13_ramanujan", "paley29_ramanujan")
    )

    all_passed = all(v["passed"] for v in results.values())
    core_36_keys = [k for k in results.keys() if k != "M38_power_sweep_dynamic_proxy_crypto_quantum_mathpy_q41to50"]
    core_35_keys = [k for k in core_36_keys if k != "M37_adaptive_scale_mathpy_q31to40"]
    core_34_keys = [k for k in core_35_keys if k != "M36_lifetime_pinning_mathpy_q26to30"]
    core_33_keys = [k for k in core_34_keys if k != "M35_false_sharing_adaptive_mathpy_q16to25"]
    core_32_keys = [k for k in core_33_keys if k != "M34_thorp8_mahler_dual_mathpy_q6to15"]
    core_31_keys = [k for k in core_32_keys if k != "M33_oct_moufang_matn_mathpy_top4_real_abel"]
    core_30_keys = [k for k in core_31_keys if k != "M32_oct_left_alt_mat3_markov_spec_29repo"]
    core_29_keys = [k for k in core_30_keys if k != "M31_noncomm_delta_moufang_bloch_budget"]
    core_28_keys = [k for k in core_29_keys if k != "M30_general_oddcycle_abel_octonion"]
    core_27_keys = [
        k for k in core_28_keys
        if k != "M29_multidim_nonabelian_envelope"
    ]
    core_26_keys = [
        k for k in core_27_keys
        if k != "M28_dual_envelope_potential_connection"
    ]
    core_25_keys = [
        k for k in core_26_keys
        if k != "M27_cognitive_structural_morphism_mapper"
    ]
    core_17_keys = [
        k for k in results.keys()
        if not k.startswith(("M20_", "M21_", "M22_", "M23_", "M24_", "M25_", "M26_", "M27_", "M28_", "M29_", "M30_", "M31_", "M32_", "M33_", "M34_", "M35_", "M36_", "M37_", "M38_"))
    ]
    core_21_keys = [
        k for k in results.keys()
        if not k.startswith(("M24_", "M25_", "M26_", "M27_", "M28_", "M29_", "M30_", "M31_", "M32_", "M33_", "M34_", "M35_", "M36_", "M37_", "M38_"))
    ]
    payload = json.dumps(results, sort_keys=True).encode("utf-8")
    return {
        "toolkit_version": "0.16.0",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_engines": len(results),
        "all_37_engines_passed": all_passed,
        "all_36_engines_passed": all(results[k]["passed"] for k in core_36_keys),
        "all_35_engines_passed": all(results[k]["passed"] for k in core_35_keys),
        "all_34_engines_passed": all(results[k]["passed"] for k in core_34_keys),
        "all_33_engines_passed": all(results[k]["passed"] for k in core_33_keys),
        "all_32_engines_passed": all(results[k]["passed"] for k in core_32_keys),
        "all_31_engines_passed": all(results[k]["passed"] for k in core_31_keys),
        "all_30_engines_passed": all(results[k]["passed"] for k in core_30_keys),
        "all_29_engines_passed": all(results[k]["passed"] for k in core_29_keys),
        "all_28_engines_passed": all(results[k]["passed"] for k in core_28_keys),
        "all_27_engines_passed": all(results[k]["passed"] for k in core_27_keys),
        "all_26_engines_passed": all(results[k]["passed"] for k in core_26_keys),
        "all_25_engines_passed": all(results[k]["passed"] for k in core_25_keys),
        "all_21_engines_passed": all(results[k]["passed"] for k in core_21_keys),
        "all_17_engines_passed": all(results[k]["passed"] for k in core_17_keys),
        "all_7_modules_passed": all(
            results[k]["passed"]
            for k in (
                "M01_tensor_bilinear_rank",
                "M02_coboundary_and_ramanujan",
                "M03_walsh_boolean_info",
                "M04_convex_duality_polytope",
                "M05_operator_stability_ulam",
                "M06_spinglass_quantum_bounds",
                "M07_logic_memory_barriers",
            )
        ),
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "hash_convention": "sha256(json.dumps(modules, sort_keys=True))",
        "receipt_sha256": hashlib.sha256(payload).hexdigest(),
        "modules": results,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        prog="das_math_toolkit",
        description="DAS-MathPy Full-Spectrum Cognitive-Core Mathematical Structure Toolkit v0.16.0",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("bench-all", help="Run all 37 verified mathematical structure engines and print JSON receipt")
    sub.add_parser("audit-lean", help="Build and leanchecker --fresh verify all 34 Lean 4.36.0 toolkit modules (262 theorems)")
    map_p = sub.add_parser("map-problem", help="Map a math or physics problem statement onto cognitive-core modules")
    map_p.add_argument("--id", default="adhoc_query")
    map_p.add_argument("--text", required=True)
    args = parser.parse_args(argv)

    if args.cmd == "bench-all":
        res = run_all_toolkit_verifications()
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res["all_37_engines_passed"] else 1
    if args.cmd == "map-problem":
        mapped = map_problem_to_core_modules(problem_id=args.id, description=args.text)
        print(json.dumps(mapped, indent=2, ensure_ascii=False))
        return 0
    if args.cmd == "audit-lean":
        lean_dir = Path(__file__).resolve().parent.parent / "lean"
        p1 = subprocess.run(["lake", "build"], cwd=str(lean_dir), capture_output=True, text=True)
        print(p1.stdout)
        if p1.returncode != 0:
            print(p1.stderr, file=sys.stderr)
            return p1.returncode
        p2 = subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", "M19_UnifiedFullMetaAudit"],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
        )
        if p2.returncode != 0:
            if p2.stdout:
                print(p2.stdout)
            if p2.stderr:
                print(p2.stderr, file=sys.stderr)
        print(f"leanchecker --fresh M19_UnifiedFullMetaAudit exit code: {p2.returncode}")
        return p2.returncode
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
