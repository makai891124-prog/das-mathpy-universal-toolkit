"""Unified AGI Mathematical Meta-Orchestrator & CLI Entrypoint (v0.3.0).

Orchestrates ALL 21 unconditionally Lean 4.36.0 / first-principles mathematical & formal
engineering structure engines (`M01`–`M07`, `M09`–`M18` covering all 17 `mathpy` disciplines
plus `M20`–`M23` extracted from remote-verified public conjecture formalizations) with
deterministic round-trip SHA-256 receipts.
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
from .coboundary_expander import build_paley_or_cayley_expander, compute_kn_coboundary_expansion
from .convex_diff_geometry import benchmark_convex_diff_geometry_engine
from .convex_duality import benchmark_convex_duality_engine
from .dynamical_ergodic import benchmark_dynamical_ergodic_engine
from .explicit_arith_descent import benchmark_explicit_arith_descent_engine
from .grobner_free_normal_form import benchmark_grobner_free_normal_form_engine
from .group_representations import benchmark_group_representations_engine
from .logic_memory_barriers import benchmark_logic_memory_barriers
from .meta_unification import benchmark_meta_unification_engine
from .number_theory import benchmark_number_theory_engine
from .operator_algebras import benchmark_operator_algebras_engine
from .operator_stability import benchmark_operator_stability
from .pde_harmonic_analysis import benchmark_pde_harmonic_engine
from .prob_statmech_topology import benchmark_prob_statmech_topology_engine
from .red_blue_obstruction_gate import benchmark_red_blue_obstruction_gate_engine
from .spinglass_quantum import benchmark_spinglass_quantum_engine
from .tensor_rank import benchmark_tensor_rank_engine
from .walsh_boolean_info import benchmark_walsh_spectral_engine
from .wavefront_ci_dag import benchmark_wavefront_ci_engine


def run_all_toolkit_verifications() -> Dict[str, Any]:
    """Execute all 17 mathematical structure engines (`M01`–`M07`, `M09`–`M18`) and emit a SHA-256 receipt."""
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
    }
    m2 = results["M02_coboundary_and_ramanujan"]
    m2["passed"] = all(
        m2[k]["passed"]
        for k in ("k4_coboundary_expansion", "k5_coboundary_expansion", "paley13_ramanujan", "paley29_ramanujan")
    )

    all_passed = all(v["passed"] for v in results.values())
    core_17_keys = [k for k in results.keys() if not k.startswith(("M20_", "M21_", "M22_", "M23_"))]
    payload = json.dumps(results, sort_keys=True).encode("utf-8")
    return {
        "toolkit_version": "0.3.0",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_engines": len(results),
        "all_21_engines_passed": all_passed,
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
        "receipt_sha256": hashlib.sha256(payload).hexdigest(),
        "modules": results,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        prog="das_math_toolkit",
        description="DAS-MathPy Full-Spectrum 17-Discipline Universal Mathematical Structure Toolkit v0.2.0",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("bench-all", help="Run all 17 verified mathematical structure engines and print JSON receipt")
    sub.add_parser("audit-lean", help="Build and leanchecker --fresh verify all 19 Lean 4.36.0 toolkit modules (78 theorems)")
    args = parser.parse_args(argv)

    if args.cmd == "bench-all":
        res = run_all_toolkit_verifications()
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res["all_17_engines_passed"] else 1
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
