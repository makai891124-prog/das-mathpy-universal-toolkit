"""M08: Unified AGI Mathematical Meta-Orchestrator & CLI Entrypoint.

Connects all 7 unconditionally verified mathematical structure engines (`M01`–`M07`) into ONE
reproducible local toolkit that any Super-AGI planner, verifier, or evolution loop can call
with cryptographic SHA-256 receipts.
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

from .coboundary_expander import build_paley_or_cayley_expander, compute_kn_coboundary_expansion
from .convex_duality import benchmark_convex_duality_engine
from .logic_memory_barriers import benchmark_logic_memory_barriers
from .operator_stability import benchmark_operator_stability
from .spinglass_quantum import benchmark_spinglass_quantum_engine
from .tensor_rank import benchmark_tensor_rank_engine
from .walsh_boolean_info import benchmark_walsh_spectral_engine


def run_all_toolkit_verifications() -> Dict[str, Any]:
    """Execute all 7 mathematical structure engines and emit a unified cryptographically hashed receipt."""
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
    }
    m2 = results["M02_coboundary_and_ramanujan"]
    m2["passed"] = all(m2[k]["passed"] for k in ("k4_coboundary_expansion", "k5_coboundary_expansion", "paley13_ramanujan", "paley29_ramanujan"))

    all_passed = all(v["passed"] for v in results.values())
    payload = json.dumps(results, sort_keys=True).encode("utf-8")
    return {
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "all_7_modules_passed": all_passed,
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "receipt_sha256": hashlib.sha256(payload).hexdigest(),
        "modules": results,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(prog="das_math_toolkit", description="DAS-MathPy Universal Mathematical Structure Toolkit")
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("bench-all", help="Run all 7 verified mathematical structure engines and print JSON receipt")
    sub.add_parser("audit-lean", help="Build and leanchecker --fresh verify all 8 Lean 4.36.0 toolkit modules")
    args = parser.parse_args(argv)

    if args.cmd == "bench-all":
        res = run_all_toolkit_verifications()
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res["all_7_modules_passed"] else 1
    if args.cmd == "audit-lean":
        lean_dir = Path(__file__).resolve().parent.parent / "lean"
        p1 = subprocess.run(["lake", "build"], cwd=str(lean_dir), capture_output=True, text=True)
        print(p1.stdout)
        if p1.returncode != 0:
            print(p1.stderr, file=sys.stderr)
            return p1.returncode
        p2 = subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", "M08_UnifiedMetaAudit"],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
        )
        if p2.returncode != 0:
            if p2.stdout:
                print(p2.stdout)
            if p2.stderr:
                print(p2.stderr, file=sys.stderr)
        print(f"leanchecker --fresh exit code: {p2.returncode}")
        return p2.returncode
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
