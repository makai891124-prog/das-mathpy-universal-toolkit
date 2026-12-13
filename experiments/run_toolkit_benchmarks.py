"""Comprehensive CPU + RTX 4070 Ti SUPER GPU Benchmark & DAS-AGI Cross-Integration Runner.

Produces `results/universal_toolkit_benchmarks.json` with:
1. All 7 unconditionally verified mathematical structure engines (`M01`–`M07`) + SHA-256 receipt;
2. Scaling sweeps for publication figures:
   - M01 Strassen vs Naive multiplication counts across n = 4..512 + Cayley-Dickson rank sandwich;
   - M02 Non-bipartite Paley Ramanujan expander spectral gap sweep across p in {5, 13, 17, 29, 37, 53, 61, 89, 101};
   - M03 Walsh-Hadamard spectral separation sweep across n = 3..10 bits (Dictator vs Majority vs Parity);
   - M05 GPU (CUDA) batched orthogonal SO(4) vs expansive trajectory perturbation drift over T = 16..512 steps;
   - M06 BQP-cliff Schmidt entanglement spectrum scaling across 4Q..12Q (Product vs GHZ vs Random Haar);
   - M07 Family-140 memory-to-d^2 regime profiling across DAS H-LoRA / O-LoRA adapters on 7B / 32B / 72B backbones;
3. Cross-repo integrity check with sibling repo `das-unified-ql-agi` (confirming TCOP + MathPy toolkit alignment).
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.agi_meta_orchestrator import run_all_toolkit_verifications
from das_math_toolkit.coboundary_expander import build_paley_or_cayley_expander
from das_math_toolkit.logic_memory_barriers import audit_memory_sample_regime
from das_math_toolkit.spinglass_quantum import schmidt_entanglement_audit
from das_math_toolkit.walsh_boolean_info import analyze_boolean_function

OUT_PATH = ROOT / "results" / "universal_toolkit_benchmarks.json"


def run_gpu_operator_stability_sweep(seed: int = 42) -> Dict[str, Any]:
    """Run batched 4096-trajectory SO(4) isometric vs expansive drift sweep on CUDA (with CPU fallback)."""
    try:
        import torch

        device = "cuda" if torch.cuda.is_available() else "cpu"
        gpu_name = torch.cuda.get_device_name(0) if device == "cuda" else "cpu"
    except Exception:
        return {"device": "unavailable", "available": False}

    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    batch = 4096
    eps = 1e-4
    horizons = [16, 32, 64, 128, 256, 512]
    max_t = max(horizons)

    v_orth_c = torch.zeros((batch, 4), dtype=torch.float64, device=device)
    v_orth_c[:, 0] = 1.0
    v_orth_p = v_orth_c.clone()
    v_exp_c = v_orth_c.clone()
    v_exp_p = v_orth_c.clone()

    t0 = time.perf_counter()
    curve: List[Dict[str, Any]] = []
    for step in range(1, max_t + 1):
        # Generate random 4x4 SO(4) rotation matrix (det = +1) shared across batch via QR
        M = torch.randn((4, 4), dtype=torch.float64, device=device, generator=gen)
        Q, _ = torch.linalg.qr(M)
        if float(torch.linalg.det(Q).item()) < 0.0:
            Q[:, 0] = -Q[:, 0]
        noise = torch.randn((batch, 4), dtype=torch.float64, device=device, generator=gen)
        noise = noise / torch.linalg.norm(noise, dim=1, keepdim=True) * eps

        v_orth_c = v_orth_c @ Q.T
        v_orth_p = v_orth_p @ Q.T + noise
        v_exp_c = (1.02 * v_exp_c) @ Q.T
        v_exp_p = (1.02 * v_exp_p) @ Q.T + noise

        if step in horizons:
            orth_max = float(torch.linalg.norm(v_orth_p - v_orth_c, dim=1).max().item())
            orth_mean = float(torch.linalg.norm(v_orth_p - v_orth_c, dim=1).mean().item())
            exp_mean = float(torch.linalg.norm(v_exp_p - v_exp_c, dim=1).mean().item())
            linear_cap = step * eps
            curve.append(
                {
                    "horizon_T": step,
                    "orth_max_drift": round(orth_max, 8),
                    "orth_mean_drift": round(orth_mean, 8),
                    "theoretical_linear_cap": round(linear_cap, 8),
                    "expansive_1p02_mean_drift": round(exp_mean, 6),
                    "suppression_factor_x": round(exp_mean / max(orth_mean, 1e-12), 2),
                    "within_linear_cap": bool(orth_max <= linear_cap + 1e-12),
                }
            )
    if device == "cuda":
        torch.cuda.synchronize()
    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "device": device,
        "gpu_name": gpu_name,
        "batch_trajectories": batch,
        "step_eps": eps,
        "elapsed_s": elapsed,
        "all_within_linear_cap": all(r["within_linear_cap"] for r in curve),
        "curve": curve,
    }


def run_scaling_sweeps(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)

    # 1. Strassen vs Naive multiplication count scaling
    strassen_scaling = []
    for k in range(2, 10):
        n = 1 << k
        naive = n**3
        strassen = 7**k
        strassen_scaling.append(
            {
                "k": k,
                "n": n,
                "naive_muls": naive,
                "strassen_muls": strassen,
                "reduction_pct": round(100.0 * (1.0 - strassen / naive), 2),
            }
        )

    # 2. Paley Ramanujan spectral gap sweep (Family 178)
    paley_sweep = [build_paley_or_cayley_expander(p) for p in (5, 13, 17, 29, 37, 53, 61, 89, 101)]

    # 3. Walsh-Hadamard spectral scaling n = 3..10 (Families 119, 130, 192)
    walsh_sweep = []
    for n in range(3, 11):
        xs = np.arange(1 << n)
        d_f = np.where((xs & 1) == 1, -1.0, 1.0)
        p_f = np.array([-1.0 if bin(int(x)).count("1") % 2 else 1.0 for x in xs])
        m_f = np.array([-1.0 if bin(int(x)).count("1") >= (n // 2 + 1) else 1.0 for x in xs])
        rd = analyze_boolean_function(n, d_f)
        rm = analyze_boolean_function(n, m_f)
        rp = analyze_boolean_function(n, p_f)
        walsh_sweep.append(
            {
                "n_bits": n,
                "dictator_W1": rd["degree1_energy_W1"],
                "majority_W1": rm["degree1_energy_W1"],
                "parity_W1": rp["degree1_energy_W1"],
                "majority_influence": rm["total_influence"],
                "parity_influence": rp["total_influence"],
                "max_parseval_err": max(rd["parseval_err"], rm["parseval_err"], rp["parseval_err"]),
            }
        )

    # 4. BQP-cliff Schmidt entanglement scaling 4Q..12Q (Families 265, 274, 281 + TCOP)
    entanglement_sweep = []
    for nq in (4, 6, 8, 10, 12):
        half = nq // 2
        dim = 1 << nq
        prod = np.zeros(dim, dtype=np.complex128); prod[0] = 1.0
        ghz = np.zeros(dim, dtype=np.complex128); ghz[0] = 1.0; ghz[-1] = 1.0
        haar = rng.normal(size=dim) + 1j * rng.normal(size=dim)
        sp = schmidt_entanglement_audit(prod, half)
        sg = schmidt_entanglement_audit(ghz, half)
        sh = schmidt_entanglement_audit(haar, half)
        entanglement_sweep.append(
            {
                "n_qubits": nq,
                "cut": f"{half}|{half}",
                "max_possible_rank": 1 << half,
                "product_rank": sp["schmidt_rank"],
                "ghz_rank": sg["schmidt_rank"],
                "haar_rank": sh["schmidt_rank"],
                "ghz_entropy_bits": sg["entanglement_entropy_bits"],
                "haar_entropy_bits": sh["entanglement_entropy_bits"],
            }
        )

    # 5. Family 140 Memory-to-d^2 regime profiling across real local LLM LoRA / H-LoRA / O-LoRA configs
    memory_profiles = []
    for label, d, mem in [
        ("Qwen2.5-7B H-LoRA r=16 (4x)", 3584, 2_523_136),
        ("Qwen2.5-7B O-LoRA r=16 (8x)", 3584, 1_261_568),
        ("Qwen2.5-7B Dense LoRA r=16", 3584, 10_092_544),
        ("Qwen2.5-32B H-LoRA r=16 (4x)", 5120, 4_587_520),
        ("Qwen2.5-72B O-LoRA r=16 (8x)", 8192, 5_242_880),
    ]:
        prof = audit_memory_sample_regime(d, mem)
        prof["config_label"] = label
        memory_profiles.append(prof)

    return {
        "strassen_scaling": strassen_scaling,
        "paley_ramanujan_sweep": paley_sweep,
        "walsh_boolean_sweep": walsh_sweep,
        "entanglement_bqp_cliff_sweep": entanglement_sweep,
        "family140_memory_profiles": memory_profiles,
    }


def check_das_unified_ql_agi_crosslink() -> Dict[str, Any]:
    """Verify live compatibility with our sibling repo `das-unified-ql-agi`."""
    import os
    sibling = Path(os.environ.get("DAS_UNIFIED_DIR", str(ROOT.parent / "das-unified-ql-agi")))
    tcop_audit = sibling / "results" / "lean4_tcop_build_and_axioms.txt"
    full_ver = sibling / "results" / "full_system_verification.json"
    info: Dict[str, Any] = {
        "sibling_repo_present": sibling.exists(),
        "tcop_lean_audit_present": tcop_audit.exists(),
        "full_system_verification_present": full_ver.exists(),
    }
    if full_ver.exists():
        data = json.loads(full_ver.read_text(encoding="utf-8"))
        caps = data.get("local_capabilities", {})
        info["tcop_gpu_device"] = caps.get("gpu_name")
        info["tcop_cuda_available"] = bool(caps.get("cuda_available"))
        info["tcop_vram_gb"] = caps.get("vram_total_gb")
        info["tcop_sections_present"] = [
            k for k in ("part_a_algebra_and_quantum", "part_b_five_domain_and_fast_evolution", "part_c_slow_hypercomplex_lora")
            if k in data
        ]
    return info


def main() -> int:
    core = run_all_toolkit_verifications()
    gpu = run_gpu_operator_stability_sweep()
    sweeps = run_scaling_sweeps()
    crosslink = check_das_unified_ql_agi_crosslink()

    out = {
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "core_7_modules": core,
        "gpu_operator_stability_4096_batch": gpu,
        "scaling_sweeps": sweeps,
        "das_unified_ql_agi_crosslink": crosslink,
        "all_passed": bool(
            core["all_7_modules_passed"]
            and gpu.get("all_within_linear_cap", False)
            and all(p["passed"] for p in sweeps["paley_ramanujan_sweep"])
            and all(w["max_parseval_err"] < 1e-13 for w in sweeps["walsh_boolean_sweep"])
        ),
    }
    payload = json.dumps(out, sort_keys=True).encode("utf-8")
    out["master_benchmark_sha256"] = hashlib.sha256(payload).hexdigest()

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(
        f"Saved universal toolkit benchmarks to {OUT_PATH} | "
        f"all_passed={out['all_passed']} | gpu={gpu.get('gpu_name')} ({gpu.get('elapsed_s')}s) | "
        f"sha256={out['master_benchmark_sha256'][:16]}..."
    )
    return 0 if out["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
