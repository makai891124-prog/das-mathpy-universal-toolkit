"""Full-Spectrum CPU + RTX 4070 Ti SUPER CUDA Benchmark & DAS-AGI Cross-Integration Runner (v0.2.0).

Produces `results/universal_toolkit_benchmarks.json` with:
1. All 17 unconditionally Lean-backed mathematical structure engines (`M01`–`M07`, `M09`–`M18`) + SHA-256 receipt;
2. Three live CUDA GPU benchmarks on NVIDIA RTX 4070 Ti SUPER (with CPU fallback):
   - M05: 4,096-trajectory batched `SO(4)` (`det Q = +1`) isometric vs expansive perturbation drift over T = 16..512;
   - M16: `128x128` 200-step explicit 2D periodic heat-equation PDE energy dissipation & exact mass conservation;
   - M17: 61-state lazy Markov chain on Paley(61) Ramanujan expander vs 61-cycle ring TV contraction over 40 steps;
3. Scaling sweeps for all 5 publication figures (`M01` Strassen, `M02` Paley Ramanujan, `M03` Walsh, `M06` Schmidt
   BQP-cliff, `M07` Family-140 memory profiles, `M12` Arnold Cat modular periods, `M13` `S_3` Ulam rectification curve);
4. Live cross-repo integrity check with sibling repo `das-unified-ql-agi`.
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.agi_meta_orchestrator import run_all_toolkit_verifications
from das_math_toolkit.coboundary_expander import build_paley_or_cayley_expander
from das_math_toolkit.dynamical_ergodic import arnold_cat_period
from das_math_toolkit.group_representations import S3_ELEMS, s3_compose, s3_standard_2d_irrep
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


def run_gpu_pde_heat_and_markov_sweeps(seed: int = 42) -> Dict[str, Any]:
    """Run CUDA 128x128 2D heat PDE dissipation (M16) & 64-state Markov TV contraction (M17)."""
    try:
        import torch
        device = "cuda" if torch.cuda.is_available() else "cpu"
        gpu_name = torch.cuda.get_device_name(0) if device == "cuda" else "cpu"
    except Exception:
        return {"device": "unavailable", "available": False}

    gen = torch.Generator(device=device)
    gen.manual_seed(seed)

    # M16: 128x128 2D periodic heat equation (200 steps, alpha = 0.20)
    t0 = time.perf_counter()
    u = torch.randn((128, 128), dtype=torch.float64, device=device, generator=gen)
    init_mass = float(u.sum().item())
    alpha = 0.20
    heat_curve = []
    e_prev = float((u * u).sum().item())
    heat_curve.append({"step": 0, "l2_energy": round(e_prev, 4)})
    monotone_heat = True
    for step in range(1, 201):
        lap = (
            torch.roll(u, 1, dims=0)
            + torch.roll(u, -1, dims=0)
            + torch.roll(u, 1, dims=1)
            + torch.roll(u, -1, dims=1)
            - 4.0 * u
        )
        u = u + alpha * lap
        e_now = float((u * u).sum().item())
        if e_now > e_prev + 1e-9:
            monotone_heat = False
        e_prev = e_now
        if step in (5, 10, 20, 40, 80, 120, 160, 200):
            heat_curve.append({"step": step, "l2_energy": round(e_now, 4)})
    if device == "cuda":
        torch.cuda.synchronize()
    heat_dt = round(time.perf_counter() - t0, 4)
    final_mass = float(u.sum().item())

    # M17: 61-state lazy Markov chain on Paley(61) Ramanujan expander vs slow 61-cycle ring on CUDA (40 steps)
    t1 = time.perf_counter()
    p = 61
    qr = {(x * x) % p for x in range(1, p)}
    A_pal = np.zeros((p, p), dtype=np.float64)
    A_ring = np.zeros((p, p), dtype=np.float64)
    for i in range(p):
        A_ring[(i + 1) % p, i] = 1.0
        A_ring[(i - 1) % p, i] = 1.0
        for j in range(p):
            if i != j and ((i - j) % p) in qr:
                A_pal[i, j] = 1.0
    P_pal = torch.tensor(0.5 * np.eye(p) + 0.5 * (A_pal / 30.0), dtype=torch.float64, device=device)
    P_ring = torch.tensor(0.5 * np.eye(p) + 0.5 * (A_ring / 2.0), dtype=torch.float64, device=device)

    mu_p = torch.zeros(p, dtype=torch.float64, device=device); mu_p[0] = 1.0
    nu_p = torch.zeros(p, dtype=torch.float64, device=device); nu_p[30] = 1.0
    mu_r = mu_p.clone(); nu_r = nu_p.clone()
    tv_curve = [{"step": 0, "paley61_tv": 1.0, "ring61_tv": 1.0}]
    tv_prev = 1.0
    monotone_tv = True
    for step in range(1, 41):
        mu_p = P_pal @ mu_p
        nu_p = P_pal @ nu_p
        mu_r = P_ring @ mu_r
        nu_r = P_ring @ nu_r
        tv_p = 0.5 * float((mu_p - nu_p).abs().sum().item())
        tv_r = 0.5 * float((mu_r - nu_r).abs().sum().item())
        if tv_p > tv_prev + 1e-12:
            monotone_tv = False
        tv_prev = tv_p
        if step in (1, 2, 4, 8, 12, 16, 24, 32, 40):
            tv_curve.append({"step": step, "paley61_tv": round(tv_p, 10), "ring61_tv": round(tv_r, 8)})
    if device == "cuda":
        torch.cuda.synchronize()
    mc_dt = round(time.perf_counter() - t1, 4)
    mc_mass_err = abs(float(mu_p.sum().item()) - 1.0)

    return {
        "device": device,
        "gpu_name": gpu_name,
        "m16_heat_128x128_200steps": {
            "elapsed_s": heat_dt,
            "mass_drift": abs(final_mass - init_mass),
            "monotone_energy_decay": monotone_heat,
            "energy_decay_pct": round(100.0 * (1.0 - heat_curve[-1]["l2_energy"] / heat_curve[0]["l2_energy"]), 2),
            "curve": heat_curve,
            "passed": bool(monotone_heat and abs(final_mass - init_mass) < 1e-9),
        },
        "m17_markov_61state_paley_vs_ring_40steps": {
            "elapsed_s": mc_dt,
            "mass_conservation_err": mc_mass_err,
            "monotone_tv_contraction": monotone_tv,
            "final_paley61_tv": tv_curve[-1]["paley61_tv"],
            "final_ring61_tv": tv_curve[-1]["ring61_tv"],
            "curve": tv_curve,
            "passed": bool(monotone_tv and mc_mass_err < 1e-12 and tv_curve[-1]["paley61_tv"] < 1e-6),
        },
    }


def run_scaling_sweeps(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)

    # 1. Strassen vs Naive multiplication count scaling
    strassen_scaling = [
        {"k": k, "n": 1 << k, "naive_muls": (1 << k) ** 3, "strassen_muls": 7**k, "reduction_pct": round(100.0 * (1.0 - (7**k) / ((1 << k) ** 3)), 2)}
        for k in range(2, 10)
    ]

    # 2. Paley Ramanujan spectral gap sweep
    paley_sweep = [build_paley_or_cayley_expander(p) for p in (5, 13, 17, 29, 37, 53, 61, 89, 101)]

    # 3. Walsh-Hadamard spectral scaling n = 3..10
    walsh_sweep = []
    for n in range(3, 11):
        xs = np.arange(1 << n)
        d_f = np.where((xs & 1) == 1, -1.0, 1.0)
        p_f = np.array([-1.0 if bin(int(x)).count("1") % 2 else 1.0 for x in xs])
        m_f = np.array([-1.0 if bin(int(x)).count("1") >= (n // 2 + 1) else 1.0 for x in xs])
        rd, rm, rp = analyze_boolean_function(n, d_f), analyze_boolean_function(n, m_f), analyze_boolean_function(n, p_f)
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

    # 4. BQP-cliff Schmidt entanglement scaling 4Q..12Q
    entanglement_sweep = []
    for nq in (4, 6, 8, 10, 12):
        half = nq // 2
        dim = 1 << nq
        prod = np.zeros(dim, dtype=np.complex128); prod[0] = 1.0
        ghz = np.zeros(dim, dtype=np.complex128); ghz[0] = 1.0; ghz[-1] = 1.0
        haar = rng.normal(size=dim) + 1j * rng.normal(size=dim)
        sp, sg, sh = schmidt_entanglement_audit(prod, half), schmidt_entanglement_audit(ghz, half), schmidt_entanglement_audit(haar, half)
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

    # 5. Family 140 Memory-to-d^2 regime profiling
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

    # 6. M12 Arnold Cat Map modular periods for m = 2..32
    arnold_cat_sweep = [{"m": m, "period": arnold_cat_period(m)} for m in range(2, 33)]

    # 7. M13 S_3 Ulam-Kazhdan quadratic convergence curve across iterations 0..6
    exact_rep = s3_standard_2d_irrep()
    cur = {}
    for g, M in exact_rep.items():
        U, _, Vt = np.linalg.svd(M + 0.04 * rng.normal(size=(2, 2)))
        cur[g] = U @ Vt

    def _defect(rep):
        return max(float(np.linalg.norm(rep[s3_compose(a, b)] - rep[a] @ rep[b], ord=2)) for a in S3_ELEMS for b in S3_ELEMS)

    ulam_curve = [{"iter": 0, "max_defect": _defect(cur)}]
    for it in range(1, 7):
        nxt = {}
        for g in S3_ELEMS:
            avg = sum(cur[s3_compose(g, h)] @ cur[h].T for h in S3_ELEMS) / len(S3_ELEMS)
            U, _, Vt = np.linalg.svd(avg)
            nxt[g] = U @ Vt
        cur = nxt
        ulam_curve.append({"iter": it, "max_defect": _defect(cur)})

    return {
        "strassen_scaling": strassen_scaling,
        "paley_ramanujan_sweep": paley_sweep,
        "walsh_boolean_sweep": walsh_sweep,
        "entanglement_bqp_cliff_sweep": entanglement_sweep,
        "family140_memory_profiles": memory_profiles,
        "arnold_cat_periods_2_to_32": arnold_cat_sweep,
        "s3_ulam_rectification_curve": ulam_curve,
    }


def check_das_unified_ql_agi_crosslink() -> Dict[str, Any]:
    """Verify live compatibility with our sibling repo `das-unified-ql-agi`."""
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
    gpu_so4 = run_gpu_operator_stability_sweep()
    gpu_pde_mc = run_gpu_pde_heat_and_markov_sweeps()
    sweeps = run_scaling_sweeps()
    crosslink = check_das_unified_ql_agi_crosslink()

    out = {
        "toolkit_version": "0.2.0",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "core_17_engines": core,
        "gpu_operator_stability_4096_batch": gpu_so4,
        "gpu_pde_and_markov_sweeps": gpu_pde_mc,
        "scaling_sweeps": sweeps,
        "das_unified_ql_agi_crosslink": crosslink,
        "all_passed": bool(
            core["all_17_engines_passed"]
            and gpu_so4.get("all_within_linear_cap", False)
            and gpu_pde_mc.get("m16_heat_128x128_200steps", {}).get("passed", False)
            and gpu_pde_mc.get("m17_markov_61state_paley_vs_ring_40steps", {}).get("passed", False)
            and all(p["passed"] for p in sweeps["paley_ramanujan_sweep"])
            and all(w["max_parseval_err"] < 1e-13 for w in sweeps["walsh_boolean_sweep"])
            and sweeps["s3_ulam_rectification_curve"][-1]["max_defect"] < 1e-12
        ),
    }
    payload = json.dumps(out, sort_keys=True).encode("utf-8")
    out["master_benchmark_sha256"] = hashlib.sha256(payload).hexdigest()

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(
        f"Saved v0.2.0 full-spectrum benchmarks to {OUT_PATH} | "
        f"all_passed={out['all_passed']} | engines={core['total_engines']} | "
        f"gpu={gpu_so4.get('gpu_name')} (SO4={gpu_so4.get('elapsed_s')}s, "
        f"PDE={gpu_pde_mc['m16_heat_128x128_200steps']['elapsed_s']}s, "
        f"MC={gpu_pde_mc['m17_markov_61state_paley_vs_ring_40steps']['elapsed_s']}s) | "
        f"sha256={out['master_benchmark_sha256'][:16]}..."
    )
    return 0 if out["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
