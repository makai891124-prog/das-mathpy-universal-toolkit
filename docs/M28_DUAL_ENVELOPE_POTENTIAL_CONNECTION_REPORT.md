# M28 Technical Report: Dual-Envelope Peak-Skyline & Accumulated Potential-Connection Field (`v0.6.0`)

**中文标题：对偶包络天际线抬升与势能-联络场认知核心（`M28`，零外部依赖 / 零公理 `[]` Lean 4.36.0）**

> **Repository**: `das-mathpy-universal-toolkit` (`v0.6.0`, branch `feat/m28-dual-envelope-potential-connection`)  
> **Lean 4.36.0 Audit**: `lake clean && lake build` + `lake env leanchecker --fresh M08_UnifiedMetaAudit` (exit `0`) + `lake env leanchecker --fresh M19_UnifiedFullMetaAudit` (exit `0`)  
> **Headline Theorems**: **121** audited in `M19` (**43 literal zero-axiom `[]`** across `M24–M28`, **54 literal `[]`** overall, including **15/15 literal `[]`** in `M28_DualEnvelopePotentialConnection.lean`), **24** `.lean` files, **27/27** Python engines passing (`results/universal_toolkit_v060_benchmarks.json`, internal `receipt_sha256` `49b79f794d48fa02f1259017ad45a1a6f5bd3dc6fc949b094dda001a9bc48b80`; `results/universal_toolkit_benchmarks.json` retains the archived `v0.2.0` RTX 4070 Ti SUPER GPU sweep).

---

## 1. Core Thesis & Epistemic Separation (`TIER-0` vs `TIER-1` vs `TIER-2` vs `TIER-3`)

A common intuition suggests replacing global minimization ("seeking deep valleys occluded by dense forest") with maximization ("climbing to peaks for an unoccluded panoramic view") and accumulating entity gravitational potential/connection data. Formalizing this honestly yields a sharp separation:

- **`TIER-0` (Naive Sign-Flip No-Go)**: Simply flipping `g(x) = -f(x)` with the same deterministic local comparison/gradient oracle (strict `<`, matched index tie-breaking on plateaus) produces **pointwise identical trajectories** and stalls in the exact same local traps (`M28.dual_flip_trajectory_iso`, `M28.naive_local_trap_witness`). Un-saturated attraction to verified peaks also stalls forever on the tallest *known* summit (`distinct_peaks_visited = 1`, `hit_global_peak = false`).
- **`TIER-1` (True Mathematical Asymmetry — 15 Literal Zero-Axiom `[]` Theorems)**: Real gain arises ONLY when coupling three non-local/history-dependent operators:
  1. **Non-local Visibility & Upper Concave Envelope**: Directional ridge occlusion vs. exposed-peak sight (`ridge_occludes_valley_universal`, `peak_sees_taller_peak_unoccluded`), `Nat`-slope affine majorant contact dominance (`upper_envelope_dominates_terrain`), strict exclusion of every occluded interior point from `a, b : Nat` affine majorants on `Nat → Nat` (`interior_trapped_point_excluded_from_envelope`; note: globally on `Nat → Nat` any `Int` majorant forces `a, b ≥ 0`, while finite-domain negative slopes and non-integer `ℚ`/`ℝ` slopes require future `Int`/`ℚ` extensions), and zero-gap flat dual global optimality (`supporting_dual_certifies_global_peak`).
  2. **Multi-Scale Smoothing (Removing "Trees / 密林")**: Forward-shifted periodic `4×` binomial heat-kernel `[1, 2, 1]` conserves total mass (`heat_step_preserves_mass`), annihilates Nyquist alternating forest noise in one step on `Nat` and even rings (`heat_step_damps_alternating_forest_noise`; odd rings break `forestAlt` periodicity for `A > 0`), bounds total variation `TV(heat4 u) ≤ 4 * TV(u)` (`heat_step_tv_bounded_ring`), and obeys the discrete upper maximum principle (`heat_step_max_principle_ring`).
  3. **Accumulated Potential-Connection & Horizon Control**: Unbounded linear scalar barrier escape (`metadynamics_deflation_forces_escape`, with concrete witness `5 < 1 + 5 * 1`), non-negative-shift translation-equivariant and convex-hull-confined weighted barycenter (`weighted_barycenter_equivariant_and_confined`; vacuous `0 ≤ 0 ≤ 0` on zero mass), gauge-invariant 3-peak `Int` connection holonomy flux with concrete twisted witness `holonomy3 = 3 ≠ 0` (`connection_holonomy_gauge_invariant`), and constructive 1-Lipschitz horizon truncation via `capMin` (`truncated_horizon_lipschitz_pinch`, equal to `Nat.min`, cross-pollinated from `Xinghan-Project/arithmetic/lean/Truncate.lean`).
- **`TIER-2` (Executable Python Engine, Planted Single-Start & 32-Start Sweep)**: `das_math_toolkit/dual_envelope_potential_connection.py` yields deterministic SHA-256 receipt `1e6eacf09b8319d1c166b3c63e604324ac92e1f5de9c5b5347756d10c3e3eb11` (`results/m28_dual_envelope_benchmarks.json`). On the 128-point rugged multi-ridge terrain (`global_peak_height = 10.175801` at index `104`, `budget = 12`):
  - **Single-start (`start_idx = 4`)** (reported transparently without cherry-picking):
    - Naive descent (`-h`) == Naive sign-flip ascent (`h`): stuck at index `4` (`1.41064`);
    - Un-saturated peak attraction (`use_skyline_launch=False`): stuck at index `4` (`1.41064`, `1` peak visited);
    - `raw_no_smooth_skyline` (`use_smoothing=False`): hits peak `104` in `2` steps (`12` distinct peaks visited — ties/edges out `full_m28` on this single start!);
    - `full_m28_dual_envelope_ascent` (`use_smoothing=True`): hits peak `104` in `2` steps (`11` distinct peaks visited, revisiting `104` on step 5).
  - **32-start robustness sweep (`s = 0, 4, ..., 124`, `budget = 12`)** isolating heat smoothing:
    - `raw_no_smooth`: **`20/32` global-peak hits** (`mean_steps_when_hit = 1.95`);
    - `full_m28_smoothed`: **`29/32` global-peak hits (`+28.1 pp`)** (`mean_steps_when_hit = 2.3103`), because smoothing prevents premature repulsion around near-summit traps from suppressing peak `104`.
  - *Implementation caveat*: `run_dual_envelope_skyline_ascent` uses an unrestricted global `argmax` over the deflated field (plus `+0.5` visibility bonus), representing a low-dim chart vantage selection rather than a hard visibility-only step.
- **`TIER-3` (Exact Spherical-Cap High-Dimensional Scaling Boundary)**: Exact `S^{d-1}` cap area fraction for half-angle `15°` (computed via log-space composite Simpson integration of the regularized incomplete beta integral): `d=3`: **`0.01703709`**, `d=7`: **`4.819707e-5`**, `d=100`: **`3.186916e-60`**. Raw parameter-space ray-casting decays exponentially with dimension; therefore skyline selection MUST run on low-dimensional structural/dual/spectral charts (e.g., 7D `STRUCTURAL_AXES`, `M24` 4D↔2D slices, `M04` dual functionals, `M16` low-freq eigenmodes).

---

## 2. Two-Column Epistemic Audit Ledger (Convention from `manhua-agi-roadmap-and-audits`)

| Already Proved in Lean 4.36.0 Kernel (`[]`, `leanchecker --fresh`) | Still Carried by Python Implementation / Tests / Empirical Experiments |
|---|---|
| `dual_flip_trajectory_iso` & `naive_local_trap_witness` (`Nat`/`Int`, deterministic `nbr`) | Continuous float gradient flow equivalence (`∇(-f) = -∇f`) & multi-neighbor tie-break parity |
| `ridge_occludes_valley_universal` & `peak_sees_taller_peak_unoccluded` (directional 1D chords) | Symmetric Python `is_unoccluded_int` & higher-dim visibility |
| `upper_envelope_dominates_terrain` & `interior_trapped_point_excluded_from_envelope` (`Nat` slopes on `Nat → Nat`) | Andrew monotone chain (`int`/float, negative slopes, duplicate-`x` max-`y`) & `d`-dim envelopes (Cycle 2) |
| `heat_step_preserves_mass`, `damps_alternating_forest_noise` (even/`Nat`), `tv_bounded_ring`, `max_principle_ring` | 2D/graph continuous float smoothing & 32-start robustness sweep |
| `metadynamics_deflation_forces_escape` (unbounded linear `k * lam` + `5 < 1 + 5*1` witness) | Static Michaelis-Menten capped Gaussian repulsion kernels on `S^6_+` (`CEV v2`) |
| `weighted_barycenter_equivariant_and_confined` (`List (Nat × Nat)`, `c : Nat`) | Overflow/subnormal-rescaled float64 `d`-dim barycenter |
| `connection_holonomy_gauge_invariant` (3-peak `Int` flux + `holonomy3 = 3 ≠ 0` witness) | Non-abelian quaternion/Lie path-ordered holonomy transport (Cycle 2) |
| `truncated_horizon_lipschitz_pinch` (constructive `capMin` 1-Lipschitz preservation) | Multi-hop graph truncated shortest-path certificates |

> **Honest Note on Verification**: The 5-agent adversarial cross-verification trail (archived in [`results/m28_5agent_adversarial_audit.json`](../results/m28_5agent_adversarial_audit.json), progressing from Round-1 `1 PASS / 4 FAIL` to final Round-2/3 `5/5 PASS`, `0` Critical, `0` Moderate) uses distinct adversarial mandates on the same model family; while effective at catching real bugs, formula errors, and over-claims, **automated same-model multi-agent review is NOT independent human external peer review**.

---

## 3. Open-Source Ecosystem Attribution (`makai891124-prog`)

- `Xinghan-Project` (`d54c71ea`): `arithmetic/lean/Truncate.lean` / `arithmetic/lean/UniformProbe.lean` bounded-height 1-Lipschitz envelope → `M28` Theorem 15.
- `finite-simple-group-obstruction-forcing` (`997ff6ce`): literal `[]` micro-kernel pattern & dual forcing pinch discipline.
- `das-distinction-foundations` (`83dc66f6`): discrete FTC/accumulation & Galois coarsen/refine duality.
- `das-mobius-forcing-confinement` (`f4c521d7`) & `das-unified-ql-agi` (`1448992b`): holonomy gauge invariance & obstruction to flat scalar lift → `M28` Theorem 14.
- `manhua-agi-roadmap-and-audits` (`281db5c2`): two-column epistemic ledger & multi-agent review caveat.

---

## 4. Cycle 2 Roadmap (Next Round)

1. **`M29` Multi-Dimensional Dual Envelope & Non-Abelian Holonomy**: Generalize 1D `Nat`-slope chord exclusion to finite-domain `Int`/`ℚ` and `d`-dim polytope supporting hyperplanes + discrete Abel single-crossing moments (`SpectralSieveAndSingleCrossing.lean` transfer) + non-abelian `Q₈`/matrix-valued holonomy (`DAS-AGI` transfer).
2. **Real-Data Coupling**: Connect `M28` truncated horizon & Schur-complement quadratic energy (`Xinghan-Project/arithmetic/r27shape.md`) to live `goldbach.tech` / `PhyslibAlpha` reduction DAGs (`open-math-agents` `type_of%` anti-weakening guard).
3. **Coarse-to-Fine `H-LoRA v6` Curriculum**: Run smoothed-to-sharp tactic evolution on local RTX 4070 Ti SUPER hardware (out-of-scope for this CPU-only cloud VM) targeting remaining `v5` holdouts.
4. **Pre-existing Hygiene Cleanup**: Sanitize legacy `v0.1.0` `results/mathpy_preprint_verifiers_audit.json` local drive paths in a dedicated cleanup PR (all `v0.6.0` / `M28` files pass hygiene strictly clean).
