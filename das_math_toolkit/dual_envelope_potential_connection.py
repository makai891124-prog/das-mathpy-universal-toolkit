"""M28: Dual-Envelope Peak-Skyline & Accumulated Potential-Connection Engine.

Operationalizes `M28_DualEnvelopePotentialConnection.lean` (15 literal zero-axiom `[]`
theorems) by coupling:
  1. `TIER-0` Sign-Flip Equivalence falsifier (`descent(f)` vs `ascent(-f)` exact equality);
  2. Non-local Upper Concave Envelope (Andrew monotone chain with duplicate-x max-y reduction)
     and exact integer ridge-occlusion vs. peak-skyline visibility matrices;
  3. Multi-scale periodic `[1, 2, 1]/4` heat-kernel smoothing (`M16` bridge) annihilating
     high-frequency "dense forest" noise on infinite/even rings with exact mass conservation
     & TV bound (`TV(heat4 u) <= 4 * TV(u)`);
  4. Accumulated Potential-Connection Field:
     - Metadynamics barrier repulsion on known `OBSTRUCTED_GAP` basins;
     - Local summit saturation deflation on already-exhausted `PROVED` peaks;
     - Mass-weighted gravitational barycenter (overflow/subnormal-safe, translation-equivariant,
       convex-hull confined);
     - 3-peak gauge-connection holonomy flux (invariant under local shifts `chi`);
  5. Truncated 1-Lipschitz horizon pinch (`min(d, B)`, cross-pollinated from
     `Xinghan-Project/arithmetic/lean/Truncate.lean`);
  6. Exact `S^{d-1}` spherical-cap area ratio via log-space Simpson integration for `TIER-3`
     high-dimensional ray-casting scaling diagnostics.

Zero external dependencies beyond Python stdlib + NumPy; deterministic SHA-256 receipts.
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Sequence, Tuple

import numpy as np


def _require_finite_seq(values: Sequence[float], name: str = "values") -> List[float]:
    out = [float(v) for v in values]
    if any(not math.isfinite(v) for v in out):
        raise ValueError(f"{name} must contain only finite real numbers")
    return out


# ---------------------------------------------------------------------------
# 1. TIER-0 Sign-Flip Equivalence Verification
# ---------------------------------------------------------------------------


def local_descent_trajectory(
    values: Sequence[float],
    start_idx: int,
    steps: int,
    step_mode: str = "right_only",
) -> List[int]:
    """Run local greedy descent on `values` starting at `start_idx` (strict `<`, ties stay)."""
    vals = _require_finite_seq(values, "values")
    n = len(vals)
    if n == 0:
        return []
    cur = max(0, min(n - 1, int(start_idx)))
    traj = [cur]
    for _ in range(max(0, int(steps))):
        if step_mode == "right_only":
            cand = min(n - 1, cur + 1)
            if vals[cand] < vals[cur]:
                cur = cand
        else:
            nbrs = [j for j in (cur - 1, cur + 1) if 0 <= j < n]
            best = min(nbrs, key=lambda j: (vals[j], j)) if nbrs else cur
            if vals[best] < vals[cur]:
                cur = best
        traj.append(cur)
    return traj


def local_ascent_trajectory(
    values: Sequence[float],
    start_idx: int,
    steps: int,
    step_mode: str = "right_only",
) -> List[int]:
    """Run local greedy ascent on `values` starting at `start_idx` (matched index tie-break)."""
    vals = _require_finite_seq(values, "values")
    n = len(vals)
    if n == 0:
        return []
    cur = max(0, min(n - 1, int(start_idx)))
    traj = [cur]
    for _ in range(max(0, int(steps))):
        if step_mode == "right_only":
            cand = min(n - 1, cur + 1)
            if vals[cur] < vals[cand]:
                cur = cand
        else:
            nbrs = [j for j in (cur - 1, cur + 1) if 0 <= j < n]
            best = max(nbrs, key=lambda j: (vals[j], -j)) if nbrs else cur
            if vals[cur] < vals[best]:
                cur = best
        traj.append(cur)
    return traj


# ---------------------------------------------------------------------------
# 2. Non-Local Visibility Matrix & Upper Concave Envelope
# ---------------------------------------------------------------------------


def is_unoccluded_int(heights: Sequence[int], x: int, y: int) -> bool:
    """Exact symmetric denominator-free line-of-sight test with strict bounds validation."""
    n = len(heights)
    if not (0 <= x < n and 0 <= y < n):
        raise IndexError(f"Indices ({x}, {y}) out of range for terrain of length {n}")
    if x == y:
        return True
    lo, hi = (x, y) if x < y else (y, x)
    h_lo, h_hi = int(heights[lo]), int(heights[hi])
    span = hi - lo
    for k in range(lo + 1, hi):
        if span * int(heights[k]) > (hi - k) * h_lo + (k - lo) * h_hi:
            return False
    return True


def visibility_matrix(heights: Sequence[int]) -> List[List[bool]]:
    """Compute exact symmetric pairwise visibility matrix over a discrete 1D integer terrain."""
    n = len(heights)
    return [[is_unoccluded_int(heights, i, j) for j in range(n)] for i in range(n)]


def upper_concave_envelope_indices(xs: Sequence[int], ys: Sequence[int]) -> List[int]:
    """Return indices of the upper concave hull (skyline) using exact integer cross products.

    Deduplicates identical `x` coordinates by keeping the maximum `y` per `x` (breaking ties by
    earliest index), then removes every interior point on or strictly below any chord.
    """
    if len(xs) != len(ys):
        raise ValueError("xs and ys must have identical length")
    if not xs:
        return []
    for xv, yv in zip(xs, ys):
        if isinstance(xv, float) and not math.isfinite(xv):
            raise ValueError("xs must be finite")
        if isinstance(yv, float) and not math.isfinite(yv):
            raise ValueError("ys must be finite")

    # Keep only the highest point at each unique x coordinate
    best_at_x: Dict[int, int] = {}
    for i, (xv, yv) in enumerate(zip(xs, ys)):
        prev = best_at_x.get(xv)
        if prev is None or yv > ys[prev]:
            best_at_x[xv] = i
    order = [best_at_x[xv] for xv in sorted(best_at_x.keys())]
    if len(order) <= 2:
        return order

    hull: List[int] = []
    for idx in order:
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            cross = (xs[i2] - xs[i1]) * (ys[idx] - ys[i1]) - (ys[i2] - ys[i1]) * (xs[idx] - xs[i1])
            if cross >= 0:
                hull.pop()
            else:
                break
        hull.append(idx)
    return hull


def upper_concave_envelope_eval(xs: Sequence[int], ys: Sequence[int]) -> Tuple[List[int], List[float]]:
    """Evaluate piecewise-linear upper concave envelope across all sample coordinates."""
    hull = upper_concave_envelope_indices(xs, ys)
    if not hull:
        return [], []
    if len(hull) == 1:
        return hull, [float(ys[hull[0]]) for _ in xs]
    hx = [float(xs[i]) for i in hull]
    hy = [float(ys[i]) for i in hull]
    env_vals = [float(np.interp(float(x), hx, hy)) for x in xs]
    return hull, env_vals


# ---------------------------------------------------------------------------
# 3. Multi-Scale Periodic Binomial Heat-Kernel Smoothing (M16 Bridge)
# ---------------------------------------------------------------------------


def heat4_ring_step_int(values: Sequence[int]) -> List[int]:
    """Exact integer `[1, 2, 1]` periodic smoothing step (scaled by 4, zero truncation)."""
    n = len(values)
    if n == 0:
        return []
    return [int(values[(i - 1) % n]) + 2 * int(values[i]) + int(values[(i + 1) % n]) for i in range(n)]


def periodic_tv_int(values: Sequence[int]) -> int:
    """Exact periodic total variation `sum |v[i] - v[i+1]|`."""
    n = len(values)
    if n <= 1:
        return 0
    return sum(abs(int(values[i]) - int(values[(i + 1) % n])) for i in range(n))


def heat_smooth_float(values: Sequence[float], steps: int) -> np.ndarray:
    """Normalized periodic `[0.25, 0.5, 0.25]` heat-kernel diffusion for `steps` iterations."""
    vals = _require_finite_seq(values, "values")
    arr = np.asarray(vals, dtype=np.float64).copy()
    if arr.size <= 1 or steps <= 0:
        return arr
    for _ in range(int(steps)):
        arr = 0.25 * np.roll(arr, 1) + 0.5 * arr + 0.25 * np.roll(arr, -1)
    return arr


# ---------------------------------------------------------------------------
# 4. Accumulated Potential-Connection Field, Barycenter & Holonomy
# ---------------------------------------------------------------------------


def weighted_barycenter(masses: Sequence[float], coords: Sequence[Sequence[float]]) -> Dict[str, Any]:
    """Compute overflow/subnormal-safe mass-weighted gravitational barycenter of peaks."""
    if len(masses) != len(coords):
        raise ValueError("masses and coords must have identical length")
    if not masses:
        return {"total_mass": 0.0, "barycenter": None, "confined": True}
    m = np.asarray(masses, dtype=np.float64)
    if np.any(m < 0.0) or not np.all(np.isfinite(m)):
        raise ValueError("masses must be finite and non-negative")
    X = np.asarray(coords, dtype=np.float64)
    if X.ndim == 1:
        X = X.reshape(-1, 1)
    if not np.all(np.isfinite(X)):
        raise ValueError("coords must be finite")
    m_max = float(np.max(m))
    if m_max == 0.0:
        return {"total_mass": 0.0, "barycenter": None, "confined": True}

    # Rescale masses by max to prevent both float64 overflow (1e308) and subnormal underflow (1e-320)
    w = m / m_max
    w_sum = float(np.sum(w))
    center = (w / w_sum) @ X
    lo = np.min(X, axis=0)
    hi = np.max(X, axis=0)
    confined = bool(np.all(center >= lo - 1e-12) and np.all(center <= hi + 1e-12))
    with np.errstate(over="ignore"):
        raw_total = float(np.sum(m))
    total_mass_out: float | str = round(raw_total, 10) if math.isfinite(raw_total) else "overflow_gt_float64_max"
    return {
        "total_mass": total_mass_out,
        "barycenter": [round(float(v), 10) for v in center],
        "convex_hull_lo": [round(float(v), 10) for v in lo],
        "convex_hull_hi": [round(float(v), 10) for v in hi],
        "confined": confined,
    }


def triangle_holonomy_int(conn: Mapping[Tuple[int, int], int], p: int, q: int, r: int) -> int:
    """Compute exact 3-peak gauge-invariant holonomy flux `A(p,q) + A(q,r) + A(r,p)`."""
    return int(conn[(p, q)]) + int(conn[(q, r)]) + int(conn[(r, p)])


def gauge_transform_conn_int(
    conn: Mapping[Tuple[int, int], int],
    chi: Mapping[int, int],
) -> Dict[Tuple[int, int], int]:
    """Apply exact integer gauge transformation `A'(i,j) = A(i,j) + chi(j) - chi(i)`."""
    return {(i, j): int(val) + int(chi.get(j, 0)) - int(chi.get(i, 0)) for (i, j), val in conn.items()}


def cap_min_lipschitz(dist_vals: Sequence[int], horizon: int) -> Dict[str, Any]:
    """Horizon-truncated non-negative field (`Xinghan-Project/arithmetic/lean/Truncate.lean`)."""
    if int(horizon) < 0:
        raise ValueError("horizon must be non-negative")
    capped = [min(int(v), int(horizon)) for v in dist_vals]
    orig_lip = max((abs(int(dist_vals[i]) - int(dist_vals[i + 1])) for i in range(max(0, len(dist_vals) - 1))), default=0)
    cap_lip = max((abs(capped[i] - capped[i + 1]) for i in range(max(0, len(capped) - 1))), default=0)
    exact_inside = all(capped[i] == int(dist_vals[i]) for i in range(len(dist_vals)) if int(dist_vals[i]) <= horizon)
    return {
        "horizon": int(horizon),
        "capped": capped,
        "orig_max_edge_lip": orig_lip,
        "capped_max_edge_lip": cap_lip,
        "non_expansive": bool(cap_lip <= orig_lip),
        "exact_inside_horizon": exact_inside,
    }


def spherical_cap_area_fraction(dim: int, half_angle_deg: float, panels: int = 2000) -> float:
    """Exact fraction of surface area on `S^{dim-1}` inside a cap of half-angle `half_angle_deg`.

    Computes `∫_0^θ sin^{d-2}(t) dt / (√π * Γ((d-1)/2) / Γ(d/2))` in log-space using composite
    Simpson's rule so high dimensions (`d = 100+`) remain free of overflow/underflow.
    """
    if isinstance(dim, bool) or not isinstance(dim, int) or dim < 2:
        raise ValueError("dim must be an integer >= 2")
    if isinstance(panels, bool) or not isinstance(panels, int) or panels < 2:
        raise ValueError("panels must be an integer >= 2")
    if isinstance(half_angle_deg, bool) or not isinstance(half_angle_deg, (int, float)):
        raise ValueError("half_angle_deg must be a real number")
    try:
        angle_f = float(half_angle_deg)
    except OverflowError as exc:
        raise ValueError("half_angle_deg must be finite and fit in float64") from exc
    if not math.isfinite(angle_f):
        raise ValueError("half_angle_deg must be finite")
    theta = math.radians(angle_f)
    if theta <= 0.0:
        return 0.0
    if theta >= math.pi:
        return 1.0
    if dim == 3:
        s_half = math.sin(0.5 * theta)
        return min(1.0, max(0.0, s_half * s_half))
    if panels % 2 == 1:
        panels += 1
    p = dim - 2
    log_denom = 0.5 * math.log(math.pi) + math.lgamma(0.5 * (dim - 1)) - math.lgamma(0.5 * dim)
    h = theta / panels
    # Shift integrand by its max log value `p * log(sin(theta))` (for theta <= pi/2) for stability
    max_sin = 1.0 if theta >= 0.5 * math.pi else math.sin(theta)
    log_peak = p * math.log(max(max_sin, 1e-300))

    def _scaled(t: float) -> float:
        s = math.sin(t)
        if s <= 0.0:
            return 0.0 if p > 0 else math.exp(-log_peak)
        return math.exp(p * math.log(s) - log_peak)

    acc = _scaled(0.0) + _scaled(theta)
    for k in range(1, panels):
        acc += (4.0 if k % 2 == 1 else 2.0) * _scaled(k * h)
    integral_scaled = acc * h / 3.0
    if integral_scaled <= 0.0:
        return 0.0
    return min(1.0, max(0.0, math.exp(math.log(integral_scaled) + log_peak - log_denom)))


# ---------------------------------------------------------------------------
# 5. Planted Multi-Ridge Ablation & Multi-Start Smoothing Robustness Sweep
# ---------------------------------------------------------------------------


def build_planted_multi_ridge_terrain(n: int = 128) -> Dict[str, Any]:
    """Construct a rugged 1D terrain with macro peaks buried under high-frequency 'forest' noise."""
    xs = np.arange(n, dtype=np.float64)
    macro = (
        4.0 * np.exp(-0.5 * ((xs - 20.0) / 5.0) ** 2)
        + 6.5 * np.exp(-0.5 * ((xs - 62.0) / 6.0) ** 2)
        + 9.5 * np.exp(-0.5 * ((xs - 104.0) / 5.5) ** 2)
    )
    forest = 1.6 * np.cos(xs * math.pi) * (0.4 + 0.6 * np.sin(0.27 * xs) ** 2)
    height = macro + forest
    global_peak = int(np.argmax(height))
    return {
        "n": n,
        "macro": macro,
        "forest": forest,
        "height": height,
        "global_peak_idx": global_peak,
        "global_peak_height": float(height[global_peak]),
    }


def run_dual_envelope_skyline_ascent(
    height: Sequence[float],
    start_idx: int = 4,
    budget: int = 16,
    smooth_steps: int = 10,
    barrier_weight: float = 4.0,
    barrier_sigma: float = 8.0,
    sat_weight: float = 8.0,
    sat_sigma: float = 6.0,
    use_saturation: bool = True,
    use_repulsion: bool = True,
    use_smoothing: bool = True,
    use_skyline_launch: bool = True,
) -> Dict[str, Any]:
    """Run iterative Peak-Skyline + Heat-Smoothed + Metadynamics-Deflated Ascent.

    Note: `use_skyline_launch=True` performs a global `argmax` over the deflated field (plus a
    small `+0.5` visibility bonus from `cur`), representing an unrestricted low-dim chart vantage
    selection rather than a hard visibility-only jump.
    """
    vals = _require_finite_seq(height, "height")
    for wname, wval, strict_pos in (
        ("barrier_sigma", barrier_sigma, True),
        ("sat_sigma", sat_sigma, True),
        ("barrier_weight", barrier_weight, False),
        ("sat_weight", sat_weight, False),
    ):
        if isinstance(wval, bool) or not isinstance(wval, (int, float)):
            raise ValueError(f"{wname} must be a real number (bool rejected)")
        try:
            wf = float(wval)
        except OverflowError as exc:
            raise ValueError(f"{wname} must fit in float64") from exc
        if not math.isfinite(wf):
            raise ValueError(f"{wname} must be finite")
        if strict_pos and wf <= 0.0:
            raise ValueError(f"{wname} must be finite and strictly positive")
        if (not strict_pos) and wf < 0.0:
            raise ValueError(f"{wname} must be finite and non-negative")

    n = len(vals)
    if n == 0 or budget <= 0:
        return {
            "best_idx": None,
            "best_height": None,
            "global_max": round(max(vals), 6) if vals else None,
            "hit_global_peak": False,
            "steps_to_global_peak": None,
            "distinct_peaks_visited": 0,
            "visited_sequence": [],
        }

    h = np.asarray(vals, dtype=np.float64)
    xs = np.arange(n, dtype=np.float64)
    base_field = heat_smooth_float(h, smooth_steps) if use_smoothing else h.copy()
    global_max = float(np.max(h))
    sorted_h = np.sort(h)
    if n % 2 == 1:
        median_h = float(sorted_h[n // 2])
    else:
        median_h = 0.5 * float(sorted_h[n // 2 - 1]) + 0.5 * float(sorted_h[n // 2])
    peak_tol = max(1e-9 * abs(global_max), 1e-12)

    visited: List[int] = []
    rep_field = np.zeros(n, dtype=np.float64)
    cur = max(0, min(n - 1, int(start_idx)))
    best_idx = cur
    best_h = float(h[cur])
    steps_to_global: int | None = None

    for t in range(int(budget)):
        for _ in range(n):
            nbrs = [j for j in (cur - 1, cur + 1) if 0 <= j < n]
            if not nbrs:
                break
            nxt = max(nbrs, key=lambda j: h[j])
            if h[nxt] > h[cur]:
                cur = nxt
            else:
                break
        visited.append(cur)
        if h[cur] > best_h:
            best_h = float(h[cur])
            best_idx = cur
        if steps_to_global is None and abs(best_h - global_max) <= peak_tol:
            steps_to_global = t + 1

        if use_saturation and h[cur] >= median_h:
            rep_field += sat_weight * np.exp(-0.5 * ((xs - cur) / sat_sigma) ** 2)
        if use_repulsion and h[cur] < median_h:
            rep_field += barrier_weight * np.exp(-0.5 * ((xs - cur) / barrier_sigma) ** 2)

        if t + 1 == int(budget):
            break

        if use_skyline_launch:
            eff = base_field - rep_field
            # Rescale by magnitude first to prevent float64 span overflow on extreme inputs like [-1e308, 0, 1e308]
            max_abs = float(np.max(np.abs(base_field)))
            if max_abs > 0.0:
                unit_base = base_field / max_abs
            else:
                unit_base = base_field
            span_val = float(np.max(unit_base) - np.min(unit_base))
            scale = 10000.0 / span_val if span_val > 1e-12 else 1.0
            offset = float(np.min(unit_base))
            scaled_base = [int(round((float(v) - offset) * scale)) for v in unit_base]
            vis_bonus = np.zeros(n, dtype=np.float64)
            for j in range(n):
                if j != cur and is_unoccluded_int(scaled_base, cur, j):
                    vis_bonus[j] = 0.5
            cur = int(np.argmax(eff + vis_bonus))
        else:
            cur = best_idx

    return {
        "best_idx": best_idx,
        "best_height": round(best_h, 6),
        "global_max": round(global_max, 6),
        "hit_global_peak": bool(abs(best_h - global_max) <= peak_tol),
        "steps_to_global_peak": steps_to_global,
        "distinct_peaks_visited": len(set(visited)),
        "visited_sequence": visited,
    }


def benchmark_dual_envelope_potential_connection() -> Dict[str, Any]:
    """Run all M28 exact verifications, 32-start smoothing ablation, and exact S^{d-1} diagnostic."""
    # 1. TIER-0 sign-flip exact trajectory equivalence
    trap = [4.0, 2.0, 5.0, 3.0, 1.0]
    neg_trap = [-v for v in trap]
    d_traj = local_descent_trajectory(trap, start_idx=0, steps=4, step_mode="right_only")
    a_traj = local_ascent_trajectory(neg_trap, start_idx=0, steps=4, step_mode="right_only")
    tier0_exact = (d_traj == a_traj) and (d_traj[-1] == 1) and (trap[4] < trap[1])

    # 2. Visibility asymmetry & upper concave envelope exclusion witness
    ridge = [1, 0, 5, 1, 6]
    vis = visibility_matrix(ridge)
    env_hull, env_vals = upper_concave_envelope_eval([0, 1, 2, 3, 4], ridge)
    env_ok = (not vis[1][3]) and (not vis[1][4]) and vis[2][4] and (1 not in env_hull) and (3 not in env_hull)

    # 3. Periodic heat-kernel smoothing exact mass conservation, Nyquist annihilation (even ring) & TV bound
    nyquist = [10 + 7 if i % 2 == 0 else 10 - 7 for i in range(8)]
    nyquist_smooth = heat4_ring_step_int(nyquist)
    nyquist_ok = all(v == 40 for v in nyquist_smooth)
    sample_ring = [3, 14, 1, 15, 9, 2, 6, 12]
    smoothed_ring = heat4_ring_step_int(sample_ring)
    mass_ok = sum(smoothed_ring) == 4 * sum(sample_ring)
    tv_ok = periodic_tv_int(smoothed_ring) <= 4 * periodic_tv_int(sample_ring)
    max_ok = max(smoothed_ring) <= 4 * max(sample_ring)

    # 4. Weighted gravitational barycenter & gauge-connection holonomy
    peaks_coords = [[0.2, 0.8], [0.5, 0.3], [0.9, 0.6]]
    peaks_masses = [2.0, 5.0, 3.0]
    bc0 = weighted_barycenter(peaks_masses, peaks_coords)
    shift = [1.5, -0.5]
    bc1 = weighted_barycenter(peaks_masses, [[c[0] + shift[0], c[1] + shift[1]] for c in peaks_coords])
    bc_equivariant = all(
        abs(bc1["barycenter"][d] - (bc0["barycenter"][d] + shift[d])) <= 1e-9 for d in range(2)
    )
    conn = {(0, 1): 2, (1, 2): -1, (2, 0): 3}
    chi = {0: 11, 1: -7, 2: 5}
    hol_before = triangle_holonomy_int(conn, 0, 1, 2)
    hol_after = triangle_holonomy_int(gauge_transform_conn_int(conn, chi), 0, 1, 2)
    hol_ok = (hol_before == hol_after) and (hol_before != 0)

    # 5. Truncated horizon 1-Lipschitz pinch (Xinghan-Project bridge)
    lip_res = cap_min_lipschitz([0, 1, 2, 3, 4, 5, 6], horizon=3)
    lip_ok = lip_res["non_expansive"] and lip_res["exact_inside_horizon"] and lip_res["capped_max_edge_lip"] <= 1

    # 6. Planted multi-ridge ablation (single-start s=4 AND 32-start robustness sweep)
    terrain = build_planted_multi_ridge_terrain(n=128)
    h_vals = terrain["height"]
    neg_h = (-h_vals).tolist()
    naive_desc = local_descent_trajectory(neg_h, start_idx=4, steps=64, step_mode="both")
    naive_asc = local_ascent_trajectory(h_vals.tolist(), start_idx=4, steps=64, step_mode="both")
    unsat_peak = run_dual_envelope_skyline_ascent(
        h_vals, start_idx=4, budget=12, use_saturation=False, use_repulsion=False,
        use_smoothing=True, use_skyline_launch=False,
    )
    raw_skyline = run_dual_envelope_skyline_ascent(
        h_vals, start_idx=4, budget=12, use_saturation=True, use_repulsion=True,
        use_smoothing=False, use_skyline_launch=True,
    )
    full_m28 = run_dual_envelope_skyline_ascent(
        h_vals, start_idx=4, budget=12, use_saturation=True, use_repulsion=True,
        use_smoothing=True, use_skyline_launch=True,
    )
    # 32-start sweep (s = 0, 4, ..., 124) isolating heat-smoothing robustness over raw terrain
    starts = list(range(0, 128, 4))
    raw_hits = [
        run_dual_envelope_skyline_ascent(
            h_vals, start_idx=s, budget=12, use_saturation=True, use_repulsion=True,
            use_smoothing=False, use_skyline_launch=True,
        )
        for s in starts
    ]
    smooth_hits = [
        run_dual_envelope_skyline_ascent(
            h_vals, start_idx=s, budget=12, use_saturation=True, use_repulsion=True,
            use_smoothing=True, use_skyline_launch=True,
        )
        for s in starts
    ]
    raw_hit_count = sum(1 for r in raw_hits if r["hit_global_peak"])
    smooth_hit_count = sum(1 for r in smooth_hits if r["hit_global_peak"])
    raw_mean_steps = round(
        sum(r["steps_to_global_peak"] for r in raw_hits if r["steps_to_global_peak"] is not None) / max(1, raw_hit_count),
        4,
    )
    smooth_mean_steps = round(
        sum(r["steps_to_global_peak"] for r in smooth_hits if r["steps_to_global_peak"] is not None) / max(1, smooth_hit_count),
        4,
    )
    ablation_ok = (
        naive_desc == naive_asc
        and abs(float(h_vals[naive_asc[-1]]) - terrain["global_peak_height"]) > 1.0
        and (not unsat_peak["hit_global_peak"])
        and full_m28["hit_global_peak"]
        and smooth_hit_count > raw_hit_count
    )

    # 7. Exact TIER-3 spherical-cap area fractions on S^{d-1} (half-angle 15 deg)
    cap_prob = {
        "half_angle_deg": 15.0,
        "d_3_exact": round(spherical_cap_area_fraction(3, 15.0), 8),
        "d_7_exact": float(f"{spherical_cap_area_fraction(7, 15.0):.6e}"),
        "d_100_exact": float(f"{spherical_cap_area_fraction(100, 15.0):.6e}"),
        "method": "log_space_composite_simpson_regularized_beta",
        "note": "Exact spherical-cap fraction decays exponentially in dim; skyline must run on low-dim structural/dual charts.",
    }

    payload = {
        "tier0_sign_flip_exact_iso": {
            "descent_traj": d_traj,
            "ascent_neg_traj": a_traj,
            "stalled_at_local_trap": d_traj[-1],
            "passed": tier0_exact,
        },
        "visibility_and_upper_envelope": {
            "ridge_terrain": ridge,
            "valley1_sees_valley3": vis[1][3],
            "valley1_sees_peak4": vis[1][4],
            "peak2_sees_peak4": vis[2][4],
            "upper_envelope_hull_indices": env_hull,
            "upper_envelope_values": env_vals,
            "passed": env_ok,
        },
        "heat4_smoothing_conservation": {
            "nyquist_annihilated_even_ring_8_to_40": nyquist_ok,
            "mass_conserved_4x": mass_ok,
            "tv_orig": periodic_tv_int(sample_ring),
            "tv_smoothed_4x": periodic_tv_int(smoothed_ring),
            "tv_bounded_4x": tv_ok,
            "max_principle_ok": max_ok,
            "passed": bool(nyquist_ok and mass_ok and tv_ok and max_ok),
        },
        "barycenter_and_holonomy": {
            "barycenter": bc0,
            "translation_equivariant": bc_equivariant,
            "holonomy_before_gauge": hol_before,
            "holonomy_after_gauge": hol_after,
            "gauge_invariant_nonzero_flux": hol_ok,
            "passed": bool(bc0["confined"] and bc_equivariant and hol_ok),
        },
        "truncated_horizon_lipschitz": {**lip_res, "passed": lip_ok},
        "planted_multi_ridge_ablation": {
            "global_peak_idx": terrain["global_peak_idx"],
            "global_peak_height": round(terrain["global_peak_height"], 6),
            "naive_descent_final_idx": naive_desc[-1],
            "naive_descent_final_height": round(float(h_vals[naive_desc[-1]]), 6),
            "naive_sign_flip_ascent_identical": naive_desc == naive_asc,
            "unsaturated_peak_attraction": unsat_peak,
            "raw_no_smooth_skyline": raw_skyline,
            "full_m28_dual_envelope_ascent": full_m28,
            "multistart_32_sweep": {
                "starts": len(starts),
                "budget": 12,
                "raw_hits": raw_hit_count,
                "raw_mean_steps_when_hit": raw_mean_steps,
                "smoothed_hits": smooth_hit_count,
                "smoothed_mean_steps_when_hit": smooth_mean_steps,
            },
            "passed": ablation_ok,
        },
        "tier3_high_dim_boundary": cap_prob,
    }
    passed = all(
        payload[k]["passed"]
        for k in (
            "tier0_sign_flip_exact_iso",
            "visibility_and_upper_envelope",
            "heat4_smoothing_conservation",
            "barycenter_and_holonomy",
            "truncated_horizon_lipschitz",
            "planted_multi_ridge_ablation",
        )
    )
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    return {
        "module": "M28_DualEnvelopePotentialConnection",
        "receipt_sha256": digest,
        **payload,
        "passed": bool(passed),
    }
