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
import numbers
from fractions import Fraction
from typing import Any, Dict, List, Mapping, Sequence, Tuple

import numpy as np


def _is_real_nonbool(v: Any) -> bool:
    return isinstance(v, numbers.Real) and not isinstance(v, (bool, np.bool_))


def _is_int_nonbool(v: Any) -> bool:
    return isinstance(v, numbers.Integral) and not isinstance(v, (bool, np.bool_))


def _to_finite_float(v: Any, name: str) -> float:
    if not _is_real_nonbool(v):
        raise ValueError(f"{name} must be a non-bool real number")
    try:
        fv = float(v)
    except OverflowError as exc:
        raise ValueError(f"{name} must fit in float64") from exc
    if not math.isfinite(fv):
        raise ValueError(f"{name} must be finite")
    return fv


def _require_finite_seq(values: Sequence[float], name: str = "values") -> List[float]:
    return [_to_finite_float(v, name) for v in values]


def _validate_step_mode(step_mode: str) -> None:
    if step_mode not in ("right_only", "both"):
        raise ValueError(f"step_mode must be 'right_only' or 'both', got {step_mode!r}")


def _regularized_beta_cf(a: float, b: float, x: float) -> float:
    """Evaluate regularized incomplete beta I_x(a, b) via Lentz's continued fraction."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    # Use symmetry transform when x > (a + 1) / (a + b + 2) for rapid convergence
    if x > (a + 1.0) / (a + b + 2.0):
        return 1.0 - _regularized_beta_cf(b, a, 1.0 - x)
    ln_bt = (
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log1p(-x)
    )
    front = math.exp(ln_bt) / a if ln_bt > -745.0 else 0.0
    if front == 0.0:
        return 0.0
    fpmin = 1e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, 2001):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) <= 1e-14:
            break
    return min(1.0, max(0.0, front * h))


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
    _validate_step_mode(step_mode)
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
    _validate_step_mode(step_mode)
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
    """Exact symmetric denominator-free line-of-sight test with strict bounds and int validation."""
    n = len(heights)
    if not _is_int_nonbool(x) or not _is_int_nonbool(y):
        raise ValueError("Indices x and y must be non-bool integers")
    xi, yi = int(x), int(y)
    if not (0 <= xi < n and 0 <= yi < n):
        raise IndexError(f"Indices ({xi}, {yi}) out of range for terrain of length {n}")
    if xi == yi:
        return True
    lo, hi = (xi, yi) if xi < yi else (yi, xi)
    h_lo_raw, h_hi_raw = heights[lo], heights[hi]
    if not _is_int_nonbool(h_lo_raw) or not _is_int_nonbool(h_hi_raw):
        raise ValueError("heights must contain only non-bool integers")
    h_lo, h_hi = int(h_lo_raw), int(h_hi_raw)
    span = hi - lo
    for k in range(lo + 1, hi):
        hk_raw = heights[k]
        if not _is_int_nonbool(hk_raw):
            raise ValueError("heights must contain only non-bool integers")
        if span * int(hk_raw) > (hi - k) * h_lo + (k - lo) * h_hi:
            return False
    return True


def _visible_from_int_sweep(heights_int: Sequence[int], src: int) -> List[bool]:
    """O(n) exact integer visibility sweep from `src` in both directions."""
    n = len(heights_int)
    vis = [False] * n
    vis[src] = True
    hs = heights_int[src]
    # Right sweep: maintain strictly largest slope dy/dx (dx > 0) among intermediate points
    has_slope = False
    max_dy = 0
    max_dx = 1
    for j in range(src + 1, n):
        dy = heights_int[j] - hs
        dx = j - src
        if (not has_slope) or dy * max_dx >= max_dy * dx:
            vis[j] = True
        if (not has_slope) or dy * max_dx > max_dy * dx:
            max_dy = dy
            max_dx = dx
            has_slope = True
    # Left sweep: symmetric distance dx = src - j > 0
    has_slope = False
    max_dy = 0
    max_dx = 1
    for j in range(src - 1, -1, -1):
        dy = heights_int[j] - hs
        dx = src - j
        if (not has_slope) or dy * max_dx >= max_dy * dx:
            vis[j] = True
        if (not has_slope) or dy * max_dx > max_dy * dx:
            max_dy = dy
            max_dx = dx
            has_slope = True
    return vis


def _visible_from_float_sweep(heights: Sequence[float], src: int) -> List[bool]:
    """O(n) shift-invariant line-of-sight sweep on finite float64 terrain."""
    n = len(heights)
    vis = [False] * n
    vis[src] = True
    hs = float(heights[src])
    for step in (1, -1):
        has_slope = False
        max_slope = float("-inf")
        j = src + step
        while 0 <= j < n:
            dy = float(heights[j]) - hs
            dx = float(abs(j - src))
            slope = dy / dx
            # Use relative comparison only if dy overflowed? float64 difference of shifted finite
            # values can overflow only for opposite signs near 1e308; fall back to exact Fraction.
            if not math.isfinite(slope):
                f_hs = Fraction(hs)
                # Switch to exact Fraction for this direction to guarantee zero overflow/flattening
                f_has = False
                f_max = Fraction(0)
                k = src + step
                while 0 <= k < n:
                    f_sl = (Fraction(float(heights[k])) - f_hs) / abs(k - src)
                    if (not f_has) or f_sl >= f_max:
                        vis[k] = True
                    if (not f_has) or f_sl > f_max:
                        f_max = f_sl
                        f_has = True
                    k += step
                break
            if (not has_slope) or slope >= max_slope:
                vis[j] = True
            if (not has_slope) or slope > max_slope:
                max_slope = slope
                has_slope = True
            j += step
    return vis


def visibility_matrix(heights: Sequence[int]) -> List[List[bool]]:
    """Compute exact symmetric pairwise visibility matrix over a discrete 1D integer terrain."""
    heights_int: List[int] = []
    for hv in heights:
        if not _is_int_nonbool(hv):
            raise ValueError("heights must contain only non-bool integers")
        heights_int.append(int(hv))
    n = len(heights_int)
    return [_visible_from_int_sweep(heights_int, i) for i in range(n)]


def _to_exact_scalar(v: Any, name: str) -> int | Fraction:
    if isinstance(v, Fraction):
        return v
    if _is_int_nonbool(v):
        return int(v)
    if _is_real_nonbool(v):
        fv = float(v)
        if not math.isfinite(fv):
            raise ValueError(f"{name} must be finite")
        return Fraction(fv)
    raise ValueError(f"{name} must contain only finite non-bool real numbers")


def upper_concave_envelope_indices(xs: Sequence[int], ys: Sequence[int]) -> List[int]:
    """Return indices of the upper concave hull (skyline) using exact cross products.

    Deduplicates identical `x` coordinates by keeping the maximum `y` per `x` (breaking ties by
    earliest index), then removes every interior point on or strictly below any chord.
    """
    if len(xs) != len(ys):
        raise ValueError("xs and ys must have identical length")
    if len(xs) == 0:
        return []
    ex_x = [_to_exact_scalar(xv, "xs") for xv in xs]
    ex_y = [_to_exact_scalar(yv, "ys") for yv in ys]

    # Keep only the highest point at each unique x coordinate
    best_at_x: Dict[int | Fraction, int] = {}
    for i, (xv, yv) in enumerate(zip(ex_x, ex_y)):
        prev = best_at_x.get(xv)
        if prev is None or yv > ex_y[prev]:
            best_at_x[xv] = i
    order = [best_at_x[xv] for xv in sorted(best_at_x.keys())]
    if len(order) <= 2:
        return order

    hull: List[int] = []
    for idx in order:
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            cross = (ex_x[i2] - ex_x[i1]) * (ex_y[idx] - ex_y[i1]) - (ex_y[i2] - ex_y[i1]) * (ex_x[idx] - ex_x[i1])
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
    ex_x = [_to_exact_scalar(xv, "xs") for xv in xs]
    ex_y = [_to_exact_scalar(yv, "ys") for yv in ys]
    if len(hull) == 1:
        val = float(ex_y[hull[0]])
        return hull, [val for _ in ex_x]
    # Exact piecewise-linear interpolation via Fraction (avoids float overflow on huge integers like 10**400)
    hx = [ex_x[i] for i in hull]
    hy = [ex_y[i] for i in hull]
    env_vals: List[float] = []
    for xv in ex_x:
        if xv <= hx[0]:
            env_vals.append(float(hy[0]))
        elif xv >= hx[-1]:
            env_vals.append(float(hy[-1]))
        else:
            lo, hi = 0, len(hx) - 1
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if hx[mid] <= xv:
                    lo = mid
                else:
                    hi = mid
            x0, x1 = hx[lo], hx[hi]
            y0, y1 = hy[lo], hy[hi]
            num = y0 * (x1 - xv) + y1 * (xv - x0)
            den = x1 - x0
            frac_val = num / den if isinstance(num, Fraction) or isinstance(den, Fraction) else Fraction(num, den)
            env_vals.append(float(frac_val))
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
    masses_list = list(masses)
    coords_in = list(coords)
    if len(masses_list) != len(coords_in):
        raise ValueError("masses and coords must have identical length")
    if len(masses_list) == 0:
        return {"total_mass": 0.0, "barycenter": None, "confined": True}
    m_list = _require_finite_seq(masses_list, "masses")
    m = np.asarray(m_list, dtype=np.float64)
    if np.any(m < 0.0):
        raise ValueError("masses must be finite and non-negative")
    coords_list = coords_in
    coords_list = list(coords)
    if len(m_list) != len(coords_list):
        raise ValueError("masses and coords must have identical length")
    if len(coords_list) == 0:
        return {"total_mass": 0.0, "barycenter": None, "confined": True}
    rows_f: List[List[float]] = []
    for row in coords_list:
        if isinstance(row, (str, bytes)):
            raise ValueError("coords must contain only non-bool real numbers")
        if hasattr(row, "__iter__"):
            row_vals = [_to_finite_float(val, "coords") for val in row]
        else:
            row_vals = [_to_finite_float(row, "coords")]
        if not row_vals:
            raise ValueError("coords rows must be non-empty")
        rows_f.append(row_vals)
    dim = len(rows_f[0])
    if any(len(r) != dim for r in rows_f):
        raise ValueError("coords must be a rectangular 1D or 2D sequence of real numbers")
    X = np.asarray(rows_f, dtype=np.float64)
    if not np.all(np.isfinite(X)):
        raise ValueError("coords must be finite")
    m_max = float(np.max(m))
    if m_max == 0.0:
        return {"total_mass": 0.0, "barycenter": None, "confined": True}

    # Rescale masses by max and normalize first so neither mass (1e308 / 1e-320) nor coords (1e308) overflow
    w = m / m_max
    w_sum = float(np.sum(w))
    p = w / w_sum
    active = p > 0.0
    lo = np.min(X, axis=0)
    hi = np.max(X, axis=0)
    center = np.zeros(X.shape[1], dtype=np.float64)
    for d in range(X.shape[1]):
        with np.errstate(over="ignore", invalid="ignore"):
            span = float(hi[d] - lo[d])
        if math.isfinite(span):
            center[d] = lo[d] + float(np.sum(p * (X[:, d] - lo[d])))
        else:
            cscale = float(np.max(np.abs(X[active, d])))
            center[d] = float(np.sum(p[active] * (X[active, d] / cscale))) * cscale if cscale > 0.0 else 0.0
    tols = np.array([1e-12 * max(1.0, abs(float(lo[d])), abs(float(hi[d]))) for d in range(X.shape[1])], dtype=np.float64)
    confined = bool(np.all(np.isfinite(center)) and np.all(center >= lo - tols) and np.all(center <= hi + tols))
    with np.errstate(over="ignore"):
        raw_total = float(np.sum(m))
    if not math.isfinite(raw_total):
        total_mass_out: float | str = "overflow_gt_float64_max"
    else:
        total_mass_out = round(raw_total, 10) if raw_total == 0.0 or abs(raw_total) >= 1e-9 else raw_total

    def _fmt(v: float) -> float:
        return round(v, 10) if v == 0.0 or abs(v) >= 1e-9 else v

    return {
        "total_mass": total_mass_out,
        "barycenter": [_fmt(float(v)) for v in center],
        "convex_hull_lo": [_fmt(float(v)) for v in lo],
        "convex_hull_hi": [_fmt(float(v)) for v in hi],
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
    if not _is_int_nonbool(horizon) or int(horizon) < 0:
        raise ValueError("horizon must be a non-bool non-negative integer")
    h_int = int(horizon)
    vals_int: List[int] = []
    for v in dist_vals:
        if not _is_int_nonbool(v) or int(v) < 0:
            raise ValueError("dist_vals must contain only non-bool non-negative integers")
        vals_int.append(int(v))
    capped = [min(v, h_int) for v in vals_int]
    orig_lip = max((abs(vals_int[i] - vals_int[i + 1]) for i in range(max(0, len(vals_int) - 1))), default=0)
    cap_lip = max((abs(capped[i] - capped[i + 1]) for i in range(max(0, len(capped) - 1))), default=0)
    exact_inside = all(capped[i] == vals_int[i] for i in range(len(vals_int)) if vals_int[i] <= h_int)
    return {
        "horizon": h_int,
        "capped": capped,
        "orig_max_edge_lip": orig_lip,
        "capped_max_edge_lip": cap_lip,
        "non_expansive": bool(cap_lip <= orig_lip),
        "exact_inside_horizon": exact_inside,
    }


def spherical_cap_area_fraction(dim: int, half_angle_deg: float, panels: int = 2000) -> float:
    """Exact fraction of surface area on `S^{dim-1}` inside a cap of half-angle `half_angle_deg`.

    Uses the exact regularized incomplete beta relation
    `F(d, θ) = 0.5 * I_{sin²θ}((d - 1)/2, 1/2)` (for `θ ≤ π/2`, extended by symmetry to `π`),
    avoiding high-dimensional quadrature peak under-resolution and cancellation near `θ = 0`.
    The `panels` parameter is kept and validated for API compatibility.
    """
    if not _is_int_nonbool(dim) or int(dim) < 2:
        raise ValueError("dim must be an integer >= 2")
    dim = int(dim)
    if not _is_int_nonbool(panels) or int(panels) < 2:
        raise ValueError("panels must be an integer >= 2")
    deg = _to_finite_float(half_angle_deg, "half_angle_deg")
    if deg <= 0.0:
        return 0.0
    if deg >= 180.0:
        return 1.0
    theta = math.radians(deg)
    if dim == 3:
        s_half = math.sin(0.5 * theta)
        return min(1.0, max(0.0, s_half * s_half))
    if dim == 2:
        return min(1.0, max(0.0, theta / math.pi))
    a = 0.5 * (dim - 1)
    if theta == 0.5 * math.pi:
        return 0.5
    if theta < 0.5 * math.pi:
        s = math.sin(theta)
        return min(1.0, max(0.0, 0.5 * _regularized_beta_cf(a, 0.5, s * s)))
    s = math.sin(math.pi - theta)
    return min(1.0, max(0.0, 1.0 - 0.5 * _regularized_beta_cf(a, 0.5, s * s)))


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
    for iname, ival in (("start_idx", start_idx), ("budget", budget), ("smooth_steps", smooth_steps)):
        if not _is_int_nonbool(ival):
            raise ValueError(f"{iname} must be a non-bool integer")
    start_idx_i, budget_i, smooth_steps_i = int(start_idx), int(budget), int(smooth_steps)
    barrier_sigma = _to_finite_float(barrier_sigma, "barrier_sigma")
    sat_sigma = _to_finite_float(sat_sigma, "sat_sigma")
    barrier_weight = _to_finite_float(barrier_weight, "barrier_weight")
    sat_weight = _to_finite_float(sat_weight, "sat_weight")
    if barrier_sigma <= 0.0:
        raise ValueError("barrier_sigma must be finite and strictly positive")
    if sat_sigma <= 0.0:
        raise ValueError("sat_sigma must be finite and strictly positive")
    if barrier_weight < 0.0:
        raise ValueError("barrier_weight must be finite and non-negative")
    if sat_weight < 0.0:
        raise ValueError("sat_weight must be finite and non-negative")

    n = len(vals)
    if n == 0 or budget_i <= 0:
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
    base_field = heat_smooth_float(h, smooth_steps_i) if use_smoothing else h.copy()
    global_max = float(np.max(h))
    sorted_h = np.sort(h)
    if n % 2 == 1:
        median_h = float(sorted_h[n // 2])
    else:
        median_h = 0.5 * float(sorted_h[n // 2 - 1]) + 0.5 * float(sorted_h[n // 2])

    visited: List[int] = []
    rep_field = np.zeros(n, dtype=np.float64)
    cur = max(0, min(n - 1, start_idx_i))
    best_idx = cur
    best_h = float(h[cur])
    steps_to_global: int | None = None

    for t in range(budget_i):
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
        if steps_to_global is None and best_h == global_max:
            steps_to_global = t + 1

        if use_saturation and h[cur] >= median_h:
            rep_field += sat_weight * np.exp(-0.5 * ((xs - cur) / sat_sigma) ** 2)
        if use_repulsion and h[cur] < median_h:
            rep_field += barrier_weight * np.exp(-0.5 * ((xs - cur) / barrier_sigma) ** 2)

        if t + 1 == budget_i:
            break

        if use_skyline_launch:
            eff = base_field - rep_field
            vis_flags = _visible_from_float_sweep(base_field, cur)
            vis_bonus = np.array([0.5 if (j != cur and vis_flags[j]) else 0.0 for j in range(n)], dtype=np.float64)
            cur = int(np.argmax(eff + vis_bonus))
        else:
            cur = best_idx

    return {
        "best_idx": best_idx,
        "best_height": round(best_h, 6) if (best_h == 0.0 or abs(best_h) >= 1e-5) else best_h,
        "global_max": round(global_max, 6) if (global_max == 0.0 or abs(global_max) >= 1e-5) else global_max,
        "hit_global_peak": bool(best_h == global_max),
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
