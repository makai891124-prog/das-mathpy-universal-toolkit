"""M16: PDE, Graph Laplacian Variational Calculus & Discrete Complex Harmonic Analysis Engine.

Operationalizes `M16_PDEHarmonicAnalysis.lean` (covering `mathpy` Disciplines 13 & 15:
Partial differential equations + Real & complex analysis — 32 families, 56 preprints):
- Verifies arbitrary-dimension Graph Laplacian Green's First Identity, self-adjointness,
  Dirichlet energy non-negativity, and exact mass conservation `sum_i (L u)_i == 0`;
- Simulates 2D discrete heat diffusion and certifies exact mass conservation + monotone L2/Dirichlet energy decay;
- Certifies the exact Ferrand-Duffin-Smirnov dual-grid discrete Cauchy-Riemann => harmonicity identity on Z^2!
"""

from __future__ import annotations

from typing import Any, Dict
import numpy as np


def verify_graph_laplacian_green(W: np.ndarray, u: np.ndarray, v: np.ndarray) -> Dict[str, Any]:
    """Verify Green's First Identity 2<u, Lv> == sum_{i,j} W_ij (u_i-u_j)(v_i-v_j) & mass conservation."""
    W = np.asarray(W, dtype=np.float64)
    u = np.asarray(u, dtype=np.float64)
    v = np.asarray(v, dtype=np.float64)
    if W.ndim != 2 or W.shape[0] != W.shape[1] or not np.allclose(W, W.T, atol=1e-12):
        raise ValueError("Graph weight matrix W must be 2D symmetric")
    if np.any(W < -1e-12):
        raise ValueError("Graph weights W must be non-negative")
    n = W.shape[0]
    if u.shape != (n,) or v.shape != (n,):
        raise ValueError("Incompatible vector shapes for graph Laplacian")
    L = np.diag(np.sum(W, axis=1)) - W
    lhs = 2.0 * float(u @ (L @ v))
    du = u[:, None] - u[None, :]
    dv = v[:, None] - v[None, :]
    rhs = float(np.sum(W * du * dv))
    green_err = abs(lhs - rhs)
    self_adj_err = abs(float(u @ (L @ v)) - float((L @ u) @ v))
    dirichlet_u = float(u @ (L @ u))
    mass_cons_err = abs(float(np.sum(L @ u)))
    return {
        "n_nodes": n,
        "greens_identity_err": green_err,
        "self_adjoint_err": self_adj_err,
        "dirichlet_energy_u": round(dirichlet_u, 6),
        "mass_conservation_err": mass_cons_err,
        "passed": bool(green_err < 1e-11 and self_adj_err < 1e-11 and dirichlet_u >= -1e-12 and mass_cons_err < 1e-12),
    }


def simulate_2d_heat_dissipation(grid_n: int = 16, steps: int = 40, alpha: float = 0.15, seed: int = 42) -> Dict[str, Any]:
    """Explicit 2D periodic heat equation u^{t+1} = u^t + alpha * Delta_5 u^t (CFL stable for alpha <= 0.25)."""
    if not (0.0 < alpha <= 0.25):
        raise ValueError("Explicit 2D 5-point heat step requires 0 < alpha <= 0.25 for CFL stability")
    rng = np.random.default_rng(seed)
    u = rng.normal(size=(grid_n, grid_n))
    init_mass = float(np.sum(u))
    energies = [float(np.sum(u * u))]
    for _ in range(steps):
        lap = (
            np.roll(u, 1, axis=0)
            + np.roll(u, -1, axis=0)
            + np.roll(u, 1, axis=1)
            + np.roll(u, -1, axis=1)
            - 4.0 * u
        )
        u = u + alpha * lap
        energies.append(float(np.sum(u * u)))
    final_mass = float(np.sum(u))
    monotone_decay = all(energies[k + 1] <= energies[k] + 1e-12 for k in range(steps))
    return {
        "grid": f"{grid_n}x{grid_n}",
        "steps": steps,
        "alpha": alpha,
        "mass_drift": abs(final_mass - init_mass),
        "initial_l2_energy": round(energies[0], 6),
        "final_l2_energy": round(energies[-1], 6),
        "energy_decay_ratio": round(energies[-1] / max(energies[0], 1e-12), 6),
        "monotone_l2_decay": monotone_decay,
        "passed": bool(abs(final_mass - init_mass) < 1e-11 and monotone_decay and energies[-1] < energies[0]),
    }


def verify_dual_grid_cauchy_riemann_harmonic(n: int = 8) -> Dict[str, Any]:
    """Verify exact dual-grid discrete Cauchy-Riemann => harmonicity on discrete holomorphic z^2 = (x+iy)^2."""
    # Exact dual-grid holomorphic pair: u(x,y) = x^2 - y^2, v(x,y) = 2*(x + 1/2)*(y + 1/2)
    # Check: u(x+1,y)-u(x,y) = 2x+1 = v(x,y)-v(x,y-1); u(x,y+1)-u(x,y) = -(2y+1) = -(v(x,y)-v(x-1,y))!
    u = lambda x, y: float(x * x - y * y)
    v = lambda x, y: float(2.0 * (x + 0.5) * (y + 0.5))
    max_cr1 = 0.0
    max_cr2 = 0.0
    max_lap_u = 0.0
    max_lap_v = 0.0
    for x in range(-n, n + 1):
        for y in range(-n, n + 1):
            max_cr1 = max(max_cr1, abs((u(x + 1, y) - u(x, y)) - (v(x, y) - v(x, y - 1))))
            max_cr2 = max(max_cr2, abs((u(x, y + 1) - u(x, y)) + (v(x, y) - v(x - 1, y))))
            max_lap_u = max(max_lap_u, abs(u(x + 1, y) + u(x - 1, y) + u(x, y + 1) + u(x, y - 1) - 4.0 * u(x, y)))
            max_lap_v = max(max_lap_v, abs(v(x + 1, y) + v(x - 1, y) + v(x, y + 1) + v(x, y - 1) - 4.0 * v(x, y)))
    return {
        "max_cr1_err": max_cr1,
        "max_cr2_err": max_cr2,
        "max_laplacian_u_err": max_lap_u,
        "max_laplacian_v_err": max_lap_v,
        "passed": bool(max(max_cr1, max_cr2, max_lap_u, max_lap_v) < 1e-12),
    }


def benchmark_pde_harmonic_engine(seed: int = 42) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    M = rng.uniform(0.0, 2.0, size=(12, 12))
    W = 0.5 * (M + M.T)
    np.fill_diagonal(W, 0.0)
    u, v = rng.normal(size=12), rng.normal(size=12)
    green = verify_graph_laplacian_green(W, u, v)
    heat = simulate_2d_heat_dissipation(16, 40, 0.15, seed)
    cr = verify_dual_grid_cauchy_riemann_harmonic(8)
    return {
        "graph_laplacian_12node": green,
        "heat_2d_16x16_dissipation": heat,
        "dual_grid_cauchy_riemann_z2": cr,
        "passed": bool(green["passed"] and heat["passed"] and cr["passed"]),
    }
