"""M02: Quantitative Z₂ Coboundary Expander & Ramanujan Spectral Expander Engine.

Operationalizes `M02_CoboundaryExpanderSheaf.lean` (fusing `mathpy` Families 133, 177, 178 + TCOP):
- Computes exact Z₂ simplicial coboundary expansion `h_1 = min_{ω ∉ Im d₀} |d₁ ω| / dist(ω, Im d₀)`
  on `K_n` (verifying `K_4` exact unnormalized expansion constant = `2.0`, every inconsistent 1-cochain triggers ≥ 2 triangles);
- Constructs & certifies **Ramanujan spectral expanders** (`λ_2 ≤ 2 √(d - 1)`) for sparse multi-agent
  verification / MoE communication graphs (Family 178).
"""

from __future__ import annotations

import itertools
import math
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np


def compute_kn_coboundary_expansion(n_vertices: int = 4) -> Dict[str, Any]:
    """Compute exact Z₂ 1-coboundary expansion on complete 2-skeleton K_n (exact enumeration for n ≤ 5)."""
    if n_vertices < 3 or n_vertices > 5:
        raise ValueError("Exact enumeration supports n_vertices in 3..5")
    edges = list(itertools.combinations(range(n_vertices), 2))
    edge_idx = {e: i for i, e in enumerate(edges)}
    triangles = list(itertools.combinations(range(n_vertices), 3))
    m_e = len(edges)

    # Generate Im(d0) (exact coboundaries)
    im_d0 = set()
    for mask in range(1 << n_vertices):
        w = 0
        for idx, (u, v) in enumerate(edges):
            if ((mask >> u) & 1) ^ ((mask >> v) & 1):
                w |= (1 << idx)
        im_d0.add(w)
    im_d0_list = sorted(im_d0)

    min_ratio = float("inf")
    min_nonzero_curv = len(triangles)
    inconsistent_count = 0

    for w in range(1 << m_e):
        if w in im_d0:
            continue
        inconsistent_count += 1
        # Compute Hamming weight of d1(w) over all triangles
        curv = 0
        for (a, b, c) in triangles:
            val = ((w >> edge_idx[(a, b)]) & 1) ^ ((w >> edge_idx[(b, c)]) & 1) ^ ((w >> edge_idx[(a, c)]) & 1)
            curv += val
        min_nonzero_curv = min(min_nonzero_curv, curv)
        dist = min((w ^ g).bit_count() for g in im_d0_list)
        ratio = curv / float(dist)
        if ratio < min_ratio:
            min_ratio = ratio

    return {
        "complex": f"K_{n_vertices}",
        "vertices": n_vertices,
        "edges": m_e,
        "triangles": len(triangles),
        "exact_coboundaries": len(im_d0),
        "inconsistent_1cochains": inconsistent_count,
        "min_triangle_violations_on_inconsistent": int(min_nonzero_curv),
        "coboundary_expansion_constant_h1": round(min_ratio, 6),
        "passed": (min_nonzero_curv >= (n_vertices - 2) and min_ratio >= 1.0),
    }


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def build_paley_or_cayley_expander(p: int = 13) -> Dict[str, Any]:
    """Build a deterministic non-bipartite Paley Ramanujan graph on prime p ≡ 1 (mod 4) and certify λ_2 ≤ 2√(d-1)."""
    if (not _is_prime(p)) or p % 4 != 1:
        raise ValueError("Paley graph requires prime p ≡ 1 (mod 4)")
    qr = {(x * x) % p for x in range(1, p)}
    A = np.zeros((p, p), dtype=np.float64)
    for i in range(p):
        for j in range(p):
            if i != j and ((i - j) % p) in qr:
                A[i, j] = 1.0
    d = int(round(float(A[0].sum())))
    evals = np.sort(np.linalg.eigvalsh(A))
    # Exclude trivial eigenvalue +d
    nontrivial = evals[:-1]
    lambda_max_nontrivial = float(np.max(np.abs(nontrivial)))
    ramanujan_bound = 2.0 * math.sqrt(max(d - 1, 0))
    is_nonbipartite = bool(abs(evals[0] + d) > 1e-6)
    is_ramanujan = bool(lambda_max_nontrivial <= ramanujan_bound + 1e-9)
    return {
        "graph": f"Paley({p})",
        "vertices": p,
        "degree_d": d,
        "lambda_nontrivial_max": round(lambda_max_nontrivial, 6),
        "ramanujan_bound_2sqrt_dm1": round(ramanujan_bound, 6),
        "spectral_gap": round(d - lambda_max_nontrivial, 6),
        "is_nonbipartite": is_nonbipartite,
        "is_ramanujan": is_ramanujan,
        "passed": (is_nonbipartite and is_ramanujan),
    }
