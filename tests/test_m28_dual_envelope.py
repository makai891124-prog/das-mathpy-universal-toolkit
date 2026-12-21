"""Dedicated unit and adversarial regression tests for M28 Dual-Envelope Potential-Connection."""

from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from das_math_toolkit.dual_envelope_potential_connection import (
    benchmark_dual_envelope_potential_connection,
    build_planted_multi_ridge_terrain,
    cap_min_lipschitz,
    gauge_transform_conn_int,
    heat4_ring_step_int,
    heat_smooth_float,
    is_unoccluded_int,
    local_ascent_trajectory,
    local_descent_trajectory,
    periodic_tv_int,
    run_dual_envelope_skyline_ascent,
    spherical_cap_area_fraction,
    triangle_holonomy_int,
    upper_concave_envelope_eval,
    upper_concave_envelope_indices,
    visibility_matrix,
    weighted_barycenter,
)


class TestM28DualEnvelopePotentialConnection(unittest.TestCase):
    def test_tier0_sign_flip_isomorphism_and_nan_rejection(self) -> None:
        terrains = [
            [4.0, 2.0, 5.0, 3.0, 1.0],
            [0.0, 0.0, 0.0, 0.0],
            [10.0, 3.0, 7.0, 2.0, 8.0, 1.0, 9.0, 0.0],
            [-5.0, -1.0, -6.0, -2.0, -10.0],
        ]
        for vals in terrains:
            neg = [-v for v in vals]
            for mode in ("right_only", "both"):
                for s in range(len(vals)):
                    self.assertEqual(
                        local_descent_trajectory(vals, s, steps=10, step_mode=mode),
                        local_ascent_trajectory(neg, s, steps=10, step_mode=mode),
                    )
        with self.assertRaises(ValueError):
            local_descent_trajectory([1.0, float("nan"), 2.0], 0, 2, step_mode="both")
        with self.assertRaises(ValueError):
            local_ascent_trajectory([1.0, float("inf"), 2.0], 0, 2)

    def test_visibility_bounds_and_upper_envelope_duplicate_x(self) -> None:
        hull = upper_concave_envelope_indices([0, 1, 2, 3, 4], [0, 1, 2, 3, 4])
        self.assertEqual(hull, [0, 4])
        # Duplicate x coordinates keep only the highest point
        self.assertEqual(upper_concave_envelope_indices([0, 0, 2], [0, 10, 0]), [1, 2])
        self.assertEqual(upper_concave_envelope_indices([3, 3, 3], [1, 5, 2]), [1])
        with self.assertRaises(ValueError):
            upper_concave_envelope_indices([0, 1], [0])
        with self.assertRaises(ValueError):
            upper_concave_envelope_indices([0, float("nan")], [0, 1])

        ridge = [1, 0, 5, 1, 6]
        vis = visibility_matrix(ridge)
        self.assertFalse(vis[1][3])
        self.assertFalse(vis[1][4])
        self.assertTrue(vis[2][4])
        self.assertTrue(is_unoccluded_int(ridge, 4, 2))
        with self.assertRaises(IndexError):
            is_unoccluded_int(ridge, -1, 2)
        with self.assertRaises(IndexError):
            is_unoccluded_int([], 0, 0)
        with self.assertRaises(IndexError):
            is_unoccluded_int(ridge, 10, 10)
        hull_r, vals_r = upper_concave_envelope_eval([0, 1, 2, 3, 4], ridge)
        self.assertNotIn(1, hull_r)
        self.assertNotIn(3, hull_r)
        for y_true, y_env in zip(ridge, vals_r):
            self.assertGreaterEqual(y_env + 1e-12, float(y_true))

    def test_heat4_smoothing_conservation_nyquist_even_vs_odd_and_tv(self) -> None:
        rng = np.random.default_rng(12345)
        for n in (1, 2, 3, 8, 17, 64):
            arr = rng.integers(0, 100, size=n).tolist()
            sm = heat4_ring_step_int(arr)
            self.assertEqual(sum(sm), 4 * sum(arr))
            self.assertLessEqual(periodic_tv_int(sm), 4 * periodic_tv_int(arr))
            self.assertLessEqual(max(sm), 4 * max(arr))
        # Exact single-step Nyquist annihilation on even rings
        alt_even = [50 + 23 if i % 2 == 0 else 50 - 23 for i in range(12)]
        self.assertEqual(heat4_ring_step_int(alt_even), [200] * 12)
        # Odd ring retains boundary mismatch (honest scope check)
        alt_odd = [10 + 7 if i % 2 == 0 else 10 - 7 for i in range(7)]
        self.assertGreater(periodic_tv_int(heat4_ring_step_int(alt_odd)), 0)
        self.assertEqual(heat4_ring_step_int([]), [])
        self.assertEqual(periodic_tv_int([]), 0)
        self.assertEqual(heat_smooth_float([5.0], 10).tolist(), [5.0])

    def test_barycenter_overflow_subnormal_and_holonomy(self) -> None:
        self.assertIsNone(weighted_barycenter([], [])["barycenter"])
        self.assertIsNone(weighted_barycenter([0.0, 0.0], [[1.0, 2.0], [3.0, 4.0]])["barycenter"])
        # Overflow-safe (1e308) and subnormal-safe (1e-320) barycenter
        bc_big = weighted_barycenter([1e308, 1e308], [[1.0, 2.0], [3.0, 4.0]])
        self.assertTrue(bc_big["confined"])
        self.assertEqual(bc_big["barycenter"], [2.0, 3.0])
        bc_tiny = weighted_barycenter([1e-320, 1e-320], [[1.0, 2.0], [3.0, 4.0]])
        self.assertTrue(bc_tiny["confined"])
        self.assertEqual(bc_tiny["barycenter"], [2.0, 3.0])
        with self.assertRaises(ValueError):
            weighted_barycenter([-1.0, 2.0], [[0.0], [1.0]])
        # Holonomy: flat scalar vs twisted
        V = {0: 3, 1: -5, 2: 17}
        flat_conn = {(i, j): V[j] - V[i] for i in range(3) for j in range(3)}
        self.assertEqual(triangle_holonomy_int(flat_conn, 0, 1, 2), 0)
        twisted = {(0, 1): 4, (1, 2): -9, (2, 0): 12}
        chi = {0: -31, 1: 42, 2: 7}
        self.assertEqual(
            triangle_holonomy_int(twisted, 0, 1, 2),
            triangle_holonomy_int(gauge_transform_conn_int(twisted, chi), 0, 1, 2),
        )
        self.assertEqual(triangle_holonomy_int(twisted, 0, 1, 2), 7)

    def test_exact_spherical_cap_and_ascent_edge_cases(self) -> None:
        self.assertAlmostEqual(spherical_cap_area_fraction(3, 15.0), 0.5 * (1.0 - math.cos(math.radians(15.0))), places=12)
        self.assertAlmostEqual(spherical_cap_area_fraction(7, 15.0), 4.819707e-5, places=9)
        c100 = spherical_cap_area_fraction(100, 15.0)
        self.assertGreater(c100, 3.15e-60)
        self.assertLess(c100, 3.22e-60)
        # Edge cases on skyline ascent
        self.assertEqual(run_dual_envelope_skyline_ascent([])["distinct_peaks_visited"], 0)
        self.assertEqual(run_dual_envelope_skyline_ascent([5.0], start_idx=0, budget=3)["best_idx"], 0)
        self.assertIsNone(run_dual_envelope_skyline_ascent([1.0, 5.0], start_idx=1, budget=0)["best_idx"])
        self.assertFalse(run_dual_envelope_skyline_ascent([1.0, 5.0], start_idx=1, budget=0)["hit_global_peak"])
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0, 3.0], sat_sigma=0.0)
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, float("nan"), 3.0])
        with self.assertRaises(ValueError):
            cap_min_lipschitz([0, 1, 2], horizon=-1)
        # Huge magnitude normalized safely without int overflow
        res_huge = run_dual_envelope_skyline_ascent([1e30, 5e30, 2e30, 9e30], start_idx=0, budget=4)
        self.assertTrue(res_huge["hit_global_peak"])

    def test_planted_multistart_ablation_and_determinism(self) -> None:
        terrain = build_planted_multi_ridge_terrain(n=128)
        full = run_dual_envelope_skyline_ascent(terrain["height"], start_idx=4, budget=12)
        unsat = run_dual_envelope_skyline_ascent(
            terrain["height"], start_idx=4, budget=12,
            use_saturation=False, use_repulsion=False, use_skyline_launch=False,
        )
        self.assertTrue(full["hit_global_peak"])
        self.assertFalse(unsat["hit_global_peak"])
        b1 = benchmark_dual_envelope_potential_connection()
        b2 = benchmark_dual_envelope_potential_connection()
        self.assertTrue(b1["passed"])
        self.assertEqual(b1["receipt_sha256"], b2["receipt_sha256"])
        ms = b1["planted_multi_ridge_ablation"]["multistart_32_sweep"]
        self.assertGreater(ms["smoothed_hits"], ms["raw_hits"])

    def test_cross_review_regressions_numpy_overflow_tol_and_cap(self) -> None:
        # NumPy emptiness checks (np.array([0]) must not be treated as empty; multi-element must not crash)
        self.assertEqual(upper_concave_envelope_indices(np.array([0]), np.array([5])), [0])
        self.assertEqual(upper_concave_envelope_indices(np.array([0, 1, 2]), np.array([0, 0, 2])), [0, 2])
        with self.assertRaises(ValueError):
            upper_concave_envelope_indices(
                [np.float32(0), np.float32(1), np.float32(2)],
                [np.float32(0), np.float32("nan"), np.float32(1)],
            )
        # Extreme float coordinates in upper concave envelope must not NaN out cross products
        self.assertEqual(upper_concave_envelope_indices([0.0, 1.0, 2.0], [1e308, -1e308, -1e308]), [0, 2])
        self.assertEqual(upper_concave_envelope_indices([0.0, 1.0, 2.0], [-1e308, 0.0, 1e308]), [0, 2])
        # Huge integer hull works exactly; eval raises explicit OverflowError beyond float64 range
        self.assertEqual(upper_concave_envelope_indices([0, 1, 2], [0, 10**400, 0]), [0, 1, 2])
        with self.assertRaises(OverflowError):
            upper_concave_envelope_eval([0, 1, 2], [0, 10**400, 0])

        # Barycenter NumPy array support, coordinate overflow safety, bool/ndim/zero-mass-NaN validation
        bc_np = weighted_barycenter(np.array([1.0, 3.0]), np.array([[0.0], [4.0]]))
        self.assertEqual(bc_np["barycenter"], [3.0])
        bc_coord_big = weighted_barycenter([1.0, 1.0], [[1e308], [1e308]])
        self.assertTrue(bc_coord_big["confined"])
        self.assertEqual(bc_coord_big["barycenter"], [1e308])
        with self.assertRaises(ValueError):
            weighted_barycenter([0.0], [[float("nan")]])
        with self.assertRaises(ValueError):
            weighted_barycenter([True, False], [[1.0], [2.0]])
        with self.assertRaises(ValueError):
            weighted_barycenter([1.0, 1.0], [[[1.0]], [[2.0]]])

        # Invalid step_mode, float visibility truncation, negative/bool cap_min_lipschitz
        with self.assertRaises(ValueError):
            local_descent_trajectory([5.0, 3.0, 4.0], 1, 2, step_mode="left_only")
        with self.assertRaises(ValueError):
            local_ascent_trajectory([5.0, 3.0, 4.0], 1, 2, step_mode="invalid")
        with self.assertRaises(ValueError):
            is_unoccluded_int([0, 1.9, 2.0], 0, 2)
        with self.assertRaises(ValueError):
            cap_min_lipschitz([-10, 5], 3)
        with self.assertRaises(ValueError):
            cap_min_lipschitz([0, 1], True)

        # Spherical cap exact regularized incomplete beta handles huge dim & extreme finite angle
        self.assertAlmostEqual(spherical_cap_area_fraction(100_000_000, 90.0), 0.5, places=12)
        self.assertEqual(spherical_cap_area_fraction(4, 1e308), 1.0)
        self.assertAlmostEqual(spherical_cap_area_fraction(2, 45.0), 0.25, places=12)

        # Exact global peak equality (no 1e13 or 1e-13 tolerance false-positive)
        r_hi = run_dual_envelope_skyline_ascent(
            [1e13, 0.0, 1e13 + 500.0], start_idx=0, budget=1, use_smoothing=False, use_skyline_launch=False
        )
        self.assertFalse(r_hi["hit_global_peak"])
        self.assertIsNone(r_hi["steps_to_global_peak"])
        r_lo = run_dual_envelope_skyline_ascent(
            [0.0, 1e-13, 0.0, 5e-13], start_idx=0, budget=2, use_smoothing=False, use_skyline_launch=False
        )
        self.assertFalse(r_lo["hit_global_peak"])
        # Shift-invariant visibility sweep must NOT flatten [1e13+1, 1e13, 1e13+5, 1e13+1, 1e13+6]
        r_shift = run_dual_envelope_skyline_ascent(
            [1e13 + 1.0, 1e13 + 0.0, 1e13 + 5.0, 1e13 + 1.0, 1e13 + 6.0],
            start_idx=1,
            budget=2,
            use_smoothing=False,
        )
        self.assertTrue(r_shift["hit_global_peak"])


if __name__ == "__main__":
    unittest.main()
