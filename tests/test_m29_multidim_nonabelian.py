"""Unit and adversarial regression tests for M29 (v0.7.0) and Cycle 1 M28 edge fixes."""

from __future__ import annotations

import math
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.dual_envelope_potential_connection import (
    run_dual_envelope_skyline_ascent,
    spherical_cap_area_fraction,
)
from das_math_toolkit.m29_multidim_nonabelian_envelope import (
    affine_pair_noncomm_audit,
    canonical_vs_mechanical_gauge,
    discrete_abel_moment_analysis,
    int_or_rat_chord_excluded,
    q8_and_left_envelope_audit,
    qconj,
    qmul,
    qnorm,
    quat_left_matrix,
    run_m29_benchmarks,
    schur_min_energy_exact,
    signed_triangle_vertex_potential_check,
    speculative_drop_tv_bias,
    two_dim_triangle_exclusion,
)
from das_math_toolkit.structural_morphism_mapper import (
    CORE_MODULE_PROFILES,
    PROFILE_BY_ID,
)


class TestM28Cycle1Regressions(unittest.TestCase):
    def test_spherical_cap_rejects_nan_and_inf(self) -> None:
        for bad in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(ValueError):
                spherical_cap_area_fraction(7, bad)

    def test_skyline_ascent_handles_extreme_float64_range_without_overflow(self) -> None:
        res = run_dual_envelope_skyline_ascent([-1e308, 0.0, 1e308], use_smoothing=False)
        self.assertTrue(res["hit_global_peak"])
        self.assertTrue(math.isfinite(float(res["best_height"])))
        self.assertEqual(res["best_idx"], 2)


class TestM29MultiDimAndNonAbelian(unittest.TestCase):
    def test_int_negative_and_rat_half_slope_exclusion(self) -> None:
        neg = int_or_rat_chord_excluded(0, 2, 4, 10, 4, 2, -2, 10)
        self.assertTrue(neg["strictly_below_chord"])
        self.assertTrue(neg["endpoints_majorize"])
        self.assertTrue(neg["excluded_from_supporting_line"])

        rat = int_or_rat_chord_excluded(0, 2, 4, 0, 0, 2, Fraction(1, 2), 0)
        self.assertTrue(rat["excluded_from_supporting_line"])
        self.assertEqual(rat["chord_val_at_p"], "1")

        # Negative x domain (beyond M28's Nat-only domain)
        neg_dom = int_or_rat_chord_excluded(-5, -2, 1, 7, 0, -5, -2, -3)
        self.assertTrue(neg_dom["excluded_from_supporting_line"])

        with self.assertRaises(ValueError):
            int_or_rat_chord_excluded(2, 2, 4, 0, 0, 0, 0, 0)

    def test_two_dim_triangle_exclusion_and_collinear_rejection(self) -> None:
        res = two_dim_triangle_exclusion([(0, 0, 3), (3, 0, 3), (0, 3, 3)], (1, 1, 1), (0, 0, 3))
        self.assertTrue(res["in_simplex"])
        self.assertTrue(res["excluded_by_plane"])
        self.assertEqual(res["barycentric"], ["1/3", "1/3", "1/3"])

        # Outside simplex point must NOT be reported as excluded_by_plane
        out = two_dim_triangle_exclusion([(0, 0, 3), (3, 0, 3), (0, 3, 3)], (4, 4, 0), (0, 0, 3))
        self.assertFalse(out["in_simplex"])
        self.assertFalse(out["excluded_by_plane"])

        with self.assertRaises(ValueError):
            two_dim_triangle_exclusion([(0, 0, 1), (1, 1, 1), (2, 2, 1)], (1, 1, 0), (0, 0, 1))

    def test_q8_holonomy_euler_4sq_left_envelope_and_octonion_nonassoc(self) -> None:
        res = q8_and_left_envelope_audit()
        self.assertEqual(res["q8_fwd_loop"], [1, 0, 0, 0])
        self.assertEqual(res["q8_rev_loop"], [-1, 0, 0, 0])
        self.assertTrue(res["q8_order_separated"])
        self.assertTrue(res["euler_4sq_norm_mult_ok"])
        self.assertTrue(res["pure_gauge_conj_invariant_ok"])
        self.assertTrue(res["quat_left_gram_eq_norm_I4"])
        self.assertTrue(res["quat_left_ring_hom_ok"])
        self.assertTrue(res["octonion_left8_gram_eq_norm_I8"])
        self.assertFalse(res["raw_octonion_assoc_holds"])

        # Additional algebraic spot-check: conj(p*q) == conj(q)*conj(p)
        p, q = (3, -2, 5, -1), (-1, 4, 2, 7)
        self.assertEqual(qconj(qmul(p, q)), qmul(qconj(q), qconj(p)))
        self.assertEqual(qnorm(qmul(p, q)), qnorm(p) * qnorm(q))
        self.assertEqual(len(quat_left_matrix(p)), 4)

    def test_affine_pair_noncomm_schur_and_signed_triangle(self) -> None:
        aff = affine_pair_noncomm_audit()
        self.assertEqual(aff["ab"], [6, 11])
        self.assertEqual(aff["ba"], [6, 8])
        self.assertTrue(aff["order_separated"])
        self.assertTrue(aff["multiplicative_channel_commutes"])

        schur = schur_min_energy_exact([1, 2, 4], [1, 1, 1])
        self.assertTrue(schur["lb_holds"])
        self.assertEqual(schur["r27cube_sum_y"], "9")
        self.assertEqual(schur["r27cube_sum_y2"], "585/16")
        self.assertTrue(schur["r27cube_matches_144_65"])
        self.assertEqual(schur["r27cube_exact_144_over_65"], "144/65")
        self.assertEqual(schur["axis_swap_collapse_energy"], "0")
        with self.assertRaises(ValueError):
            schur_min_energy_exact([1, 0], [1, 1])

        tight = signed_triangle_vertex_potential_check((3, -1, 1), (1, 1, 1))
        self.assertTrue(tight["feasible"])
        self.assertTrue(tight["bound_holds"])
        self.assertTrue(tight["tight"])

        infeas = signed_triangle_vertex_potential_check((3, -1, -1), (1, 1, 1))
        self.assertFalse(infeas["feasible"])
        self.assertTrue(infeas["bound_holds"])
        with self.assertRaises(ValueError):
            signed_triangle_vertex_potential_check((0, 0, 0), (-1, 1, 1))

    def test_discrete_abel_moments_tv_bias_gauge_and_receipt(self) -> None:
        abel = discrete_abel_moment_analysis([0, 4, 5], [3, 4, 4], max_k=8)
        self.assertEqual(abel["mu_sum"], 0)
        self.assertTrue(abel["single_crossing_pos"])
        self.assertTrue(abel["abel_identities_all_exact"])
        self.assertTrue(abel["all_higher_moments_strictly_pos"])
        self.assertGreater(abel["moment_diffs_T_minus_U"]["k=3"], 0)

        bias = speculative_drop_tv_bias(3, 10)
        self.assertTrue(bias["exact_identity_holds"])
        self.assertTrue(bias["strictly_positive"])
        self.assertEqual(bias["tv_bias"], "21/100")
        with self.assertRaises(ValueError):
            speculative_drop_tv_bias(10, 10)

        gauge = canonical_vs_mechanical_gauge(7, 3, 11)
        self.assertTrue(gauge["mechanical_invariant"])
        self.assertTrue(gauge["canonical_shifted"])

        b1 = run_m29_benchmarks()
        b2 = run_m29_benchmarks()
        self.assertTrue(b1["passed"])
        self.assertEqual(b1["lean_theorems_literal_zero_axiom"], 16)
        self.assertEqual(b1["receipt_sha256"], b2["receipt_sha256"])

    def test_m29_registered_in_structural_morphism_mapper(self) -> None:
        self.assertIn("M29", PROFILE_BY_ID)
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 27)
        self.assertEqual(
            PROFILE_BY_ID["M29"].lean_module,
            "M29_MultiDimDualEnvelopeAndNonAbelianHolonomy",
        )

    def test_round1_adversarial_regressions_m28_and_m29(self) -> None:
        # spherical_cap_area_fraction hardening
        for bad_panels in (0, -4, 1, True):
            with self.assertRaises(ValueError):
                spherical_cap_area_fraction(5, 45.0, panels=bad_panels)
        for bad_dim in (1, 3.5, True):
            with self.assertRaises(ValueError):
                spherical_cap_area_fraction(bad_dim, 45.0)
        with self.assertRaises(ValueError):
            spherical_cap_area_fraction(3, True)
        self.assertLessEqual(spherical_cap_area_fraction(4, 179.9999, panels=2000), 1.0)
        self.assertLessEqual(spherical_cap_area_fraction(500, 179.99, panels=2), 1.0)
        # Tiny angle cancellation fix for dim=3
        theta = math.radians(1e-6)
        self.assertAlmostEqual(
            spherical_cap_area_fraction(3, 1e-6),
            math.sin(0.5 * theta) ** 2,
            delta=1e-20,
        )

        # run_dual_envelope_skyline_ascent hardening
        for bad_w in (float("nan"), float("inf"), -1.0):
            with self.assertRaises(ValueError):
                run_dual_envelope_skyline_ascent([1.0, 2.0], sat_weight=bad_w)
            with self.assertRaises(ValueError):
                run_dual_envelope_skyline_ascent([1.0, 2.0], barrier_weight=bad_w)
        # Overflow-safe median
        res_big = run_dual_envelope_skyline_ascent([1e308, 1e308, 1e308, 0.0], use_smoothing=False)
        self.assertTrue(res_big["hit_global_peak"])
        # Relative tolerance eliminates [1e-10, 0.0, 1e-9] false positive when stuck at idx 0
        res_tiny = run_dual_envelope_skyline_ascent(
            [1e-10, 0.0, 1e-9], start_idx=0, use_smoothing=False, use_skyline_launch=False
        )
        self.assertFalse(res_tiny["hit_global_peak"])

        # M29 vertex conflict, tau=None, and AxisSwap provenance
        with self.assertRaises(ValueError):
            two_dim_triangle_exclusion([(0, 0, 3), (3, 0, 3), (0, 3, 3)], (0, 0, 2), (0, 0, 3))
        non_sc = discrete_abel_moment_analysis([2, 4, 4], [2, 4, 4], max_k=6)
        self.assertFalse(non_sc["single_crossing_pos"])
        self.assertIsNone(non_sc["tau"])
        schur = schur_min_energy_exact([1, 2], [1, 1])
        self.assertIn("external_reference", schur["axis_swap_collapse_energy_provenance"])

    def test_cross_review_regressions_numpy_bool_and_linear_abel(self) -> None:
        import numpy as np

        # NumPy array support in Schur & discrete Abel
        schur_np = schur_min_energy_exact(np.array([1, 2]), np.array([1, 1]))
        self.assertTrue(schur_np["lb_holds"])
        abel_np = discrete_abel_moment_analysis(np.array([0, 4, 5]), np.array([3, 4, 4]), max_k=6)
        self.assertEqual(abel_np["mu_sum"], 0)
        self.assertTrue(abel_np["abel_identities_all_exact"])

        # Reject bool and float truncation
        with self.assertRaises(ValueError):
            discrete_abel_moment_analysis([True, False], [False, True])
        with self.assertRaises(ValueError):
            signed_triangle_vertex_potential_check((3.9, -1.9, 1.9), (1, 1, 1))
        with self.assertRaises(ValueError):
            speculative_drop_tv_bias(True, 2)
        with self.assertRaises(ValueError):
            int_or_rat_chord_excluded(0, 1, 2, 0, 0, 2, 0.5, 0)

        # Verify O(n log n + H) suffix-sum tail produces exact Abel identities on large horizon
        large = discrete_abel_moment_analysis([0, 4000, 5000], [3000, 4000, 4000], max_k=4)
        self.assertEqual(large["mu_sum"], 0)
        self.assertTrue(large["single_crossing_pos"])
        self.assertTrue(large["abel_identities_all_exact"])
        self.assertEqual(large["horizon"], 5000)
        asym = discrete_abel_moment_analysis([0, 20000], [10000, 10000], max_k=4)
        self.assertEqual(asym["mu_sum"], 200_000_000)
        self.assertTrue(asym["abel_identities_all_exact"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
