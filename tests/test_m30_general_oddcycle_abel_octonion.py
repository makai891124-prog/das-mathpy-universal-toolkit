"""Unit, adversarial, and regression tests for M30 v0.8.0 (Cycle 3)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.dual_envelope_potential_connection import (
    run_dual_envelope_skyline_ascent,
    spherical_cap_area_fraction,
)
from das_math_toolkit.m30_general_oddcycle_abel_octonion import (
    barycentric_hyperplane_check,
    benchmark_m30_general_oddcycle_abel_octonion,
    n_cell_weighted_cs,
    o_basis,
    o_conj,
    o_mul,
    o_norm,
    q_conj,
    q_mul,
    q_norm,
    s_mul,
    solve_odd_signed_cycle_dual,
    verify_abel_single_crossing_all_k,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES


class TestM30GeneralOddCycleAbelAndOctonion(unittest.TestCase):
    def test_m30_full_benchmark_deterministic_and_passes(self) -> None:
        r1 = benchmark_m30_general_oddcycle_abel_octonion()
        r2 = benchmark_m30_general_oddcycle_abel_octonion()
        self.assertTrue(r1["passed"])
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])

    def test_odd_cycle_strong_duality_lengths_and_validation(self) -> None:
        for edges in (
            [(5, True)],
            [(4, True), (3, False), (2, False)],
            [(1, True), (2, True), (3, True), (4, False), (5, False)],
            [(0, True), (2, False), (3, False), (1, False), (4, False), (2, False), (6, False)],
        ):
            res = solve_odd_signed_cycle_dual(edges)
            self.assertTrue(res["strong_duality_exact"])
            self.assertEqual(res["potentials"][0], res["weight_sum"])
            self.assertEqual(res["potentials"][-1], res["weight_sum"])
        with self.assertRaises(ValueError):
            solve_odd_signed_cycle_dual([(2, True), (3, True)])  # even parity
        with self.assertRaises(ValueError):
            solve_odd_signed_cycle_dual([(-1, True), (2, False)])  # negative weight
        with self.assertRaises(ValueError):
            solve_odd_signed_cycle_dual([(True, True)])  # bool weight

    def test_n_cell_weighted_cs_and_r27cube(self) -> None:
        r27 = n_cell_weighted_cs([(72, 8), (216, -4), (288, 2), (144, -1)])
        self.assertEqual(r27["sum_d"], 720)
        self.assertEqual(r27["sum_dm"], 144)
        self.assertEqual(r27["sum_dm2"], 9360)
        self.assertEqual(r27["exact_ratio_lhs_sq_over_sum_dm2"], "144/65")
        self.assertTrue(r27["holds"])
        with self.assertRaises(ValueError):
            n_cell_weighted_cs([(-1, 2)])

    def test_barycentric_3d_exclusion(self) -> None:
        res = barycentric_hyperplane_check(
            [(1, [0, 0, 0], 10), (1, [4, 0, 0], 14), (1, [0, 4, 0], 18), (1, [0, 0, 4], 14)],
            normal=[1, 2, 1],
            offset=12,
            p_coords=[1, 1, 1],
            p_height=3,
        )
        self.assertTrue(res["bary_ok"])
        self.assertTrue(res["occluded"])
        self.assertTrue(res["majorizes_all_verts"])
        self.assertTrue(res["strictly_excludes_p"])

    def test_abel_all_order_dichotomy_groups(self) -> None:
        for T, U, M, tau, t_star in (
            ([2, 2, 4, 6], [1, 3, 3, 4, 5], 6, 2, 3),
            ([1, 3, 3, 6, 7, 8], [4, 4, 6, 6, 8], 8, 3, 4),
            ([15, 15, 15, 21, 45, 45, 63, 63, 84], [1, 20, 35, 35, 35, 45, 45, 63, 63, 64], 84, 28, 29),
        ):
            sc = verify_abel_single_crossing_all_k(T, U, M, tau, t_star, test_ks=(3, 4, 5, 12))
            self.assertTrue(sc["plancherel_equal"])
            self.assertTrue(sc["mu_sum_zero"])
            self.assertTrue(sc["single_crossing_certified"])
            self.assertTrue(sc["abel_identity_exact"])
            self.assertTrue(sc["dominates_for_test_ks"])

    def test_octonion_gram_and_sedenion_zero_divisor(self) -> None:
        a = (2, -3, 1, 4, -5, 2, -1, 3)
        b = (-1, 5, -2, 1, 3, -4, 6, -2)
        self.assertEqual(o_conj(o_mul(a, b)), o_mul(o_conj(b), o_conj(a)))
        self.assertEqual(o_norm(o_conj(a)), o_norm(a))
        self.assertEqual(o_norm(o_mul(a, b)), o_norm(a) * o_norm(b))
        cols = [o_mul(a, o_basis(i)) for i in range(8)]
        for i in range(8):
            for j in range(8):
                expected = o_norm(a) if i == j else 0
                self.assertEqual(sum(x * y for x, y in zip(cols[i], cols[j])), expected)
        u = o_basis(1) + o_basis(2)
        v = o_basis(4) + (0, 0, 0, 0, 0, 0, 0, -1)
        self.assertEqual(sum(x * x for x in s_mul(u, v)), 0)

    def test_su2_overrelaxation_all_unit_q8(self) -> None:
        u = (5, -2, 3, 7)
        for v in ((1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, -1)):
            self.assertEqual(q_norm(v), 1)
            up = q_mul(q_mul(q_conj(v), q_conj(u)), q_conj(v))
            s = tuple(4 * c for c in v)
            self.assertEqual(q_norm(up), q_norm(u))
            self.assertEqual(q_mul(up, s)[0], q_mul(u, s)[0])

    def test_cycle2_minor_fixes_m28(self) -> None:
        # 10**400 must raise ValueError, not OverflowError
        with self.assertRaises(ValueError):
            spherical_cap_area_fraction(5, 10 ** 400)
        # bool sat_weight / barrier_weight / 10**400 must raise ValueError
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0, 3.0], sat_weight=True)
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0, 3.0], barrier_weight=np.bool_(True))
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0, 3.0], sat_weight=10 ** 400)
        # At least 28 profiles registered (M30 baseline; M31+ extend this registry)
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 28)
        self.assertIn("M30", {p.module_id for p in CORE_MODULE_PROFILES})

    def test_round1_adversarial_m30_and_m28_overflow(self) -> None:
        from das_math_toolkit.dual_envelope_potential_connection import weighted_barycenter
        from das_math_toolkit.m30_general_oddcycle_abel_octonion import mu_weight, w_pow

        # Negative tau/t_star wraparound must NOT certify single crossing
        bad_sc = verify_abel_single_crossing_all_k([2, 2], [1, 1], 2, -2, -1)
        self.assertFalse(bad_sc["single_crossing_certified"])
        with self.assertRaises(ValueError):
            verify_abel_single_crossing_all_k([2, 2], [1, 1], 2, 0, 1, test_ks=[])
        with self.assertRaises(ValueError):
            verify_abel_single_crossing_all_k([2, 2], [1, 1], 1, 0, 1)
        with self.assertRaises(ValueError):
            w_pow(-1, 1)
        with self.assertRaises(ValueError):
            mu_weight([3], [1], -1)

        # Barycentric guards: negative weight, dim mismatch, bool, NaN
        with self.assertRaises(ValueError):
            barycentric_hyperplane_check([(-1, [0], 100), (2, [1], 1)], [1], 0, [1], 0)
        with self.assertRaises(ValueError):
            barycentric_hyperplane_check([(1, [0, 0], 10)], [1], 0, [0], 0)
        with self.assertRaises(ValueError):
            barycentric_hyperplane_check([(True, [0], 10)], [1], 0, [0], 0)  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            barycentric_hyperplane_check([(1, [float("nan")], 10)], [1], 0, [0], 0)  # type: ignore[list-item]

        # Cayley-Dickson tuple lengths & basis bounds
        with self.assertRaises(ValueError):
            o_basis(99)
        with self.assertRaises(ValueError):
            o_basis(-1)
        with self.assertRaises(ValueError):
            q_mul((1, 0, 0, 0, 0), (1, 0, 0, 0))
        with self.assertRaises(ValueError):
            o_mul((1, 0), (1, 0))
        with self.assertRaises(ValueError):
            s_mul((1,) * 15, (1,) * 16)

        # weighted_barycenter intermediate matmul overflow fix
        wb = weighted_barycenter([1e308, 1e308], [[1e308, 0.0], [1e308, 0.0]])
        self.assertTrue(wb["confined"])
        self.assertEqual(wb["barycenter"][0], 1e308)


if __name__ == "__main__":
    unittest.main(verbosity=2)
