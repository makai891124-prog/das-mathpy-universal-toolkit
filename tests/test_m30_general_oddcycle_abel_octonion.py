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
        q8_units = (
            (1, 0, 0, 0), (-1, 0, 0, 0),
            (0, 1, 0, 0), (0, -1, 0, 0),
            (0, 0, 1, 0), (0, 0, -1, 0),
            (0, 0, 0, 1), (0, 0, 0, -1),
        )
        for v in q8_units:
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

    def test_r2_audit_regressions_m28_m30_and_orchestrator(self) -> None:
        from fractions import Fraction
        from unittest import mock

        from das_math_toolkit import agi_meta_orchestrator
        from das_math_toolkit.dual_envelope_potential_connection import weighted_barycenter
        from das_math_toolkit.m30_general_oddcycle_abel_octonion import _det4_int, mu_weight

        # Generator inputs must not be exhausted silently
        self.assertTrue(solve_odd_signed_cycle_dual(e for e in [(4, True), (3, False), (2, False)])["strong_duality_exact"])
        self.assertEqual(n_cell_weighted_cs(c for c in [(72, 8), (216, -4), (288, 2), (144, -1)])["exact_ratio_lhs_sq_over_sum_dm2"], "144/65")
        self.assertTrue(
            barycentric_hyperplane_check(
                (v for v in [(1, (x for x in [0, 0]), 10), (1, (x for x in [2, 0]), 10)]),
                normal=(a for a in [1, 0]),
                offset=12,
                p_coords=(c for c in [1, 0]),
                p_height=3,
            )["majorizes_all_verts"]
        )
        sc_gen = verify_abel_single_crossing_all_k(
            (d for d in [2, 2, 4, 6]),
            (d for d in [1, 3, 3, 4, 5]),
            6, 2, 3,
            test_ks=(k for k in (3, 4, 5)),
        )
        self.assertTrue(sc_gen["single_crossing_certified"])
        self.assertTrue(sc_gen["abel_identity_exact"])

        # Huge M must complete quickly via eff_M suffix-sum sweep and match direct mu_weight
        sc_huge_m = verify_abel_single_crossing_all_k([2, 2, 4, 6], [1, 3, 3, 4, 5], 10 ** 9, 2, 3, test_ks=(3, 4, 5))
        self.assertTrue(sc_huge_m["single_crossing_certified"])
        self.assertTrue(sc_huge_m["abel_identity_exact"])
        self.assertFalse(verify_abel_single_crossing_all_k([2, 2, 4, 6], [1, 3, 3, 4, 5], 100, 2, 10)["single_crossing_certified"])
        self.assertEqual(mu_weight((d for d in [2, 2, 4, 6]), (d for d in [1, 3, 3, 4, 5]), 3), 2)
        from das_math_toolkit.m30_general_oddcycle_abel_octonion import _tail_sums_up_to
        t_seq, u_seq = [2, 2, 4, 6], [1, 3, 3, 4, 5]
        tt, tu = _tail_sums_up_to(t_seq, 8), _tail_sums_up_to(u_seq, 8)
        for t in range(9):
            calc = (tt[t] - tu[t]) if t == 0 else 2 * (tt[t] - tu[t])
            self.assertEqual(calc, mu_weight(t_seq, u_seq, t))

        # Cayley-Dickson rejects bool/float/list elements
        with self.assertRaises(ValueError):
            q_mul((True, 0, 0, 0), (1, 0, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            o_mul((1.0, 0, 0, 0, 0, 0, 0, 0), o_basis(0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            o_conj([1, 0, 0, 0, 0, 0, 0, 0])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            o_norm((float("nan"), 0, 0, 0, 0, 0, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            s_mul((1,) * 15 + (False,), (1,) * 16)
        self.assertEqual(_det4_int([[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]), 1)
        self.assertEqual(_det4_int([[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, 4, 0], [0, 0, 0, 5]]), 120)

        # M28 numeric type hardening: accept numpy reals & Fraction, reject bool/np.bool_/complex/OverflowError
        self.assertAlmostEqual(spherical_cap_area_fraction(3, np.float32(30.0)), spherical_cap_area_fraction(3, 30.0), places=6)
        self.assertAlmostEqual(spherical_cap_area_fraction(3, Fraction(60, 1)), 0.25, places=12)
        self.assertGreater(spherical_cap_area_fraction(3, np.int64(15)), 0.0)
        with self.assertRaises(ValueError):
            spherical_cap_area_fraction(np.bool_(True), 15.0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            spherical_cap_area_fraction(3, np.bool_(True))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            spherical_cap_area_fraction(3, 1 + 0j)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0], start_idx=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0], budget=np.bool_(True))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_dual_envelope_skyline_ascent([1.0, 2.0], smooth_steps=True)  # type: ignore[arg-type]
        # Zero-mass extreme coordinate must not corrupt active barycenter scale
        wb_zm = weighted_barycenter([0.0, 1.0], [[-1e308, 0.0], [1e308, 2.0]])
        self.assertTrue(wb_zm["confined"])
        self.assertEqual(wb_zm["barycenter"], [1e308, 2.0])
        wb_frac = weighted_barycenter([Fraction(1, 2), Fraction(1, 2)], [[0, 2], [4, 6]])
        self.assertEqual(wb_frac["barycenter"], [2.0, 4.0])
        with self.assertRaises(ValueError):
            weighted_barycenter([1.0], [[10 ** 400]])

        # Orchestrator historical engine flags must reflect exact subsets, not alias all_29
        def _fail() -> dict:
            return {"passed": False}

        with mock.patch.object(agi_meta_orchestrator, "benchmark_m30_general_oddcycle_abel_octonion", _fail):
            res_m30 = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertFalse(res_m30["all_29_engines_passed"])
            self.assertTrue(res_m30["all_28_engines_passed"])
            self.assertTrue(res_m30["all_27_engines_passed"])
            self.assertTrue(res_m30["all_26_engines_passed"])
            self.assertTrue(res_m30["all_25_engines_passed"])
        with mock.patch.object(agi_meta_orchestrator, "benchmark_m29_multidim_nonabelian_envelope", _fail):
            res_m29 = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertFalse(res_m29["all_28_engines_passed"])
            self.assertTrue(res_m29["all_27_engines_passed"])
        with mock.patch.object(agi_meta_orchestrator, "benchmark_dual_envelope_potential_connection", _fail):
            res_m28 = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertFalse(res_m28["all_27_engines_passed"])
            self.assertTrue(res_m28["all_26_engines_passed"])
        with mock.patch.object(agi_meta_orchestrator, "benchmark_structural_morphism_mapper", _fail):
            res_morph = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertFalse(res_morph["all_26_engines_passed"])
            self.assertTrue(res_morph["all_25_engines_passed"])
        with mock.patch.object(agi_meta_orchestrator, "benchmark_arithmetic_invariant_lte_certifier", _fail):
            res_lte = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertFalse(res_lte["all_25_engines_passed"])
            self.assertTrue(res_lte["all_21_engines_passed"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
