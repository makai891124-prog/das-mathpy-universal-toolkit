"""Unit & regression tests for M34 (v0.12.0 — Cycle 7 / Phase 16)."""

from __future__ import annotations

import json
from pathlib import Path
from unittest.mock import patch
import subprocess
import sys
import unittest

from das_math_toolkit import agi_meta_orchestrator
from das_math_toolkit import m34_thorp8_mahler_dual_mathpy_q6to15 as m34_mod

ROOT = Path(__file__).resolve().parent.parent

from das_math_toolkit.m29_multidim_nonabelian_envelope import benchmark_m29_multidim_nonabelian_envelope
from das_math_toolkit.m30_general_oddcycle_abel_octonion import benchmark_m30_general_oddcycle_abel_octonion
from das_math_toolkit.m31_noncomm_delta_moufang_bloch_budget import benchmark_m31_noncomm_delta_moufang_bloch_budget
from das_math_toolkit.m32_oct_left_alt_mat3_markov_spec_29repo import benchmark_m32_oct_left_alt_mat3_markov_spec_29repo
from das_math_toolkit.m33_oct_moufang_matn_mathpy_top4_real_abel import benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel
from das_math_toolkit.m34_thorp8_mahler_dual_mathpy_q6to15 import (
    benchmark_m34_thorp8_mahler_dual_mathpy_q6to15,
    check_alpha2_coloring_bound,
    thorp8_inv,
    thorp8_step,
    verify_fsg_abel_quarter_int,
    verify_mahler_cross_polytope_duality,
    verify_mahler_scaling_and_supermult,
    verify_mathpy_113_vdw_and_matchings,
    verify_mathpy_134_monoids,
    verify_mathpy_157_hadwiger_alpha2,
    verify_mathpy_266_f6_eisenstein_mub,
    verify_mathpy_281_sk_qaoa_k4,
    verify_noflush_lazy_root_dominance,
    verify_thorp_2powr_marginal,
    verify_thorp_8card_step_bijection,
    verify_vec_n_iterated_contraction,
)
from das_math_toolkit.dual_envelope_potential_connection import benchmark_dual_envelope_potential_connection
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID


class TestM34Thorp8MahlerDualMathpyQ6To15(unittest.TestCase):
    def test_thorp_2powr_and_8card_exact(self) -> None:
        r = verify_thorp_2powr_marginal(5)
        self.assertTrue(r["passed"])
        r8 = verify_thorp_8card_step_bijection()
        self.assertEqual(r8["marginal_cell_count"], 512)
        self.assertEqual(r8["total_schedules"], 4096)
        self.assertEqual(r8["eight_factorial"], 40320)
        with self.assertRaises(ValueError):
            thorp8_step((True, False, False, False), True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            thorp8_inv((1, False, False, False), 0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_thorp_2powr_marginal(99)

    def test_mahler_duality_and_supermult(self) -> None:
        d = verify_mahler_cross_polytope_duality(15)
        self.assertEqual(d["samples"]["n1"]["cube_cross"], "4")
        self.assertEqual(d["samples"]["n1"]["simplex"], "4")
        self.assertTrue(verify_mahler_scaling_and_supermult(8, 8)["passed"])
        with self.assertRaises(ValueError):
            verify_mahler_cross_polytope_duality(True)  # type: ignore[arg-type]

    def test_mathpy_q6to15_finite_cores(self) -> None:
        self.assertTrue(verify_mathpy_134_monoids()["passed"])
        m113 = verify_mathpy_113_vdw_and_matchings(25)
        self.assertEqual((m113["k4_matchings"], m113["c4_matchings"], m113["k3_matchings"]), (3, 2, 0))
        m157 = verify_mathpy_157_hadwiger_alpha2()
        self.assertEqual((m157["c5_alpha"], m157["c5_proper_2colorings"], m157["c5_chi"]), (2, 0, 3))
        with self.assertRaises(ValueError):
            check_alpha2_coloring_bound([0, 0, 0], 1)
        m266 = verify_mathpy_266_f6_eisenstein_mub(20)
        self.assertEqual(m266["d6_mub_ceiling"], 7)
        m281 = verify_mathpy_281_sk_qaoa_k4()
        self.assertEqual(m281["k4_histogram"], {"-2": 6, "0": 8, "6": 2})

    def test_fsg_quarter_int_vec_n_tstep_and_noflush_guards(self) -> None:
        self.assertEqual(verify_fsg_abel_quarter_int(60)["zero_at_m"], 8)
        self.assertTrue(verify_vec_n_iterated_contraction([1000, 500, 250], 1, 2)["strict_decay"])
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([100, 101], 1, 2)
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([100], 3, 2)
        nf = verify_noflush_lazy_root_dominance([(1024, 2, 5), (512, 0, 3)], 6)
        self.assertEqual(nf["strict_gap_steps"], [0, 1])
        with self.assertRaises(ValueError):
            verify_noflush_lazy_root_dominance([(10, 0, 1)] * 600, 5)
        with self.assertRaises(ValueError):
            verify_noflush_lazy_root_dominance([(True, 0, 1)], 2)  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            verify_noflush_lazy_root_dominance([(10, 4, 2)], 5)

    def test_m34_receipt_determinism_mapper_and_m28_to_m33_preservation(self) -> None:
        r1 = benchmark_m34_thorp8_mahler_dual_mathpy_q6to15()
        r2 = benchmark_m34_thorp8_mahler_dual_mathpy_q6to15()
        self.assertTrue(r1["all_passed"])
        self.assertEqual(r1["checks_count"], 12)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 32)
        self.assertIn("M34", PROFILE_BY_ID)
        self.assertEqual(PROFILE_BY_ID["M34"].lean_module, "M34_Thorp8MahlerDualAndMathpyQ6To15Core")
        self.assertEqual(
            benchmark_dual_envelope_potential_connection()["receipt_sha256"],
            "1e6eacf09b8319d1c166b3c63e604324ac92e1f5de9c5b5347756d10c3e3eb11",
        )
        self.assertEqual(
            benchmark_m29_multidim_nonabelian_envelope()["receipt_sha256"],
            "c01166e19bf268ee081a730f5caf9ecbf12d70e13dfcacd84fa47b3df0a569b8",
        )
        self.assertEqual(
            benchmark_m30_general_oddcycle_abel_octonion()["receipt_sha256"],
            "b29426f4c1731429c63fa6c30c82263275c5b896ae8988070be4243f5585674e",
        )
        self.assertEqual(
            benchmark_m31_noncomm_delta_moufang_bloch_budget()["receipt_sha256"],
            "4af612934043fc079f390e664f04fbf0787414f00b71b1edfb63afa1400df09f",
        )
        self.assertEqual(
            benchmark_m32_oct_left_alt_mat3_markov_spec_29repo()["receipt_sha256"],
            "d7d903e8b2daa35a951ffc9b546c8e5dccce4cb5858a66b87dc249096a694c27",
        )
        self.assertEqual(
            benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel()["receipt_sha256"],
            "e20843333af52a902257949e4e0cba2a9e6c5ed72a090cdc57899062d52df04b",
        )
        # Live parity vs archived m34_benchmarks.json & v0.12.0 composite module
        arch_m34 = json.loads((ROOT / "results" / "m34_benchmarks.json").read_text(encoding="utf-8"))
        self.assertEqual(r1, arch_m34)
        arch_v0120 = json.loads((ROOT / "results" / "universal_toolkit_v0120_benchmarks.json").read_text(encoding="utf-8"))
        self.assertEqual(r1, arch_v0120["modules"]["M34_thorp8_mahler_dual_mathpy_q6to15"])

    def test_w7_opt_safety_dos_caps_adversarial_types_and_fail_mock(self) -> None:
        import numpy as np

        class SneakyInt(int):
            pass

        class SneakyList(list):
            pass

        class SneakyTuple(tuple):
            pass

        # Must fail (NOT silently pass) under python -O if an invariant helper is broken
        code = (
            "from unittest.mock import patch\n"
            "import das_math_toolkit.m34_thorp8_mahler_dual_mathpy_q6to15 as m\n"
            "with patch.object(m, '_e_mul', return_value=(0, 0)):\n"
            "    try:\n"
            "        m.verify_mathpy_266_f6_eisenstein_mub(6)\n"
            "        raise SystemExit(2)\n"
            "    except AssertionError:\n"
            "        pass\n"
        )
        proc = subprocess.run([sys.executable, "-B", "-O", "-c", code], cwd=str(ROOT), capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, msg=f"-O bypass detected: rc={proc.returncode} stdout={proc.stdout} stderr={proc.stderr}")

        # Bigint DoS magnitude caps
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([10**5000, 0], 1, 2)
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([10, 5], 10**5000, 2 * 10**5000)
        with self.assertRaises(ValueError):
            verify_noflush_lazy_root_dominance([(10**5000, 0, 1)], 2)
        with self.assertRaises(ValueError):
            verify_noflush_lazy_root_dominance([(10, 10**7, 10**7)], 2)
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([100], 1, 0)
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([-1], 1, 2)
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([], 1, 2)
        with self.assertRaises(ValueError):
            verify_vec_n_iterated_contraction([1] * 66, 1, 2)

        # Adversarial exact-type rejections
        for bad in (np.bool_(True), np.int64(1), SneakyInt(1), float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                verify_mahler_cross_polytope_duality(bad)  # type: ignore[arg-type]
        for bad_seq in (SneakyList([0]), SneakyTuple((0,)), b"0", {0: 0}, (x for x in (0,))):
            with self.assertRaises(ValueError):
                check_alpha2_coloring_bound(bad_seq, 1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            check_alpha2_coloring_bound([0], 0)
        with self.assertRaises(ValueError):
            check_alpha2_coloring_bound([2], 2)
        with self.assertRaises(ValueError):
            verify_noflush_lazy_root_dominance([SneakyTuple((1, 0, 1))], 2)  # type: ignore[list-item]
        # Verify broken helper raises AssertionError directly too
        with patch.object(m34_mod, "thorp8_inv", return_value=0):
            with self.assertRaises(AssertionError):
                verify_thorp_8card_step_bijection()

        # Orchestrator M34 fail-mock propagation
        with patch.object(
            agi_meta_orchestrator,
            "benchmark_m34_thorp8_mahler_dual_mathpy_q6to15",
            return_value={"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
        self.assertFalse(out["all_33_engines_passed"])
        for k in (
            "all_32_engines_passed",
            "all_31_engines_passed",
            "all_30_engines_passed",
            "all_29_engines_passed",
            "all_28_engines_passed",
            "all_27_engines_passed",
            "all_26_engines_passed",
            "all_25_engines_passed",
            "all_21_engines_passed",
            "all_17_engines_passed",
        ):
            self.assertTrue(out[k], f"Expected {k}=True when only M34 fails")


if __name__ == "__main__":
    unittest.main(verbosity=2)
