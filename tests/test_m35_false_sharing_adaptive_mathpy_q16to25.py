"""Unit, adversarial, boundary, determinism, and receipt-preservation tests for M35 (v0.13.0 — Cycle 8 / Phase 17)."""

from __future__ import annotations

import json
import unittest
from pathlib import Path
from unittest import mock

from das_math_toolkit import agi_meta_orchestrator
from das_math_toolkit.dual_envelope_potential_connection import benchmark_dual_envelope_potential_connection
from das_math_toolkit.m29_multidim_nonabelian_envelope import benchmark_m29_multidim_nonabelian_envelope
from das_math_toolkit.m30_general_oddcycle_abel_octonion import benchmark_m30_general_oddcycle_abel_octonion
from das_math_toolkit.m31_noncomm_delta_moufang_bloch_budget import benchmark_m31_noncomm_delta_moufang_bloch_budget
from das_math_toolkit.m32_oct_left_alt_mat3_markov_spec_29repo import benchmark_m32_oct_left_alt_mat3_markov_spec_29repo
from das_math_toolkit.m33_oct_moufang_matn_mathpy_top4_real_abel import benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel
from das_math_toolkit.m34_thorp8_mahler_dual_mathpy_q6to15 import benchmark_m34_thorp8_mahler_dual_mathpy_q6to15
from das_math_toolkit.m35_false_sharing_adaptive_mathpy_q16to25 import (
    benchmark_m35_false_sharing_adaptive_mathpy_q16to25,
    verify_adaptive_flush_threshold_monotone,
    verify_false_sharing_chunk_lifetime_coupling,
    verify_fsg_abel_eighth_int,
    verify_mahler_submult_strict,
    verify_mathpy_017_diophantine_bracket,
    verify_mathpy_126_psd_shift_matching_rank,
    verify_mathpy_218_ising_pinned_transfer,
    verify_mathpy_229_kesten_stigum_tree,
    verify_mathpy_260_penrose_horizon_rigidity,
    verify_thorp_2powr_both_inverses,
    verify_vec_n_inhom_contraction,
    verify_welch_gram_cauchy_schwarz,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID

ROOT = Path(__file__).resolve().parent.parent


class TestM35FalseSharingAdaptiveMathpyQ16To25(unittest.TestCase):
    def test_false_sharing_and_adaptive_flush_guards(self) -> None:
        fs = verify_false_sharing_chunk_lifetime_coupling(1024, 2048, 3, 7)
        self.assertEqual(fs["strict_penalty_steps"], 4)
        self.assertEqual(fs["penalty_bytes"], 1024)
        af = verify_adaptive_flush_threshold_monotone(12000, 4)
        self.assertTrue(af["passed"])
        for fn, args in (
            (verify_false_sharing_chunk_lifetime_coupling, (True, 1, 1, 2)),
            (verify_false_sharing_chunk_lifetime_coupling, (10, 20, 5, 5)),
            (verify_false_sharing_chunk_lifetime_coupling, (10, 20, 6, 3)),
            (verify_adaptive_flush_threshold_monotone, (0, 4)),
            (verify_adaptive_flush_threshold_monotone, (12000, 0)),
            (verify_adaptive_flush_threshold_monotone, (12000, 99)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_mathpy_q16to25_five_finite_cores(self) -> None:
        m126 = verify_mathpy_126_psd_shift_matching_rank(4)
        self.assertEqual((m126["q2_s0_witness"], m126["q3_s0_witness"]), (-2, -2))
        m229 = verify_mathpy_229_kesten_stigum_tree()
        self.assertEqual(m229["q4_ks_lhs_gt_rhs"], [18, 16])
        self.assertEqual(m229["q3_ks_lhs_le_rhs"], [8, 9])
        m017 = verify_mathpy_017_diophantine_bracket()
        self.assertEqual(m017["convergents"], ["3/1", "333/106", "355/113", "22/7"])
        self.assertTrue(verify_mathpy_218_ising_pinned_transfer(12)["passed"])
        self.assertTrue(verify_mathpy_260_penrose_horizon_rigidity()["passed"])
        with self.assertRaises(ValueError):
            verify_mathpy_126_psd_shift_matching_rank(99)
        with self.assertRaises(ValueError):
            verify_mathpy_218_ising_pinned_transfer(True)  # type: ignore[arg-type]

    def test_thorp_mahler_fsg_eighth_vecn_welch(self) -> None:
        self.assertTrue(verify_thorp_2powr_both_inverses(4)["passed"])
        self.assertEqual(verify_mahler_submult_strict(6, 6)["strict_pairs"], 36)
        fsg = verify_fsg_abel_eighth_int(40)
        self.assertEqual(fsg["neg_range"], "1..15")
        self.assertEqual(fsg["zero_at_m"], 16)
        self.assertEqual(fsg["pos_range"], "17..40")
        self.assertEqual(fsg["pos_checked"], 24)
        self.assertTrue(verify_vec_n_inhom_contraction([1000, 760, 582, 448], 3, 4, 50)["passed"])
        welch = verify_welch_gram_cauchy_schwarz([1, 2, 3, 5, 8])
        self.assertEqual(welch["sic_saturated_dims"], [2, 3, 6])
        for fn, args in (
            (verify_thorp_2powr_both_inverses, (9,)),
            (verify_mahler_submult_strict, (0, 5)),
            (verify_fsg_abel_eighth_int, (10,)),
            (verify_vec_n_inhom_contraction, ([], 3, 4, 1)),
            (verify_vec_n_inhom_contraction, ([10, True], 3, 4, 1)),
            (verify_vec_n_inhom_contraction, ([10] * 100, 3, 4, 1)),
            (verify_welch_gram_cauchy_schwarz, ([1, -2],)),
            (verify_welch_gram_cauchy_schwarz, ([1] * 300,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_m35_orchestrator_failure_propagation(self) -> None:
        with mock.patch.object(
            agi_meta_orchestrator,
            "benchmark_m35_false_sharing_adaptive_mathpy_q16to25",
            lambda: {"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertGreaterEqual(out["total_engines"], 34)
            self.assertFalse(out["all_34_engines_passed"])
            for k in (
                "all_33_engines_passed",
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
                self.assertTrue(out[k], f"Expected {k}=True when only M35 fails")

    def test_m35_receipt_determinism_mapper_and_m28_to_m34_preservation(self) -> None:
        r1 = benchmark_m35_false_sharing_adaptive_mathpy_q16to25()
        r2 = benchmark_m35_false_sharing_adaptive_mathpy_q16to25()
        self.assertTrue(r1["all_passed"])
        self.assertEqual(r1["checks_count"], 12)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 33)
        self.assertIn("M35", PROFILE_BY_ID)
        self.assertEqual(PROFILE_BY_ID["M35"].lean_module, "M35_FalseSharingAdaptiveMathpyQ16To25Core")

        archived_m35 = ROOT / "results" / "m35_benchmarks.json"
        self.assertTrue(archived_m35.exists())
        self.assertEqual(r1, json.loads(archived_m35.read_text(encoding="utf-8")))
        v0130 = json.loads((ROOT / "results" / "universal_toolkit_v0130_benchmarks.json").read_text(encoding="utf-8"))
        self.assertEqual(v0130["modules"]["M35_false_sharing_adaptive_mathpy_q16to25"], r1)
        self.assertEqual(
            v0130["modules"]["M34_thorp8_mahler_dual_mathpy_q6to15"]["receipt_sha256"],
            "0946c2f9a6ac55bb664deedd506e18c8d732df7411061011b11048daeae9ed13",
        )

    def test_w8_opt_safety_dos_caps_adversarial_types_and_final_geom(self) -> None:
        import subprocess
        import sys
        import numpy as np

        class MyInt(int):
            pass

        class MyList(list):
            pass

        class MyTuple(tuple):
            pass

        # Exact final_geom = inhomGeom(3, 4, 5) = 781 (not 3367 = inhomGeom(3, 4, 6))
        vn = verify_vec_n_inhom_contraction()
        self.assertEqual(vn["steps"], 5)
        self.assertEqual(vn["final_geom"], 781)

        # -O subprocess regression: non-contractive caller seq & mocked internal failure MUST fail
        code = (
            "from unittest import mock; "
            "from das_math_toolkit import m35_false_sharing_adaptive_mathpy_q16to25 as m; "
            "assert not __debug__, 'must run with -O'; "
            "bad_ok = False\n"
            "try:\n m.verify_vec_n_inhom_contraction([1000, 999999999], 1, 2, 0)\n"
            "except ValueError:\n bad_ok = True\n"
            "if not bad_ok: raise SystemExit(2)\n"
            "mock_ok = False\n"
            "with mock.patch.object(m, '_should_flush', lambda *a: False):\n"
            " try:\n  m.verify_adaptive_flush_threshold_monotone(12000, 4)\n"
            " except AssertionError:\n  mock_ok = True\n"
            "if not mock_ok: raise SystemExit(3)\n"
        )
        proc = subprocess.run([sys.executable, "-B", "-O", "-c", code], cwd=str(ROOT), capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, f"-O regression failed: {proc.stdout}\n{proc.stderr}")

        # Bigint DoS caps, contraction guard, exact-type matrix & boundary edges
        huge = 10**5000
        for fn, args in (
            (verify_false_sharing_chunk_lifetime_coupling, (huge, 1, 1, 2)),
            (verify_false_sharing_chunk_lifetime_coupling, (1, huge, 1, 2)),
            (verify_false_sharing_chunk_lifetime_coupling, (np.bool_(True), 1, 1, 2)),
            (verify_false_sharing_chunk_lifetime_coupling, (np.int64(1), 1, 1, 2)),
            (verify_false_sharing_chunk_lifetime_coupling, (MyInt(1), 1, 1, 2)),
            (verify_false_sharing_chunk_lifetime_coupling, (1, 1, 513, 514)),
            (verify_adaptive_flush_threshold_monotone, (1.5, 4)),
            (verify_adaptive_flush_threshold_monotone, (12000, "4")),
            (verify_thorp_2powr_both_inverses, (0,)),
            (verify_mahler_submult_strict, (21, 1)),
            (verify_fsg_abel_eighth_int, (201,)),
            (verify_vec_n_inhom_contraction, ([huge, 0], 1, 1, 0)),
            (verify_vec_n_inhom_contraction, ([1, 100], 100, 1, 0)),
            (verify_vec_n_inhom_contraction, (MyList([10, 5]), 1, 2, 0)),
            (verify_vec_n_inhom_contraction, (MyTuple((10, 5)), 1, 2, 0)),
            (verify_vec_n_inhom_contraction, ([MyInt(10), 5], 1, 2, 0)),
            (verify_welch_gram_cauchy_schwarz, ([huge, 1],)),
            (verify_welch_gram_cauchy_schwarz, (MyList([1, 2]),)),
            (verify_welch_gram_cauchy_schwarz, ([np.int64(1), 2],)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        # Valid boundary cases
        self.assertEqual(verify_false_sharing_chunk_lifetime_coupling(0, 10, 1, 2)["strict_penalty_steps"], 0)
        self.assertEqual(verify_adaptive_flush_threshold_monotone(1, 1)["pairs_checked"], 6)
        self.assertEqual(verify_fsg_abel_eighth_int(15)["pos_range"], "empty")
        self.assertEqual(verify_welch_gram_cauchy_schwarz([])["cs_rhs"], 0)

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
        self.assertEqual(
            benchmark_m34_thorp8_mahler_dual_mathpy_q6to15()["receipt_sha256"],
            "0946c2f9a6ac55bb664deedd506e18c8d732df7411061011b11048daeae9ed13",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
