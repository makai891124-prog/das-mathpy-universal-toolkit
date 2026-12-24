"""Unit, adversarial, -O-safety, determinism, and receipt-preservation tests for M36 (v0.14.0 — Cycle 9 / Phase 18)."""

from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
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
from das_math_toolkit.m35_false_sharing_adaptive_mathpy_q16to25 import benchmark_m35_false_sharing_adaptive_mathpy_q16to25
from das_math_toolkit.m36_lifetime_pinning_mathpy_q26to30 import (
    benchmark_m36_lifetime_pinning_mathpy_q26to30,
    verify_fine_theta_monotone_interpolation,
    verify_fsg_abel_sixteenth_int_exponent_sep,
    verify_lifetime_pinning_gap_bound,
    verify_mahler_central_binom_and_product_bounds,
    verify_mathpy_261_anderson_finite_disorder_gershgorin,
    verify_mathpy_280_voa_conformal_mobius_sl2z_core,
    verify_mathpy_287_free_group_reduced_word_trace_core,
    verify_mathpy_295_kadison_ringrose_hochschild_m2_core,
    verify_mathpy_317_thomason_globular_nerve_core,
    verify_thorp_2powr_deck_bit_involution_and_conservation,
    verify_vec_n_lyapunov_amortized_budget_envelope,
    verify_welch_tetrahedral_exact_tight_frame,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID

ROOT = Path(__file__).resolve().parent.parent


class TestM36LifetimePinningMathpyQ26To30(unittest.TestCase):
    def test_pinning_gap_and_fine_theta_guards(self) -> None:
        pg = verify_lifetime_pinning_gap_bound(1024, 2048, 3, 9, 5)
        self.assertTrue(pg["blocked_at_max_gap"])
        self.assertEqual(pg["gap"], 6)
        self.assertEqual(pg["wasted_byte_steps_if_merged"], 6144)
        ft = verify_fine_theta_monotone_interpolation(12000)
        self.assertEqual(ft["chain"], ["0/1", "1/10", "3/20", "1/5", "1/4", "3/10", "1/1"])
        for fn, args in (
            (verify_lifetime_pinning_gap_bound, (True, 1, 1, 2, 1)),
            (verify_lifetime_pinning_gap_bound, (10, 20, 5, 5, 2)),
            (verify_lifetime_pinning_gap_bound, (10, 20, 6, 3, 2)),
            (verify_lifetime_pinning_gap_bound, (10, 20, 1, 3, -1)),
            (verify_fine_theta_monotone_interpolation, (0,)),
            (verify_fine_theta_monotone_interpolation, (10**10,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_mathpy_q26to30_five_finite_cores(self) -> None:
        m261 = verify_mathpy_261_anderson_finite_disorder_gershgorin(3)
        self.assertEqual(m261["shift_formula"], "deg + h")
        m280 = verify_mathpy_280_voa_conformal_mobius_sl2z_core(8)
        self.assertEqual(m280["c_1_to_3"], ["1/2", "7/10", "4/5"])
        self.assertEqual(verify_mathpy_287_free_group_reduced_word_trace_core()["pairs_checked"], 16)
        self.assertTrue(verify_mathpy_295_kadison_ringrose_hochschild_m2_core()["passed"])
        m317 = verify_mathpy_317_thomason_globular_nerve_core()
        self.assertEqual(m317["simplicial_identities_checked"], 6)
        self.assertGreater(m317["interchange_pairs"], 0)
        self.assertGreater(m317["non_interchange_negative_controls"], 0)
        for fn, args in (
            (verify_mathpy_261_anderson_finite_disorder_gershgorin, (99,)),
            (verify_mathpy_261_anderson_finite_disorder_gershgorin, (True,)),
            (verify_mathpy_280_voa_conformal_mobius_sl2z_core, (0,)),
            (verify_mathpy_280_voa_conformal_mobius_sl2z_core, (2,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_fsg16_mahler_thorp_vecn_welch_etf(self) -> None:
        fsg = verify_fsg_abel_sixteenth_int_exponent_sep(64)
        self.assertEqual(fsg["neg_range"], "1..31")
        self.assertEqual(fsg["zero_at_m"], 32)
        self.assertEqual(fsg["pos_range"], "33..64")
        self.assertEqual(fsg["pos_checked"], 32)
        self.assertEqual(fsg["neg_brackets"], 8)
        self.assertEqual(fsg["pos_brackets"], 15)
        mb = verify_mahler_central_binom_and_product_bounds(12)
        self.assertEqual(mb["spots_0_to_5"], [1, 2, 6, 20, 70, 252])
        th = verify_thorp_2powr_deck_bit_involution_and_conservation(4)
        self.assertEqual(th["deck_size"], 32)
        vn = verify_vec_n_lyapunov_amortized_budget_envelope([3, -4, 5, -2, 7], 3, 4, 5, 100)
        self.assertEqual(vn["final_balance"] + vn["final_spent"], 100 + vn["final_refunded"])
        wf = verify_welch_tetrahedral_exact_tight_frame()
        self.assertEqual(wf["gram_sum_sq"], 48)
        for fn, args in (
            (verify_fsg_abel_sixteenth_int_exponent_sep, (47,)),
            (verify_fsg_abel_sixteenth_int_exponent_sep, (200,)),
            (verify_mahler_central_binom_and_product_bounds, (-1,)),
            (verify_mahler_central_binom_and_product_bounds, (40,)),
            (verify_thorp_2powr_deck_bit_involution_and_conservation, (9,)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([1, 2], 5, 4, 2, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([1, True], 2, 4, 2, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([1] * 300, 2, 4, 2, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([10**6 + 1], 2, 4, 2, 10)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_m36_orchestrator_failure_propagation(self) -> None:
        with mock.patch.object(
            agi_meta_orchestrator,
            "benchmark_m36_lifetime_pinning_mathpy_q26to30",
            lambda: {"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertEqual(out["total_engines"], 37)
            self.assertFalse(out["all_37_engines_passed"])
            self.assertFalse(out["all_36_engines_passed"])
            self.assertFalse(out["all_35_engines_passed"])
            for k in (
                "all_34_engines_passed",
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
                self.assertTrue(out[k], f"Expected {k}=True when only M36 fails")

    def test_m36_receipt_determinism_mapper_and_m28_to_m35_preservation(self) -> None:
        m36_path = ROOT / "das_math_toolkit" / "m36_lifetime_pinning_mathpy_q26to30.py"
        for py_path in (m36_path, Path(__file__).resolve()):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py_path.name}: {asserts}")

        r1 = benchmark_m36_lifetime_pinning_mathpy_q26to30()
        r2 = benchmark_m36_lifetime_pinning_mathpy_q26to30()
        self.assertTrue(r1["all_passed"])
        self.assertEqual(r1["checks_count"], 12)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))
        self.assertEqual(len(CORE_MODULE_PROFILES), 36)
        self.assertIn("M36", PROFILE_BY_ID)
        self.assertEqual(PROFILE_BY_ID["M36"].lean_module, "M36_LifetimePinningMathpyQ26To30Core")

        archived_m36 = ROOT / "results" / "m36_benchmarks.json"
        self.assertTrue(archived_m36.exists(), "Archived results/m36_benchmarks.json must exist")
        self.assertEqual(r1, json.loads(archived_m36.read_text(encoding="utf-8")))

        archived_v0140 = ROOT / "results" / "universal_toolkit_v0140_benchmarks.json"
        self.assertTrue(archived_v0140.exists(), "Archived results/universal_toolkit_v0140_benchmarks.json must exist")
        v0140 = json.loads(archived_v0140.read_text(encoding="utf-8"))
        self.assertEqual(v0140["total_engines"], 35)
        self.assertTrue(v0140["all_35_engines_passed"])
        self.assertEqual(
            hashlib.sha256(json.dumps(v0140["modules"], sort_keys=True).encode("utf-8")).hexdigest(),
            v0140["receipt_sha256"],
        )
        self.assertEqual(v0140["modules"]["M36_lifetime_pinning_mathpy_q26to30"], r1)
        self.assertEqual(
            v0140["modules"]["M35_false_sharing_adaptive_mathpy_q16to25"]["receipt_sha256"],
            "a6125f8fd52845ce2e812af1983ae249be26f3f4410d8cbe0334cb69e72d5bb7",
        )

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
        self.assertEqual(
            benchmark_m35_false_sharing_adaptive_mathpy_q16to25()["receipt_sha256"],
            "a6125f8fd52845ce2e812af1983ae249be26f3f4410d8cbe0334cb69e72d5bb7",
        )

    def test_w9_opt_safety_dos_and_exact_types(self) -> None:
        class IntSub(int):
            pass

        # Boundary checks incl. cap=1, max_h=0, max_n=0..4
        self.assertTrue(verify_fine_theta_monotone_interpolation(1)["passed"])
        self.assertEqual(verify_mathpy_261_anderson_finite_disorder_gershgorin(0)["cases_checked"], 58)
        for n in range(5):
            mb = verify_mahler_central_binom_and_product_bounds(n)
            self.assertEqual(mb["spots_0_to_5"], [1, 2, 6, 20, 70, 252][: n + 1])

        # Exact-type / subclass / DoS / range / generator matrix
        bad_calls = [
            (verify_lifetime_pinning_gap_bound, (IntSub(10), 20, 1, 3, 2)),
            (verify_lifetime_pinning_gap_bound, (10**12 + 1, 20, 1, 3, 2)),
            (verify_fine_theta_monotone_interpolation, (IntSub(100),)),
            (verify_fine_theta_monotone_interpolation, (True,)),
            (verify_mathpy_261_anderson_finite_disorder_gershgorin, (IntSub(1),)),
            (verify_mathpy_261_anderson_finite_disorder_gershgorin, (-1,)),
            (verify_mathpy_280_voa_conformal_mobius_sl2z_core, (IntSub(4),)),
            (verify_mathpy_280_voa_conformal_mobius_sl2z_core, (33,)),
            (verify_fsg_abel_sixteenth_int_exponent_sep, (IntSub(48),)),
            (verify_mahler_central_binom_and_product_bounds, (IntSub(4),)),
            (verify_thorp_2powr_deck_bit_involution_and_conservation, (IntSub(2),)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, (range(10**12), 1, 2, 1, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ((x for x in (1, 2)), 1, 2, 1, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([IntSub(1), 2], 1, 2, 1, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([1, 2], IntSub(1), 2, 1, 10)),
            (verify_vec_n_lyapunov_amortized_budget_envelope, ([1, 2], 1, 2, 21, 10)),
        ]
        for fn, args in bad_calls:
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        try:
            import numpy as np  # type: ignore

            with self.assertRaises(ValueError):
                verify_vec_n_lyapunov_amortized_budget_envelope([np.int64(1), 2], 1, 2, 1, 10)  # type: ignore[list-item]
        except ImportError:
            pass

        # Real python -B -O subprocess ensuring zero asserts are stripped & tampering fails loudly
        script = (
            "from unittest import mock\n"
            "import das_math_toolkit.m36_lifetime_pinning_mathpy_q26to30 as m36\n"
            "assert False, 'sanity: -O must strip asserts'\n"
            "res = m36.benchmark_m36_lifetime_pinning_mathpy_q26to30()\n"
            "if not res['passed']:\n"
            "    raise SystemExit(2)\n"
            "def bad_flush(cur, cap, p, q):\n"
            "    return p == 1 and q == 1 and cur == cap + 1\n"
            "with mock.patch.object(m36, '_should_flush', bad_flush):\n"
            "    try:\n"
            "        m36.verify_fine_theta_monotone_interpolation(12000)\n"
            "    except ValueError:\n"
            "        pass\n"
            "    else:\n"
            "        raise SystemExit(3)\n"
            "with mock.patch.object(m36, '_thorp_apply_pairs', lambda cs, xs, ys: [v for pair in zip(xs, ys) for v in pair]):\n"
            "    try:\n"
            "        m36.verify_thorp_2powr_deck_bit_involution_and_conservation(4)\n"
            "    except ValueError:\n"
            "        pass\n"
            "    else:\n"
            "        raise SystemExit(4)\n"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-c", script],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"-O subprocess failed: {proc.stdout}\n{proc.stderr}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
