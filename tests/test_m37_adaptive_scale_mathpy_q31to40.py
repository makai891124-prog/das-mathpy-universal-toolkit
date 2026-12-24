"""Unit, adversarial, -O-safety, determinism, and receipt-preservation tests for M37 (v0.15.0 — Cycle 10 / Phase 19)."""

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
from das_math_toolkit.m36_lifetime_pinning_mathpy_q26to30 import benchmark_m36_lifetime_pinning_mathpy_q26to30
from das_math_toolkit.m37_adaptive_scale_mathpy_q31to40 import (
    benchmark_m37_adaptive_scale_mathpy_q31to40,
    verify_adaptive_scale_selector_monotone,
    verify_fsg_abel_thirtysecond_int_exponent_sep,
    verify_held_out_split_disjoint,
    verify_mahler_central_binom_sharp_sqrt_sandwich,
    verify_mathpy_003_dirichlet_euler_factor_core,
    verify_mathpy_020_quartic_local_squarefree_core,
    verify_mathpy_049_stable_coord_triangular_jacobian_core,
    verify_mathpy_137_onetape_crossing_exponent_core,
    verify_mathpy_173_seymour_oriented_graph_core,
    verify_thorp_2powr_deck_orbit_count_identity,
    verify_vec_n_lyapunov_inhom_seq_and_budget_mono,
    verify_welch_mercedes_zsqrt3_exact_tight_frame,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID

ROOT = Path(__file__).resolve().parent.parent


class TestM37AdaptiveScaleMathpyQ31To40(unittest.TestCase):
    def test_selectors_and_split_guards(self) -> None:
        self.assertTrue(verify_adaptive_scale_selector_monotone(12000)["passed"])
        sp = verify_held_out_split_disjoint(10, 20)
        self.assertEqual((sp["train_count"], sp["heldout_count"], sp["total"]), (10, 10, 20))
        for fn, args in (
            (verify_adaptive_scale_selector_monotone, (0,)),
            (verify_adaptive_scale_selector_monotone, (True,)),
            (verify_held_out_split_disjoint, (0, 20)),
            (verify_held_out_split_disjoint, (10, 10)),
            (verify_held_out_split_disjoint, (True, 20)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_mathpy_q31to40_five_finite_cores(self) -> None:
        self.assertTrue(verify_mathpy_020_quartic_local_squarefree_core(200)["passed"])
        self.assertTrue(verify_mathpy_137_onetape_crossing_exponent_core(32)["passed"])
        m173 = verify_mathpy_173_seymour_oriented_graph_core()
        self.assertEqual(m173["oriented_3vertex_checked"], 27)
        self.assertEqual(m173["c5sq_n1_n2"], [2, 2])
        self.assertEqual(verify_mathpy_003_dirichlet_euler_factor_core(20)["geom_identities_checked"], 48)
        self.assertEqual(verify_mathpy_049_stable_coord_triangular_jacobian_core()["triangular_cases_checked"], 45)
        for fn, args in (
            (verify_mathpy_020_quartic_local_squarefree_core, (10,)),
            (verify_mathpy_137_onetape_crossing_exponent_core, (1,)),
            (verify_mathpy_003_dirichlet_euler_factor_core, (1,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_fsg32_mahler_sharp_thorp_vecn_mercedes(self) -> None:
        fsg = verify_fsg_abel_thirtysecond_int_exponent_sep(128)
        self.assertEqual(fsg["zero_at_m"], 64)
        self.assertEqual(fsg["neg_brackets"], 17)
        self.assertEqual(fsg["pos_brackets"], 31)
        self.assertTrue(verify_mahler_central_binom_sharp_sqrt_sandwich(20)["passed"])
        th = verify_thorp_2powr_deck_orbit_count_identity(4)
        self.assertEqual(th["fixed"] + 2 * th["swaps"], th["deck_size"])
        vn = verify_vec_n_lyapunov_inhom_seq_and_budget_mono()
        self.assertEqual(vn["prod_c_sq"], 36)
        self.assertEqual(vn["prod_d_sq"], 64)
        wm = verify_welch_mercedes_zsqrt3_exact_tight_frame()
        self.assertEqual(wm["gram_sum_sq"], [72, 0])
        self.assertEqual(wm["parseval_points_checked"], 54)
        for fn, args in (
            (verify_fsg_abel_thirtysecond_int_exponent_sep, (95,)),
            (verify_fsg_abel_thirtysecond_int_exponent_sep, (200,)),
            (verify_mahler_central_binom_sharp_sqrt_sandwich, (-1,)),
            (verify_thorp_2powr_deck_orbit_count_identity, (8,)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([10**6 + 1], [1], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1, 2], [3], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1, 2], [1, 2], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1, True], [1], [2], 10)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_m37_orchestrator_failure_propagation(self) -> None:
        with mock.patch.object(
            agi_meta_orchestrator,
            "benchmark_m37_adaptive_scale_mathpy_q31to40",
            lambda: {"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertEqual(out["total_engines"], 37)
            self.assertFalse(out["all_37_engines_passed"])
            self.assertFalse(out["all_36_engines_passed"])
            for k in (
                "all_35_engines_passed",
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
                self.assertTrue(out[k], f"Expected {k}=True when only M37 fails")

    def test_m37_receipt_determinism_mapper_and_m28_to_m36_preservation(self) -> None:
        m37_path = ROOT / "das_math_toolkit" / "m37_adaptive_scale_mathpy_q31to40.py"
        for py_path in (m37_path, Path(__file__).resolve()):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], f"Bare assert in {py_path.name}")

        for bad_val in (float("nan"), float("inf"), float("-inf"), 1.0, "12000"):
            with self.assertRaises(ValueError):
                verify_adaptive_scale_selector_monotone(bad_val)  # type: ignore[arg-type]
        vn_empty = verify_vec_n_lyapunov_inhom_seq_and_budget_mono([], [], [], 0)
        self.assertEqual((vn_empty["dim"], vn_empty["norm0"], vn_empty["prod_c_sq"], vn_empty["prod_d_sq"]), (0, 0, 1, 1))

        r1 = benchmark_m37_adaptive_scale_mathpy_q31to40()
        r2 = benchmark_m37_adaptive_scale_mathpy_q31to40()
        self.assertTrue(r1["all_passed"])
        self.assertEqual(r1["checks_count"], 12)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))
        self.assertEqual(len(CORE_MODULE_PROFILES), 36)
        self.assertIn("M37", PROFILE_BY_ID)
        self.assertEqual(PROFILE_BY_ID["M37"].lean_module, "M37_AdaptiveScaleMathpyQ31To40Core")

        archived_m37 = ROOT / "results" / "m37_benchmarks.json"
        self.assertTrue(archived_m37.exists(), "Archived results/m37_benchmarks.json must exist")
        self.assertEqual(r1, json.loads(archived_m37.read_text(encoding="utf-8")))

        archived_v0150 = ROOT / "results" / "universal_toolkit_v0150_benchmarks.json"
        self.assertTrue(archived_v0150.exists(), "Archived results/universal_toolkit_v0150_benchmarks.json must exist")
        v0150 = json.loads(archived_v0150.read_text(encoding="utf-8"))
        self.assertEqual(v0150["total_engines"], 36)
        self.assertTrue(v0150["all_36_engines_passed"])
        self.assertEqual(
            hashlib.sha256(json.dumps(v0150["modules"], sort_keys=True).encode("utf-8")).hexdigest(),
            v0150["receipt_sha256"],
        )
        self.assertEqual(v0150["modules"]["M37_adaptive_scale_mathpy_q31to40"], r1)
        self.assertEqual(
            v0150["modules"]["M36_lifetime_pinning_mathpy_q26to30"]["receipt_sha256"],
            "807df0a0d298114a1d128c34c3bea82068298f30d2056faf894cf8051fc6b4b6",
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
        self.assertEqual(
            benchmark_m36_lifetime_pinning_mathpy_q26to30()["receipt_sha256"],
            "807df0a0d298114a1d128c34c3bea82068298f30d2056faf894cf8051fc6b4b6",
        )

    def test_w9_opt_safety_thorp_noop_dos_and_exact_types(self) -> None:
        class IntSub(int):
            pass

        self.assertEqual(verify_adaptive_scale_selector_monotone(1)["pairs_checked"], 1092)
        bad_calls = [
            (verify_adaptive_scale_selector_monotone, (IntSub(100),)),
            (verify_adaptive_scale_selector_monotone, (10**9 + 1,)),
            (verify_held_out_split_disjoint, (IntSub(10), 20)),
            (verify_mathpy_020_quartic_local_squarefree_core, (IntSub(30),)),
            (verify_mathpy_137_onetape_crossing_exponent_core, (IntSub(5),)),
            (verify_mathpy_003_dirichlet_euler_factor_core, (IntSub(5),)),
            (verify_fsg_abel_thirtysecond_int_exponent_sep, (IntSub(96),)),
            (verify_mahler_central_binom_sharp_sqrt_sandwich, (IntSub(5),)),
            (verify_mahler_central_binom_sharp_sqrt_sandwich, (33,)),
            (verify_thorp_2powr_deck_orbit_count_identity, (IntSub(2),)),
            (verify_thorp_2powr_deck_orbit_count_identity, (7,)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, (range(10**12), [1], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ((x for x in (1, 2)), [1], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1] * 257, [1], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1], [1] * 33, [2] * 33, 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([IntSub(1)], [1], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1], [IntSub(1)], [2], 10)),
            (verify_vec_n_lyapunov_inhom_seq_and_budget_mono, ([1], [1], [2], IntSub(10))),
        ]
        for fn, args in bad_calls:
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        try:
            import numpy as np  # type: ignore

            with self.assertRaises(ValueError):
                verify_vec_n_lyapunov_inhom_seq_and_budget_mono([np.int64(1)], [1], [2], 10)  # type: ignore[list-item]
        except ImportError:
            pass

        script = (
            "from unittest import mock\n"
            "import das_math_toolkit.m37_adaptive_scale_mathpy_q31to40 as m37\n"
            "assert False, 'sanity: -O must strip asserts'\n"
            "res = m37.benchmark_m37_adaptive_scale_mathpy_q31to40()\n"
            "if not res['passed']:\n"
            "    raise SystemExit(2)\n"
            "with mock.patch.object(m37, '_thorp_apply_pairs', lambda cs, xs, ys: [v for pair in zip(xs, ys) for v in pair]):\n"
            "    try:\n"
            "        m37.verify_thorp_2powr_deck_orbit_count_identity(4)\n"
            "    except ValueError:\n"
            "        pass\n"
            "    else:\n"
            "        raise SystemExit(3)\n"
            "with mock.patch.object(m37, '_select_theta4', lambda n: (1, 4) if n <= 150 else (1, 1)):\n"
            "    try:\n"
            "        m37.verify_adaptive_scale_selector_monotone(12000)\n"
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
