"""Unit & adversarial tests for M32 (`v0.10.0`) Python engine."""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit import agi_meta_orchestrator
from das_math_toolkit.m32_oct_left_alt_mat3_markov_spec_29repo import (
    _zs_pow,
    benchmark_m32_oct_left_alt_mat3_markov_spec_29repo,
    verify_fsg_exact_invariants,
    verify_grqc_dirac_and_taylor,
    verify_hyperssm_sign_and_affine,
    verify_mahler_and_xinghan_r27,
    verify_mat3_delta_rule,
    verify_mat3_intertwining_fold,
    verify_octonion_cd3_alternativity,
    verify_speculative_markov_tstep,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID


class TestM32OctAltMat3MarkovSpec29Repo(unittest.TestCase):
    def test_benchmark_deterministic_and_passed(self) -> None:
        r1 = benchmark_m32_oct_left_alt_mat3_markov_spec_29repo()
        r2 = benchmark_m32_oct_left_alt_mat3_markov_spec_29repo()
        self.assertTrue(r1["passed"])
        self.assertEqual(r1["lean_theorems_literal_zero_axiom"], 14)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        rehash = hashlib.sha256(json.dumps(r1["checks"], sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(rehash, r1["receipt_sha256"])
        archived = json.loads((ROOT / "results" / "m32_benchmarks.json").read_text(encoding="utf-8"))
        self.assertEqual(archived, r1)
        self.assertEqual(json.dumps(archived, sort_keys=True), json.dumps(r1, sort_keys=True))

    def test_octonion_alternativity_multiple_samples(self) -> None:
        samples = [
            (((1, 0, 2, -1), (3, 1, 0, -2)), ((-2, 1, 1, 0), (0, -1, 3, 2))),
            (((0, 1, 0, 0), (0, 0, 1, 0)), ((0, 0, 0, 1), (1, 1, -1, 1))),
        ]
        for x, y in samples:
            self.assertTrue(verify_octonion_cd3_alternativity(x, y)["passed"])

    def test_mat3_delta_and_fold(self) -> None:
        self.assertTrue(verify_mat3_delta_rule(5, 1, (1, 2, 1), (3, -1, 2))["passed"])
        self.assertTrue(verify_mat3_delta_rule(2, 1, (1, 2, 1), (1, 1, 1))["passed"])
        self.assertTrue(verify_mat3_delta_rule(4, 3, (1, -1, 0), (1, 1, 5))["passed"])
        self.assertTrue(verify_mat3_intertwining_fold(
            (2, 1, 0, 0, 3, -1, 1, 0, 1),
            (1, 0, 2, -1, 2, 0, 0, 1, 3),
            (1, -1, 2, 0, 1, 1, 2, 0, -1),
            n=0,
        )["passed"])
        self.assertTrue(verify_mat3_intertwining_fold(
            (2, 1, 0, 0, 3, -1, 1, 0, 1),
            (1, 0, 2, -1, 2, 0, 0, 1, 3),
            (1, -1, 2, 0, 1, 1, 2, 0, -1),
            n=5,
        )["passed"])

    def test_speculative_markov_and_29repo_invariants(self) -> None:
        for t in (0, 1, 4, 8):
            res = verify_speculative_markov_tstep(10, 3, 2, t)
            self.assertTrue(res["passed"])
        self.assertTrue(verify_hyperssm_sign_and_affine()["passed"])
        for p_val in (0, 1, -1, 3, 10**200):
            self.assertTrue(verify_grqc_dirac_and_taylor(p_val, 25, 24, 3, 4)["passed"])
        big17 = verify_grqc_dirac_and_taylor(10**17, 10**17, 10**17 - 1, 2, 3)
        self.assertTrue(big17["passed"])
        big200 = verify_grqc_dirac_and_taylor(10**200, 10**200, 10**200 - 1, 2, 3)
        self.assertTrue(big200["passed"])
        self.assertIsNone(big200["r_at_2D_float"])
        # Exact sqrt(5) cancellation in Z[sqrt(5)] icosahedral frame potential for t=1..6
        for t in range(1, 7):
            self.assertEqual(_zs_pow((5, 1), t)[1] + _zs_pow((5, -1), t)[1], 0)
        fsg = verify_fsg_exact_invariants()
        self.assertTrue(fsg["passed"])
        r27 = verify_mahler_and_xinghan_r27()
        self.assertTrue(r27["passed"])
        self.assertTrue(r27["r27_cauchy_schwarz_ok"])
        self.assertTrue(r27["axis_swap_15_nonempty_zero"])
        self.assertEqual(r27["axis_swap_empty_face_residual"], 1)
        self.assertTrue(r27["joint_opt_diff_faces_zero"])
        self.assertTrue(r27["legal_col_budget_sep"])
        self.assertNotIn("r27_axis_swap_energy", r27)
        # Huge coprime D must not crash int_max_str_digits formatting
        huge_d = 10**2000 + 1
        mk_huge = verify_speculative_markov_tstep(huge_d, 3, 2, 3)
        self.assertTrue(mk_huge["passed"])
        self.assertIsNone(mk_huge["p_t"])
        self.assertIsNone(mk_huge["p_t_plus_1"])
        self.assertIsNone(mk_huge["gap_exact"])

    def test_w5_dos_bounds_and_orchestrator_fail_mock(self) -> None:
        with self.assertRaises(ValueError):
            verify_mat3_intertwining_fold((1,) * 9, (1,) * 9, (1,) * 9, 1025)
        with self.assertRaises(ValueError):
            verify_mat3_intertwining_fold((1,) * 9, (1,) * 9, (1,) * 9, 2, max_n=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_speculative_markov_tstep(10, 3, 2, 4300)
        with self.assertRaises(ValueError):
            verify_speculative_markov_tstep(10, 3, 2, 1, max_t=-1)
        with patch.object(
            agi_meta_orchestrator,
            "benchmark_m32_oct_left_alt_mat3_markov_spec_29repo",
            return_value={"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
        self.assertFalse(out["all_32_engines_passed"])
        self.assertFalse(out["all_31_engines_passed"])
        for k in (
            "all_30_engines_passed",
            "all_29_engines_passed",
            "all_28_engines_passed",
            "all_27_engines_passed",
            "all_26_engines_passed",
            "all_25_engines_passed",
            "all_21_engines_passed",
            "all_17_engines_passed",
        ):
            self.assertTrue(out[k], f"Expected {k}=True when only M32 fails")

    def test_strict_input_guards(self) -> None:
        import numpy as np

        class SneakyInt(int):
            pass

        with self.assertRaises(ValueError):
            verify_octonion_cd3_alternativity({0: (1, 2, 3, 4), 1: (1, 2, 3, 4)}, ((0, 0, 0, 0), (0, 0, 0, 0)))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_octonion_cd3_alternativity(((True, 0, 0, 0), (0, 0, 0, 0)), ((0, 0, 0, 0), (0, 0, 0, 0)))
        with self.assertRaises(ValueError):
            verify_octonion_cd3_alternativity(((np.int64(1), 0, 0, 0), (0, 0, 0, 0)), ((0, 0, 0, 0), (0, 0, 0, 0)))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_octonion_cd3_alternativity(((SneakyInt(1), 0, 0, 0), (0, 0, 0, 0)), ((0, 0, 0, 0), (0, 0, 0, 0)))
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(True, 1, (1, 0, 0), (1, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(np.bool_(True), 1, (1, 0, 0), (1, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(float("nan"), 1, (1, 0, 0), (1, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(float("inf"), 1, (1, 0, 0), (1, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(1, 1, b"123", (1, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_intertwining_fold((x for x in range(9)), (1,) * 9, (1,) * 9, 1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_intertwining_fold((1,) * 9, (1,) * 9, (1,) * 9, -1)
        with self.assertRaises(ValueError):
            verify_speculative_markov_tstep(10, 10, 1, 2)
        with self.assertRaises(ValueError):
            verify_speculative_markov_tstep(10, 3, 10, 2)
        with self.assertRaises(ValueError):
            verify_grqc_dirac_and_taylor(1, 5, 5, 1, 1)
        with self.assertRaises(ValueError):
            verify_grqc_dirac_and_taylor(1, 5, 2, 0, 1)

    def test_mapper_registers_m32_profile(self) -> None:
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 30)
        self.assertIn("M32", PROFILE_BY_ID)
        self.assertEqual(PROFILE_BY_ID["M32"].lean_module, "M32_UniversalOctAltMat3MarkovSpecAnd29RepoCore")


if __name__ == "__main__":
    unittest.main(verbosity=2)
