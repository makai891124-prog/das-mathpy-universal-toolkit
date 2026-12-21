"""Unit & adversarial tests for M32 (`v0.10.0`) Python engine."""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.m32_oct_left_alt_mat3_markov_spec_29repo import (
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
        self.assertTrue(verify_grqc_dirac_and_taylor(5, 25, 24, 3, 4)["passed"])
        big17 = verify_grqc_dirac_and_taylor(10**17, 10**17, 10**17 - 1, 2, 3)
        self.assertTrue(big17["passed"])
        big200 = verify_grqc_dirac_and_taylor(10**200, 10**200, 10**200 - 1, 2, 3)
        self.assertTrue(big200["passed"])
        self.assertIsNone(big200["r_at_2D_float"])
        self.assertTrue(verify_fsg_exact_invariants()["passed"])
        self.assertTrue(verify_mahler_and_xinghan_r27()["passed"])

    def test_strict_input_guards(self) -> None:
        with self.assertRaises(ValueError):
            verify_octonion_cd3_alternativity({0: (1, 2, 3, 4), 1: (1, 2, 3, 4)}, ((0, 0, 0, 0), (0, 0, 0, 0)))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_octonion_cd3_alternativity(((True, 0, 0, 0), (0, 0, 0, 0)), ((0, 0, 0, 0), (0, 0, 0, 0)))
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(True, 1, (1, 0, 0), (1, 0, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_mat3_delta_rule(1, 1, b"123", (1, 0, 0))  # type: ignore[arg-type]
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

    def test_mapper_registers_m32_30_profiles(self) -> None:
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 30)
        self.assertIn("M32", PROFILE_BY_ID)
        self.assertEqual(PROFILE_BY_ID["M32"].lean_module, "M32_UniversalOctAltMat3MarkovSpecAnd29RepoCore")


if __name__ == "__main__":
    unittest.main(verbosity=2)
