"""Unit, adversarial, boundary, determinism, and receipt-preservation tests for M33 (v0.11.0, 13 literal [] theorems)."""

from __future__ import annotations

import hashlib
import json
import sys
import time
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit import agi_meta_orchestrator

from das_math_toolkit.dual_envelope_potential_connection import benchmark_dual_envelope_potential_connection
from das_math_toolkit.m29_multidim_nonabelian_envelope import benchmark_m29_multidim_nonabelian_envelope
from das_math_toolkit.m30_general_oddcycle_abel_octonion import benchmark_m30_general_oddcycle_abel_octonion
from das_math_toolkit.m31_noncomm_delta_moufang_bloch_budget import benchmark_m31_noncomm_delta_moufang_bloch_budget
from das_math_toolkit.m32_oct_left_alt_mat3_markov_spec_29repo import benchmark_m32_oct_left_alt_mat3_markov_spec_29repo
from das_math_toolkit.m33_oct_moufang_matn_mathpy_top4_real_abel import (
    benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel,
    verify_fsg_half_int_abel_and_inhom_markov_and_mahler,
    verify_mat_n_intertwining_fold,
    verify_mathpy_140_replica_and_pigeonhole,
    verify_mathpy_227_sk_triangle_gauge_and_frustration,
    verify_mathpy_238_thorp_shuffle,
    verify_mathpy_376_box_transport_and_fredkin,
    verify_octonion_moufang_and_flex,
    verify_vec_n_delta_rule,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID


class TestM33OctMoufangMatNMathpyTop4RealAbel(unittest.TestCase):
    def test_octonion_moufang_and_guards(self) -> None:
        res = verify_octonion_moufang_and_flex(
            ((2, -3, 1, 5), (-1, 4, 0, -2)),
            ((0, 2, -5, 1), (3, -1, 2, 4)),
            ((-4, 1, 2, 0), (2, 2, -3, 1)),
        )
        self.assertTrue(res["passed"])
        for bad in (True, 1.5, "1"):
            with self.assertRaises(ValueError):
                verify_octonion_moufang_and_flex(
                    ((bad, 0, 0, 0), (0, 0, 0, 0)),
                    ((0, 0, 0, 0), (0, 0, 0, 0)),
                    ((0, 0, 0, 0), (0, 0, 0, 0)),
                )

    def test_vec_n_and_mat_n_arbitrary_dim(self) -> None:
        # Contraction, amplification, orthogonal, dim=0/1 edge cases
        self.assertTrue(verify_vec_n_delta_rule(7, 1, (1, 2, -1, 1, 0, 2), (3, -2, 1, 4, 5, -1))["passed"])
        self.assertTrue(verify_vec_n_delta_rule(2, 1, (2, 1, 1, 1), (1, 1, 1, 1))["passed"])
        self.assertTrue(verify_vec_n_delta_rule(5, 9, (1, 2, -1), (1, 0, 1))["passed"])
        # Exact boundary eta * norm_k == 2 * d
        self.assertTrue(verify_vec_n_delta_rule(3, 2, (1, 1, 1), (2, -1, 0))["passed"])
        self.assertTrue(verify_vec_n_delta_rule(3, 1, (), ())["passed"])
        with self.assertRaises(ValueError):
            verify_vec_n_delta_rule(3, 1, (1, 2), (1,))
        with self.assertRaises(ValueError):
            verify_vec_n_delta_rule(True, 1, (1,), (1,))  # type: ignore[arg-type]

        # Mat_n dim=1, 4, 5
        self.assertTrue(verify_mat_n_intertwining_fold(((3,),), ((2,),), ((5,),), 4)["passed"])
        A5 = tuple(tuple((i * 2 + j + 1) % 3 for j in range(5)) for i in range(5))
        B5 = tuple(tuple((i + j * 3) % 3 for j in range(5)) for i in range(5))
        V5 = tuple(tuple(1 if (i + j) % 2 == 0 else -1 for j in range(5)) for i in range(5))
        self.assertTrue(verify_mat_n_intertwining_fold(A5, B5, V5, 3)["passed"])
        with self.assertRaises(ValueError):
            verify_mat_n_intertwining_fold((), (), (), 1)
        with self.assertRaises(ValueError):
            verify_mat_n_intertwining_fold(((1,),), ((1,),), ((1,),), 33)

    def test_mathpy_top4_finite_cores_and_guards(self) -> None:
        r140 = verify_mathpy_140_replica_and_pigeonhole(
            (4, -2, 7, 1, 3), (True, True, False, False, True), (0, 1, 2, 1), 3
        )
        self.assertTrue(r140["passed"])
        self.assertIsNotNone(r140["collision"])
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole((1, 2), (True, False), (0, 1), 2)
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole((1,), (1,), (0, 0), 1)  # type: ignore[arg-type]

        r238 = verify_mathpy_238_thorp_shuffle(5, (True, False, False, True, True))
        self.assertTrue(r238["passed"])
        self.assertTrue(r238["card4_full_law_nonuniform"])
        self.assertLessEqual(r238["card4_distinct_2step_perms"], 16)
        with self.assertRaises(ValueError):
            verify_mathpy_238_thorp_shuffle(0, ())

        r227 = verify_mathpy_227_sk_triangle_gauge_and_frustration((1, -1, 1), (-1, 1, 1), (1, -1, -1))
        self.assertTrue(r227["passed"])
        self.assertEqual(r227["frustrated_hist"], {"-1": 6, "3": 2})
        self.assertEqual(r227["unfrustrated_hist"], {"-3": 2, "1": 6})
        with self.assertRaises(ValueError):
            verify_mathpy_227_sk_triangle_gauge_and_frustration((1, 1, 1), (1, 1, 1), (2, 1, 1))

        r376 = verify_mathpy_376_box_transport_and_fredkin(((0, 2), (2, 1), (0, 0)), (10, -5, 3))
        self.assertTrue(r376["passed"])
        with self.assertRaises(ValueError):
            verify_mathpy_376_box_transport_and_fredkin(((0, 3),), (1, 2, 3))

    def test_fsg_inhom_markov_and_mahler_exact(self) -> None:
        res = verify_fsg_half_int_abel_and_inhom_markov_and_mahler(40, 25)
        self.assertTrue(res["passed"])
        with self.assertRaises(ValueError):
            verify_fsg_half_int_abel_and_inhom_markov_and_mahler(0, 5)
        with self.assertRaises(ValueError):
            verify_fsg_half_int_abel_and_inhom_markov_and_mahler(10, 31)

    def test_m33_receipt_determinism_mapper_and_m28_to_m32_preservation(self) -> None:
        b1 = benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel()
        b2 = benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel()
        self.assertTrue(b1["passed"])
        self.assertEqual(b1["lean_theorems"], 13)
        self.assertEqual(b1["literal_zero_axiom_theorems"], 13)
        self.assertEqual(b1["receipt_sha256"], b2["receipt_sha256"])
        rehash = hashlib.sha256(json.dumps(b1["checks"], sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(rehash, b1["receipt_sha256"])
        self.assertIn("M33", PROFILE_BY_ID)
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 31)

        # Verify live benchmark matches archived m33_benchmarks.json & v0110 embedded entry bit-for-bit
        archived_m33 = json.loads((ROOT / "results" / "m33_benchmarks.json").read_text(encoding="utf-8"))
        self.assertEqual(b1, archived_m33)
        archived_v0110 = json.loads((ROOT / "results" / "universal_toolkit_v0110_benchmarks.json").read_text(encoding="utf-8"))
        self.assertEqual(b1, archived_v0110["modules"]["M33_oct_moufang_matn_mathpy_top4_real_abel"])

        # Verify ALL pinned M28-M32 standalone receipts remain bit-for-bit identical!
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

    def test_w6_dos_precopy_caps_adversarial_types_and_orchestrator_fail_mock(self) -> None:
        import numpy as np

        class SneakyInt(int):
            pass

        class SneakyStr(str):
            pass

        class SneakyList(list):
            pass

        class SneakyTuple(tuple):
            pass

        # Pre-copy length caps reject huge lists rapidly without element-by-element traversal
        big_200k = [0] * 200_000
        t0 = time.perf_counter()
        with self.assertRaises(ValueError):
            verify_vec_n_delta_rule(1, 1, big_200k, big_200k)
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole(big_200k, [False] * 200_000, [0, 0], 1)
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole([1], [True], list(range(200_000)) + [0], 200_000)
        with self.assertRaises(ValueError):
            verify_mathpy_376_box_transport_and_fredkin([], big_200k)
        with self.assertRaises(ValueError):
            verify_mathpy_376_box_transport_and_fredkin([(0, 0)] * 1025, [1])
        with self.assertRaises(ValueError):
            verify_mat_n_intertwining_fold([[] for _ in range(17)], [[]], [[]], 1)
        self.assertLess(time.perf_counter() - t0, 0.25)

        # Magnitude caps prevent int_max_str_digits DoS
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole((10**2500,), (True,), (0, 0), 1)
        with self.assertRaises(ValueError):
            verify_mathpy_376_box_transport_and_fredkin((), (10**4500,))
        with self.assertRaises(ValueError):
            verify_vec_n_delta_rule(10**720, 1, (1,), (1,))
        with self.assertRaises(ValueError):
            verify_mat_n_intertwining_fold(((10**10,),), ((1,),), ((1,),), 1)

        # Adversarial exact-type rejections
        for bad in (np.bool_(True), np.int64(1), SneakyInt(1), float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                verify_vec_n_delta_rule(bad, 1, (1,), (1,))  # type: ignore[arg-type]
        for bad_seq in (SneakyList([1]), SneakyTuple((1,)), b"1", bytearray(b"1"), {0: 1}, (x for x in (1,))):
            with self.assertRaises(ValueError):
                verify_vec_n_delta_rule(1, 1, bad_seq, (1,))
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole((1,), (True,), (-1, 0), 1)
        with self.assertRaises(ValueError):
            verify_mathpy_140_replica_and_pigeonhole((1,), (True,), (0, 1), -1)
        self.assertTrue(verify_fsg_half_int_abel_and_inhom_markov_and_mahler(1, 1)["passed"])

        # Orchestrator M33 failure propagation
        with patch.object(
            agi_meta_orchestrator,
            "benchmark_m33_oct_moufang_matn_mathpy_top4_real_abel",
            return_value={"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
        self.assertFalse(out["all_33_engines_passed"])
        self.assertFalse(out["all_32_engines_passed"])
        for k in (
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
            self.assertTrue(out[k], f"Expected {k}=True when only M33 fails")


if __name__ == "__main__":
    unittest.main(verbosity=2)
