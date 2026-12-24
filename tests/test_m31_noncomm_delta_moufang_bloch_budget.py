"""Unit, adversarial, boundary, and determinism tests for M31 (v0.9.0, 18 literal [] theorems)."""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.m31_noncomm_delta_moufang_bloch_budget import (
    benchmark_m31_noncomm_delta_moufang_bloch_budget,
    run_budget_trace,
    verify_h2q_and_frontier_invariants,
    verify_mat2_delta_rule,
    verify_mat2_intertwining_fold,
    verify_mat2_noncomm_fold_sep,
    verify_octonion_degen_8square,
    verify_qec_bloch_and_trace_ambiguity,
    verify_sedenion_cd4_moufang_failure,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID


class TestM31NonCommDeltaMoufangBlochBudget(unittest.TestCase):
    def test_mat2_delta_rule_regimes_and_guards(self) -> None:
        # Contraction
        self.assertTrue(verify_mat2_delta_rule(5, 1, (1, 2), (3, -1))["passed"])
        # Amplification (eta * ||k||^2 = 5 > 4 = 2*d)
        amp = verify_mat2_delta_rule(2, 1, (2, 1), (1, 1))
        self.assertTrue(amp["passed"])
        self.assertGreater(amp["mv_norm_sq"], 4 * (1 + 1))
        # Orthogonal preservation
        ortho = verify_mat2_delta_rule(3, 5, (1, 2), (-2, 1))
        self.assertTrue(ortho["passed"])
        self.assertEqual(ortho["kv_dot"], 0)
        self.assertEqual(ortho["mv"], [-6, 3])
        # Reject bool masquerading as int, bytes, bytearray, dict
        with self.assertRaises(ValueError):
            verify_mat2_delta_rule(True, 1, (1, 0), (1, 0))  # type: ignore[arg-type]
        for bad_vec in (b"ab", bytearray(b"\x01\x02"), {0: 1, 1: 2}):
            with self.assertRaises(ValueError):
                verify_mat2_delta_rule(5, 1, bad_vec, (1, 2))  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                verify_mat2_delta_rule(5, 1, (1, 2), bad_vec)  # type: ignore[arg-type]

    def test_mat2_intertwining_fold_and_order_sep(self) -> None:
        for n in (0, 1, 2, 3, 5):
            res = verify_mat2_intertwining_fold((1, 1, 0, 1), (2, 0, 1, 1), (0, 1, 1, 0), n)
            self.assertTrue(res["passed"])
        for bad_mat in (b"abcd", bytearray(b"abcd"), {0: 1, 1: 0, 2: 0, 3: 1}):
            with self.assertRaises(ValueError):
                verify_mat2_intertwining_fold(bad_mat, (1, 0, 0, 1), (1, 0, 0, 1), 1)  # type: ignore[arg-type]
        sep = verify_mat2_noncomm_fold_sep()
        self.assertTrue(sep["passed"])
        self.assertNotEqual(sep["lhs2"], sep["naive2"])

    def test_budget_trace_invariants_and_rejections(self) -> None:
        ops = [("reserve", 80), ("reserve", 50), ("settle", 40), ("settle", 50), ("release", 20), ("reserve", 55), ("release", 10)]
        res = run_budget_trace(100, ops)
        self.assertTrue(res["passed"])
        self.assertEqual(res["spent"], 40)
        self.assertEqual(res["reserved"], 10)
        self.assertEqual(res["accepted"], 4)
        self.assertEqual(res["rejected"], 3)
        class SneakyStr(str):
            def __eq__(self, other: object) -> bool:
                return other == "reserve"
        class FakeOp:
            def __eq__(self, other: object) -> bool:
                return other == "reserve"
        with self.assertRaises(ValueError):
            run_budget_trace(10, [("reserve", 5)], spent=6, reserved=6)
        with self.assertRaises(ValueError):
            run_budget_trace(10, [("unknown", 1)])
        with self.assertRaises(ValueError):
            run_budget_trace(10, [(SneakyStr("x"), 1)])
        with self.assertRaises(ValueError):
            run_budget_trace(10, [(FakeOp(), 1)])  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            run_budget_trace(10, "ab")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_budget_trace(True, [])  # type: ignore[arg-type]

    def test_degen_8square_and_sedenion_moufang_failure(self) -> None:
        with self.assertRaises(ValueError):
            verify_octonion_degen_8square((b"abcd", b"efgh"), (((0, 0, 0, 0), (0, 0, 0, 0))))  # type: ignore[arg-type]
        pairs = [
            (((1, -2, 3, 0), (2, 1, -1, 4)), ((-1, 3, 0, 2), (1, -2, 2, 1))),
            (((0, 1, 0, 0), (0, 0, 1, 0)), ((0, 0, 0, 1), (1, 1, -1, 0))),
            (((3, 1, 4, 1), (5, 9, -2, 6)), ((-5, 3, 5, -8), (9, -7, 9, 3))),
        ]
        for x, y in pairs:
            self.assertTrue(verify_octonion_degen_8square(x, y)["passed"])
        mou = verify_sedenion_cd4_moufang_failure()
        self.assertTrue(mou["passed"])
        self.assertEqual((mou["moufang_L_hi_hi_y"], mou["moufang_R_hi_hi_y"]), (1, -1))
        self.assertEqual((mou["left_alt_L_hi_hi_z"], mou["left_alt_R_hi_hi_z"]), (0, -2))

    def test_qec_bloch_and_frontier_invariants(self) -> None:
        for D, p, b in ((10, 3, 4), (10, 3, 5), (7, 2, 1), (4, 0, 0)):
            self.assertTrue(verify_qec_bloch_and_trace_ambiguity(D, p, b)["passed"])
        self.assertTrue(verify_h2q_and_frontier_invariants()["passed"])

    def test_m31_receipt_determinism_and_mapper_registration(self) -> None:
        b1 = benchmark_m31_noncomm_delta_moufang_bloch_budget()
        b2 = benchmark_m31_noncomm_delta_moufang_bloch_budget()
        self.assertTrue(b1["passed"])
        self.assertEqual(b1["lean_theorems"], 18)
        self.assertEqual(b1["receipt_sha256"], b2["receipt_sha256"])
        rehash = hashlib.sha256(json.dumps(b1["checks"], sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(rehash, b1["receipt_sha256"])
        self.assertIn("M31", PROFILE_BY_ID)
        self.assertGreaterEqual(len(CORE_MODULE_PROFILES), 29)

    def test_w4_audit_regressions_flags_receipts_cap_dos_and_versions(self) -> None:
        from unittest import mock

        import numpy as np

        from das_math_toolkit import __version__, agi_meta_orchestrator, structural_morphism_mapper
        from das_math_toolkit.dual_envelope_potential_connection import benchmark_dual_envelope_potential_connection as b28
        from das_math_toolkit.m29_multidim_nonabelian_envelope import benchmark_m29_multidim_nonabelian_envelope as b29
        from das_math_toolkit.m30_general_oddcycle_abel_octonion import benchmark_m30_general_oddcycle_abel_octonion as b30
        from das_math_toolkit.m31_noncomm_delta_moufang_bloch_budget import verify_union_bound_cap

        # Pinned M28-M31 standalone receipts remain bit-for-bit identical
        self.assertEqual(b28()["receipt_sha256"], "1e6eacf09b8319d1c166b3c63e604324ac92e1f5de9c5b5347756d10c3e3eb11")
        self.assertEqual(b29()["receipt_sha256"], "c01166e19bf268ee081a730f5caf9ecbf12d70e13dfcacd84fa47b3df0a569b8")
        self.assertEqual(b30()["receipt_sha256"], "b29426f4c1731429c63fa6c30c82263275c5b896ae8988070be4243f5585674e")
        archived_m31 = json.loads((ROOT / "results" / "m31_benchmarks.json").read_text(encoding="utf-8"))
        live_m31 = benchmark_m31_noncomm_delta_moufang_bloch_budget()
        self.assertEqual(live_m31["receipt_sha256"], archived_m31["receipt_sha256"])
        self.assertEqual(live_m31["checks"], archived_m31["checks"])

        # Copilot amplification counterexample without `0 < eta` must still satisfy theorem guard
        neg_eta = verify_mat2_delta_rule(-1, -1, (1, 0), (1, 0))
        self.assertTrue(neg_eta["passed"])
        self.assertEqual(neg_eta["mv_norm_sq"], 0)

        # Standalone min(1, T*delta/D) cap verification
        self.assertTrue(verify_union_bound_cap(10, 3, 2)["passed"])
        self.assertEqual(verify_union_bound_cap(10, 3, 2)["cap_fraction"], "3/5")
        self.assertEqual(verify_union_bound_cap(10, 9, 2)["cap_fraction"], "1")
        with self.assertRaises(ValueError):
            verify_union_bound_cap(0, 1, 1)
        with self.assertRaises(ValueError):
            verify_union_bound_cap(10, -1, 1)
        with self.assertRaises(ValueError):
            verify_union_bound_cap(10, True, 1)  # type: ignore[arg-type]

        # Bounded n DoS guard & numpy/float/negative guards
        with self.assertRaises(ValueError):
            verify_mat2_intertwining_fold((1, 1, 0, 1), (2, 0, 1, 1), (0, 1, 1, 0), 1025)
        with self.assertRaises(ValueError):
            verify_mat2_intertwining_fold((1, 1, 0, 1), (2, 0, 1, 1), (0, 1, 1, 0), -1)
        for bad in (np.bool_(True), np.int64(1), float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                verify_mat2_delta_rule(bad, 1, (1, 0), (1, 0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_qec_bloch_and_trace_ambiguity(np.int64(10), 3, 4)  # type: ignore[arg-type]

        # Orchestrator historical flags must exclude M38/M37/M36/M35/M34/M33/M32/M31 (and M30..M27_morph) properly
        def _fail() -> dict:
            return {"passed": False}

        with mock.patch.object(agi_meta_orchestrator, "benchmark_m31_noncomm_delta_moufang_bloch_budget", _fail):
            r = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertEqual(r["total_engines"], 37)
            self.assertFalse(r["all_37_engines_passed"])
            self.assertFalse(r["all_36_engines_passed"])
            self.assertFalse(r["all_35_engines_passed"])
            self.assertFalse(r["all_34_engines_passed"])
            self.assertFalse(r["all_33_engines_passed"])
            self.assertFalse(r["all_32_engines_passed"])
            self.assertFalse(r["all_31_engines_passed"])
            self.assertFalse(r["all_30_engines_passed"])
            self.assertTrue(r["all_29_engines_passed"])
            self.assertTrue(r["all_28_engines_passed"])
            self.assertTrue(r["all_27_engines_passed"])
            self.assertTrue(r["all_26_engines_passed"])
            self.assertTrue(r["all_25_engines_passed"])

        # Version consistency across package metadata and docs
        self.assertEqual(__version__, "0.16.0")
        self.assertIn('version = "0.16.0"', (ROOT / "pyproject.toml").read_text(encoding="utf-8"))
        self.assertIn('version = "0.16.0"', (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8"))
        self.assertIn("(v0.16.0)", structural_morphism_mapper.__doc__ or "")


if __name__ == "__main__":
    unittest.main(verbosity=2)
