"""Unit, adversarial, -O-safety, determinism, and receipt-preservation tests for M38 (v0.16.0 — Cycle 11 / Phase 20)."""

from __future__ import annotations

import ast
import hashlib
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
from das_math_toolkit.m35_false_sharing_adaptive_mathpy_q16to25 import benchmark_m35_false_sharing_adaptive_mathpy_q16to25
from das_math_toolkit.m36_lifetime_pinning_mathpy_q26to30 import benchmark_m36_lifetime_pinning_mathpy_q26to30
from das_math_toolkit.m37_adaptive_scale_mathpy_q31to40 import benchmark_m37_adaptive_scale_mathpy_q31to40
from das_math_toolkit.m38_power_crypto_quantum_mathpy_q41to50 import (
    HASH_CONVENTION,
    benchmark_m38_power_crypto_quantum_mathpy_q41to50,
    verify_consumer_zero_eviction_peak_drop,
    verify_fsg_abel_general_rational_bracket_soundness_and_64th_core,
    verify_mathpy_005_catalan_alternating_rational_bracket_core,
    verify_mathpy_013_ostmann_finite_non_sumset_core,
    verify_mathpy_021_jacobsthal_primorial_gap_core,
    verify_mathpy_024_totient_and_crypto_dh_rsa_core,
    verify_mathpy_383_diophantine_mod4_mod8_obstruction_core,
    verify_quantum_iqp_z4_histogram_and_vertex_cover_sep_core,
    verify_quantum_pauli_symplectic_clifford_invariance_core,
    verify_three_split_disjoint_and_paired_sign_mono,
    verify_vec_n_contractive_lyapunov_and_thorp_kround_core,
    verify_welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core,
)
from das_math_toolkit.structural_morphism_mapper import CORE_MODULE_PROFILES, PROFILE_BY_ID

ROOT = Path(__file__).resolve().parent.parent


class TestM38PowerCryptoQuantumMathpyQ41To50(unittest.TestCase):
    def test_splits_consumer_and_input_guards(self) -> None:
        sp = verify_three_split_disjoint_and_paired_sign_mono(10, 20, 70)
        self.assertEqual((sp["sizes"], sp["total"]), ([10, 10, 50], 70))
        co = verify_consumer_zero_eviction_peak_drop(1000, 250, 400)
        self.assertLess(co["evicted"], co["retained"])
        self.assertEqual(co["dec_sum"], 4)

        for fn, args in (
            (verify_three_split_disjoint_and_paired_sign_mono, (0, 20, 70)),
            (verify_three_split_disjoint_and_paired_sign_mono, (True, 20, 70)),
            (verify_three_split_disjoint_and_paired_sign_mono, (20, 20, 70)),
            (verify_three_split_disjoint_and_paired_sign_mono, (10, 70, 70)),
            (verify_three_split_disjoint_and_paired_sign_mono, (10, 20, 5001)),
            (verify_consumer_zero_eviction_peak_drop, (-1, 250, 400)),
            (verify_consumer_zero_eviction_peak_drop, (1000, 0, 400)),
            (verify_consumer_zero_eviction_peak_drop, (1000, 250, False)),
            (verify_consumer_zero_eviction_peak_drop, (1000, 250, None)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        for bad_val in (float("nan"), float("inf"), float("-inf"), 1.0, "10"):
            with self.assertRaises(ValueError):
                verify_three_split_disjoint_and_paired_sign_mono(bad_val, 20, 70)  # type: ignore[arg-type]

    def test_mathpy_q41to50_crypto_and_quantum_verifiers(self) -> None:
        self.assertTrue(verify_mathpy_383_diophantine_mod4_mod8_obstruction_core(25)["passed"])
        self.assertTrue(verify_mathpy_005_catalan_alternating_rational_bracket_core()["passed"])
        self.assertTrue(verify_mathpy_013_ostmann_finite_non_sumset_core()["passed"])
        self.assertTrue(verify_mathpy_021_jacobsthal_primorial_gap_core(120)["passed"])
        self.assertTrue(verify_mathpy_024_totient_and_crypto_dh_rsa_core(6)["passed"])
        self.assertTrue(verify_quantum_pauli_symplectic_clifford_invariance_core()["passed"])
        self.assertTrue(verify_quantum_iqp_z4_histogram_and_vertex_cover_sep_core()["passed"])

        for fn, args in (
            (verify_mathpy_383_diophantine_mod4_mod8_obstruction_core, (7,)),
            (verify_mathpy_383_diophantine_mod4_mod8_obstruction_core, (65,)),
            (verify_mathpy_383_diophantine_mod4_mod8_obstruction_core, (True,)),
            (verify_mathpy_021_jacobsthal_primorial_gap_core, (5,)),
            (verify_mathpy_024_totient_and_crypto_dh_rsa_core, (0,)),
            (verify_mathpy_024_totient_and_crypto_dh_rsa_core, (100,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_fsg64_vecn_thorp_kround_and_pythagorean_welch(self) -> None:
        fsg = verify_fsg_abel_general_rational_bracket_soundness_and_64th_core()
        self.assertEqual(fsg["m127_bracket"], [53, 27])
        self.assertEqual(fsg["m129_bracket"], [53, 52])
        vn = verify_vec_n_contractive_lyapunov_and_thorp_kround_core()
        self.assertTrue(vn["passed"])
        self.assertEqual(vn["deck_len"], 16)
        self.assertEqual(vn["scaled_check_prod_d_sq"], 36)
        self.assertEqual((vn["all_false_orbits"], vn["all_true_orbits"]), (16, 8))
        vn_sc = verify_vec_n_contractive_lyapunov_and_thorp_kround_core([3, -4], [1], [2], 2, 4, 1, 4)
        self.assertEqual((vn_sc["prod_d_sq"], vn_sc["all_false_orbits"], vn_sc["all_true_orbits"]), (4, 8, 4))
        w = verify_welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core()
        self.assertEqual((w["tight_2gsum"], w["tight_excess"], w["unbal_excess"]), (10000, 0, 4804))

        for fn, args in (
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([10**6 + 1], [1], [1], 1, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([1, 2], [2], [1], 1, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([1, 2], [1, 1], [1], 1, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([1, True], [1], [1], 1, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([1], [1], [1], 17, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([1], [1], [1], 1, 1025)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([1] * 2049, [1], [1], 1, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, (None, [1], [1], 1, 2)),
            (verify_vec_n_contractive_lyapunov_and_thorp_kround_core, ([3, -4], [1], [2], 2, 4, 1, 3)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_m38_orchestrator_failure_propagation(self) -> None:
        with mock.patch.object(
            agi_meta_orchestrator,
            "benchmark_m38_power_crypto_quantum_mathpy_q41to50",
            lambda: {"passed": False},
        ):
            out = agi_meta_orchestrator.run_all_toolkit_verifications()
            self.assertEqual(out["total_engines"], 37)
            self.assertFalse(out["all_37_engines_passed"])
            self.assertTrue(out["all_36_engines_passed"])
            self.assertTrue(out["all_35_engines_passed"])

    def test_m38_ast_zero_assert_determinism_mapper_and_m28_to_m37_preservation(self) -> None:
        src = (ROOT / "das_math_toolkit" / "m38_power_crypto_quantum_mathpy_q41to50.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

        r1 = benchmark_m38_power_crypto_quantum_mathpy_q41to50()
        r2 = benchmark_m38_power_crypto_quantum_mathpy_q41to50()
        self.assertTrue(r1["all_passed"])
        self.assertEqual(r1["version"], "0.16.0")
        self.assertEqual(r1["hash_convention"], HASH_CONVENTION)
        self.assertEqual(r1["checks_count"], 12)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        expected_hash = hashlib.sha256(json.dumps(r1["checks"], sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(r1["receipt_sha256"], expected_hash)
        self.assertEqual(len(CORE_MODULE_PROFILES), 36)
        self.assertIn("M38", PROFILE_BY_ID)
        self.assertIn("iqp_parseval_16_and_vertex_cover_sep", PROFILE_BY_ID["M38"].output_invariants)
        self.assertEqual(
            PROFILE_BY_ID["M38"].lean_module,
            "M38_PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core",
        )

        archived_m38 = ROOT / "results" / "m38_benchmarks.json"
        if archived_m38.exists():
            self.assertEqual(r1, json.loads(archived_m38.read_text(encoding="utf-8")))

        olean_path = ROOT / "results" / "m38_olean_axiom_sweep.json"
        if olean_path.exists():
            ol = json.loads(olean_path.read_text(encoding="utf-8"))
            ol_payload = {k: v for k, v in ol.items() if k != "receipt_sha256"}
            self.assertEqual(
                hashlib.sha256(json.dumps(ol_payload, sort_keys=True).encode("utf-8")).hexdigest(),
                ol["receipt_sha256"],
            )
            self.assertEqual(ol["counts"]["nonempty_user"], 0)
            self.assertEqual(ol["counts"]["total"], 484)
            self.assertEqual(ol["counts"]["clean"], 483)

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
        self.assertEqual(
            benchmark_m37_adaptive_scale_mathpy_q31to40()["receipt_sha256"],
            "a78f0c413fe98033c56cdacfdac82f28d1c82b507b58200cd4434b971c5c54f5",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
