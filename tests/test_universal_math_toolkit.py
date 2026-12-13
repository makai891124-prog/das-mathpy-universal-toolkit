"""Comprehensive unit, adversarial, regression, Lean-4-receipt, and secret-hygiene tests for das_math_toolkit."""

from __future__ import annotations

import json
import re
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.agi_meta_orchestrator import run_all_toolkit_verifications
from das_math_toolkit.coboundary_expander import build_paley_or_cayley_expander, compute_kn_coboundary_expansion
from das_math_toolkit.convex_duality import solve_and_certify_lp
from das_math_toolkit.logic_memory_barriers import (
    audit_memory_sample_regime,
    solve_cnf_dpll,
    verify_adelic_product_formula,
)
from das_math_toolkit.operator_stability import benchmark_operator_stability, numerical_radius
from das_math_toolkit.spinglass_quantum import exact_ising_ground_state, schmidt_entanglement_audit
from das_math_toolkit.tensor_rank import howell_lafon_quat_mul, karatsuba_complex_mul, strassen_matmul
from das_math_toolkit.walsh_boolean_info import analyze_boolean_function, fwht


class TestM01TensorBilinearRank(unittest.TestCase):
    def test_karatsuba_exact_identities(self) -> None:
        rng = np.random.default_rng(123)
        for _ in range(100):
            a = (float(rng.normal()), float(rng.normal()))
            b = (float(rng.normal()), float(rng.normal()))
            got = karatsuba_complex_mul(a, b)
            ref = complex(*a) * complex(*b)
            self.assertAlmostEqual(got[0], ref.real, places=12)
            self.assertAlmostEqual(got[1], ref.imag, places=12)

    def test_howell_lafon_noncommutativity_associativity_and_norm(self) -> None:
        i_q = np.array([0.0, 1.0, 0.0, 0.0])
        j_q = np.array([0.0, 0.0, 1.0, 0.0])
        k_q = np.array([0.0, 0.0, 0.0, 1.0])
        np.testing.assert_allclose(howell_lafon_quat_mul(i_q, j_q), k_q, atol=1e-14)
        np.testing.assert_allclose(howell_lafon_quat_mul(j_q, i_q), -k_q, atol=1e-14)
        rng = np.random.default_rng(7)
        a, b, c = rng.normal(size=4), rng.normal(size=4), rng.normal(size=4)
        ab = howell_lafon_quat_mul(a, b)
        self.assertAlmostEqual(float(np.dot(ab, ab)), float(np.dot(a, a) * np.dot(b, b)), places=11)
        lhs = howell_lafon_quat_mul(ab, c)
        rhs = howell_lafon_quat_mul(a, howell_lafon_quat_mul(b, c))
        np.testing.assert_allclose(lhs, rhs, atol=1e-12)

    def test_strassen_exact_mixed_dtype_and_rectangular_fallback(self) -> None:
        rng = np.random.default_rng(9)
        A = rng.normal(size=(32, 32))
        B = rng.normal(size=(32, 32))
        C, muls = strassen_matmul(A, B, leaf_size=1)
        np.testing.assert_allclose(C, A @ B, atol=1e-11)
        self.assertEqual(muls, 7**5)

        # Regression: int64 @ float64 must promote dtype without truncation!
        Ai = np.array([[1, 2, 3, 4], [5, 6, 7, 8], [9, 1, 2, 3], [4, 5, 6, 7]], dtype=np.int64)
        Bf = rng.normal(size=(4, 4)).astype(np.float64)
        Cm, _ = strassen_matmul(Ai, Bf, leaf_size=1)
        np.testing.assert_allclose(Cm, Ai @ Bf, atol=1e-12)

        # Regression: rectangular (4, 6) @ (6, 4) falls back cleanly with 4*6*4=96 muls
        Ar = rng.normal(size=(4, 6))
        Br = rng.normal(size=(6, 4))
        Cr, muls_r = strassen_matmul(Ar, Br, leaf_size=1)
        np.testing.assert_allclose(Cr, Ar @ Br, atol=1e-12)
        self.assertEqual(muls_r, 96)


class TestM02CoboundaryAndRamanujan(unittest.TestCase):
    def test_k3_k4_k5_exact_coboundary_expansion(self) -> None:
        k3 = compute_kn_coboundary_expansion(3)
        self.assertTrue(k3["passed"])
        self.assertEqual(k3["min_triangle_violations_on_inconsistent"], 1)
        self.assertAlmostEqual(k3["coboundary_expansion_constant_h1"], 1.0, places=6)

        k4 = compute_kn_coboundary_expansion(4)
        self.assertTrue(k4["passed"])
        self.assertEqual(k4["exact_coboundaries"], 8)
        self.assertEqual(k4["inconsistent_1cochains"], 56)
        self.assertEqual(k4["min_triangle_violations_on_inconsistent"], 2)
        self.assertAlmostEqual(k4["coboundary_expansion_constant_h1"], 2.0, places=6)

        k5 = compute_kn_coboundary_expansion(5)
        self.assertTrue(k5["passed"])
        self.assertEqual(k5["min_triangle_violations_on_inconsistent"], 3)

    def test_paley_ramanujan_and_invalid_prime_rejection(self) -> None:
        for p in (5, 13, 17, 29, 53):
            res = build_paley_or_cayley_expander(p)
            self.assertTrue(res["is_ramanujan"])
            self.assertTrue(res["is_nonbipartite"])
        for bad in (0, 1, 2, 7, 9, 21, 25):
            with self.assertRaises(ValueError):
                build_paley_or_cayley_expander(bad)


class TestM03WalshBooleanInfo(unittest.TestCase):
    def test_fwht_involution_and_bent_function(self) -> None:
        v = np.array([1.0, -2.0, 3.5, 0.5, -1.0, 4.0, 0.0, -0.25])
        np.testing.assert_allclose(fwht(fwht(v)) / len(v), v, atol=1e-13)
        with self.assertRaises(ValueError):
            fwht(np.array([1.0, 2.0, 3.0]))
        # 4-bit bent function f(x) = (-1)^(x0*x1 xor x2*x3)
        xs = np.arange(16)
        bent = np.array([-1.0 if (((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1))) else 1.0 for x in xs])
        rb = analyze_boolean_function(4, bent)
        self.assertEqual(rb["parseval_err"], 0.0)
        self.assertAlmostEqual(rb["degree1_energy_W1"], 0.25, places=6)
        self.assertAlmostEqual(rb["total_influence"], 2.0, places=6)

    def test_dictator_vs_parity_spectral_extremes(self) -> None:
        n = 5
        xs = np.arange(1 << n)
        dict_f = np.where((xs & 1) == 1, -1.0, 1.0)
        par_f = np.array([-1.0 if bin(int(x)).count("1") % 2 else 1.0 for x in xs])
        rd = analyze_boolean_function(n, dict_f)
        rp = analyze_boolean_function(n, par_f)
        self.assertEqual(rd["degree1_energy_W1"], 1.0)
        self.assertEqual(rp["degree1_energy_W1"], 0.0)
        self.assertEqual(rp["total_influence"], float(n))
        self.assertLess(rd["parseval_err"], 1e-14)


class TestM04ConvexDuality(unittest.TestCase):
    def test_feasible_infeasible_scaled_and_unbounded_lps(self) -> None:
        # Large-coefficient LP: returned unrounded primal_x MUST satisfy constraints!
        A_big = np.array([[7e5, 11e5], [11e5, 7e5]])
        b_big = np.array([1e5, 1e5])
        c_big = np.array([1.0, 1.0])
        rb = solve_and_certify_lp(A_big, b_big, c_big)
        self.assertTrue(rb["certified"])
        x_ret = np.array(rb["primal_x"])
        self.assertLessEqual(float(np.max(A_big @ x_ret - b_big)), 1e-6)

        # Tiny-scale infeasible LP: scale-invariant Farkas b^T y = -1 MUST certify!
        A_tiny = np.array([[1e-4, 1e-4]])
        b_tiny = np.array([-5e-10])
        c_tiny = np.array([1.0, 1.0])
        rt = solve_and_certify_lp(A_tiny, b_tiny, c_tiny)
        self.assertTrue(rt["certified"])
        self.assertEqual(rt["status"], "INFEASIBLE_FARKAS_CERTIFIED")
        self.assertLess(rt["b_dot_y"], 0.0)
        self.assertGreaterEqual(rt["min_AT_y"], 0.0)

        # Unbounded LP -> clean UNBOUNDED status
        A_unb = np.array([[-1.0, 0.0]])
        b_unb = np.array([0.0])
        c_unb = np.array([1.0, 0.0])
        r_unb = solve_and_certify_lp(A_unb, b_unb, c_unb)
        self.assertEqual(r_unb["status"], "UNBOUNDED")
        self.assertFalse(r_unb["certified"])


class TestM05OperatorStability(unittest.TestCase):
    def test_crouzeix_j2_j3_and_so4_isometric_cap(self) -> None:
        J2 = np.array([[0.0, 1.0], [0.0, 0.0]])
        self.assertAlmostEqual(numerical_radius(J2), 0.5, places=4)
        J3 = np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0]])
        self.assertAlmostEqual(numerical_radius(J3), np.sqrt(2.0) / 2.0, places=4)
        res = benchmark_operator_stability(horizon=128, eps=1e-4, seed=77)
        self.assertTrue(res["passed"])
        self.assertTrue(res["orthogonal_within_linear_cap"])
        self.assertGreater(res["drift_suppression_ratio_x"], 10.0)


class TestM06SpinGlassQuantum(unittest.TestCase):
    def test_frustrated_triangle_validation_and_bell(self) -> None:
        J = np.array([[0.0, -1.0, -1.0], [-1.0, 0.0, -1.0], [-1.0, -1.0, 0.0]])
        r = exact_ising_ground_state(J)
        self.assertAlmostEqual(r["ground_energy"], -1.0, places=9)
        self.assertEqual(r["frustrated_triangles"], 1)

        # Validation regressions: asymmetric, nonzero diagonal, empty matrix
        with self.assertRaises(ValueError):
            exact_ising_ground_state(np.array([[0.0, 1.0], [0.0, 0.0]]))
        with self.assertRaises(ValueError):
            exact_ising_ground_state(np.array([[1.0, 0.0], [0.0, 0.0]]))
        with self.assertRaises(ValueError):
            exact_ising_ground_state(np.zeros((0, 0)))

        bell = np.array([1.0, 0.0, 0.0, 1.0], dtype=np.complex128) / np.sqrt(2.0)
        sb = schmidt_entanglement_audit(bell, 1)
        self.assertEqual(sb["schmidt_rank"], 2)
        self.assertFalse(sb["is_product_state"])
        self.assertAlmostEqual(sb["entanglement_entropy_bits"], 1.0, places=6)


class TestM07LogicMemoryAdelic(unittest.TestCase):
    def test_sat_unsat_validation_and_large_adelic_balance(self) -> None:
        self.assertFalse(solve_cnf_dpll(2, [[1], []])["satisfiable"])
        self.assertTrue(solve_cnf_dpll(2, [])["satisfiable"])
        with self.assertRaises(ValueError):
            solve_cnf_dpll(2, [[0]])
        with self.assertRaises(ValueError):
            solve_cnf_dpll(2, [[3]])
        php = [[1, 2], [3, 4], [5, 6], [-1, -3], [-1, -5], [-3, -5], [-2, -4], [-2, -6], [-4, -6]]
        r_php = solve_cnf_dpll(6, php)
        self.assertFalse(r_php["satisfiable"])
        self.assertEqual(r_php["verification_mode"], "exhaustive_dpll_search")

        # Regression: huge rationals > 2^1024 must NOT overflow or false-negative!
        for num, den in [(-120, 77), (1024, 243), (1, 1), (2**1100, 3**700), (2**1000, 3**600)]:
            ad = verify_adelic_product_formula(num, den)
            self.assertTrue(ad["passed"], f"Failed adelic balance on {num}/{den}")
            self.assertTrue(ad["exact_integer_balance"])
        with self.assertRaises(ValueError):
            verify_adelic_product_formula(0, 5)
        self.assertEqual(audit_memory_sample_regime(1000, 100_000)["regime"], "SUBQUADRATIC_MEMORY_CONSTRAINED")
        self.assertEqual(audit_memory_sample_regime(1000, 500_000)["regime"], "QUADRATIC_FULL_COVARIANCE_OK")


class TestM08EndToEndAndHygiene(unittest.TestCase):
    def test_deterministic_receipt_reproducibility_and_json_roundtrip(self) -> None:
        import hashlib
        r1 = run_all_toolkit_verifications()
        r2 = run_all_toolkit_verifications()
        self.assertTrue(r1["all_7_modules_passed"])
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        # Regression: SHA-256 MUST match after JSON serialize -> deserialize round-trip!
        reloaded = json.loads(json.dumps(r1))
        rehash = hashlib.sha256(json.dumps(reloaded["modules"], sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(rehash, r1["receipt_sha256"])

    @staticmethod
    def _strip_lean_comments(src: str) -> str:
        out = []
        i, n, depth = 0, len(src), 0
        while i < n:
            if depth == 0 and src[i : i + 2] == "--":
                j = src.find("\n", i)
                i = n if j == -1 else j
            elif src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif depth > 0 and src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            elif depth == 0:
                out.append(src[i])
                i += 1
            else:
                i += 1
        return "".join(out)

    def test_lean4_audit_receipt_zero_sorry_zero_custom_axioms(self) -> None:
        audit_path = ROOT / "results" / "lean4_universal_toolkit_audit.txt"
        self.assertTrue(audit_path.exists(), "Lean 4 audit receipt must exist")
        txt = audit_path.read_text(encoding="utf-8")
        self.assertIn("leanchecker --fresh M08_UnifiedMetaAudit exit code: 0", txt)
        self.assertNotIn("sorryAx", txt)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        axiom_lines = [ln for ln in txt.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
        self.assertEqual(len(axiom_lines), 35, f"Expected 35 headline theorems, found {len(axiom_lines)}")
        for ln in axiom_lines:
            if "depends on axioms:" in ln:
                bracket = ln.split("[", 1)[1].split("]", 1)[0]
                used = {a.strip() for a in bracket.split(",") if a.strip()}
                self.assertTrue(used.issubset(allowed), f"Unexpected axiom in line: {ln}")
        for lf in (ROOT / "lean").glob("*.lean"):
            code = self._strip_lean_comments(lf.read_text(encoding="utf-8"))
            self.assertNotRegex(code, r"\bsorry\b", f"Forbidden sorry in {lf.name}")
            self.assertNotRegex(code, r"\bnative_decide\b", f"Forbidden native_decide in {lf.name}")
            self.assertNotRegex(code, r"^\s*axiom\b", f"Forbidden custom axiom in {lf.name}")

    def test_secret_hygiene_across_repo_code(self) -> None:
        secret_patterns = [
            re.compile(r"ghp_[A-Za-z0-9]{20,}"),
            re.compile(r"github_pat_[A-Za-z0-9_]{20,}"),
            re.compile(r"sk-[A-Za-z0-9]{20,}"),
            re.compile(r"AIza[0-9A-Za-z\-_]{35}"),
            re.compile(r"-----BEGIN (RSA |EC |OPENSSH )?PRIVATE KEY-----"),
        ]
        scan_dirs = [ROOT / "das_math_toolkit", ROOT / "experiments", ROOT / "tests", ROOT / "lean", ROOT / "results"]
        for d in scan_dirs:
            if not d.exists():
                continue
            for p in d.rglob("*"):
                if p.is_file() and p.suffix in {".py", ".lean", ".toml", ".md", ".tex", ".json"}:
                    if ".lake" in p.parts:
                        continue
                    content = p.read_text(encoding="utf-8", errors="ignore")
                    for pat in secret_patterns:
                        self.assertIsNone(pat.search(content), f"Potential secret match in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
