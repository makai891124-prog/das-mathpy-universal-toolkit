"""Comprehensive unit, adversarial, regression, 78-theorem Lean-4-receipt, and secret-hygiene tests (v0.2.0)."""

from __future__ import annotations

import hashlib
import json
import re
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from das_math_toolkit.agi_meta_orchestrator import run_all_toolkit_verifications
from das_math_toolkit.algebra_rings import analyze_linear_kernel, verify_cayley_hamilton_2x2, verify_lie_jacobi
from das_math_toolkit.algebraic_geometry import audit_quadratic_discriminant_exact, plucker_gr24
from das_math_toolkit.coboundary_expander import build_paley_or_cayley_expander, compute_kn_coboundary_expansion
from das_math_toolkit.convex_diff_geometry import symplectic_form_2d, verify_cat0_parallelogram, verify_platonic_gauss_bonnet
from das_math_toolkit.convex_duality import solve_and_certify_lp
from das_math_toolkit.dynamical_ergodic import arnold_cat_period, find_poincare_return_time
from das_math_toolkit.group_representations import benchmark_group_representations_engine
from das_math_toolkit.logic_memory_barriers import audit_memory_sample_regime, solve_cnf_dpll, verify_adelic_product_formula
from das_math_toolkit.meta_unification import benchmark_meta_unification_engine, verify_finite_poset_adjunction
from das_math_toolkit.number_theory import euclid_prime_above, extended_gcd_certificate, generate_pell_family
from das_math_toolkit.operator_algebras import verify_orthogonal_projection_split, verify_star_algebra_and_trace
from das_math_toolkit.operator_stability import benchmark_operator_stability, numerical_radius
from das_math_toolkit.pde_harmonic_analysis import (
    simulate_2d_heat_dissipation,
    verify_dual_grid_cauchy_riemann_harmonic,
    verify_graph_laplacian_green,
)
from das_math_toolkit.prob_statmech_topology import verify_markov_chain_l1_contraction, verify_s2_simplicial_homology
from das_math_toolkit.spinglass_quantum import exact_ising_ground_state, schmidt_entanglement_audit
from das_math_toolkit.tensor_rank import howell_lafon_quat_mul, karatsuba_complex_mul, strassen_matmul
from das_math_toolkit.walsh_boolean_info import analyze_boolean_function, fwht


class TestCoreM01ToM07(unittest.TestCase):
    def test_m01_karatsuba_howell_strassen(self) -> None:
        rng = np.random.default_rng(123)
        a, b = (float(rng.normal()), float(rng.normal())), (float(rng.normal()), float(rng.normal()))
        got = karatsuba_complex_mul(a, b)
        ref = complex(*a) * complex(*b)
        self.assertAlmostEqual(got[0], ref.real, places=12)
        self.assertAlmostEqual(got[1], ref.imag, places=12)
        qa, qb, qc = rng.normal(size=4), rng.normal(size=4), rng.normal(size=4)
        np.testing.assert_allclose(
            howell_lafon_quat_mul(howell_lafon_quat_mul(qa, qb), qc),
            howell_lafon_quat_mul(qa, howell_lafon_quat_mul(qb, qc)),
            atol=1e-12,
        )
        Ai = np.array([[1, 2, 3, 4], [5, 6, 7, 8], [9, 1, 2, 3], [4, 5, 6, 7]], dtype=np.int64)
        Bf = rng.normal(size=(4, 4)).astype(np.float64)
        Cm, _ = strassen_matmul(Ai, Bf, leaf_size=1)
        np.testing.assert_allclose(Cm, Ai @ Bf, atol=1e-12)
        Cr, muls_r = strassen_matmul(rng.normal(size=(4, 6)), rng.normal(size=(6, 4)), leaf_size=1)
        self.assertEqual(Cr.shape, (4, 4))
        self.assertEqual(muls_r, 96)

    def test_m02_coboundary_and_paley(self) -> None:
        self.assertTrue(compute_kn_coboundary_expansion(3)["passed"])
        k4 = compute_kn_coboundary_expansion(4)
        self.assertAlmostEqual(k4["coboundary_expansion_constant_h1"], 2.0, places=6)
        self.assertTrue(build_paley_or_cayley_expander(29)["is_ramanujan"])
        with self.assertRaises(ValueError):
            build_paley_or_cayley_expander(9)

    def test_m03_walsh_and_bent(self) -> None:
        xs = np.arange(16)
        bent = np.array([-1.0 if (((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1))) else 1.0 for x in xs])
        rb = analyze_boolean_function(4, bent)
        self.assertEqual(rb["parseval_err"], 0.0)
        self.assertAlmostEqual(rb["degree1_energy_W1"], 0.25, places=6)

    def test_m04_lp_farkas_and_scaling(self) -> None:
        A_big = np.array([[7e5, 11e5], [11e5, 7e5]])
        rb = solve_and_certify_lp(A_big, np.array([1e5, 1e5]), np.array([1.0, 1.0]))
        self.assertTrue(rb["certified"])
        self.assertLessEqual(float(np.max(A_big @ np.array(rb["primal_x"]) - np.array([1e5, 1e5]))), 1e-6)
        rt = solve_and_certify_lp(np.array([[1e-4, 1e-4]]), np.array([-5e-10]), np.array([1.0, 1.0]))
        self.assertTrue(rt["certified"])
        self.assertEqual(rt["status"], "INFEASIBLE_FARKAS_CERTIFIED")
        ru = solve_and_certify_lp(np.array([[-1.0, 0.0]]), np.array([0.0]), np.array([1.0, 0.0]))
        self.assertEqual(ru["status"], "UNBOUNDED")

    def test_m05_m06_m07_core_and_extreme_adelic(self) -> None:
        self.assertAlmostEqual(numerical_radius(np.array([[0.0, 1.0], [0.0, 0.0]])), 0.5, places=4)
        self.assertTrue(benchmark_operator_stability(128, 1e-4, 77)["passed"])
        J = np.array([[0.0, -1.0, -1.0], [-1.0, 0.0, -1.0], [-1.0, -1.0, 0.0]])
        self.assertAlmostEqual(exact_ising_ground_state(J)["ground_energy"], -1.0, places=9)
        bell = np.array([1.0, 0.0, 0.0, 1.0], dtype=np.complex128) / np.sqrt(2.0)
        self.assertEqual(schmidt_entanglement_audit(bell, 1)["schmidt_rank"], 2)
        self.assertFalse(solve_cnf_dpll(2, [[1], []])["satisfiable"])
        # Includes 4,200-digit near-unity rational regression!
        for num, den in [(2**1100, 3**700), (2**14000, 3**8833)]:
            ad = verify_adelic_product_formula(num, den)
            self.assertTrue(ad["passed"])
            self.assertTrue(ad["exact_integer_balance"])
        self.assertEqual(audit_memory_sample_regime(1000, 100_000)["regime"], "SUBQUADRATIC_MEMORY_CONSTRAINED")


class TestExpandedDisciplinesM09ToM18(unittest.TestCase):
    def test_m09_algebra_rings(self) -> None:
        rng = np.random.default_rng(11)
        A, B, C = rng.normal(size=(4, 4)), rng.normal(size=(4, 4)), rng.normal(size=(4, 4))
        self.assertLess(verify_lie_jacobi(A, B, C), 1e-12)
        self.assertTrue(verify_cayley_hamilton_2x2(rng.normal(size=(2, 2)))["passed"])
        self.assertEqual(analyze_linear_kernel(np.array([[1.0, 2.0], [2.0, 4.0]]))["nullity"], 1)

    def test_m10_algebraic_geometry(self) -> None:
        _, k = plucker_gr24(np.array([1, 2, 3, 4]), np.array([5, -1, 2, 7]))
        self.assertAlmostEqual(k, 0.0, places=12)
        self.assertEqual(audit_quadratic_discriminant_exact(1, 0, 5)["status"], "NO_REAL_OR_RATIONAL_ROOT")
        self.assertEqual(audit_quadratic_discriminant_exact(1, -3, 2)["status"], "TWO_RATIONAL_ROOTS")
        # Regression: degenerate linear case a == 0, b != 0 MUST be LINEAR_SINGLE_RATIONAL_ROOT!
        self.assertEqual(audit_quadratic_discriminant_exact(0, 2, 1)["status"], "LINEAR_SINGLE_RATIONAL_ROOT")
        self.assertEqual(audit_quadratic_discriminant_exact(0, 0, 0)["status"], "DEGENERATE_IDENTITY")
        self.assertEqual(audit_quadratic_discriminant_exact(0, 0, 5)["status"], "DEGENERATE_NO_ROOT")

    def test_m11_convex_diff_geometry(self) -> None:
        S = np.array([[2.0, 1.0], [1.0, 1.0]])
        u, v = np.array([3.0, -2.0]), np.array([1.0, 5.0])
        self.assertAlmostEqual(symplectic_form_2d(S @ u, S @ v), symplectic_form_2d(u, v), places=12)
        self.assertLess(verify_cat0_parallelogram(np.array([1, 2, 3]), np.array([-1, 0, 4]), np.array([2, 2, 1])), 1e-12)
        self.assertTrue(all(r["passed"] for r in verify_platonic_gauss_bonnet()))

    def test_m12_dynamical_ergodic(self) -> None:
        self.assertEqual(arnold_cat_period(2), 3)
        self.assertEqual(arnold_cat_period(5), 10)
        self.assertEqual(find_poincare_return_time([1, 2, 0, 4, 3], 0), 3)
        self.assertEqual(find_poincare_return_time([1, 2, 0, 4, 3], 3), 2)
        with self.assertRaises(ValueError):
            find_poincare_return_time([0, 0, 1], 0)

    def test_m13_group_representations(self) -> None:
        res = benchmark_group_representations_engine(seed=99)
        self.assertTrue(res["passed"])
        self.assertLess(res["ulam_s3_rectification"]["rectified_homomorphism_defect"], 1e-12)

    def test_m14_number_theory(self) -> None:
        bez = extended_gcd_certificate(10**30 + 7, 10**25 + 13)
        self.assertTrue(bez["certified"])
        self.assertTrue(euclid_prime_above(12)["passed"])
        self.assertTrue(generate_pell_family(2, 3, 2, 10)["passed"])
        with self.assertRaises(ValueError):
            generate_pell_family(2, 4, 2, 5)

    def test_m15_operator_algebras(self) -> None:
        rng = np.random.default_rng(21)
        A = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        B = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        self.assertTrue(verify_star_algebra_and_trace(A, B)["passed"])
        P = np.diag([1.0, 0.0, 1.0, 0.0]).astype(np.complex128)
        self.assertTrue(verify_orthogonal_projection_split(P, rng.normal(size=4) + 1j * rng.normal(size=4))["passed"])

    def test_m16_pde_harmonic_analysis(self) -> None:
        W = np.array([[0.0, 1.0, 2.0], [1.0, 0.0, 3.0], [2.0, 3.0, 0.0]])
        self.assertTrue(verify_graph_laplacian_green(W, np.array([1.0, -2.0, 3.0]), np.array([0.5, 1.5, -1.0]))["passed"])
        self.assertTrue(simulate_2d_heat_dissipation(12, 20, 0.15, 7)["passed"])
        self.assertTrue(verify_dual_grid_cauchy_riemann_harmonic(5)["passed"])
        with self.assertRaises(ValueError):
            simulate_2d_heat_dissipation(8, 5, 0.5, 1)  # violates CFL <= 0.25

    def test_m17_prob_statmech_topology(self) -> None:
        P = np.array([[0.7, 0.2], [0.3, 0.8]])
        self.assertTrue(verify_markov_chain_l1_contraction(P, np.array([1.0, 0.0]), np.array([0.0, 1.0]), 15)["passed"])
        self.assertTrue(verify_s2_simplicial_homology()["passed"])

    def test_m18_meta_unification(self) -> None:
        self.assertTrue(verify_finite_poset_adjunction(12)["passed"])
        self.assertTrue(benchmark_meta_unification_engine()["passed"])

    def test_m20_to_m23_first_principles_formal_engines(self) -> None:
        from das_math_toolkit.wavefront_ci_dag import (
            benchmark_wavefront_ci_engine,
            compute_wavefront_schedule,
        )
        from das_math_toolkit.grobner_free_normal_form import (
            benchmark_grobner_free_normal_form_engine,
            poly_mod_by_monic,
        )
        from das_math_toolkit.explicit_arith_descent import (
            benchmark_explicit_arith_descent_engine,
            padic_newton_lift,
        )
        from das_math_toolkit.red_blue_obstruction_gate import (
            benchmark_red_blue_obstruction_gate_engine,
        )

        self.assertTrue(benchmark_wavefront_ci_engine()["passed"])
        with self.assertRaises(ValueError):
            compute_wavefront_schedule({"A": ["B"], "B": ["A"]})

        self.assertTrue(benchmark_grobner_free_normal_form_engine()["passed"])
        with self.assertRaises(ValueError):
            poly_mod_by_monic([1, 2, 1], [1, 2], p=3)  # non-monic modulus

        self.assertTrue(benchmark_explicit_arith_descent_engine()["passed"])
        with self.assertRaises(ValueError):
            padic_newton_lift([0, 0, 1], p=3, root_mod_p=0, steps=2)  # singular root x^2=0

        self.assertTrue(benchmark_red_blue_obstruction_gate_engine()["passed"])


class TestFullSpectrumOrchestrationLeanAndHygiene(unittest.TestCase):
    def test_21_engines_deterministic_roundtrip_sha256(self) -> None:
        r1 = run_all_toolkit_verifications()
        r2 = run_all_toolkit_verifications()
        self.assertEqual(r1["total_engines"], 21)
        self.assertTrue(r1["all_17_engines_passed"])
        self.assertTrue(r1["all_21_engines_passed"])
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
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

    def test_lean4_full_78_theorems_zero_sorry_zero_custom_axioms(self) -> None:
        audit_path = ROOT / "results" / "lean4_universal_toolkit_audit.txt"
        self.assertTrue(audit_path.exists())
        txt = audit_path.read_text(encoding="utf-8")
        self.assertIn("leanchecker --fresh M08_UnifiedMetaAudit exit code: 0", txt)
        self.assertIn("leanchecker --fresh M19_UnifiedFullMetaAudit exit code: 0", txt)
        self.assertNotIn("sorryAx", txt)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        m19_lines = [
            ln for ln in txt.splitlines()
            if "M19_UnifiedFullMetaAudit.lean:" in ln and ("depends on axioms:" in ln or "does not depend on any axioms" in ln)
        ]
        self.assertEqual(len(m19_lines), 78, f"Expected 78 headline theorems in M19, found {len(m19_lines)}")
        for ln in m19_lines:
            if "depends on axioms:" in ln:
                bracket = ln.split("[", 1)[1].split("]", 1)[0]
                used = {a.strip() for a in bracket.split(",") if a.strip()}
                self.assertTrue(used.issubset(allowed), f"Unexpected axiom in line: {ln}")
        lean_files = sorted((ROOT / "lean").glob("*.lean"))
        self.assertEqual(len(lean_files), 19, f"Expected 19 Lean modules, found {len(lean_files)}")
        for lf in lean_files:
            code = self._strip_lean_comments(lf.read_text(encoding="utf-8"))
            self.assertNotRegex(code, r"\bsorry\b", f"Forbidden sorry in {lf.name}")
            self.assertNotRegex(code, r"\bnative_decide\b", f"Forbidden native_decide in {lf.name}")
            self.assertNotRegex(code, r"^\s*axiom\b", f"Forbidden custom axiom in {lf.name}")

    def test_secret_and_user_path_hygiene(self) -> None:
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
                    if ".lake" in p.parts or "discipline_inputs" in p.parts or "discipline_analyses" in p.parts:
                        continue
                    content = p.read_text(encoding="utf-8", errors="ignore")
                    for pat in secret_patterns:
                        self.assertIsNone(pat.search(content), f"Potential secret match in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
