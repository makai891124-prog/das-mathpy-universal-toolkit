"""Comprehensive unit, adversarial, regression, 238-theorem Lean-4-receipt, and secret-hygiene tests (v0.14.0)."""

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

    def test_m24_to_m27_cognitive_core_and_morphism_mapper(self) -> None:
        from das_math_toolkit.atg_adelic_tensor_core import benchmark_atg_adelic_tensor_core
        from das_math_toolkit.cotg_obstruction_forcing_bridge import benchmark_cotg_obstruction_forcing_bridge
        from das_math_toolkit.holographic_cut_project_monotile import (
            CutProject4D2D,
            ZPhi,
            benchmark_holographic_cut_project_monotile_engine,
        )
        from das_math_toolkit.structural_morphism_mapper import (
            benchmark_structural_morphism_mapper,
            detect_cross_domain_transfers,
            map_problem_to_core_modules,
            synthesize_expansion_blueprint,
        )

        # M24: 4D <-> 2D Hat Monotile Holography
        m24 = benchmark_holographic_cut_project_monotile_engine()
        self.assertTrue(m24["passed"])
        self.assertEqual(CutProject4D2D.lift_from_2d(CutProject4D2D.proj_phys((3, -5, 7, -11))), (3, -5, 7, -11))
        self.assertEqual((ZPhi(0, 1) * ZPhi(0, 1)), ZPhi(1, 1))

        # M25: ATG Adelic Tensor Core
        m25 = benchmark_atg_adelic_tensor_core()
        self.assertTrue(m25["passed"])

        # M26: COTG Obstruction-Forcing Bridge
        m26 = benchmark_cotg_obstruction_forcing_bridge()
        self.assertTrue(m26["passed"])

        # M27: Arithmetic Invariant Jump & LTE Certifier
        from das_math_toolkit.arithmetic_invariant_lte_certifier import (
            benchmark_arithmetic_invariant_lte_certifier,
            lte_iterated_tower_certificate,
        )
        m27_lte = benchmark_arithmetic_invariant_lte_certifier()
        self.assertTrue(m27_lte["passed"])
        self.assertTrue(lte_iterated_tower_certificate(b=2, q=1, m=3, height=2)["exact_match"])

        # M27-Meta: Cognitive-Core Structural Morphism Mapper
        m27 = benchmark_structural_morphism_mapper()
        self.assertTrue(m27["passed"])
        mapped = map_problem_to_core_modules(
            "unit_probe_quasicrystal",
            "4D bulk cut-and-project Hat monotile with Z2 chirality flip holonomy and erasure recovery",
        )
        self.assertEqual(mapped["top_modules"][0]["module_id"], "M24")
        transfers = detect_cross_domain_transfers(
            {
                "problem_id": "src_math_cotg",
                "domain": "math",
                "desk": "kourovka",
                "outcome": "PROVED",
                "title": "Finite group Schur multiplier H2 cocycle flux obstruction",
                "description": "Group cohomology cocycle holonomy obstruction forbidding global section",
            },
            [
                {
                    "problem_id": "dst_phys_gauge",
                    "domain": "physics",
                    "desk": "physlib",
                    "title": "Gauge group anomaly cocycle flux obstruction",
                    "description": "Gauge symmetry group cohomology anomaly holonomy obstruction",
                }
            ],
        )
        self.assertGreaterEqual(len(transfers), 1)
        self.assertTrue(transfers[0]["cross_disciplinary"])
        bp = synthesize_expansion_blueprint(
            [{"problem_id": "g1", "outcome": "OBSTRUCTED_GAP", "title": "Super-Wieferich p-adic LTE valuation wall"}]
        )
        self.assertEqual(bp["records_analyzed"], 1)


class TestFullSpectrumOrchestrationLeanAndHygiene(unittest.TestCase):
    def test_37_engines_deterministic_roundtrip_sha256(self) -> None:
        r1 = run_all_toolkit_verifications()
        r2 = run_all_toolkit_verifications()
        self.assertEqual(r1["toolkit_version"], "0.16.0")
        self.assertEqual(r1["total_engines"], 37)
        self.assertTrue(r1["all_17_engines_passed"])
        self.assertTrue(r1["all_21_engines_passed"])
        self.assertTrue(r1["all_25_engines_passed"])
        self.assertTrue(r1["all_26_engines_passed"])
        self.assertTrue(r1["all_27_engines_passed"])
        self.assertTrue(r1["all_28_engines_passed"])
        self.assertTrue(r1["all_29_engines_passed"])
        self.assertTrue(r1["all_30_engines_passed"])
        self.assertTrue(r1["all_31_engines_passed"])
        self.assertTrue(r1["all_32_engines_passed"])
        self.assertTrue(r1["all_33_engines_passed"])
        self.assertTrue(r1["all_34_engines_passed"])
        self.assertTrue(r1["all_35_engines_passed"])
        self.assertTrue(r1["all_36_engines_passed"])
        self.assertTrue(r1["all_37_engines_passed"])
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

    def test_lean4_full_262_theorems_zero_sorry_zero_custom_axioms(self) -> None:
        audit_path = ROOT / "results" / "lean4_universal_toolkit_audit.txt"
        self.assertTrue(audit_path.exists())
        txt = audit_path.read_text(encoding="utf-8")
        self.assertIn("leanchecker --fresh M08_UnifiedMetaAudit exit code: 0", txt)
        self.assertIn("leanchecker --fresh M19_UnifiedFullMetaAudit exit code: 0", txt)
        self.assertIn("leanchecker --fresh M38_PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core exit code: 0", txt)
        self.assertNotIn("sorryAx", txt)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        m19_matches = list(
            re.finditer(
                r"M19_UnifiedFullMetaAudit\.lean:\d+:\d+:\s+'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                txt,
                re.S,
            )
        )
        self.assertEqual(len(m19_matches), 262, f"Expected 262 headline theorems in M19, found {len(m19_matches)}")
        m24_to_m38 = [
            m for m in m19_matches
            if any(
                m.group(1).startswith(pfx)
                for pfx in (
                    "DAS.MathToolkit.M24.",
                    "DAS.MathToolkit.M25.",
                    "DAS.MathToolkit.M26.",
                    "DAS.MathToolkit.M27.",
                    "DAS.MathToolkit.M28.",
                    "DAS.MathToolkit.M29.",
                    "DAS.MathToolkit.M30.",
                    "DAS.MathToolkit.M31.",
                    "DAS.MathToolkit.M32.",
                    "DAS.MathToolkit.M33.",
                    "DAS.MathToolkit.M34.",
                    "DAS.MathToolkit.M35.",
                    "DAS.MathToolkit.M36.",
                    "DAS.MathToolkit.M37.",
                    "DAS.MathToolkit.M38.",
                )
            )
        ]
        self.assertEqual(len(m24_to_m38), 184, f"Expected 184 literal zero-axiom M24-M38 theorems, found {len(m24_to_m38)}")
        for m in m24_to_m38:
            self.assertEqual(
                m.group(2),
                "does not depend on any axioms",
                f"M24-M38 theorem must be literal zero-axiom: {m.group(1)} ({m.group(2)})",
            )
        lit_zero_all = [m for m in m19_matches if m.group(2) == "does not depend on any axioms"]
        self.assertEqual(len(lit_zero_all), 195, f"Expected 195 overall literal zero-axiom theorems, found {len(lit_zero_all)}")
        for m in m19_matches:
            if m.group(3) is not None:
                used = {a.strip() for a in m.group(3).split(",") if a.strip()}
                self.assertTrue(used.issubset(allowed), f"Unexpected axiom in {m.group(1)}: {used}")
        lean_files = sorted((ROOT / "lean").glob("*.lean"))
        self.assertEqual(len(lean_files), 34, f"Expected 34 Lean modules, found {len(lean_files)}")
        forbidden_lean = (
            ("sorry", r"\bsorry\b"),
            ("admit", r"\badmit\b"),
            ("native_decide", r"\bnative_decide\b"),
            ("unsafe", r"\bunsafe\b"),
            ("partial", r"\bpartial\b"),
            ("implemented_by", r"\bimplemented_by\b"),
            ("extern", r"\bextern\b"),
            ("ofReduceBool", r"\bofReduceBool\b"),
            ("ofReduceNat", r"\bofReduceNat\b"),
            ("trustCompiler", r"\btrustCompiler\b"),
            ("opaque", r"\bopaque\b"),
            ("axiom", r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b"),
        )
        for lf in lean_files:
            code = self._strip_lean_comments(lf.read_text(encoding="utf-8"))
            for label, pat in forbidden_lean:
                self.assertNotRegex(code, pat, f"Forbidden {label} in {lf.name}")

    def test_secret_and_user_path_hygiene(self) -> None:
        secret_patterns = [
            re.compile(r"ghp_[A-Za-z0-9]{20,}"),
            re.compile(r"github_pat_[A-Za-z0-9_]{20,}"),
            re.compile(r"hf_[A-Za-z0-9]{20,}"),
            re.compile(r"sk-[A-Za-z0-9]{20,}"),
            re.compile(r"AIza[0-9A-Za-z\-_]{30,}"),
            re.compile(r"-----BEGIN (RSA |EC |OPENSSH )?PRIVATE KEY-----"),
            re.compile(r"[A-Za-z]:\\Users\\"),
            re.compile(r"[A-Za-z]:/Users/"),
            re.compile(r"/home/[A-Za-z0-9._-]+/"),
            re.compile(r"/Users/[A-Za-z0-9._-]+/"),
        ]
        scan_dirs = [
            ROOT / "das_math_toolkit",
            ROOT / "experiments",
            ROOT / "tests",
            ROOT / "lean",
            ROOT / "results",
            ROOT / "docs",
        ]
        scan_files = [
            ROOT / "README.md",
            ROOT / "pyproject.toml",
            ROOT / "lean" / "lakefile.toml",
        ]
        targets = [p for p in scan_files if p.is_file()]
        for d in scan_dirs:
            if not d.exists():
                continue
            for p in d.rglob("*"):
                if p.is_file() and p.suffix in {".py", ".lean", ".toml", ".md", ".tex", ".json", ".txt"}:
                    if ".lake" in p.parts or "discipline_inputs" in p.parts or "discipline_analyses" in p.parts:
                        continue
                    targets.append(p)
        for p in targets:
            content = p.read_text(encoding="utf-8", errors="ignore")
            for pat in secret_patterns:
                self.assertIsNone(pat.search(content), f"Potential secret/path match ({pat.pattern}) in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
