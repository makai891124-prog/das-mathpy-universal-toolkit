"""M27-Meta / Cognitive-Core Structural Morphism Mapper & Cross-Domain Transfer Engine (v0.16.0).

Turns `das-mathpy-universal-toolkit` from a static library into an active mathematical
cognitive core capable of:
  1. Extracting a deterministic 7-dimensional Canonical Structural Signature from any
     formal Lean statement, mathematical conjecture, or theoretical physics theorem;
  2. Mapping problems to optimal core modules (`M01`–`M18`, `M20`–`M38`) via functorial
     resonance and computing explicit per-axis Structural Gap Vectors;
  3. Discovering cross-domain transfer hypotheses (Math <-> Theoretical Physics,
     Number Theory <-> Gauge/QFT, Hat Quasicrystal Holography <-> HQEC/Spin Glass)
     from BOTH successful proofs AND diagnosed obstruction/failure contours;
  4. Synthesizing next-generation tool expansion blueprints (`M39+`) directly from
     empirical failure/gap contours.

Zero external dependencies (Python standard library only); deterministic SHA-256 receipts.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import asdict, dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


STRUCTURAL_AXES: Tuple[str, ...] = (
    "D1_SymmetryGroup",
    "D2_CohomologyObstruction",
    "D3_AdelicArithmetic",
    "D4_HolographicProjection",
    "D5_DualityForcing",
    "D6_OperatorHarmonic",
    "D7_ConstructiveProofShape",
)


@dataclass(frozen=True)
class CoreModuleProfile:
    """Formal structural profile of one verified cognitive-core toolkit module."""

    module_id: str
    name: str
    discipline: str
    signature: Tuple[float, float, float, float, float, float, float]
    input_premises: Tuple[str, ...]
    output_invariants: Tuple[str, ...]
    obstruction_boundaries: Tuple[str, ...]
    transfer_domains: Tuple[str, ...]
    lean_module: str


# All 36 module profiles covering 37 verified engines (`M01`–`M07`, `M09`–`M18`, `M20`–`M38`; `M27` maps to 2 engines, `M08` legacy excluded).
CORE_MODULE_PROFILES: Tuple[CoreModuleProfile, ...] = (
    CoreModuleProfile(
        module_id="M01",
        name="TensorBilinearRank",
        discipline="TCS_FastAlgebra",
        signature=(0.25, 0.05, 0.40, 0.15, 0.25, 0.30, 0.35),
        input_premises=("bilinear_map", "tensor_contraction", "ring_multiplication"),
        output_invariants=("bilinear_rank_upper_bound", "kronecker_submultiplicativity"),
        obstruction_boundaries=("border_rank_vs_rank_gap", "asymptotic_laser_method"),
        transfer_domains=("fast_matrix_multiplication", "quantum_tensor_networks", "adelic_rank"),
        lean_module="M01_TensorBilinearRank",
    ),
    CoreModuleProfile(
        module_id="M02",
        name="CoboundaryExpanderSheaf",
        discipline="Combinatorics_Topology",
        signature=(0.25, 0.90, 0.05, 0.20, 0.45, 0.15, 0.30),
        input_premises=("simplicial_complex", "z2_cochain", "graph_lift"),
        output_invariants=("h1_coboundary_expansion", "1wl_lift_indistinguishability"),
        obstruction_boundaries=("high_dim_hd_expander_construction",),
        transfer_domains=("ldpc_quantum_codes", "sheaf_consistency", "gauge_plaquettes"),
        lean_module="M02_CoboundaryExpanderSheaf",
    ),
    CoreModuleProfile(
        module_id="M03",
        name="FourierBooleanInfo",
        discipline="Discrete_Harmonic_Analysis",
        signature=(0.20, 0.15, 0.15, 0.25, 0.35, 0.85, 0.40),
        input_premises=("boolean_cube", "walsh_characters", "spectral_energy"),
        output_invariants=("parseval_identity", "degree1_sensitivity_separation"),
        obstruction_boundaries=("non_abelian_fourier_leakage",),
        transfer_domains=("quantum_boolean_circuits", "parity_obstruction", "communication_complexity"),
        lean_module="M03_FourierBooleanInfo",
    ),
    CoreModuleProfile(
        module_id="M04",
        name="ConvexDualityPolytope",
        discipline="Convex_Optimization",
        signature=(0.05, 0.10, 0.15, 0.15, 0.95, 0.10, 0.50),
        input_premises=("linear_inequalities", "polytope_constraints", "primal_dual_pair"),
        output_invariants=("weak_duality_bound", "farkas_infeasibility_certificate"),
        obstruction_boundaries=("nonconvex_sdp_hierarchy_blowup",),
        transfer_domains=("extremal_graph_domination", "bell_polytope_facets", "sieve_linear_programs"),
        lean_module="M04_ConvexDualityPolytope",
    ),
    CoreModuleProfile(
        module_id="M05",
        name="OperatorStabilityUlam",
        discipline="Functional_Analysis",
        signature=(0.20, 0.10, 0.05, 0.15, 0.35, 0.90, 0.25),
        input_premises=("isometry_semigroup", "matrix_commutator", "numerical_radius"),
        output_invariants=("linear_drift_certificate", "wagner_polynomial_identity"),
        obstruction_boundaries=("infinite_dim_compact_perturbation",),
        transfer_domains=("open_quantum_dynamics", "approx_representation_stability"),
        lean_module="M05_OperatorStabilityUlam",
    ),
    CoreModuleProfile(
        module_id="M06",
        name="SpinGlassQuantumBounds",
        discipline="Mathematical_Physics",
        signature=(0.30, 0.45, 0.05, 0.35, 0.55, 0.80, 0.35),
        input_premises=("ising_couplings", "bipartite_quantum_state", "schmidt_spectrum"),
        output_invariants=("frustrated_ground_energy_bound", "bell_non_separability"),
        obstruction_boundaries=("np_hard_arbitrary_3d_spin_glass",),
        transfer_domains=("frustrated_gauge_plaquettes", "holographic_entanglement", "maxcut_forcing"),
        lean_module="M06_SpinGlassQuantumBounds",
    ),
    CoreModuleProfile(
        module_id="M07",
        name="LogicSearchMemoryBarriers",
        discipline="Logic_InfoTheory",
        signature=(0.05, 0.15, 0.55, 0.20, 0.40, 0.10, 0.85),
        input_premises=("finite_pigeonhole", "cnf_clauses", "rational_valuations"),
        output_invariants=("memory_collision_barrier", "unit_prop_soundness", "adelic_product"),
        obstruction_boundaries=("zfc_independence_sigma12", "proof_complexity_exponential"),
        transfer_domains=("sat_refutation", "formal_verification_gates", "ostrowski_balance"),
        lean_module="M07_LogicSearchMemoryBarriers",
    ),
    CoreModuleProfile(
        module_id="M09",
        name="AlgebraHomologicalRings",
        discipline="Abstract_Algebra",
        signature=(0.70, 0.30, 0.35, 0.10, 0.20, 0.65, 0.40),
        input_premises=("matrix_ring", "lie_bracket", "linear_homomorphism"),
        output_invariants=("lie_jacobi_identity", "cayley_hamilton", "kernel_submodule"),
        obstruction_boundaries=("non_noetherian_syzygy_chain",),
        transfer_domains=("poisson_bracket_mechanics", "gauge_lie_algebras", "qft_commutators"),
        lean_module="M09_AlgebraHomologicalRings",
    ),
    CoreModuleProfile(
        module_id="M10",
        name="AlgebraicComplexGeometry",
        discipline="Algebraic_Geometry",
        signature=(0.35, 0.25, 0.55, 0.35, 0.20, 0.25, 0.30),
        input_premises=("grassmannian_plucker", "homogeneous_quadric", "polynomial_discriminant"),
        output_invariants=("plucker_quadric_zero", "projective_invariance", "no_rational_root"),
        obstruction_boundaries=("higher_genus_rational_points_faltings",),
        transfer_domains=("twistor_space_physics", "amplituhedron_grassmannian", "diophantine_obstruction"),
        lean_module="M10_AlgebraicComplexGeometry",
    ),
    CoreModuleProfile(
        module_id="M11",
        name="ConvexMetricDifferentialGeom",
        discipline="Differential_Metric_Geometry",
        signature=(0.45, 0.25, 0.10, 0.40, 0.55, 0.70, 0.30),
        input_premises=("sl2_action", "symplectic_form", "cat0_metric", "polyhedral_angle_defect"),
        output_invariants=("symplectic_preservation", "cat0_parallelogram", "discrete_gauss_bonnet"),
        obstruction_boundaries=("riemannian_4d_scalar_curvature_rigidity",),
        transfer_domains=("hamiltonian_mechanics", "regge_discrete_gravity", "hyperbolic_holography"),
        lean_module="M11_ConvexMetricDifferentialGeom",
    ),
    CoreModuleProfile(
        module_id="M12",
        name="DynamicalErgodicTheory",
        discipline="Dynamical_Systems",
        signature=(0.25, 0.15, 0.30, 0.65, 0.40, 0.45, 0.35),
        input_premises=("hyperbolic_torus_map", "finite_bijection", "lyapunov_functional"),
        output_invariants=("birkhoff_telescoping", "poincare_recurrence", "arnold_cat_period"),
        obstruction_boundaries=("ergodic_mixing_rate_open_gaps",),
        transfer_domains=("hat_monotile_inflation_sl2", "statmech_recurrence", "renormalization_flow"),
        lean_module="M12_DynamicalErgodicTheory",
    ),
    CoreModuleProfile(
        module_id="M13",
        name="GroupTheoryRepresentations",
        discipline="Group_Theory",
        signature=(0.95, 0.45, 0.15, 0.15, 0.25, 0.35, 0.35),
        input_premises=("group_axioms", "group_homomorphism", "finite_nonabelian_action"),
        output_invariants=("normal_kernel", "sign_homomorphism", "haar_left_invariance"),
        obstruction_boundaries=("infinite_burnside_word_problem",),
        transfer_domains=("pati_salam_sm_gauge_reps", "kourovka_group_problems", "crystal_point_groups"),
        lean_module="M13_GroupTheoryRepresentations",
    ),
    CoreModuleProfile(
        module_id="M14",
        name="NumberTheoryArithmetic",
        discipline="Number_Theory",
        signature=(0.15, 0.10, 0.95, 0.25, 0.25, 0.15, 0.55),
        input_premises=("integer_divisibility", "prime_factorization", "pell_diophantine", "norm_form"),
        output_invariants=("bezout_certificate", "euclid_prime_infinitude", "lagrange_four_square"),
        obstruction_boundaries=("super_wieferich_open_wall", "goldbach_twin_prime_barrier"),
        transfer_domains=("quadratic_number_fields_zphi", "oeis_recurrence_invariants", "lte_lifting"),
        lean_module="M14_NumberTheoryArithmetic",
    ),
    CoreModuleProfile(
        module_id="M15",
        name="OperatorAlgebrasFreeProb",
        discipline="Operator_Algebras",
        signature=(0.55, 0.30, 0.10, 0.20, 0.35, 0.95, 0.30),
        input_premises=("matrix_star_algebra", "tracial_state", "orthogonal_projection"),
        output_invariants=("faithful_trace_positivity", "commutator_trace_zero_obstruction", "pythagorean_split"),
        obstruction_boundaries=("connes_embedding_mip_star_barrier",),
        transfer_domains=("qft_pauli_clifford_algebras", "quantum_channel_tomography", "bmv_trace_words"),
        lean_module="M15_OperatorAlgebrasFreeProb",
    ),
    CoreModuleProfile(
        module_id="M16",
        name="PDEHarmonicAnalysis",
        discipline="PDE_Analysis",
        signature=(0.15, 0.20, 0.15, 0.30, 0.45, 0.90, 0.30),
        input_premises=("graph_laplacian", "discrete_divergence", "cauchy_riemann_pair"),
        output_invariants=("greens_first_identity", "mass_conservation", "harmonic_max_principle"),
        obstruction_boundaries=("3d_navier_stokes_regularity", "continuum_ym_mass_gap"),
        transfer_domains=("noether_flux_conservation", "discrete_maxwell_em", "heat_kernel_bounds"),
        lean_module="M16_PDEHarmonicAnalysis",
    ),
    CoreModuleProfile(
        module_id="M17",
        name="ProbabilityStatMechTopology",
        discipline="Probability_StatMech_Topology",
        signature=(0.20, 0.55, 0.15, 0.25, 0.50, 0.65, 0.40),
        input_premises=("markov_kernel", "simplicial_boundary_d2", "euler_characteristic"),
        output_invariants=("dobrushin_l1_contraction", "jensen_variance_nonneg", "boundary_sq_zero"),
        obstruction_boundaries=("sle_continuum_conformal_invariance_zfc",),
        transfer_domains=("boltzmann_statmech", "brownian_discrete_skeleton", "topological_phases"),
        lean_module="M17_ProbabilityStatMechTopology",
    ),
    CoreModuleProfile(
        module_id="M18",
        name="UnifiedMetaUnification",
        discipline="Category_Theory_Meta",
        signature=(0.55, 0.65, 0.20, 0.35, 0.50, 0.40, 0.65),
        input_premises=("functor_pair", "natural_transformation", "adjunction", "chain_complex"),
        output_invariants=("isomorphism_preservation", "triangle_identities", "cohomology_functoriality"),
        obstruction_boundaries=("higher_infinity_topos_coherence",),
        transfer_domains=("cross_domain_functorial_transfer", "tqft_monoidal_functors", "tcop_presheaf"),
        lean_module="M18_UnifiedMetaUnification",
    ),
    CoreModuleProfile(
        module_id="M20",
        name="WavefrontCIDAG",
        discipline="Formal_Engineering",
        signature=(0.10, 0.20, 0.10, 0.25, 0.40, 0.10, 0.90),
        input_premises=("module_dependency_dag", "ci_closure_budget"),
        output_invariants=("topological_wavefront_schedule", "closure_cap_check"),
        obstruction_boundaries=("hard_ci_closure_limit_1024",),
        transfer_domains=("remote_lean_replay_optimization", "parallel_proof_decomposition"),
        lean_module="M19_UnifiedFullMetaAudit",
    ),
    CoreModuleProfile(
        module_id="M21",
        name="GrobnerFreeNormalForm",
        discipline="CharP_Polynomial_Algebra",
        signature=(0.25, 0.15, 0.90, 0.10, 0.25, 0.20, 0.70),
        input_premises=("monic_polynomial_char_p", "frobenius_endomorphism", "mod_by_monic"),
        output_invariants=("grobner_free_normal_form", "char_p_frobenius_rank"),
        obstruction_boundaries=("non_monic_high_var_elimination",),
        transfer_domains=("function_field_goldbach_lx3", "finite_field_codes", "char2_lean_tactics"),
        lean_module="M25_ATG_AdelicTensorCore",
    ),
    CoreModuleProfile(
        module_id="M22",
        name="ExplicitArithDescent",
        discipline="Number_Field_Descent",
        signature=(0.15, 0.10, 0.95, 0.20, 0.30, 0.10, 0.75),
        input_premises=("integer_polynomial", "bareiss_pivot", "hensel_lift"),
        output_invariants=("denominator_free_det", "padic_newton_certificate"),
        obstruction_boundaries=("singular_ramified_root_obstruction",),
        transfer_domains=("algebraic_number_field_norms", "oeis_lte_valuations", "exact_lean_decide"),
        lean_module="M25_ATG_AdelicTensorCore",
    ),
    CoreModuleProfile(
        module_id="M23",
        name="RedBlueObstructionGate",
        discipline="Adversarial_Falsification",
        signature=(0.15, 0.45, 0.30, 0.20, 0.70, 0.20, 0.95),
        input_premises=("frozen_statement", "closure_size", "finite_witness_search"),
        output_invariants=("go_refute_nogo_verdict", "zfc_closure_frontier_gate"),
        obstruction_boundaries=("undecidable_halting_search",),
        transfer_domains=("red_blue_local_model_calibration", "problem_contour_classification"),
        lean_module="M26_COTG_ObstructionForcingBridge",
    ),
    CoreModuleProfile(
        module_id="M24",
        name="HolographicCutProjectMonotile",
        discipline="Quasicrystal_Holography",
        signature=(0.45, 0.65, 0.75, 0.98, 0.40, 0.45, 0.60),
        input_premises=("zphi_golden_ring", "4d_bulk_lattice", "internal_acceptance_window", "chiral_flip"),
        output_invariants=("lossless_4d_2d_bijection", "phi4_perron_ratio", "chiral_holonomy_obstruction", "window_erasure_recovery"),
        obstruction_boundaries=("continuous_spectre_cech_deformation", "3d_aperiodic_monotile_open"),
        transfer_domains=("quasicrystal_hqec_codes", "ads_cft_discrete_holography", "z2_chirality_bundle", "quadratic_diophantine_windows"),
        lean_module="M24_HolographicCutProjectMonotile",
    ),
    CoreModuleProfile(
        module_id="M25",
        name="ATG_AdelicTensorCore",
        discipline="Adelic_Tensor_Geometry",
        signature=(0.15, 0.15, 0.98, 0.20, 0.25, 0.15, 0.55),
        input_premises=("adelic", "ostrowski", "projective", "frobenius", "bareiss", "companion", "modbymonic", "tensor"),
        output_invariants=("adelic_product_balance", "kronecker_rank_submult", "char2_square_cancel", "companion_norm_invariance"),
        obstruction_boundaries=("analytic_l_function_zero_free_region", "grh_unconditional_wall"),
        transfer_domains=("analytic_number_theory_sieves", "gauge_monodromy_p1", "quasicrystal_ring_arithmetic", "theta_sum_identities"),
        lean_module="M25_ATG_AdelicTensorCore",
    ),
    CoreModuleProfile(
        module_id="M26",
        name="COTG_ObstructionForcingBridge",
        discipline="Group_Cohomology_Forcing",
        signature=(0.85, 0.98, 0.25, 0.45, 0.92, 0.50, 0.70),
        input_premises=("local_chart_cover", "two_cocycle_flux", "cyclic_z2_torsor", "forcing_chisel_bounds"),
        output_invariants=("no_global_lift_theorem", "schur_commutator_gauge_invariance", "lorentzian_inertia_obstruction", "farkas_two_domination"),
        obstruction_boundaries=("5_coord_mols10_shadow_explosion", "unconditional_ramsey_asymptotics"),
        transfer_domains=("dijkgraaf_witten_tqft_anomaly", "z2_gauge_confinement", "pauli_stabilizer_contextuality", "extremal_combinatorics_forcing"),
        lean_module="M26_COTG_ObstructionForcingBridge",
    ),
    CoreModuleProfile(
        module_id="M27",
        name="ArithmeticInvariantJumpAndLTECertifier",
        discipline="Constructive_Adelic_Lifting",
        signature=(0.25, 0.25, 0.98, 0.15, 0.45, 0.15, 0.98),
        input_premises=("divisibility_witness", "order_3_wieferich_base", "stepwise_invariant_jump", "coprime_bezout_pair"),
        output_invariants=("lte_tower_m_adic_lifting", "wieferich_p2_obstruction_iff", "telescoping_jump_certificate", "constructive_crt_recombination"),
        obstruction_boundaries=("infinite_super_wieferich_density", "unbounded_prime_jump_search"),
        transfer_domains=("oeis_order_3_wieferich", "padic_hensel_towers", "modular_period_forcing", "zero_axiom_number_theory"),
        lean_module="M27_ArithmeticInvariantJumpAndLTECertifier",
    ),
    CoreModuleProfile(
        module_id="M28",
        name="DualEnvelopePotentialConnection",
        discipline="Dual_Optimization_Potential_Geometry",
        signature=(0.25, 0.72, 0.10, 0.65, 0.98, 0.85, 0.92),
        input_premises=("upper_concave_envelope", "ridge_visibility_test", "periodic_heat_kernel", "weighted_peak_connection"),
        output_invariants=("sign_flip_equivalence_nogo", "envelope_trap_exclusion", "heat_mass_tv_max_bounds", "metadynamics_escape", "barycenter_holonomy_gauge_invariance"),
        obstruction_boundaries=("high_dim_ray_casting_curse", "nonzero_holonomy_no_flat_potential", "naive_local_sign_flip_trap"),
        transfer_domains=("cev_skyline_problem_capture", "coarse_to_fine_curriculum", "primal_dual_optimization", "gauge_connection_transfer"),
        lean_module="M28_DualEnvelopePotentialConnection",
    ),
    CoreModuleProfile(
        module_id="M29",
        name="MultiDimDualEnvelopeAndNonAbelianHolonomy",
        discipline="NonAbelian_Holonomy_Schur_Abel_Duality",
        signature=(0.82, 0.88, 0.62, 0.58, 0.96, 0.86, 0.95),
        input_premises=("int_rat_2d_support_plane", "quaternion_q8_holonomy", "schur_complement_energy", "discrete_abel_single_crossing", "odd_cycle_vertex_potential"),
        output_invariants=("multidim_envelope_exclusion", "euler_4sq_left_gram_norm", "pure_gauge_conjugation_invariants", "noncomm_affine_pair_sep", "schur_144_65_lb", "abel_moment_dominance"),
        obstruction_boundaries=("raw_octonion_nonassociativity", "speculative_drop_tv_bias", "high_dim_convex_hull_exponential"),
        transfer_domains=("nonabelian_gauge_holonomy", "signed_cycle_conflict_pricing", "spectral_sieve_moments", "hypercomplex_left_envelope"),
        lean_module="M29_MultiDimDualEnvelopeAndNonAbelianHolonomy",
    ),
    CoreModuleProfile(
        module_id="M30",
        name="GeneralOddCycleAbelAndOctonionCore",
        discipline="Strong_Duality_Abel_CayleyDickson_Streaming",
        signature=(0.86, 0.90, 0.72, 0.64, 0.98, 0.88, 0.98),
        input_premises=("odd_signed_cycle_list", "n_cell_weighted_schur", "d_dim_barycentric_polytope", "wpow_abel_single_crossing", "octonion_cd3_sedenion_cd4", "atomic_budget_ledger"),
        output_invariants=("odd_cycle_strong_duality", "r27cube_80cell_144_65", "all_order_k_ge_3_dichotomy", "l8_gram_norm_I8", "sedenion_zero_divisor", "su2_overrelax_trace", "atomic_budget_invariant"),
        obstruction_boundaries=("sedenion_zero_divisors_no_norm_comp", "det1_not_symplectic_shear", "hdc_cyclic_wraparound", "iqp_greedy_2k_gap"),
        transfer_domains=("streaming_wavefront_execution", "spectral_obstruction_forcing", "cayley_dickson_hypercomplex", "lattice_gauge_overrelaxation", "quantum_hitting_set_bounds"),
        lean_module="M30_GeneralOddCycleAbelAndOctonionCore",
    ),
    CoreModuleProfile(
        module_id="M31",
        name="NonCommDeltaMoufangBlochAndBudgetCore",
        discipline="NonCommutative_Algebra_QEC_Frontier_Invariants",
        signature=(0.90, 0.92, 0.68, 0.72, 0.94, 0.96, 0.99),
        input_premises=("mat2_noncomm_delta_operator", "budget_op_trace", "octonion_cd3_sedenion_cd4", "qec_bloch_pauli_channel", "z2_group_averaging", "speculative_rejection_branch"),
        output_invariants=("mat2_intertwining_fold_telescoping", "budget_trace_spent_plus_reserved_le_cap", "degen_8square_norm_multiplicative", "sedenion_moufang_and_alt_failure", "bloch_multiplier_norm_iff", "mobius_zero_global_section", "speculative_drift_2a_minus_a2"),
        obstruction_boundaries=("sedenion_no_moufang_or_alternativity", "pauli_peq_trace_ambiguity", "kronecker_rank1_vs_rank4_collapse", "amp_untracked_grad_inflation", "quotient_word_50pct_cap"),
        transfer_domains=("noncommutative_operator_folding", "quantum_error_correction", "group_equivariant_metric_averaging", "pauli_propagation_truncation", "speculative_decoding_bias"),
        lean_module="M31_NonCommDeltaMoufangBlochAndBudgetCore",
    ),
    CoreModuleProfile(
        module_id="M32",
        name="UniversalOctAltMat3MarkovSpecAnd29RepoCore",
        discipline="Universal_Alternativity_Mat3_Markov_29Repo_Synergy",
        signature=(0.91, 0.89, 0.78, 0.82, 0.96, 0.95, 1.00),
        input_premises=("octonion_cd3_universal", "mat3_noncomm_delta_operator", "speculative_markov_tstep_chain", "dirac_ratio_and_taylor_radius", "zsqrt5_icosahedral_frame", "mahler_polar_volume_r27"),
        output_invariants=("cd3_left_right_alternativity_universal", "mat3_intertwining_fold_telescoping", "speculative_tstep_drift_and_monotone", "dirac_sup_one_and_taylor_x4", "icosahedral_spherical_5design_43_300", "mahler_8_vs_27_4", "r27_axis_swap_energy_collapse"),
        obstruction_boundaries=("dirac_no_uniform_contraction_lt_1", "taylor_diverges_at_p_2mc", "euler_char_insufficient_for_collapse", "rank1_quat_proj_z2_sign_collision"),
        transfer_domains=("hypercomplex_alternativity", "3d_noncomm_operator_folding", "markov_speculative_convergence", "spherical_design_bloch_frames", "convex_mahler_polar_duality"),
        lean_module="M32_UniversalOctAltMat3MarkovSpecAnd29RepoCore",
    ),
    CoreModuleProfile(
        module_id="M33",
        name="OctMoufangMatNMathpyTop4AndRealAbelCore",
        discipline="Moufang_Loops_ArbitraryDim_Operators_Reversible_And_Mahler",
        signature=(0.94, 0.90, 0.80, 0.78, 0.97, 0.95, 1.00),
        input_premises=("octonion_cd3_teichmuller", "vec_n_mat_n_arbitrary_dim", "mathpy_140_238_227_376_finite_core", "thorp_shuffle_bijection", "sk_triangle_gauge", "fredkin_reversible_box_transport", "half_int_abel_mahler_all_n"),
        output_invariants=("cd3_flexible_left_right_middle_moufang_universal", "general_vec_n_delta_and_mat_n_fold", "replica_pigeonhole_barrier", "thorp_2k_bijection_4card_marginal", "sk_8state_frustration_gap", "box_transport_fredkin_reversible", "fsg_half_int_all_m_abel", "inhom_markov_upper_envelope", "mahler_all_n_ge_2_strict"),
        obstruction_boundaries=("thorp_2step_16_lt_24_full_law", "and_gate_irreversible_collision", "gaussian_continuum_out_of_scope", "navier_stokes_3d_out_of_scope"),
        transfer_domains=("moufang_loop_algebra", "arbitrary_dim_operator_folding", "reversible_computing_gates", "spin_glass_frustration", "high_dim_convex_mahler"),
        lean_module="M33_OctMoufangMatNMathpyTop4AndRealAbelCore",
    ),
    CoreModuleProfile(
        module_id="M34",
        name="Thorp8MahlerDualAndMathpyQ6To15Core",
        discipline="DeBruijn_Thorp_Mahler_Duality_MUB_SyntacticMonoids_And_NoFlushStreaming",
        signature=(0.95, 0.91, 0.84, 0.80, 0.98, 0.96, 1.00),
        input_premises=("thorp_2powr_de_bruijn", "mahler_cube_cross_polytope", "mathpy_134_113_157_266_281_finite_core", "eisenstein_f6_hadamard", "alpha2_hadwiger_bound", "quarter_int_abel_81_gt_16", "lazy_noflush_live_root"),
        output_invariants=("thorp_2powr_exact_marginal_and_8card_4096_lt_8fact", "mahler_4n_over_nfact_polar_dual_and_submult", "monoid_aperiodic_vs_z2_parity", "vdw_2x2_exact_and_k4_c4_k3_matchings", "alpha2_n_le_2chi_and_c5_boundary", "f6_eisenstein_gram_6i_mub_d_plus_1", "k4_ising_16state_frustration_gap", "fsg_quarter_int_all_m_abel", "vec_n_t_step_contraction", "noflush_lazy_root_dominance"),
        obstruction_boundaries=("thorp_8card_3step_4096_lt_40320_full_law", "mub_dim6_m_le_3_excluded_out_of_scope", "general_star_height_3_out_of_scope", "general_fpras_out_of_scope", "large_hadwiger_construction_out_of_scope", "parisi_diffusion_out_of_scope"),
        transfer_domains=("card_shuffle_de_bruijn_mixing", "symmetric_mahler_convex_duality", "mutually_unbiased_bases_mub", "finite_monoid_star_height", "streaming_dag_noflush_memory"),
        lean_module="M34_Thorp8MahlerDualAndMathpyQ6To15Core",
    ),
    CoreModuleProfile(
        module_id="M35",
        name="FalseSharingAdaptiveMathpyQ16To25Core",
        discipline="FalseSharing_AdaptiveFlush_GrothendieckZInt_Welch_And_MathpyQ16To25",
        signature=(0.96, 0.92, 0.85, 0.82, 0.99, 0.97, 1.00),
        input_premises=("chunk_lifetime_coupling", "adaptive_flush_theta", "grothendieck_zint_ring", "mathpy_126_229_017_218_260_finite_core", "thorp_2powr_two_sided_bijection", "mahler_strict_submult", "eighth_int_abel_brackets", "welch_gram_cauchy_schwarz"),
        output_invariants=("false_sharing_3phase_exact_penalty", "adaptive_flush_theta_monotone", "psd_shift_s_ge_1_and_rank1_obstruction", "ks_3state_4state_tree_sep", "pi_convergent_unimodular_bracket", "ising_1d_all_n_dobrushin", "penrose_schwarzschild_rn_rigidity", "thorp_2powr_both_inverses", "mahler_strict_submult_m_n_ge_1", "fsg_eighth_int_all_m_abel", "vec_n_inhom_t_step_envelope", "list_cs_and_sic_welch_bound"),
        obstruction_boundaries=("chunk_false_sharing_unflush_penalty", "theta_1_4_loses_12of20_individual_peaks", "general_psd_ext_complexity_out_of_scope", "general_2d_random_bond_ising_out_of_scope", "continuum_pi_mu_out_of_scope", "full_spacetime_penrose_out_of_scope"),
        transfer_domains=("streaming_adaptive_flush_pareto", "zero_propext_grothendieck_zint", "kesten_stigum_tree_broadcast", "diophantine_convergent_brackets", "sic_povm_welch_bounds"),
        lean_module="M35_FalseSharingAdaptiveMathpyQ16To25Core",
    ),
    CoreModuleProfile(
        module_id="M36",
        name="LifetimePinningMathpyQ26To30Core",
        discipline="LifetimePinning_FineTheta_MathpyQ26To30_SixteenthAbel_MahlerBinom_And_WelchETF",
        signature=(0.97, 0.93, 0.87, 0.84, 0.99, 0.98, 1.00),
        input_premises=("lifetime_pinning_gap_delta", "fine_rational_theta_chain", "anderson_disorder_gershgorin", "sl2z_mobius_voa_energy", "f2_reduced_word_trace", "hochschild_m2_derivation", "simplicial_nerve_eckmann_hilton", "sixteenth_int_abel_brackets", "mahler_central_binom", "thorp_2powr_deck", "vec_n_lyapunov_budget", "tetrahedral_welch_etf"),
        output_invariants=("pinning_gap_penalty_le_sa_delta", "fine_theta_7step_monotone_chain", "anderson_1d_dimer_and_4cycle_psd", "sl2z_det_closure_and_unitary_cm", "f2_faithful_trace_cyclicity", "hochschild_d2d1_zero_and_m2_leibniz", "delta3_6_face_identities_and_type_eh", "fsg_sixteenth_int_m32_zero_all_m", "central_binom_4n_sandwich_and_rec", "thorp_2powr_deck_conservation", "vec_n_lyapunov_and_budget_inv", "tetrahedral_parseval_4x_identity"),
        obstruction_boundaries=("no_single_static_theta_delta_wins_all_scales", "anderson_continuum_localization_out_of_scope", "full_voa_modularity_out_of_scope", "general_free_group_factor_iso_out_of_scope", "thomason_model_structure_out_of_scope", "higher_dim_sic_povm_out_of_scope"),
        transfer_domains=("lifetime_aware_dag_pinning", "discrete_anderson_gershgorin", "sl2z_mobius_and_hochschild", "eckmann_hilton_nerve_algebra", "equiangular_tight_frame_parseval"),
        lean_module="M36_LifetimePinningMathpyQ26To30Core",
    ),
    CoreModuleProfile(
        module_id="M37",
        name="AdaptiveScaleMathpyQ31To40Core",
        discipline="AdaptiveScale_HeldOut_MathpyQ31To40_ThirtySecondAbel_SharpBinom_ThorpOrbit_And_MercedesETF",
        signature=(0.98, 0.94, 0.88, 0.86, 0.99, 0.99, 1.00),
        input_premises=("adaptive_scale_rule_table", "disjoint_index_split", "quartic_local_squarefree", "onetape_crossing_exponent", "oriented_graph_seymour", "geometric_euler_factor", "triangular_jacobian", "thirtysecond_int_abel_brackets", "central_binom_sq_sandwich", "thorp_burnside_orbit", "inhom_vecn_budget_mono", "zsqrt3_mercedes_etf"),
        output_invariants=("selector_theta4_and_joint_mono", "interval_split_disjoint_10_10", "quartic_4_9_25_nondiv_core", "t4_lt_t5_and_crossing_sum_bound", "seymour_all27_3v_and_c5sq_witness", "euler_factor_id_and_n4_n7_n8", "triangular_inv_and_unitri_det1", "fsg_thirtysecond_int_m64_zero_all_m", "sharp_2n1_4n1_binom_sq_sandwich", "thorp_orbit_count_and_deck_roundtrip", "inhom_vecn_env_and_budget_mono", "mercedes_zsqrt3_welch_parseval_6x"),
        obstruction_boundaries=("static_10seed_selectors_fail_heldout_phase19", "full_powerfree_sieve_out_of_scope", "full_onetape_turing_sim_out_of_scope", "general_seymour_conjecture_out_of_scope", "analytic_zero_free_strip_out_of_scope", "noncoordinate_c4_counterexample_out_of_scope"),
        transfer_domains=("heldout_adaptive_dag_scheduling", "local_obstruction_sieve_arith", "oriented_graph_second_neighborhood", "burnside_involution_orbits", "algebraic_extension_tight_frames"),
        lean_module="M37_AdaptiveScaleMathpyQ31To40Core",
    ),
    CoreModuleProfile(
        module_id="M38",
        name="PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core",
        discipline="PowerSweep_3Split_DynamicConsumer_CryptoDH_RSA55_QuantumPauli_IQP_MathpyQ41To50_FSG64_VecN_ThorpK_PythWelch",
        signature=(0.99, 0.96, 0.96, 0.90, 0.99, 1.00, 1.00),
        input_premises=("three_split_disjoint_indices", "consumer_zero_eviction_model", "mod4_mod8_squares", "catalan_alternating_sums", "prime_sumset_2357", "primorial_2_6_30", "totient_and_dh_rsa55", "pauli_symplectic_gf2", "iqp_z4_phase_and_h3_cover", "fsg_rational_bracket_1_64", "contractive_vecn_kround_thorp", "pythagorean_2d_welch_frame"),
        output_invariants=("three_split_disjoint_and_paired_sign_mono", "consumer_zero_eviction_peak_drop", "mod4_mod8_sum_of_squares_obstruction", "catalan_g0_g5_rational_bracket", "ostmann_2357_non_sumset_and_witness", "jacobsthal_g2_g6_g30_exact", "dh_rsa55_roundtrip_all_m_and_phi14_empty", "clifford_symplectic_invariance_and_comm", "iqp_parseval_16_and_vertex_cover_sep", "fsg_general_rational_bracket_and_64th", "vecn_lyapunov_contraction_and_thorp_kround", "welch_2d_sos_tight_0_vs_gap_4804"),
        obstruction_boundaries=("static_proxy_vs_dynamic_consumer_tradeoff", "infinite_ostmann_open", "general_jacobsthal_bound_out_of_scope", "toy_rsa55_not_real_world_crypto", "two_qubit_iqp_not_asymptotic_advantage", "higher_dim_sic_povm_out_of_scope"),
        transfer_domains=("power_sweep_dag_scheduling", "constructive_modular_arithmetic", "symplectic_clifford_simulation", "rational_bracket_soundness", "tight_frame_sos_diagnostics"),
        lean_module="M38_PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core",
    ),
)

PROFILE_BY_ID: Dict[str, CoreModuleProfile] = {p.module_id: p for p in CORE_MODULE_PROFILES}


# Weighted mathematical/physical/Lean feature patterns for deterministic 7D signature extraction.
_AXIS_PATTERNS: Dict[str, Tuple[Tuple[str, float], ...]] = {
    "D1_SymmetryGroup": (
        (r"\b(group|subgroup|normal|quotient|homomorphism|isomorphism|automorphism|orbit|stabilizer)\b", 1.0),
        (r"\b(representation|irrep|character|haar|weyl|lorentz|poincare|su\(?2\)?|su\(?3\)?|so\(?1,3\)?|sl2|sl_2)\b", 1.2),
        (r"\b(pati[-_\s]?salam|standard\s+model|gauge\s+group|symmetr\w*|kourovka|burnside|simple\s+group|coxeter)\b", 1.3),
        (r"\b(zmod|mulEquiv|monoidHom|groupHom|equiv\.perm|action)\b", 0.9),
    ),
    "D2_CohomologyObstruction": (
        (r"\b(cohomolog\w*|homolog\w*|cocycle|coboundary|holonom\w*|torsor|sheaf|presheaf|exact\s+sequence)\b", 1.4),
        (r"\b(obstruction|anomaly|anomalies|chirality|chiral|flip|twist\w*|bundle|plaquette|wilson\s+loop|vortex)\b", 1.2),
        (r"\b(schur\s+multiplier|dijkgraaf|witten|borromean|contextuality|mermin|kochen|specker|tqft|spt)\b", 1.3),
        (r"\b(h\^?[123]|w_1|z_2|z2|mobius|m\u00f6bius|lift\w*\s+obstruction|no\s+section)\b", 1.1),
    ),
    "D3_AdelicArithmetic": (
        (r"\b(prime|primes|goldbach|legendre|chen|sieve|buchstab|li[-_\s]?liu|divisor|gcd|bezout|pell|diophantine)\b", 1.2),
        (r"\b(adelic|ostrowski|valuation|padic|p-adic|lte|wieferich|frobenius|char\s*[23p]|f_2\[x\]|fq\[x\])\b", 1.4),
        (r"\b(bareiss|hensel|modbymonic|polynomial|quadratic\s+ring|z\[phi\]|z\[\\phi\]|cyclotomic|norm\s+form|brahmagupta)\b", 1.3),
        (r"\b(theta\s+sum|modular|dirichlet|riemann|grh|nat\.prime|padicvalnat|orderof|zmod)\b", 1.1),
    ),
    "D4_HolographicProjection": (
        (r"\b(holograph\w*|monotile|hat\s+tile|spectre|aperiodic|quasicrystal|cut[-_\s]and[-_\s]project|projection)\b", 1.6),
        (r"\b(4d\s*(to|->|<->)\s*2d|bulk|boundary|internal\s+space|acceptance\s+window|golden\s+ratio|phi\^?4)\b", 1.4),
        (r"\b(tiling|tile|metatile|inflation|substitution\s+matrix|perron|diffraction|bragg|erasure\s+recovery|hqec)\b", 1.3),
        (r"\b(irrational\s+slope|non[-_\s]?periodic|embedding|liftfrom2d|projphys|projint)\b", 1.2),
    ),
    "D5_DualityForcing": (
        (r"\b(forcing|chisel|farkas|linear\s+program|convex|polytope|duality|primal|dual|minimax|extremal)\b", 1.3),
        (r"\b(domination|graffiti|turan|ramsey|mols|latin\s+square|orthogonal\s+array|mds\s+code|exact\s+cover)\b", 1.1),
        (r"\b(lorentzian|inertia|spectral\s+gap|ramanujan|expander|lower\s+bound|upper\s+bound|sandwich|pinch)\b", 1.1),
        (r"\b(inequality|optim\w*|saddle|bottleneck|packing|covering)\b", 0.8),
    ),
    "D6_OperatorHarmonic": (
        (r"\b(operator|c\*-algebra|star[-_\s]?algebra|trace|tracial|commutator|jacobi|poisson\s+bracket|lie\s+bracket)\b", 1.4),
        (r"\b(pauli|clifford|dirac|spin|qubit|stabilizer|entanglement|bell|chsh|mub|ame|bmv|hilbert|hermitian|unitary)\b", 1.3),
        (r"\b(symplectic|hamiltonian|lagrangian|noether|maxwell|bianchi|laplacian|harmonic|green|heat|wave|pde|wick)\b", 1.3),
        (r"\b(walsh|fourier|boltzmann|entropy|partition\s+function|microstate|statmech|ising|spin\s+glass|qft)\b", 1.1),
    ),
    "D7_ConstructiveProofShape": (
        (r"\b(induction|list\.|nat\.rec|decide|counterexample|refut\w*|witness|computable|constructive|zero[-_\s]axiom)\b", 1.2),
        (r"\b(red[-_\s]?blue|hard_no_go|zfc|sigma\^?1_2|closure|timeout|wavefront|lean\s*4|mathlib|physlib|axqm)\b", 1.1),
        (r"\b(invariant|recurrence|finite\s+check|certificate|verified|audit|rollback)\b", 0.9),
    ),
}


def _l2_norm(vec: Sequence[float]) -> float:
    return math.sqrt(sum(v * v for v in vec))


def _cosine_similarity(a: Sequence[float], b: Sequence[float]) -> float:
    na = _l2_norm(a)
    nb = _l2_norm(b)
    if not math.isfinite(na) or not math.isfinite(nb) or na <= 1e-12 or nb <= 1e-12:
        return 0.0
    return sum(x * y for x, y in zip(a, b)) / (na * nb)


def extract_structural_signature(
    text: str,
    tags: Optional[Sequence[str]] = None,
    lean_statement: str = "",
) -> Dict[str, Any]:
    """Extract a deterministic, normalized 7D structural signature from text/tags/Lean code."""
    combined = " ".join(
        part for part in (text or "", " ".join(tags or ()), lean_statement or "") if part
    ).lower()

    raw_scores: List[float] = []
    activated_features: Dict[str, List[str]] = {}
    for axis in STRUCTURAL_AXES:
        axis_score = 0.0
        hits: List[str] = []
        for pattern, weight in _AXIS_PATTERNS[axis]:
            matches = re.findall(pattern, combined, flags=re.IGNORECASE)
            if matches:
                # Sublinear saturation prevents repetitive keywords from hijacking the axis
                distinct = sorted({m[0] if isinstance(m, tuple) else m for m in matches})
                axis_score += weight * (1.0 + 0.35 * math.log1p(len(distinct)))
                hits.extend(distinct[:6])
        raw_scores.append(round(axis_score, 6))
        activated_features[axis] = sorted(set(hits))[:8]

    norm = _l2_norm(raw_scores)
    if norm > 1e-12:
        unit_vec = [round(v / norm, 6) for v in raw_scores]
    else:
        # Uniform minimal prior when a problem statement is purely abstract/untagged
        u = round(1.0 / math.sqrt(len(STRUCTURAL_AXES)), 6)
        unit_vec = [u for _ in STRUCTURAL_AXES]

    dominant_idx = max(range(len(unit_vec)), key=lambda i: unit_vec[i])
    active_axes = [
        STRUCTURAL_AXES[i]
        for i, val in enumerate(unit_vec)
        if val >= 0.25 and raw_scores[i] > 0.0
    ]

    return {
        "axes": list(STRUCTURAL_AXES),
        "raw_scores": raw_scores,
        "vector": unit_vec,
        "axis_map": {axis: unit_vec[i] for i, axis in enumerate(STRUCTURAL_AXES)},
        "dominant_axis": STRUCTURAL_AXES[dominant_idx],
        "active_axes": active_axes,
        "activated_features": activated_features,
        "signal_strength": round(norm, 6),
    }


def map_problem_to_core_modules(
    problem_id: str,
    description: str,
    tags: Optional[Sequence[str]] = None,
    lean_statement: str = "",
    top_k: int = 5,
) -> Dict[str, Any]:
    """Map a mathematical or physical problem to the cognitive core (`M01`–`M38`) and compute Gap Vector."""
    sig = extract_structural_signature(description, tags=tags, lean_statement=lean_statement)
    q_vec = sig["vector"]
    combined_lower = f"{description} {' '.join(tags or ())} {lean_statement}".lower()

    scored: List[Tuple[float, CoreModuleProfile]] = []
    for prof in CORE_MODULE_PROFILES:
        cos_sim = _cosine_similarity(q_vec, prof.signature)
        premise_tokens = [tok for p in prof.input_premises for tok in re.split(r"[_\s]+", p.lower()) if len(tok) >= 3]
        premise_hits = sum(1 for tok in set(premise_tokens) if tok in combined_lower)
        premise_bonus = min(1.0, premise_hits / max(1, min(4, len(set(premise_tokens)))))
        blended = 0.85 * cos_sim + 0.15 * premise_bonus
        scored.append((blended, prof))
    scored.sort(key=lambda item: (-item[0], item[1].module_id))

    top_matches = scored[: max(1, top_k)]
    # Composite envelope = elementwise max over top-3 mapped modules (multi-tool升维 coverage)
    top3_sigs = [prof.signature for _, prof in scored[:3]]
    composite_envelope = [
        max(s[i] for s in top3_sigs) for i in range(len(STRUCTURAL_AXES))
    ]
    # Normalize envelope to compare fairly on the unit sphere
    env_norm = _l2_norm(composite_envelope)
    env_unit = [v / env_norm for v in composite_envelope] if env_norm > 1e-12 else composite_envelope

    # Structural Gap Vector: positive entries show axes where the problem pulls beyond current top-3 coverage
    gap_vector = [
        round(max(0.0, q_vec[i] - env_unit[i]), 6) for i in range(len(STRUCTURAL_AXES))
    ]
    gap_magnitude = round(_l2_norm(gap_vector), 6)
    uncovered_axes = [
        STRUCTURAL_AXES[i] for i, g in enumerate(gap_vector) if g >= 0.08
    ]

    # Focus-core stretch: specifically measures resonance with our flagship Phase 8/9 expanding cores M24/M25/M26
    flagship_sims = {
        mid: round(_cosine_similarity(q_vec, PROFILE_BY_ID[mid].signature), 6)
        for mid in ("M24", "M25", "M26")
    }
    best_flagship_id = max(flagship_sims, key=lambda k: flagship_sims[k])

    return {
        "problem_id": problem_id,
        "signature": sig,
        "top_modules": [
            {
                "module_id": prof.module_id,
                "name": prof.name,
                "discipline": prof.discipline,
                "resonance": round(sim, 6),
                "lean_module": prof.lean_module,
                "output_invariants": list(prof.output_invariants),
                "obstruction_boundaries": list(prof.obstruction_boundaries),
                "transfer_domains": list(prof.transfer_domains),
            }
            for sim, prof in top_matches
        ],
        "composite_pipeline": [prof.module_id for _, prof in scored[:3]],
        "flagship_resonance": flagship_sims,
        "best_flagship_core": best_flagship_id,
        "gap_vector": {STRUCTURAL_AXES[i]: gap_vector[i] for i in range(len(STRUCTURAL_AXES))},
        "gap_magnitude": gap_magnitude,
        "uncovered_axes": uncovered_axes,
    }


def detect_cross_domain_transfers(
    source_record: Mapping[str, Any],
    candidate_pool: Sequence[Mapping[str, Any]],
    min_similarity: float = 0.48,
    max_results: int = 5,
) -> List[Dict[str, Any]]:
    """Discover cross-domain structural transfer hypotheses from any success OR failure/gap record.

    Enforces genuine domain/desk diversity (cross-domain or cross-desk transfer) so the
    cognitive core discovers non-trivial morphisms rather than trivial same-desk neighbors.
    """
    src_id = str(source_record.get("problem_id", "unknown"))
    src_domain = str(source_record.get("domain", "math")).lower()
    src_desk = str(source_record.get("desk", "")).lower()
    src_outcome = str(source_record.get("outcome", "PARTIAL_CONTOUR")).upper()

    src_vec = source_record.get("signature_vector")
    if not src_vec:
        src_text = " ".join(
            str(source_record.get(k, ""))
            for k in ("title", "description", "gap_contour_diagnosis", "reusable_insight")
        )
        src_vec = extract_structural_signature(
            src_text,
            tags=source_record.get("tags"),
            lean_statement=str(source_record.get("lean_statement", "")),
        )["vector"]

    if src_outcome in {"PROVED", "PROVED_LOCAL_READY"}:
        transfer_mode = "CONSTRUCTIVE_TOOL_TRANSFER"
    elif src_outcome in {"REFUTED", "REFUTED_LOCAL_READY"}:
        transfer_mode = "COUNTEREXAMPLE_MECHANISM_TRANSFER"
    elif src_outcome == "OBSTRUCTED_GAP":
        transfer_mode = "OBSTRUCTION_WALL_EARLY_WARNING"
    else:
        transfer_mode = "CONTOUR_REDUCTION_TRANSFER"

    hypotheses: List[Dict[str, Any]] = []
    for cand in candidate_pool:
        cand_id = str(cand.get("problem_id", ""))
        if not cand_id or cand_id == src_id:
            continue
        cand_domain = str(cand.get("domain", "math")).lower()
        cand_desk = str(cand.get("desk", "")).lower()

        # Require either cross-domain (math <-> physics) OR cross-desk transfer
        is_cross_domain = cand_domain != src_domain
        is_cross_desk = bool(src_desk and cand_desk and cand_desk != src_desk)
        if not (is_cross_domain or is_cross_desk):
            continue

        cand_vec = cand.get("signature_vector")
        if not cand_vec:
            cand_text = " ".join(
                str(cand.get(k, ""))
                for k in ("title", "description", "gap_contour_diagnosis", "reusable_insight")
            )
            cand_vec = extract_structural_signature(
                cand_text,
                tags=cand.get("tags"),
                lean_statement=str(cand.get("lean_statement", "")),
            )["vector"]

        sim = _cosine_similarity(src_vec, cand_vec)
        if not math.isfinite(sim) or sim < min_similarity:
            continue

        # Identify shared load-bearing structural axes
        shared_axes = [
            STRUCTURAL_AXES[i]
            for i in range(len(STRUCTURAL_AXES))
            if min(src_vec[i], cand_vec[i]) >= 0.25
        ]
        # Bonus priority for true cross-disciplinary (math <-> physics) bridges
        transfer_score = round(sim + (0.08 if is_cross_domain else 0.0), 6)

        hypotheses.append(
            {
                "source_problem_id": src_id,
                "target_problem_id": cand_id,
                "source_domain": src_domain,
                "target_domain": cand_domain,
                "source_desk": src_desk,
                "target_desk": cand_desk,
                "cross_disciplinary": is_cross_domain,
                "transfer_mode": transfer_mode,
                "structural_similarity": round(sim, 6),
                "transfer_score": transfer_score,
                "shared_axes": shared_axes,
                "morphism_rationale": (
                    f"{transfer_mode}: [{src_domain}/{src_desk}] {src_id} -> "
                    f"[{cand_domain}/{cand_desk}] {cand_id} via {', '.join(shared_axes) or 'global_resonance'}"
                ),
            }
        )

    hypotheses.sort(key=lambda h: (-h["transfer_score"], h["target_problem_id"]))
    return hypotheses[: max(1, max_results)]


def synthesize_expansion_blueprint(gap_records: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    """Aggregate empirical gap vectors (successes + failures) to propose next core module M39+."""
    axis_pressure = {axis: 0.0 for axis in STRUCTURAL_AXES}
    outcome_counts: Dict[str, int] = {}
    contributing_ids: List[str] = []

    for rec in gap_records:
        outcome = str(rec.get("outcome", "PARTIAL_CONTOUR")).upper()
        outcome_counts[outcome] = outcome_counts.get(outcome, 0) + 1
        pid = str(rec.get("problem_id", "unknown"))
        contributing_ids.append(pid)

        # Failures and partial contours exert stronger expansion pressure than already-solved items
        weight = {
            "OBSTRUCTED_GAP": 1.35,
            "PARTIAL_CONTOUR": 1.15,
            "REFUTED": 0.90,
            "REFUTED_LOCAL_READY": 0.90,
            "PROVED": 0.70,
            "PROVED_LOCAL_READY": 0.70,
        }.get(outcome, 1.0)

        text = " ".join(
            str(rec.get(k, ""))
            for k in ("title", "description", "gap_contour_diagnosis", "minimal_missing_lemma")
        )
        mapped = map_problem_to_core_modules(
            pid,
            text,
            tags=rec.get("tags"),
            lean_statement=str(rec.get("lean_statement", "")),
            top_k=3,
        )
        for axis, gval in mapped["gap_vector"].items():
            # Blend uncovered gap + raw structural load on obstructed axes
            load = mapped["signature"]["axis_map"][axis]
            axis_pressure[axis] += weight * (gval + 0.25 * load)

    ranked_axes = sorted(axis_pressure.items(), key=lambda kv: (-kv[1], kv[0]))
    primary_axis = ranked_axes[0][0]
    secondary_axis = ranked_axes[1][0]

    blueprint_templates: Dict[Tuple[str, str], Tuple[str, str]] = {
        ("D3_AdelicArithmetic", "D7_ConstructiveProofShape"): (
            "M27_ArithmeticInvariantJumpAndLTECertifier",
            "Formalizes recurrence jump invariants (Rowland/Shevelev C=m+a(m)), exact p-adic LTE valuation ceilings, and char-p/modular induction tactics.",
        ),
        ("D2_CohomologyObstruction", "D1_SymmetryGroup"): (
            "M27_NonAbelianGaugeAnomalyAndRepresentationBridge",
            "Extends M26 COTG cocycle fluxes to non-Abelian Lie/finite group representation anomalies (Pati-Salam / Standard Model / Kourovka).",
        ),
        ("D4_HolographicProjection", "D6_OperatorHarmonic"): (
            "M27_QuasicrystalHQECAndSpectreDeformation",
            "Connects M24 4D<->2D Hat/Spectre cut-and-project erasure recovery directly to operator-algebraic holographic quantum error-correcting codes.",
        ),
    }
    key = (primary_axis, secondary_axis)
    rev_key = (secondary_axis, primary_axis)
    if key in blueprint_templates:
        mod_name, spec = blueprint_templates[key]
    elif rev_key in blueprint_templates:
        mod_name, spec = blueprint_templates[rev_key]
    else:
        mod_name = f"M27_Bridge_{primary_axis.split('_')[1]}_{secondary_axis.split('_')[1]}"
        spec = (
            f"Unified structural bridge expanding cognitive-core coverage across "
            f"{primary_axis} and {secondary_axis} driven by {len(gap_records)} empirical contact contours."
        )

    return {
        "records_analyzed": len(gap_records),
        "outcome_breakdown": outcome_counts,
        "axis_expansion_pressure": {k: round(v, 6) for k, v in ranked_axes},
        "priority_axes": [primary_axis, secondary_axis],
        "recommended_next_module": mod_name,
        "blueprint_specification": spec,
        "evidence_problem_ids": contributing_ids[:20],
    }


def benchmark_structural_morphism_mapper() -> Dict[str, Any]:
    """Deterministic self-verification of cognitive-core structural mapping & cross-domain transfer."""
    # 1. Verify Hat monotile maps primarily to M24
    hat_map = map_problem_to_core_modules(
        problem_id="probe_hat_hqec",
        description="4D to 2D cut-and-project aperiodic Hat monotile with golden ratio phi^4 chiral flip and erasure recovery.",
        tags=["holography", "quasicrystal", "z2_chirality"],
    )
    hat_top_ids = [m["module_id"] for m in hat_map["top_modules"][:3]]
    hat_ok = hat_top_ids[0] == "M24"

    # 2. Verify Pati-Salam / Gauge Anomaly maps to M13 / M26 / M09
    phys_map = map_problem_to_core_modules(
        problem_id="probe_pati_salam_anomaly",
        description="Pati-Salam SU(4)xSU(2)xSU(2) gauge group representation anomaly cancellation and cohomology flux.",
        tags=["physlib", "gauge_group", "anomaly"],
    )
    phys_top_ids = [m["module_id"] for m in phys_map["top_modules"][:3]]
    phys_ok = ("M13" in phys_top_ids or "M26" in phys_top_ids)

    # 3. Verify Function-Field Char-2 Frobenius maps to M25 / M21
    atg_map = map_problem_to_core_modules(
        problem_id="probe_char2_adelic",
        description="Adelic Ostrowski valuation balance and char 2 Frobenius modByMonic polynomial normal form with Bareiss determinant.",
        tags=["number_theory", "char2", "adelic"],
    )
    atg_top_ids = [m["module_id"] for m in atg_map["top_modules"][:3]]
    atg_ok = ("M25" in atg_top_ids and "M21" in atg_top_ids)

    # 4. Verify cross-domain transfer detection (Math Hat Monotile -> Physics Quasicrystal HQEC & Gauge)
    src = {
        "problem_id": "M24_hat_chiral_holography",
        "domain": "math",
        "desk": "quasicrystal-holography",
        "outcome": "PROVED",
        "title": "Hat Monotile 4D->2D Cut-and-Project Lossless Recovery and Z2 Chiral Flip Holonomy",
        "description": "4D bulk lattice cut-and-project with golden ratio acceptance window, erasure recovery, and Z2 chirality flip holonomy obstruction.",
    }
    pool = [
        {
            "problem_id": "physlib_quasicrystal_hqec_erasure",
            "domain": "physics",
            "desk": "physlib",
            "title": "Aperiodic Quasicrystal Holographic Quantum Error-Correcting Code Erasure Recovery",
            "description": "Bulk to boundary holographic projection with aperiodic inflation window, erasure recovery, and Z2 plaquette chirality holonomy.",
        },
        {
            "problem_id": "goldbach_irrelevant_trivial",
            "domain": "math",
            "desk": "goldbach",
            "title": "Simple Integer Addition Associativity",
            "description": "Basic natural number addition associativity by induction.",
        },
    ]
    transfers = detect_cross_domain_transfers(src, pool, min_similarity=0.45)
    transfer_ok = (
        len(transfers) >= 1
        and transfers[0]["target_problem_id"] == "physlib_quasicrystal_hqec_erasure"
        and transfers[0]["cross_disciplinary"] is True
        and transfers[0]["transfer_mode"] == "CONSTRUCTIVE_TOOL_TRANSFER"
    )

    # 5. Verify empirical blueprint synthesis from mixed success + failure contour records
    blueprint = synthesize_expansion_blueprint(
        [
            {
                "problem_id": "L-oeis-a002326-conjecture2",
                "outcome": "OBSTRUCTED_GAP",
                "title": "Multiplicative order of 2 mod p^k and order-3 super-Wieferich primes",
                "gap_contour_diagnosis": "Exact LTE equivalence to v_p(2^(p-1)-1) <= 2; open prime valuation barrier.",
            },
            {
                "problem_id": "hlora_v4_char2_induction_gap",
                "outcome": "PARTIAL_CONTOUR",
                "title": "Lean 4 char 2 Frobenius sum and structural list induction tactic gap",
                "gap_contour_diagnosis": "Local 7B model misses structural induction and mod-4/char-2 constructive proof shapes.",
            },
        ]
    )
    blueprint_ok = (
        blueprint["records_analyzed"] == 2
        and bool(blueprint["recommended_next_module"])
        and blueprint["priority_axes"][0] in STRUCTURAL_AXES
    )

    passed = bool(hat_ok and phys_ok and atg_ok and transfer_ok and blueprint_ok)
    core_payload = {
        "module": "StructuralMorphismMapper",
        "registered_core_modules": len(CORE_MODULE_PROFILES),
        "hat_top3": hat_top_ids,
        "phys_top3": phys_top_ids,
        "atg_top3": atg_top_ids,
        "cross_domain_transfers_found": len(transfers),
        "top_transfer_target": transfers[0]["target_problem_id"] if transfers else None,
        "top_transfer_score": transfers[0]["transfer_score"] if transfers else 0.0,
        "synthesized_blueprint_module": blueprint["recommended_next_module"],
        "passed": passed,
    }
    receipt = hashlib.sha256(
        json.dumps(core_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {**core_payload, "sha256": receipt}


if __name__ == "__main__":
    res = benchmark_structural_morphism_mapper()
    print(json.dumps(res, indent=2, ensure_ascii=False))
    raise SystemExit(0 if res["passed"] else 1)
