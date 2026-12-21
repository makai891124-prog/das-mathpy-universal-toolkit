# M35 Report — False-Sharing Lifetime Coupling, Adaptive Flush Threshold `θ`, Grothendieck-`ZInt` `mathpy` `#16–#25` Finite Cores, Two-Sided `2^R` Thorp, Strict Mahler, Eighth-Int `FSG` Abel & Welch/CS (`v0.13.0` — Cycle 8 / Phase 17)

- **Lean 4.36.0 module**: [`lean/M35_FalseSharingAdaptiveMathpyQ16To25Core.lean`](../lean/M35_FalseSharingAdaptiveMathpyQ16To25Core.lean) (`1,537` lines, **zero external imports / `Mathlib`-free**, **zero `sorry`/`admit`/`native_decide`/`unsafe`/custom axioms**, **zero `Quot` / zero `Int.*`**, **all `83/83` internal + `12/12` headline theorems literal zero-axiom `[]`**)
- **Meta-audit receipt**: [`results/lean4_universal_toolkit_audit.txt`](../results/lean4_universal_toolkit_audit.txt) (`31` Lean files, `226` headline theorems, `148` literal `[]` in `M24–M35`, `159` literal `[]` overall; `Build completed successfully (65 jobs).`; `leanchecker --fresh M08_UnifiedMetaAudit` & `M19_UnifiedFullMetaAudit` exit code `0`)
- **Python verifier**: [`das_math_toolkit/m35_false_sharing_adaptive_mathpy_q16to25.py`](../das_math_toolkit/m35_false_sharing_adaptive_mathpy_q16to25.py) (`12/12` exact `int`/`Fraction`/`bool` checks, zero float64 gating, strict `_req_int`/`_req_seq_ints` + DoS caps)
- **Standalone receipt**: [`results/m35_benchmarks.json`](../results/m35_benchmarks.json) (`3f5c34feecd0e7a469d6ae56f0776ac01cf2a94626d20ef3ff86cb9d21f129f7`)
- **Full `v0.13.0` 34-engine receipt**: [`results/universal_toolkit_v0130_benchmarks.json`](../results/universal_toolkit_v0130_benchmarks.json) (`663695fa5e57ed292ab894ef9c9c14081d57a8c01d6e003c2697b9334bdfaaf4`)
- **5-agent adversarial review**: **`5/5 PASS`** (`0 Critical, 0 Moderate` after R2; [`results/m35_5agent_adversarial_audit.json`](../results/m35_5agent_adversarial_audit.json), `receipt_sha256: e10002697257ad365ab8c5b6a9092467052ab134e11e21e34f8edeb742ae0715`; automated same-model AI review, not external human peer review).

## 1. Key Engineering Discovery: Zero-`propext` Grothendieck `ZInt` & Sorted `Nat`-Sum Normalizer

In Lean 4.36.0 Core (`Mathlib`-free), standard integer ring lemmas (`Int.add_comm`, `Int.add_assoc`, `Int.mul_add`, `Int.add_mul`, `Int.mul_comm`, `Int.add_right_neg`, `Int.neg_add`, `Int.neg_mul`, `Int.mul_neg`), as well as `ac_rfl` and broad `simp only`, all introduce **`[propext]`**! To keep **all `12/12` `M35` headline theorems (and all `83/83` helper+headline theorems inside `M35`) at literal `[]` (`does not depend on any axioms`)**, `M35` constructs:
1. A quotient-free Grothendieck integer pair `structure ZInt where p : Nat; n : Nat` with equivalence `zEq a b := a.p + b.n = b.p + a.n` and non-negativity `zNonneg a := a.n ≤ a.p` (zero `Quot`, zero `Int.*`).
2. A 30-line insertion-sort `Nat`-sum normalizer `evalIds_eq_of_sort` using only literal-`[]` `Nat.add_comm`, `Nat.add_assoc`, and `Nat.add_right_comm`.

## 2. All 12 Literal Zero-Axiom `[]` Headline Theorems (`DAS.MathToolkit.M35.*`)

| # | Line | Theorem | Scope & Proven Statement |
|---:|---:|---|---|
| 1 | `L447` | `false_sharing_chunk_lifetime_coupling` | Exact 3-phase merged-chunk vs separated-chunk live bytes (`dA < dB`): equal on `t ≤ dA` & `t > dB`, exact `+ sA` penalty on `dA < t ≤ dB`, weak dominance everywhere, strict when `sA > 0` |
| 2 | `L497` | `adaptive_flush_threshold_monotone_and_bounds` | Exact integer gate `shouldFlush cur cap p q`: monotone in `p/q`, `θ=0` always flushes when `cur > 0`, `θ=1` never flushes when `cur ≤ cap`, and flush implies `q*(cap - cur) < (q - p)*cap` |
| 3 | `L668` | `mathpy_126_psd_shift_matching_rank_core` | `mathpy` `126.md` finite core: `M_k(s) = s·I + (J − I)` (`k=2,3`) fails PSD at `s=0` (`-2`), is PSD for ALL `s = t + 1 ≥ 1` via exact `ZInt` sum-of-squares, and `[[0,1],[1,0]]` admits no symmetric rank-1 (`u uᵀ`) `ZInt` factorization |
| 4 | `L775` | `mathpy_229_kesten_stigum_3state_4state_tree` | `mathpy` `229.md` finite core: row-stochastic conservation & `M²` eigenvalue squaring (`λ²`) on `(1,-1,0)` / `(1,-1,0,0)` for `q=3,4`, binary-tree KS separation for sample eigenvalues `λ=3/4` vs `λ=2/3` straddling `1/√2` (`2·3² = 18 > 16 = 4²` vs `2·2² = 8 ≤ 9 = 3²`), and `λ = -1/2` (`d=2` vs `d=5`) |
| 5 | `L1020` | `mathpy_017_diophantine_irrationality_bracket` | `mathpy` `017.md` finite core: distinct rationals satisfy `1 ≤ |p₁q₂ - p₂q₁|`, unit-determinant convergents strictly ordered, and `π` convergents `3/1 < 333/106 < 355/113 < 22/7` satisfy unimodular adjacency (`3` det-1 pairs proved in Lean; `4` total det-1 pairs among all 6 unordered pairs checked in Python) |
| 6 | `L1094` | `mathpy_218_ising_pinned_boundary_transfer` | `mathpy` `218.md` finite core: all-`n` 1D Ising transfer-matrix sum `T^n[0,0]+T^n[0,1] = (a+b)^n`, difference `T^n[0,0] = T^n[0,1] + (a-b)^n` (`b ≤ a`), and strict Dobrushin contraction `(a-b)^n < (a+b)^n` (`b > 0, n ≥ 1`) |
| 7 | `L1110` | `mathpy_260_penrose_horizon_rigidity_grqc` | `mathpy` `260.md` + `gr-qc@47e1687a`: Schwarzschild `r = 2m → 16m² = 4r²`, Penrose bound `4r² ≤ 16m²` (`r ≤ 2m`), Reissner–Nordström `(r²+Q²)² = 4m²r²`, extremality `Q² ≤ m²`, and `Q=0 → r=2m` |
| 8 | `L1188` | `thorp_2powr_both_inverses_and_injectivity` | Two-sided inverse & injectivity of `2^R`-card Thorp flip maps (`unflipsFor ∘ flipsFor = id`, `flipsFor ∘ unflipsFor = id`) for arbitrary `k0, p : Nat` and `List Bool` |
| 9 | `L1292` | `mahler_submult_strict_and_simplex_ratio` | Strict Mahler submultiplicativity `4^{m+n} m! n! < 4^m 4^n (m+n)!` for ALL `m, n ≥ 1`, with exact equality at `m = 0` (note: theorem name carries legacy `_and_simplex_ratio` suffix; no simplex conjunct is stated inside this theorem) |
| 10 | `L1387` | `fsg_abel_eighth_int_exponent_sep` | `FSG` Abel separation (`T=[3], U=[2,2,1]`: `3^{m/8}` vs `1 + 2·2^{m/8}`) for ALL `m ≥ 1` at eighth-integer resolution `p = m/8` using exact rational `2^{r/8}` brackets (`9/8, 4/3, 3/2, 3/2, 2, 2, 2` upper; `4/3, 3/2, 3/2, 7/4` lower): strictly negative for `m=1..15`, **exact zero at `m=16` (`p=2`: `3² = 9 = 2·2² + 1`)**, strictly positive for ALL `m ≥ 17` |
| 11 | `L1437` | `vec_n_inhom_contraction_t_step` | Universal `∀ T : Nat` inhomogeneous contraction envelope `D^T sq(T) ≤ N^T sq(0) + E · inhomGeom N D T` |
| 12 | `L1508` | `welch_bound_gram_cauchy_schwarz_and_sic` | List Cauchy–Schwarz `(∑x)² ≤ n·∑x²`, denominator-cleared rational Welch bound `bDen·(M-d) ≤ d·(M-1)·bNum` (taking `M² ≤ d·sumSq` as hypothesis), and SIC-POVM saturation at `(d, M) ∈ {(2,4), (3,9), (6,36)}` |

## 3. Honest Scope Limits (Non-Claims)

- The 5 `mathpy` theorems (`126/229/017/218/260`) formalize **finite algebraic/combinatorial cores** only — NOT full exponential PSD extension complexity lower bounds (`126`), infinite-tree reconstruction ergodicity (`229`), irrationality exponent bounds `μ(π) < c` (`017`), 2D random-bond Ising conformal universality (`218`), or full geometric spacetime Penrose inequalities (`260`).
- `adaptive_flush_threshold_monotone_and_bounds` proves threshold monotonicity and exact flush algebra; empirical Pareto dominance (`θ=1/4` knee losing `12/20` individual peaks to `θ=0` while keeping `chunks ≤ lazy` `20/20`) is documented honestly in `das-self-evolving-orchestrator/docs/PHASE17_CYCLE8_M35_ADAPTIVE_FLUSH_AND_CYCLE9_PLAN.md`.
- All pre-existing standalone receipts (`M28`–`M34`) remain **bit-for-bit unchanged** (verified by `tests/test_m35_false_sharing_adaptive_mathpy_q16to25.py`).
