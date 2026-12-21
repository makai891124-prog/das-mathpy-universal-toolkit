# `M34` — Universal `2^R` Thorp Marginals, Mahler `L_1` Cross-Polytope Polar Duality, `mathpy` `#6–#15` Finite Cores (`134/113/157/266/281`), Quarter-Int `FSG` Abel, `T`-Step `Vec_n` & No-Flush Dominance (`v0.12.0`)

- **Lean 4.36.0 module**: [`lean/M34_Thorp8MahlerDualAndMathpyQ6To15Core.lean`](../lean/M34_Thorp8MahlerDualAndMathpyQ6To15Core.lean) (`1,686` lines, **zero external imports / `Mathlib`-free**, **zero `sorry`/`admit`/`native_decide`/custom axioms**)
- **Python exact engine**: [`das_math_toolkit/m34_thorp8_mahler_dual_mathpy_q6to15.py`](../das_math_toolkit/m34_thorp8_mahler_dual_mathpy_q6to15.py) (`receipt_sha256`: `0946c2f9a6ac55bb664deedd506e18c8d732df7411061011b11048daeae9ed13`, pure exact `int`/`Fraction`/`bool`/`tuple`/`list` checks, zero float64 gating)
- **Full `v0.12.0` receipt**: [`results/universal_toolkit_v0120_benchmarks.json`](../results/universal_toolkit_v0120_benchmarks.json) (`receipt_sha256`: `8a59e1b84a56401f6627a061f057adb03a1305a0c2c9a6fe536c4c9ebeb57b85`, `33/33` engines passing; `M28`–`M33` standalone receipts preserved bit-for-bit)
- **Kernel audit log**: [`results/lean4_universal_toolkit_audit.txt`](../results/lean4_universal_toolkit_audit.txt) (`30` Lean files, **`214` headline theorems**, **`136` literal `[]` in `M24`–`M34`**, **`147` literal `[]` overall**, `lake build` summary/exit `0`, `leanchecker --fresh M08_UnifiedMetaAudit` & `M19_UnifiedFullMetaAudit` exit `0`)

## 1. Theorem Ledger (`12/12` Literal `[]` — `does not depend on any axioms`)

| # | Line | Theorem | Source / Upgrade | Exact Content & Honest Scope |
|---:|---:|---|---|---|
| 1 | `611` | `thorp_2powr_de_bruijn_exact_uniformity` | `M33.mathpy_238` → `∀ R` | Universal `2^R`-card (`R = k0 + 1`) `R`-step Thorp shift-register left-inverse (`flipsFor`/`unflipsFor`/`runFlip`) yielding exact `1/2^R` single-card marginal uniformity independent of starting card `p` *(proves left-inverse/existence on `target`; right-inverse/uniqueness is not stated separately; single-card marginal only, not full permutation law).* |
| 2 | `653` | `thorp_8card_step_bijection` | `M33.mathpy_238` → `k=4` | Exact `8`-card single-step bijection for ALL `16 × 8` `(flip4, p)` pairs, arithmetic count `512 × 8 = 4096 = 2^12` *(not expanded as a 3-round sum)*, and honest full-law barrier `4096 < 40320 = 8!` (`TV ≥ 36224/40320`). |
| 3 | `946` | `mahler_cross_polytope_exact_and_duality` | `M33` Mahler → `L_1/L_∞` | Symmetric `L_∞` cube (`2^n`) × polar `L_1` cross-polytope (`2^n/n!`) exact polar-dual pair Mahler product `4^n/n!`, equality with simplex at `n = 1` (`4 = 4`), strict dominance `(n+1)^{n+1} < 4^n · n!` for ALL `n ≥ 2` (with witnesses `n = 2, 3, 4`). |
| 4 | `963` | `mahler_product_scaling_and_supermult` | Mahler geometry | Reciprocal polar homothety invariance (`a > 0`, `d_n > 0`, `d_s > 0`: `((a^n v_n)/d_n)·(v_s/(a^n d_s)) = (v_n/d_n)·(v_s/d_s)` cross-multiplied with positive denominator, plus `a^n·v_s' = v_s → (a^n·v_n)·v_s' = v_n·v_s`) AND Cartesian product Mahler **submultiplicativity** of `M(C_n)`: `4^{m+n}/(m+n)! ≤ (4^m/m!)(4^n/n!)` (equivalently `1/M(C_n)` is supermultiplicative) via `C(m+n, m) ≥ 1`. |
| 5 | `1035` | `mathpy_134_finite_monoid_star_height` | `mathpy@eeea77e0` `134.md` | Aperiodic reset monoid `R3` (`x² = x`, homomorphism) vs cyclic `Z₂` parity monoid (`g² = false ≠ g`, exact even-length characterization). *(Finite core; not general star-height `≤ 3`.)* |
| 6 | `1189` | `mathpy_113_birkhoff_matching_vdw_gap` | `mathpy@eeea77e0` `113.md` | Universal `2 × 2` doubly-stochastic van der Waerden identity `2·perm(A) = (a+b)² + (a−b)² ≥ (a+b)²` with equality iff `a = b`, exact `K₄ (3) > C₄ (2)` counts, AND exact `no_perfect_matching_k3` (`L1136`) proving NO 3-vertex graph (in particular `K₃`) admits a fixed-point-free involution (`K₃ = 0`). *(Finite core; not general-graph FPRAS.)* |
| 7 | `1360` | `mathpy_157_hadwiger_alpha2_bound` | `mathpy@eeea77e0` `157.md` | Universal `α(G) ≤ 2 ⇒ n ≤ 2χ(G)` counting bound, `2h < n ⇒ h < χ` Hadwiger obstruction criterion, and tight `C₅` boundary witness (`α = 2`, `0` proper 2-colorings, `χ = 3`, `5 ≤ 6`). *(Finite criterion; not arbitrarily large counterexample construction.)* |
| 8 | `1430` | `mathpy_266_mub_dim6_fourier_welch_bound` | `mathpy@eeea77e0` `266.md` | Exact Eisenstein `ℤ[ω]` ring (`ω³ = 1`, `1 + ω + ω² = 0`, `ζ⁶ = 1`), exact `F₆ · F₆ᴴ = 6 · I₆` (36/36), mutual unbiasedness of `(I₆, F₆)` (`|F₆[r,c]|² = 1`, 36/36), and universal MUB ceiling `1 + m(d−1) ≤ d² ⇒ m ≤ d + 1`. *(Not `m ≤ 3` exclusion in `ℂ⁶`.)* |
| 9 | `1530` | `mathpy_281_sk_qaoa_k4_variational_bound` | `mathpy@eeea77e0` `281.md` | Universal `|E(σ)| ≤ ∑|J_e|` Ising envelope, exact 16-state frustrated `K₄` histogram (`−2: 6, 0: 8, +6: 2`, zero mean, `4`-unit frustration gap vs `−6`), and `n = 2, p = 1` QAOA-motivated product-of-squares bound `x² ≤ d² ∧ y² ≤ d² ⇒ (xy)² ≤ d⁴`. *(Finite core; not thermodynamic Parisi diffusion.)* |
| 10 | `1588` | `fsg_abel_quarter_int_exponent_sep` | `M33` FSG → `p = m/4` | ALL quarter-integers `p = m/4` (`m ≥ 1`) on `T=[3], U=[2,2,1]`: exact rational brackets on `2^{1/4}, 2^{2/4}, 2^{3/4}`, `m = 1..7` strictly negative, `m = 8` (`p = 2`) exact zero (`9 = 9`), ALL `m ≥ 9` strictly positive via `81 > 16` induction. |
| 11 | `1612` | `vec_n_delta_iterated_contraction_t_step` | `M33` `Vec_n` → `T` steps | Arbitrary `T`-step envelope `D^T · sq(T) ≤ N^T · sq(0)`, with strict decay `D^T · sq(T) < D^T · sq(0)` when `N < D, T ≥ 1, sq(0) > 0`. |
| 12 | `1656` | `noflush_lazy_root_live_bytes_dominance` | `Phase 15 → 16` bridge | Combinatorial indicator-sum proof that deferring micro-root compaction until `firstCone` keeps live root bytes `≤` eager upfront prefix compaction at EVERY `t`, with strict `<` whenever a positive-size root is pinned early *(abstract root-indicator model; does not model cross-cone chunk false-sharing).* |

## 2. Preserved Standalone Receipts

- `M28`: `1e6eacf09b8319d1c166b3c63e604324ac92e1f5de9c5b5347756d10c3e3eb11`
- `M29`: `c01166e19bf268ee081a730f5caf9ecbf12d70e13dfcacd84fa47b3df0a569b8`
- `M30`: `b29426f4c1731429c63fa6c30c82263275c5b896ae8988070be4243f5585674e`
- `M31`: `4af612934043fc079f390e664f04fbf0787414f00b71b1edfb63afa1400df09f`
- `M32`: `d7d903e8b2daa35a951ffc9b546c8e5dccce4cb5858a66b87dc249096a694c27`
- `M33`: `e20843333af52a902257949e4e0cba2a9e6c5ed72a090cdc57899062d52df04b`
- **`M34`**: `0946c2f9a6ac55bb664deedd506e18c8d732df7411061011b11048daeae9ed13`
- **`v0.12.0`**: `8a59e1b84a56401f6627a061f057adb03a1305a0c2c9a6fe536c4c9ebeb57b85`

## 3. Zero-`propext` Discoveries, Hashing Rules & Review Disclosure

- **New Lean 4.36.0 zero-`propext` finding**: `Nat.mul_assoc`, `Nat.add_mul`, `Nat.mul_right_comm`, `Nat.lt_of_mul_lt_mul_left`, `Nat.le_of_add_le_add_left`, and `exact nomatch h` on `m + 1 < 1` (as well as multi-equation `Nat.brecOn` splitters on `0, _+1`) introduce `[propext]`/`[Classical.choice, Quot.sound]`. Replacing them with structural helpers (`natMulAssoc`, `natAddMul`, `natMulRightComm`, `natLtOfMulLtMulLeft`, `natLeOfAddLeLeft`, and `Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le m)) h`) reduced **all 12/12** `M34` theorems to literal `[]`.
- **Receipt hashing rules**: `m34_benchmarks.json` hashes `json.dumps(checks, sort_keys=True)`; `universal_toolkit_v0120_benchmarks.json` hashes `json.dumps(modules, sort_keys=True)`.
- **Audit status**: **5/5 `PASS`** (0 Crit, 0 Mod; original joint Cycle 7 audit: Agents 1/2/5 R1→R2, Agents 3/4 R1 PASS; followed by independent Wave 7 5-agent PR review fixes and **`73/73` Python unit tests OK** incl. `-O` bypass & DoS tests) archived in [`results/m34_5agent_adversarial_audit.json`](../results/m34_5agent_adversarial_audit.json) (`receipt_sha256`: `960538a97d4711a83b6911f90e30eba3c377433170ddd0985e7c2b00e9aa913b`; **automated same-model AI cross-verification, not external human peer review**).
