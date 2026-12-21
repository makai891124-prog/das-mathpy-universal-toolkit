/-!
# M28_DualEnvelopePotentialConnection.lean

**DUAL-ENVELOPE PEAK-SKYLINE & ACCUMULATED POTENTIAL-CONNECTION FIELD (`M28`)**

Formalizes the exact mathematical separation between naive landscape sign-flipping
(`TIER-0` No-Go) and genuine non-local peak-skyline / potential-connection ascent
(`TIER-1` constructive theorems) over standard Lean 4 `Nat`, `Int`, and `List` types.

Cross-pollinated conceptually (zero external imports) from:
- `das-mathpy-universal-toolkit` (`M04` primal-dual/Farkas, `M16` heat-PDE, `M26` holonomy);
- `Xinghan-Project` (`Truncate.lean` / `UniformProbe.lean` bounded-height 1-Lipschitz envelope);
- `das-distinction-foundations` (`AdjointIntCalculus` discrete accumulation);
- `das-mobius-forcing-confinement` & `das-unified-ql-agi` (gauge holonomy & obstruction to flat lift).

Zero external imports (`Mathlib`-free), **literal zero-axiom** (`[]` — zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorry`, zero `admit`, zero
`native_decide`, zero custom axioms) Lean 4.36.0 formalization of 15 headline theorems:

1. `dual_flip_trajectory_iso` (`TIER-0`): Naive sign flip `g(x) = -f(x)` yields pointwise
   identical deterministic single-neighbor (`nbr : α → α`) descent/ascent trajectories for
   ALL `α : Type`, terrains `f : α → Int`, starting states, and horizons (strict `<`, ties stay).
2. `naive_local_trap_witness` (`TIER-0`): Non-vacuous 5-point witness `[4, 2, 5, 3, 1]` where
   descent from `0` and ascent on `-f` from `0` both stall at `1`, missing global optimum `4`.
3. `ridge_occludes_valley_universal` (`TIER-1`): Any intermediate ridge strictly taller than
   both endpoints blocks exact denominator-free directional chord line-of-sight (`x < y`).
4. `peak_sees_taller_peak_unoccluded` (`TIER-1`): Standing at a peak at or above every
   intermediate point guarantees unoccluded directional sight (`p < q` explicit or vacuous on
   `q ≤ p`) to any taller/equal peak; plus concrete 5-point witness `[1, 0, 5, 1, 6]` where
   valley `1` is occluded while peak `2` sees peak `4`.
5. `upper_envelope_dominates_terrain` (`TIER-1`): Contact dominance for `Nat`-slope/intercept
   affine upper majorants `a * u + b ≥ h u` on `Nat → Nat` (note: globally on infinite
   `Nat → Nat`, any `Int` majorant forces `a, b ≥ 0`; finite-domain negative slopes and
   non-integer `ℚ`/`ℝ` slopes require `Int`/`ℚ` extensions).
6. `interior_trapped_point_excluded_from_envelope` (`TIER-1`): Any point strictly below a
   chord between two terrain points cannot touch ANY `a, b : Nat` affine upper supporting line
   on `Nat → Nat` (same finite-domain / non-integer scope note as Theorem 5).
7. `supporting_dual_certifies_global_peak` (`TIER-1`): Zero-gap flat dual upper bound
   `∀ u, h u ≤ B` with `h p = B` certifies global optimality, explicit positive gap witness
   `h q + gap = h p`, and a separate `capMax B₁ B₂` union bound lemma.
8. `heat_step_preserves_mass` (`TIER-1`): Forward-shifted periodic `4×` binomial heat-kernel
   `[1, 2, 1]` on ANY `n`-periodic terrain `u : Nat → Nat` conserves total mass (`4 * sumRange u n`).
9. `heat_step_damps_alternating_forest_noise` (`TIER-1`): Exact single-step annihilation of
   ALL-index Nyquist alternating "dense forest" noise `(M ± A)` on `Nat` (and even rings; odd
   rings break `forestAlt` periodicity for `A > 0`) to constant `4 * M`, plus exact additive
   linearity of `heat4Cell` on arbitrary `macro + forest` triples.
10. `heat_step_tv_bounded_ring` (`TIER-1`): Constructive total-variation bound
    `tvRange (heat4Fn u) n ≤ 4 * tvRange u n` for ALL `n`-periodic terrains `u : Nat → Nat`.
11. `heat_step_max_principle_ring` (`TIER-1`): Discrete smoothing upper maximum principle
    (`∀ i, u i ≤ M → ∀ i, heat4Fn u i ≤ 4 * M`, zero phantom peaks above `M`).
12. `metadynamics_deflation_forces_escape` (`TIER-1`): Scalar finite-step barrier deflation:
    for `lam ≥ 1` and `base₁ ≥ 1`, `k = base₀` visits satisfy `base₀ < base₁ + k * lam`
    (equivalent over `ℤ` to `base₀ - k * lam < base₁`; note: models unbounded linear barrier,
    not capped Michaelis-Menten weights), plus concrete `base₀ = 5, base₁ = 1, lam = 1` witness.
13. `weighted_barycenter_equivariant_and_confined` (`TIER-1`): Denominator-free non-negative
    shift equivariance (`moment(shift c) = moment + c * mass`) AND convex-hull confinement
    (`lo * mass ≤ moment ≤ hi * mass`; vacuous `0 ≤ 0 ≤ 0` when `totalMass = 0`).
14. `connection_holonomy_gauge_invariant` (`TIER-1`): Exact `Int` gauge invariance of the
    3-peak connection holonomy flux `A(p,q) + A(q,r) + A(r,p)` under arbitrary local chart
    shifts `χ`, impossibility of collapsing nonzero holonomy to any flat scalar potential,
    plus concrete twisted witness `A(0,1)=A(1,2)=A(2,0)=1 → holonomy3 = 3 ≠ 0`.
15. `truncated_horizon_lipschitz_pinch` (`TIER-1`): Horizon-capped elevation `capMin (d u) B`
    (constructive `Nat.ble` minimum equal to `Nat.min`) preserves 1-Lipschitzness across every
    edge (`natDist ≤ 1`) and matches `d u` identically inside the horizon `d u ≤ B`
    (inspired by `Xinghan-Project/arithmetic/lean/Truncate.lean`).

Zero external imports, zero custom axioms, literal zero axioms `[]`.
-/

namespace DAS.MathToolkit.M28

/-! ## 0. Self-Contained Literal Zero-Axiom `Nat` / `Int` / `List` Micro-Kernel (`[]`) -/

private theorem nat_add_zero : ∀ a : Nat, a + 0 = a
  | _ => rfl

private theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

private theorem nat_succ_add (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nat_succ_add a b)

private theorem nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

private theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => by rw [nat_add_zero, nat_zero_add]
  | b + 1 => by
    change (a + b) + 1 = (b + 1) + a
    rw [nat_add_comm a b, nat_succ_add]

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← nat_add_assoc, nat_add_comm a b, nat_add_assoc]

private theorem nat_add_right_comm (a b c : Nat) : (a + b) + c = (a + c) + b := by
  rw [nat_add_assoc, nat_add_comm b c, ← nat_add_assoc]

private theorem nat_mul_zero : ∀ a : Nat, a * 0 = 0
  | _ => rfl

private theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; rw [nat_zero_mul a]

private theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

private theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

private theorem nat_mul_one (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  rw [nat_mul_zero, nat_zero_add]

private theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_succ_mul 0 a, nat_zero_mul, nat_zero_add]

private theorem nat_two_mul (a : Nat) : 2 * a = a + a := by
  rw [nat_succ_mul 1 a, nat_one_mul]

private theorem nat_four_mul (a : Nat) : 4 * a = a + a + a + a := by
  rw [nat_succ_mul 3 a, nat_succ_mul 2 a, nat_succ_mul 1 a, nat_one_mul]

private theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => by rw [nat_mul_zero, nat_zero_mul]
  | b + 1 => by rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

private theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => by rw [nat_add_zero, nat_mul_zero, nat_add_zero]
  | c + 1 => by
    change a * ((b + c) + 1) = a * b + (a * c + a)
    rw [nat_mul_succ, nat_mul_add a b c, nat_add_assoc]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add c a b, nat_mul_comm c a, nat_mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add]

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction h2 with
  | refl =>
    induction h1 with
    | refl => exact Nat.le.refl
    | step _ ih =>
      rw [nat_succ_add]
      exact Nat.le.step ih
  | step _ ih => exact Nat.le.step ih

private theorem nat_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih =>
    change k * a ≤ k * _ + k
    exact Nat.le_trans ih (nat_add_le_add Nat.le.refl (Nat.zero_le k))

private theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  match Nat.lt_or_ge a b with
  | Or.inl h => exact Or.inl (Nat.le_of_lt h)
  | Or.inr h => exact Or.inr h

private theorem nat_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge => exact False.elim (Nat.not_lt_of_ge (nat_mul_le_mul_left k hge) h)

private theorem nat_lt_add_of_pos_right (a : Nat) {b : Nat} (hb : 0 < b) : a < a + b := by
  match b with
  | 0 => exact False.elim (Nat.not_lt_zero 0 hb)
  | k + 1 => exact nat_add_le_add Nat.le.refl (Nat.succ_le_succ (Nat.zero_le k))

private theorem nat_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_add_sub_add_right : ∀ (a b c : Nat), (a + c) - (b + c) = a - b
  | a, b, 0 => rfl
  | a, b, c + 1 => by
    change ((a + c) + 1) - ((b + c) + 1) = a - b
    rw [Nat.succ_sub_succ]
    exact nat_add_sub_add_right a b c

private theorem nat_add_sub_add_left (c a b : Nat) : (c + a) - (c + b) = a - b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_sub_add_right a b c

private theorem nat_zero_sub_c : ∀ b : Nat, 0 - b = 0
  | 0 => rfl
  | b + 1 => by
    change Nat.pred (0 - b) = 0
    rw [nat_zero_sub_c b]
    rfl

private theorem nat_succ_sub_succ_c (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by
    change Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [nat_succ_sub_succ_c a b]

private theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub_c b
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ_c]
    exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ_c]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_sub_pos_of_lt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 0, b + 1, _ => Nat.succ_pos b
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero (a + 1) h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ_c]
    exact nat_sub_pos_of_lt (Nat.le_of_succ_le_succ h)

private theorem nat_sub_le_sub_right : ∀ {a b : Nat}, a ≤ b → ∀ c : Nat, a - c ≤ b - c
  | a, b, h, 0 => h
  | 0, b, _, c + 1 => by rw [nat_zero_sub_c]; exact Nat.zero_le _
  | a + 1, 0, h, _ + 1 => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h, c + 1 => by
    rw [nat_succ_sub_succ_c, nat_succ_sub_succ_c]
    exact nat_sub_le_sub_right (Nat.le_of_succ_le_succ h) c

private theorem nat_sub_le_succ_left (c : Nat) : ∀ b : Nat, c - (b + 1) ≤ c - b
  | b => by
    change Nat.pred (c - b) ≤ c - b
    cases c - b with
    | zero => exact Nat.le.refl
    | succ k => exact Nat.le_succ k

private theorem nat_sub_le_sub_left : ∀ (c : Nat) {a b : Nat}, a ≤ b → c - b ≤ c - a
  | c, 0, b, _ => by
    induction b with
    | zero => exact Nat.le.refl
    | succ b ih => exact Nat.le_trans (nat_sub_le_succ_left c b) (ih (Nat.zero_le b))
  | 0, _ + 1, _, _ => by rw [nat_zero_sub_c, nat_zero_sub_c]; exact Nat.le.refl
  | _ + 1, _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | c + 1, a + 1, b + 1, h => by
    rw [nat_succ_sub_succ_c, nat_succ_sub_succ_c]
    exact nat_sub_le_sub_left c (Nat.le_of_succ_le_succ h)

private theorem nat_add_sub_cancel_c (a b : Nat) : (a + b) - b = a := by
  have h := nat_add_sub_add_right a 0 b
  rw [nat_zero_add] at h
  exact h

private theorem nat_sub_self_c : ∀ a : Nat, a - a = 0
  | 0 => rfl
  | a + 1 => by rw [nat_succ_sub_succ_c]; exact nat_sub_self_c a

/-- Constructive max avoiding `propext` from `Nat.max` / `Nat.le_max_*`. -/
def capMax (a b : Nat) : Nat := if Nat.ble a b then b else a

private theorem ble_to_le_c : ∀ x y : Nat, Nat.ble x y = true → x ≤ y
  | 0, y, _ => Nat.zero_le y
  | _ + 1, 0, h => by cases h
  | x + 1, y + 1, h => Nat.succ_le_succ (ble_to_le_c x y h)

private theorem ble_false_to_ge_c : ∀ x y : Nat, Nat.ble x y = false → y ≤ x
  | 0, _, h => by cases h
  | x + 1, 0, _ => Nat.zero_le _
  | x + 1, y + 1, h => Nat.succ_le_succ (ble_false_to_ge_c x y h)

private theorem nat_le_capMax_left (a b : Nat) : a ≤ capMax a b := by
  unfold capMax
  cases hb : Nat.ble a b with
  | false => exact Nat.le.refl
  | true => exact ble_to_le_c a b hb

private theorem nat_le_capMax_right (a b : Nat) : b ≤ capMax a b := by
  unfold capMax
  cases hb : Nat.ble a b with
  | true => exact Nat.le.refl
  | false => exact ble_false_to_ge_c a b hb

/-- Exact symmetric integer distance `|a - b|` over `Nat` (never truncates). -/
def natDist (a b : Nat) : Nat := (a - b) + (b - a)

private theorem natDist_symm (a b : Nat) : natDist a b = natDist b a :=
  nat_add_comm (a - b) (b - a)

private theorem natDist_of_le {a b : Nat} (h : a ≤ b) : natDist a b = b - a := by
  unfold natDist
  rw [nat_sub_eq_zero_of_le h, nat_zero_add]

private theorem natDist_of_ge {a b : Nat} (h : b ≤ a) : natDist a b = a - b := by
  rw [natDist_symm]
  exact natDist_of_le h

private theorem natDist_self (a : Nat) : natDist a a = 0 := by
  rw [natDist_of_le Nat.le.refl, nat_sub_self_c]

private theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  match nat_le_total a b, nat_le_total b c with
  | Or.inl hab, Or.inl hbc =>
    rw [natDist_of_le hab, natDist_of_le hbc, natDist_of_le (Nat.le_trans hab hbc)]
    have heq : (b - a) + (c - b) = c - a := by
      apply nat_add_right_cancel (c := a)
      rw [nat_sub_add_cancel (Nat.le_trans hab hbc)]
      rw [nat_add_comm (b - a) (c - b), nat_add_assoc, nat_sub_add_cancel hab, nat_sub_add_cancel hbc]
    rw [heq]
    exact Nat.le.refl
  | Or.inr hba, Or.inr hcb =>
    rw [natDist_of_ge hba, natDist_of_ge hcb, natDist_of_ge (Nat.le_trans hcb hba)]
    have heq : (a - b) + (b - c) = a - c := by
      apply nat_add_right_cancel (c := c)
      rw [nat_sub_add_cancel (Nat.le_trans hcb hba)]
      rw [nat_add_assoc, nat_sub_add_cancel hcb, nat_sub_add_cancel hba]
    rw [heq]
    exact Nat.le.refl
  | Or.inl hab, Or.inr hcb =>
    rw [natDist_of_le hab, natDist_of_ge hcb]
    match nat_le_total a c with
    | Or.inl hac =>
      rw [natDist_of_le hac]
      exact Nat.le_trans (nat_sub_le_sub_right hcb a) (Nat.le_add_right (b - a) (b - c))
    | Or.inr hca =>
      rw [natDist_of_ge hca]
      exact Nat.le_trans (nat_sub_le_sub_right hab c) (Nat.le_add_left (b - c) (b - a))
  | Or.inr hba, Or.inl hbc =>
    rw [natDist_of_ge hba, natDist_of_le hbc]
    match nat_le_total a c with
    | Or.inl hac =>
      rw [natDist_of_le hac]
      exact Nat.le_trans (nat_sub_le_sub_left c hba) (Nat.le_add_left (c - b) (a - b))
    | Or.inr hca =>
      rw [natDist_of_ge hca]
      exact Nat.le_trans (nat_sub_le_sub_left a hbc) (Nat.le_add_right (a - b) (c - b))

private theorem natDist_add_add (a b c d : Nat) :
    natDist (a + c) (b + d) ≤ natDist a b + natDist c d := by
  have htri := natDist_triangle (a + c) (b + c) (b + d)
  have h1 : natDist (a + c) (b + c) = natDist a b := by
    unfold natDist
    rw [nat_add_sub_add_right, nat_add_sub_add_right]
  have h2 : natDist (b + c) (b + d) = natDist c d := by
    unfold natDist
    rw [nat_add_sub_add_left, nat_add_sub_add_left]
  rw [h1, h2] at htri
  exact htri

private theorem natDist_four_sum (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    natDist (a0 + a1 + a2 + a3) (b0 + b1 + b2 + b3) ≤
      natDist a0 b0 + natDist a1 b1 + natDist a2 b2 + natDist a3 b3 := by
  have h01 := natDist_add_add a0 b0 a1 b1
  have h012 := natDist_add_add (a0 + a1) (b0 + b1) a2 b2
  have h0123 := natDist_add_add (a0 + a1 + a2) (b0 + b1 + b2) a3 b3
  exact Nat.le_trans h0123 (nat_add_le_add (Nat.le_trans h012 (nat_add_le_add h01 Nat.le.refl)) Nat.le.refl)

/-- Zero-axiom Boolean strict order on `Int`. -/
def intLtBool : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.blt m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => Nat.blt n m

private def intNeg : Int → Int
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (m + 1) => Int.negSucc m
  | Int.negSucc m => Int.ofNat (m + 1)

private theorem intNeg_eq_neg : ∀ a : Int, intNeg a = -a
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

private theorem intLtBool_neg_swap (a b : Int) :
    intLtBool (intNeg a) (intNeg b) = intLtBool b a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases m with
      | zero => cases n <;> rfl
      | succ _ => cases n <;> rfl
    | negSucc _ => cases m <;> rfl
  | negSucc _ =>
    cases b with
    | ofNat n => cases n <;> rfl
    | negSucc _ => rfl

private theorem int_add_zero_c : ∀ a : Int, a + 0 = a
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

private theorem int_zero_add_c : ∀ a : Int, 0 + a = a
  | Int.ofNat n => by change Int.ofNat (0 + n) = Int.ofNat n; rw [nat_zero_add]
  | Int.negSucc _ => rfl

private theorem int_add_comm_c (a b : Int) : a + b = b + a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => change Int.ofNat (m + n) = Int.ofNat (n + m); rw [nat_add_comm]
    | negSucc _ => rfl
  | negSucc m =>
    cases b with
    | ofNat _ => rfl
    | negSucc n => change Int.negSucc (m + n + 1) = Int.negSucc (n + m + 1); rw [nat_add_comm m n]

private theorem int_subNatNat_eq_of_ge {m n : Nat} (h : n ≤ m) :
    Int.subNatNat m n = Int.ofNat (m - n) := by
  unfold Int.subNatNat
  rw [nat_sub_eq_zero_of_le h]

private theorem int_subNatNat_eq_of_lt {m n : Nat} (h : m < n) :
    Int.subNatNat m n = Int.negSucc (n - m - 1) := by
  unfold Int.subNatNat
  have hpos : 0 < n - m := nat_sub_pos_of_lt h
  cases hd : n - m with
  | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hd] at hpos; exact hpos))
  | succ _ => rfl

private theorem int_subNatNat_add_eq (a b c : Nat) :
    Int.subNatNat (a + c) (b + c) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [nat_add_sub_add_right, nat_add_sub_add_right]

private theorem int_subNatNat_add (p1 n1 p2 n2 : Nat) :
    Int.subNatNat p1 n1 + Int.subNatNat p2 n2 = Int.subNatNat (p1 + p2) (n1 + n2) := by
  match nat_le_total n1 p1, nat_le_total n2 p2 with
  | Or.inl h1, Or.inl h2 =>
    rw [int_subNatNat_eq_of_ge h1, int_subNatNat_eq_of_ge h2]
    change Int.ofNat ((p1 - n1) + (p2 - n2)) = Int.subNatNat (p1 + p2) (n1 + n2)
    rw [int_subNatNat_eq_of_ge (nat_add_le_add h1 h2)]
    apply congrArg Int.ofNat
    apply nat_add_right_cancel (c := n1 + n2)
    rw [nat_sub_add_cancel (nat_add_le_add h1 h2)]
    rw [nat_add_assoc (p1 - n1), nat_add_left_comm (p2 - n2) n1 n2, ← nat_add_assoc]
    rw [nat_sub_add_cancel h1, nat_sub_add_cancel h2]
  | Or.inr h1, Or.inr h2 =>
    cases Nat.eq_or_lt_of_le h1 with
    | inl e1 =>
      rw [e1, int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]
      change Int.ofNat 0 + Int.subNatNat p2 n2 = Int.subNatNat (n1 + p2) (n1 + n2)
      rw [show (Int.ofNat 0 : Int) = 0 from rfl, int_zero_add_c]
      rw [nat_add_comm n1 p2, nat_add_comm n1 n2, int_subNatNat_add_eq]
    | inr l1 =>
      cases Nat.eq_or_lt_of_le h2 with
      | inl e2 =>
        rw [e2, int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]
        change Int.subNatNat p1 n1 + 0 = Int.subNatNat (p1 + n2) (n1 + n2)
        rw [int_add_zero_c, int_subNatNat_add_eq]
      | inr l2 =>
        rw [int_subNatNat_eq_of_lt l1, int_subNatNat_eq_of_lt l2]
        have hlt_sum : p1 + p2 < n1 + n2 := by
          have hs := nat_add_le_add l1 (Nat.le_of_lt l2)
          rw [nat_succ_add] at hs
          exact hs
        rw [int_subNatNat_eq_of_lt hlt_sum]
        have hd1 : 0 < n1 - p1 := nat_sub_pos_of_lt l1
        have hd2 : 0 < n2 - p2 := nat_sub_pos_of_lt l2
        cases hq1 : n1 - p1 with
        | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hq1] at hd1; exact hd1))
        | succ d1 =>
          cases hq2 : n2 - p2 with
          | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hq2] at hd2; exact hd2))
          | succ d2 =>
            change Int.negSucc (d1 + d2 + 1) = Int.negSucc ((n1 + n2) - (p1 + p2) - 1)
            apply congrArg Int.negSucc
            have hsum_eq : (n1 + n2) - (p1 + p2) = (d1 + 1) + (d2 + 1) := by
              apply nat_add_right_cancel (c := p1 + p2)
              rw [nat_sub_add_cancel (Nat.le_of_lt hlt_sum), ← hq1, ← hq2]
              rw [nat_add_assoc (n1 - p1), nat_add_left_comm (n2 - p2) p1 p2, ← nat_add_assoc]
              rw [nat_sub_add_cancel (Nat.le_of_lt l1), nat_sub_add_cancel (Nat.le_of_lt l2)]
            rw [hsum_eq]
            have : (d1 + 1) + (d2 + 1) = (d1 + d2 + 1) + 1 := by
              calc
                (d1 + 1) + (d2 + 1) = d1 + (d2 + 1 + 1) := by rw [nat_add_assoc, nat_add_comm 1 (d2 + 1)]
                _ = (d1 + d2 + 1) + 1 := by rw [← nat_add_assoc, ← nat_add_assoc]
            rw [this, nat_add_sub_cancel_c]
  | Or.inl h1, Or.inr h2 =>
    cases Nat.eq_or_lt_of_le h2 with
    | inl e2 =>
      rw [e2, int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]
      change Int.subNatNat p1 n1 + 0 = Int.subNatNat (p1 + n2) (n1 + n2)
      rw [int_add_zero_c, int_subNatNat_add_eq]
    | inr l2 =>
      rw [int_subNatNat_eq_of_ge h1, int_subNatNat_eq_of_lt l2]
      have hd2 : 0 < n2 - p2 := nat_sub_pos_of_lt l2
      cases hq2 : n2 - p2 with
      | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hq2] at hd2; exact hd2))
      | succ d2 =>
        change Int.subNatNat (p1 - n1) (d2 + 1) = Int.subNatNat (p1 + p2) (n1 + n2)
        have h1' : (p1 - n1) + (n1 + p2) = p1 + p2 := by
          rw [← nat_add_assoc, nat_sub_add_cancel h1]
        have h2' : (d2 + 1) + (n1 + p2) = n1 + n2 := by
          rw [← hq2, nat_add_comm n1 p2, ← nat_add_assoc, nat_sub_add_cancel (Nat.le_of_lt l2), nat_add_comm]
        rw [← h1', ← h2', int_subNatNat_add_eq]
  | Or.inr h1, Or.inl h2 =>
    rw [int_add_comm_c]
    cases Nat.eq_or_lt_of_le h1 with
    | inl e1 =>
      rw [e1, int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]
      change Int.subNatNat p2 n2 + 0 = Int.subNatNat (n1 + p2) (n1 + n2)
      rw [int_add_zero_c, nat_add_comm n1 p2, nat_add_comm n1 n2, int_subNatNat_add_eq]
    | inr l1 =>
      rw [int_subNatNat_eq_of_ge h2, int_subNatNat_eq_of_lt l1]
      have hd1 : 0 < n1 - p1 := nat_sub_pos_of_lt l1
      cases hq1 : n1 - p1 with
      | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hq1] at hd1; exact hd1))
      | succ d1 =>
        change Int.subNatNat (p2 - n2) (d1 + 1) = Int.subNatNat (p1 + p2) (n1 + n2)
        have h1' : (p2 - n2) + (p1 + n2) = p1 + p2 := by
          rw [nat_add_comm p1 n2, ← nat_add_assoc, nat_sub_add_cancel h2, nat_add_comm]
        have h2' : (d1 + 1) + (p1 + n2) = n1 + n2 := by
          rw [← hq1, ← nat_add_assoc, nat_sub_add_cancel (Nat.le_of_lt l1)]
        rw [← h1', ← h2', int_subNatNat_add_eq]

private theorem int_subNatNat_neg (p n : Nat) : -(Int.subNatNat p n) = Int.subNatNat n p := by
  match nat_le_total n p with
  | Or.inl h =>
    rw [int_subNatNat_eq_of_ge h]
    cases Nat.eq_or_lt_of_le h with
    | inl e => rw [e, nat_sub_self_c, int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]; rfl
    | inr l =>
      rw [int_subNatNat_eq_of_lt l]
      have hd : 0 < p - n := nat_sub_pos_of_lt l
      cases hq : p - n with
      | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hq] at hd; exact hd))
      | succ _ => rfl
  | Or.inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl e => rw [e, int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]; rfl
    | inr l =>
      rw [int_subNatNat_eq_of_lt l, int_subNatNat_eq_of_ge (Nat.le_of_lt l)]
      have hd : 0 < n - p := nat_sub_pos_of_lt l
      cases hq : n - p with
      | zero => exact False.elim (Nat.not_lt_zero 0 (by rw [hq] at hd; exact hd))
      | succ _ => rfl

private def intPos : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

private def intNegPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

private theorem int_repr : ∀ a : Int, a = Int.subNatNat (intPos a) (intNegPart a)
  | Int.ofNat n => by
    change Int.ofNat n = Int.subNatNat n 0
    rw [int_subNatNat_eq_of_ge (Nat.zero_le n), Nat.sub_zero]
  | Int.negSucc n => by
    change Int.negSucc n = Int.subNatNat 0 (n + 1)
    rw [int_subNatNat_eq_of_lt (Nat.succ_pos n), Nat.sub_zero]
    rfl

private theorem int_add_assoc_c (a b c : Int) : (a + b) + c = a + (b + c) := by
  conv => lhs; rw [int_repr a, int_repr b, int_repr c]
  conv => rhs; rw [int_repr a, int_repr b, int_repr c]
  rw [int_subNatNat_add, int_subNatNat_add, int_subNatNat_add, int_subNatNat_add]
  rw [nat_add_assoc, nat_add_assoc]

private theorem int_neg_add_self_c (a : Int) : (-a) + a = 0 := by
  rw [int_repr a, int_subNatNat_neg, int_subNatNat_add, nat_add_comm,
      int_subNatNat_eq_of_ge Nat.le.refl, nat_sub_self_c]
  rfl

private theorem int_add_neg_self_c (a : Int) : a + (-a) = 0 := by
  rw [int_add_comm_c, int_neg_add_self_c]

private theorem int_sub_eq_add_neg_c (a b : Int) : a - b = a + (-b) := rfl

private theorem int_neg_add_c (a b : Int) : -(a + b) = (-a) + (-b) := by
  rw [int_repr a, int_repr b, int_subNatNat_add, int_subNatNat_neg,
      int_subNatNat_neg, int_subNatNat_neg, int_subNatNat_add]

/-! ## 1. `TIER-0` Naive Sign-Flip Equivalence No-Go -/

/-- One-step local greedy descent moving to `nbr x` iff `f (nbr x) < f x`. -/
def localDescentStep {α : Type} (f : α → Int) (nbr : α → α) (x : α) : α :=
  if intLtBool (f (nbr x)) (f x) then nbr x else x

/-- One-step local greedy ascent moving to `nbr x` iff `g x < g (nbr x)`. -/
def localAscentStep {α : Type} (g : α → Int) (nbr : α → α) (x : α) : α :=
  if intLtBool (g x) (g (nbr x)) then nbr x else x

/-- Iterate local greedy descent for `t` steps from `x₀`. -/
def descentTraj {α : Type} (f : α → Int) (nbr : α → α) (x₀ : α) : Nat → α
  | 0 => x₀
  | t + 1 => localDescentStep f nbr (descentTraj f nbr x₀ t)

/-- Iterate local greedy ascent for `t` steps from `x₀`. -/
def ascentTraj {α : Type} (g : α → Int) (nbr : α → α) (x₀ : α) : Nat → α
  | 0 => x₀
  | t + 1 => localAscentStep g nbr (ascentTraj g nbr x₀ t)

/-- **Headline Theorem 1 (`dual_flip_trajectory_iso`, `TIER-0` No-Go)**:
Negating `g(x) = -f(x)` with the same local comparison oracle produces **pointwise identical**
trajectories for ALL state spaces, neighbor maps, terrains, starting points, and horizons. -/
theorem dual_flip_trajectory_iso {α : Type} (f : α → Int) (nbr : α → α) (x₀ : α) :
    ∀ t : Nat, descentTraj f nbr x₀ t = ascentTraj (fun x => -f x) nbr x₀ t
  | 0 => rfl
  | t + 1 => by
    change localDescentStep f nbr (descentTraj f nbr x₀ t) =
      localAscentStep (fun x => -f x) nbr (ascentTraj (fun x => -f x) nbr x₀ t)
    rw [dual_flip_trajectory_iso f nbr x₀ t]
    unfold localDescentStep localAscentStep
    have hsw : intLtBool (-f (ascentTraj (fun x => -f x) nbr x₀ t))
        (-f (nbr (ascentTraj (fun x => -f x) nbr x₀ t))) =
      intLtBool (f (nbr (ascentTraj (fun x => -f x) nbr x₀ t)))
        (f (ascentTraj (fun x => -f x) nbr x₀ t)) := by
      rw [← intNeg_eq_neg, ← intNeg_eq_neg]
      exact intLtBool_neg_swap _ _
    rw [hsw]

/-- Concrete 5-point multi-ridge landscape `[4, 2, 5, 3, 1]` with global minimum at `4`. -/
def trapTerrain : Nat → Int
  | 0 => 4
  | 1 => 2
  | 2 => 5
  | 3 => 3
  | _ => 1

/-- Local right-neighbor selector on `[0..4]`. -/
def stepRightNbr (x : Nat) : Nat := if Nat.blt x 4 then x + 1 else x

/-- **Headline Theorem 2 (`naive_local_trap_witness`, `TIER-0` Witness)**:
On `[4, 2, 5, 3, 1]`, local descent from `0` and local ascent on `-f` from `0` BOTH stall
at local trap `1`, strictly missing the global optimum `4`. -/
theorem naive_local_trap_witness :
    descentTraj trapTerrain stepRightNbr 0 4 = 1 ∧
    ascentTraj (fun x => -trapTerrain x) stepRightNbr 0 4 = 1 ∧
    intLtBool (trapTerrain 4) (trapTerrain 1) = true ∧
    intLtBool (-trapTerrain 1) (-trapTerrain 4) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. `TIER-1` Visibility Asymmetry & Upper-Concave-Envelope Dominance -/

/-- Exact denominator-free line-of-sight predicate on a 1D integer terrain `h : Nat → Nat`. -/
def VisibleFrom (h : Nat → Nat) (x y : Nat) : Prop :=
  ∀ k : Nat, x < k → k < y →
    (y - x) * h k ≤ (y - k) * h x + (k - x) * h y

private theorem split_interval {x k y : Nat} (hxk : x < k) (hky : k < y) :
    (y - k) + (k - x) = y - x := by
  apply nat_add_right_cancel (c := x)
  rw [nat_sub_add_cancel (Nat.le_of_lt (Nat.lt_trans hxk hky))]
  rw [nat_add_assoc, nat_sub_add_cancel (Nat.le_of_lt hxk), nat_sub_add_cancel (Nat.le_of_lt hky)]

/-- **Headline Theorem 3 (`ridge_occludes_valley_universal`, `TIER-1`)**:
Any intermediate ridge `k` strictly taller than both endpoints blocks line-of-sight. -/
theorem ridge_occludes_valley_universal (h : Nat → Nat) (x k y : Nat)
    (hxk : x < k) (hky : k < y) (h1 : h x < h k) (h2 : h y < h k) :
    ¬ VisibleFrom h x y := by
  intro hvis
  have hbound := hvis k hxk hky
  have ha : (y - k) * h x < (y - k) * h k := by
    have hs := nat_mul_le_mul_left (y - k) h1
    rw [nat_mul_succ] at hs
    exact Nat.lt_of_lt_of_le (nat_lt_add_of_pos_right ((y - k) * h x) (nat_sub_pos_of_lt hky)) hs
  have hb : (k - x) * h y < (k - x) * h k := by
    have hs := nat_mul_le_mul_left (k - x) h2
    rw [nat_mul_succ] at hs
    exact Nat.lt_of_lt_of_le (nat_lt_add_of_pos_right ((k - x) * h y) (nat_sub_pos_of_lt hxk)) hs
  have hstep1 : (y - k) * h x + (k - x) * h y < (y - k) * h k + (k - x) * h y := by
    have hs := nat_add_le_add (c := (k - x) * h y) (d := (k - x) * h y) ha Nat.le.refl
    rw [nat_succ_add] at hs
    exact hs
  have hstep2 : (y - k) * h k + (k - x) * h y < (y - k) * h k + (k - x) * h k :=
    nat_add_le_add (a := (y - k) * h k) (b := (y - k) * h k) Nat.le.refl hb
  have hsum := Nat.lt_trans hstep1 hstep2
  rw [← nat_add_mul (y - k) (k - x) (h k), split_interval hxk hky] at hsum
  exact Nat.not_lt_of_ge hbound hsum

/-- Concrete 5-point ridge witness `[1, 0, 5, 1, 6]`. -/
def ridgeTerrain : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 5
  | 3 => 1
  | _ => 6

/-- **Headline Theorem 4 (`peak_sees_taller_peak_unoccluded`, `TIER-1`)**:
From a peak at or above every intermediate point, sight to any taller/equal peak is
unoccluded; plus concrete 5-point witness where valley `1` is blocked from `3` and `4`
while peak `2` sees peak `4`. -/
theorem peak_sees_taller_peak_unoccluded (h : Nat → Nat) (p q : Nat)
    (hpq : h p ≤ h q) (hclear : ∀ k : Nat, p < k → k < q → h k ≤ h p) :
    VisibleFrom h p q ∧
    (¬ VisibleFrom ridgeTerrain 1 3) ∧
    (¬ VisibleFrom ridgeTerrain 1 4) ∧
    VisibleFrom ridgeTerrain 2 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hpk hkq
    have h1 := nat_mul_le_mul_left (q - p) (hclear k hpk hkq)
    have hsplit : (q - p) * h p = (q - k) * h p + (k - p) * h p := by
      rw [← split_interval hpk hkq, nat_add_mul]
    rw [hsplit] at h1
    exact Nat.le_trans h1 (nat_add_le_add Nat.le.refl (nat_mul_le_mul_left (k - p) hpq))
  · exact ridge_occludes_valley_universal ridgeTerrain 1 2 3 (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)
      (Nat.succ_pos 4) (Nat.succ_lt_succ (Nat.succ_pos 3))
  · intro hvis
    have hb := hvis 2 (Nat.lt_succ_self 1) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))
    change 15 ≤ 6 at hb
    exact Nat.not_lt_of_ge hb (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))))))))
  · intro k hk1 hk2
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero 2 hk1)
    | succ k1 =>
      cases k1 with
      | zero => exact False.elim (Nat.not_lt_zero 1 (Nat.le_of_succ_le_succ hk1))
      | succ k2 =>
        cases k2 with
        | zero => exact False.elim (Nat.not_lt_of_ge Nat.le.refl hk1)
        | succ k3 =>
          cases k3 with
          | zero =>
            change 2 ≤ 11
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 9))
          | succ k4 =>
            exact False.elim (Nat.not_lt_of_ge
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k4))))) hk2)

/-- **Headline Theorem 5 (`upper_envelope_dominates_terrain`, `TIER-1`)**:
`Nat`-slope/intercept affine upper majorant contact dominance `h u + a * p ≤ h p + a * u` for all
`u : Nat` on `Nat → Nat` (finite-domain negative and non-integer slopes handled in `M29`). -/
theorem upper_envelope_dominates_terrain (h : Nat → Nat) (a b p : Nat)
    (hmaj : ∀ u : Nat, h u ≤ a * u + b)
    (htouch : h p = a * p + b) :
    ∀ u : Nat, h u + a * p ≤ h p + a * u := by
  intro u
  have h1 := nat_add_le_add (c := a * p) (d := a * p) (hmaj u) Nat.le.refl
  have h2 : (a * u + b) + a * p = (a * p + b) + a * u := by
    rw [nat_add_right_comm (a * u) b (a * p), nat_add_comm (a * u) (a * p),
        nat_add_right_comm (a * p) (a * u) b]
  rw [h2, ← htouch] at h1
  exact h1

/-- **Headline Theorem 6 (`interior_trapped_point_excluded_from_envelope`, `TIER-1`)**:
Any point strictly below a chord joining `x < p < y` is strictly excluded from EVERY `a, b : Nat`
affine upper supporting line `a * u + b ≥ h u` on `Nat → Nat` (finite-domain `Int`/`ℚ` and 2D
extensions are proved in `M29`). -/
theorem interior_trapped_point_excluded_from_envelope (h : Nat → Nat) (x p y : Nat)
    (hxp : x < p) (hpy : p < y)
    (hoccluded : (y - x) * h p < (y - p) * h x + (p - x) * h y) :
    ∀ a b : Nat, (∀ u : Nat, h u ≤ a * u + b) → h p < a * p + b := by
  intro a b hmaj
  have hsplit := split_interval hxp hpy
  have hsum := nat_add_le_add (nat_mul_le_mul_left (y - p) (hmaj x)) (nat_mul_le_mul_left (p - x) (hmaj y))
  have hlin_x : (y - p) * x + (p - x) * y = (y - x) * p := by
    have hx_eq : x + (p - x) = p := by rw [nat_add_comm]; exact nat_sub_add_cancel (Nat.le_of_lt hxp)
    have hy_eq : p + (y - p) = y := by rw [nat_add_comm]; exact nat_sub_add_cancel (Nat.le_of_lt hpy)
    calc
      (y - p) * x + (p - x) * y
        = (y - p) * x + (p - x) * (p + (y - p)) := by rw [hy_eq]
      _ = (y - p) * x + ((p - x) * p + (p - x) * (y - p)) := by rw [nat_mul_add]
      _ = ((y - p) * x + (y - p) * (p - x)) + (p - x) * p := by
          rw [nat_mul_comm (p - x) (y - p),
              nat_add_left_comm ((y - p) * x) ((p - x) * p) ((y - p) * (p - x)),
              nat_add_comm ((p - x) * p) ((y - p) * x + (y - p) * (p - x))]
      _ = (y - p) * (x + (p - x)) + (p - x) * p := by rw [← nat_mul_add]
      _ = (y - p) * p + (p - x) * p := by rw [hx_eq]
      _ = ((y - p) + (p - x)) * p := by rw [← nat_add_mul]
      _ = (y - x) * p := by rw [hsplit]
  have hrhs : (y - p) * (a * x + b) + (p - x) * (a * y + b) = (y - x) * (a * p + b) := by
    rw [nat_mul_add (y - p), nat_mul_add (p - x)]
    have hre : ((y - p) * (a * x) + (y - p) * b) + ((p - x) * (a * y) + (p - x) * b) =
        ((y - p) * (a * x) + (p - x) * (a * y)) + ((y - p) * b + (p - x) * b) := by
      rw [nat_add_assoc ((y - p) * (a * x)) ((y - p) * b),
          nat_add_left_comm ((y - p) * b) ((p - x) * (a * y)) ((p - x) * b),
          ← nat_add_assoc]
    rw [hre]
    have ha_part : (y - p) * (a * x) + (p - x) * (a * y) = (y - x) * (a * p) := by
      have t1 : (y - p) * (a * x) = a * ((y - p) * x) := by
        rw [← nat_mul_assoc, nat_mul_comm (y - p) a, nat_mul_assoc]
      have t2 : (p - x) * (a * y) = a * ((p - x) * y) := by
        rw [← nat_mul_assoc, nat_mul_comm (p - x) a, nat_mul_assoc]
      rw [t1, t2, ← nat_mul_add, hlin_x, ← nat_mul_assoc, nat_mul_comm a (y - x), nat_mul_assoc]
    have hb_part : (y - p) * b + (p - x) * b = (y - x) * b := by
      rw [← nat_add_mul, hsplit]
    rw [ha_part, hb_part, ← nat_mul_add]
  rw [hrhs] at hsum
  exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hoccluded hsum)

/-- **Headline Theorem 7 (`supporting_dual_certifies_global_peak`, `TIER-1`)**:
Zero-gap flat dual upper certificate certifying global optimality, positive skyline gap,
and a separate `capMax B₁ B₂` union bound lemma. -/
theorem supporting_dual_certifies_global_peak {α : Type}
    (h : α → Nat) (B : Nat) (p q : α)
    (hdual : ∀ u : α, h u ≤ B)
    (htouch : h p = B)
    (hsub : h q < B) :
    (∀ u : α, h u ≤ h p) ∧
    (∃ gap : Nat, 0 < gap ∧ h q + gap = h p) ∧
    (∀ (B1 B2 : Nat), (h q ≤ B1 ∨ h q ≤ B2) → h q ≤ capMax B1 B2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u; rw [htouch]; exact hdual u
  · refine ⟨B - h q, nat_sub_pos_of_lt hsub, ?_⟩
    rw [nat_add_comm, nat_sub_add_cancel (Nat.le_of_lt hsub), htouch]
  · intro B1 B2 hor
    cases hor with
    | inl h1 => exact Nat.le_trans h1 (nat_le_capMax_left B1 B2)
    | inr h2 => exact Nat.le_trans h2 (nat_le_capMax_right B1 B2)

/-! ## 3. `TIER-1` Multi-Scale Periodic Heat-Kernel Smoothing (Removing "Trees") -/

/-- Exact range sum `∑_{i=0}^{n-1} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) : ∀ n : Nat,
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    change sumRange (fun i => f i + g i) n + (f n + g n) =
      (sumRange f n + f n) + (sumRange g n + g n)
    rw [sumRange_add f g n]
    rw [nat_add_assoc (sumRange f n) (sumRange g n) (f n + g n),
        nat_add_left_comm (sumRange g n) (f n) (g n),
        ← nat_add_assoc (sumRange f n) (f n) (sumRange g n + g n)]

private theorem sumRange_le_mono (f g : Nat → Nat) (h : ∀ i : Nat, f i ≤ g i) :
    ∀ n : Nat, sumRange f n ≤ sumRange g n
  | 0 => Nat.le.refl
  | n + 1 => nat_add_le_add (sumRange_le_mono f g h n) (h n)

private theorem sumRange_const_mul (c : Nat) (f : Nat → Nat) : ∀ n : Nat,
    sumRange (fun i => c * f i) n = c * sumRange f n
  | 0 => by change 0 = c * 0; rw [nat_mul_zero]
  | n + 1 => by
    change sumRange (fun i => c * f i) n + c * f n = c * (sumRange f n + f n)
    rw [sumRange_const_mul c f n, nat_mul_add]

private theorem sumRange_succ_eq (f : Nat → Nat) : ∀ n : Nat,
    f 0 + sumRange (fun i => f (i + 1)) n = sumRange f n + f n
  | 0 => by change f 0 + 0 = 0 + f 0; rw [nat_add_zero, nat_zero_add]
  | n + 1 => by
    change f 0 + (sumRange (fun i => f (i + 1)) n + f (n + 1)) = (sumRange f n + f n) + f (n + 1)
    rw [← nat_add_assoc, sumRange_succ_eq f n]

private theorem sumRange_shift (f : Nat → Nat) (n : Nat) (hper : f n = f 0) :
    sumRange (fun i => f (i + 1)) n = sumRange f n := by
  have hs := sumRange_succ_eq f n
  rw [hper, nat_add_comm (f 0) (sumRange (fun i => f (i + 1)) n)] at hs
  exact nat_add_right_cancel hs

/-- Exact 4× binomial heat-kernel stencil `[1, 2, 1]`. -/
def heat4Cell (prev cur next : Nat) : Nat := prev + 2 * cur + next

/-- Shifted periodic heat-kernel operator `(heat4Fn u)(i) = u(i) + 2*u(i+1) + u(i+2)`. -/
def heat4Fn (u : Nat → Nat) (i : Nat) : Nat := heat4Cell (u i) (u (i + 1)) (u (i + 2))

/-- **Headline Theorem 8 (`heat_step_preserves_mass`, `TIER-1`)**:
Exact total mass conservation for ALL `n`-periodic terrains `u : Nat → Nat`. -/
theorem heat_step_preserves_mass (u : Nat → Nat) (n : Nat)
    (hper : ∀ i : Nat, u (i + n) = u i) :
    sumRange (heat4Fn u) n = 4 * sumRange u n := by
  have hsh1 : sumRange (fun i => u (i + 1)) n = sumRange u n :=
    sumRange_shift u n (by have h := hper 0; rw [nat_zero_add] at h; exact h)
  have hsh2 : sumRange (fun i => u (i + 2)) n = sumRange u n := by
    have hstep := sumRange_shift (fun i => u (i + 1)) n (by
      have h := hper 1
      rw [nat_add_comm 1 n] at h
      exact h)
    rw [hsh1] at hstep
    exact hstep
  unfold heat4Fn heat4Cell
  rw [sumRange_add (fun i => u i + 2 * u (i + 1)) (fun i => u (i + 2)) n]
  rw [sumRange_add u (fun i => 2 * u (i + 1)) n]
  rw [sumRange_const_mul 2 (fun i => u (i + 1)) n, hsh1, hsh2]
  rw [nat_two_mul (sumRange u n), nat_four_mul (sumRange u n)]
  rw [← nat_add_assoc]

/-- Constructive parity predicate `isEven` avoiding `propext` from `% 2`. -/
def isEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => isEven n

/-- Alternating Nyquist-frequency "dense forest" perturbation `M + (-1)^i * A`. -/
def forestAlt (M A i : Nat) : Nat := if isEven i then M + A else M - A

/-- **Headline Theorem 9 (`heat_step_damps_alternating_forest_noise`, `TIER-1`)**:
Exact single-step annihilation of alternating "dense forest" noise to flat `4 * M` at EVERY
index `i : Nat`, plus exact linearity of `heat4Cell` on arbitrary `macro + forest` sums. -/
theorem heat_step_damps_alternating_forest_noise (M A i : Nat) (hAM : A ≤ M)
    (mp mc mn fp fc fn : Nat) :
    heat4Fn (forestAlt M A) i = 4 * M ∧
    heat4Cell (mp + fp) (mc + fc) (mn + fn) = heat4Cell mp mc mn + heat4Cell fp fc fn := by
  have hc1 : heat4Cell (M - A) (M + A) (M - A) = 4 * M := by
    unfold heat4Cell
    rw [nat_two_mul, nat_four_mul]
    calc
      (M - A) + ((M + A) + (M + A)) + (M - A)
        = ((M - A) + A) + ((M - A) + A) + (M + M) := by
          rw [nat_add_right_comm (M - A) ((M + A) + (M + A)) (M - A)]
          calc
            (M - A) + (M - A) + ((M + A) + (M + A))
              = (M - A) + (M - A) + ((A + A) + (M + M)) := by
                rw [nat_add_assoc M A (M + A), nat_add_left_comm A M A,
                    ← nat_add_assoc M M (A + A), nat_add_comm (M + M) (A + A)]
            _ = ((M - A) + (M - A) + (A + A)) + (M + M) := by rw [← nat_add_assoc]
            _ = (((M - A) + A) + ((M - A) + A)) + (M + M) := by
                rw [nat_add_assoc (M - A) (M - A) (A + A),
                    nat_add_left_comm (M - A) A A, ← nat_add_assoc (M - A) A ((M - A) + A)]
      _ = M + M + (M + M) := by rw [nat_sub_add_cancel hAM]
      _ = M + M + M + M := by rw [← nat_add_assoc]
  have hc2 : heat4Cell (M + A) (M - A) (M + A) = 4 * M := by
    unfold heat4Cell
    rw [nat_two_mul, nat_four_mul]
    calc
      (M + A) + ((M - A) + (M - A)) + (M + A)
        = (M + M) + (((M - A) + A) + ((M - A) + A)) := by
          rw [nat_add_right_comm (M + A) ((M - A) + (M - A)) (M + A)]
          calc
            (M + A) + (M + A) + ((M - A) + (M - A))
              = (M + M) + (A + A) + ((M - A) + (M - A)) := by
                rw [nat_add_assoc M A (M + A), nat_add_left_comm A M A, ← nat_add_assoc M M (A + A)]
            _ = (M + M) + ((M - A) + (M - A) + (A + A)) := by
                rw [nat_add_assoc (M + M) (A + A) _, nat_add_comm (A + A) _]
            _ = (M + M) + (((M - A) + A) + ((M - A) + A)) := by
                rw [nat_add_assoc (M - A) (M - A) (A + A),
                    nat_add_left_comm (M - A) A A, ← nat_add_assoc (M - A) A ((M - A) + A)]
      _ = (M + M) + (M + M) := by rw [nat_sub_add_cancel hAM]
      _ = M + M + M + M := by rw [← nat_add_assoc]
  have hflip : ∀ k : Nat, isEven (k + 1) = !(isEven k) := by
    intro k
    have haux : ∀ n : Nat, isEven (n + 1) = !(isEven n) ∧ isEven (n + 2) = isEven n := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih => exact ⟨by change isEven n = !(isEven (n + 1)); rw [ih.1]; cases isEven n <;> rfl, rfl⟩
    exact (haux k).1
  constructor
  · unfold heat4Fn forestAlt
    have h2 : isEven (i + 2) = isEven i := rfl
    rw [h2, hflip i]
    cases isEven i with
    | true => exact hc2
    | false => exact hc1
  · unfold heat4Cell
    rw [nat_mul_add 2 mc fc]
    calc
      (mp + fp) + (2 * mc + 2 * fc) + (mn + fn)
        = (mp + 2 * mc + (fp + 2 * fc)) + (mn + fn) := by
          rw [nat_add_assoc mp fp _, nat_add_left_comm fp (2 * mc) (2 * fc), ← nat_add_assoc mp (2 * mc)]
      _ = (mp + 2 * mc + mn) + (fp + 2 * fc + fn) := by
          rw [nat_add_assoc (mp + 2 * mc) (fp + 2 * fc) (mn + fn),
              nat_add_left_comm (fp + 2 * fc) mn fn, ← nat_add_assoc (mp + 2 * mc) mn]

/-- Total periodic variation `∑_{i=0}^{n-1} |u(i) - u(i+1)|`. -/
def tvRange (u : Nat → Nat) (n : Nat) : Nat :=
  sumRange (fun i => natDist (u i) (u (i + 1))) n

/-- **Headline Theorem 10 (`heat_step_tv_bounded_ring`, `TIER-1`)**:
Exact total-variation non-increase `tvRange (heat4Fn u) n ≤ 4 * tvRange u n` for ALL
`n`-periodic terrains `u : Nat → Nat` (normalizing by `4` yields `TV(H u) ≤ TV(u)`). -/
theorem heat_step_tv_bounded_ring (u : Nat → Nat) (n : Nat)
    (hper : ∀ i : Nat, u (i + n) = u i) :
    tvRange (heat4Fn u) n ≤ 4 * tvRange u n := by
  let d : Nat → Nat := fun i => natDist (u i) (u (i + 1))
  have hpoint : ∀ i : Nat, natDist (heat4Fn u i) (heat4Fn u (i + 1)) ≤
      d i + 2 * d (i + 1) + d (i + 2) := by
    intro i
    unfold heat4Fn heat4Cell
    rw [nat_two_mul (u (i + 1)), nat_two_mul (u (i + 2)), nat_two_mul (d (i + 1))]
    have h1 : u i + (u (i + 1) + u (i + 1)) + u (i + 2) =
        u i + u (i + 1) + u (i + 1) + u (i + 2) := by rw [← nat_add_assoc]
    have h2 : u (i + 1) + (u (i + 2) + u (i + 2)) + u (i + 3) =
        u (i + 1) + u (i + 2) + u (i + 2) + u (i + 3) := by rw [← nat_add_assoc]
    rw [h1, h2]
    change natDist (u i + u (i + 1) + u (i + 1) + u (i + 2))
                   (u (i + 1) + u (i + 2) + u (i + 2) + u (i + 3)) ≤
      natDist (u i) (u (i + 1)) + (natDist (u (i + 1)) (u (i + 2)) + natDist (u (i + 1)) (u (i + 2))) +
        natDist (u (i + 2)) (u (i + 3))
    rw [← nat_add_assoc (natDist (u i) (u (i + 1)))]
    exact natDist_four_sum (u i) (u (i + 1)) (u (i + 1)) (u (i + 2))
                           (u (i + 1)) (u (i + 2)) (u (i + 2)) (u (i + 3))
  have hd_per : ∀ i : Nat, d (i + n) = d i := by
    intro i
    change natDist (u (i + n)) (u (i + n + 1)) = natDist (u i) (u (i + 1))
    rw [hper i, nat_add_right_comm i n 1, hper (i + 1)]
  have hsh1 : sumRange (fun i => d (i + 1)) n = sumRange d n :=
    sumRange_shift d n (by have h := hd_per 0; rw [nat_zero_add] at h; exact h)
  have hsh2 : sumRange (fun i => d (i + 2)) n = sumRange d n := by
    have h := sumRange_shift (fun i => d (i + 1)) n (by
      have hp := hd_per 1; rw [nat_add_comm 1 n] at hp; exact hp)
    rw [hsh1] at h
    exact h
  have hsum := sumRange_le_mono
    (fun i => natDist (heat4Fn u i) (heat4Fn u (i + 1)))
    (fun i => d i + 2 * d (i + 1) + d (i + 2)) hpoint n
  rw [sumRange_add (fun i => d i + 2 * d (i + 1)) (fun i => d (i + 2)) n,
      sumRange_add d (fun i => 2 * d (i + 1)) n,
      sumRange_const_mul 2 (fun i => d (i + 1)) n,
      hsh1, hsh2] at hsum
  have hrhs : sumRange d n + 2 * sumRange d n + sumRange d n = 4 * sumRange d n := by
    rw [nat_two_mul, nat_four_mul, ← nat_add_assoc]
  rw [hrhs] at hsum
  exact hsum

/-- **Headline Theorem 11 (`heat_step_max_principle_ring`, `TIER-1`)**:
Smoothing never invents phantom peaks above the global ceiling `M`. -/
theorem heat_step_max_principle_ring (u : Nat → Nat) (M : Nat)
    (hmax : ∀ i : Nat, u i ≤ M) :
    ∀ i : Nat, heat4Fn u i ≤ 4 * M := by
  intro i
  unfold heat4Fn heat4Cell
  rw [nat_two_mul, nat_four_mul]
  have h12 : u i + (u (i + 1) + u (i + 1)) ≤ M + (M + M) :=
    nat_add_le_add (hmax i) (nat_add_le_add (hmax (i + 1)) (hmax (i + 1)))
  have h123 : u i + (u (i + 1) + u (i + 1)) + u (i + 2) ≤ M + (M + M) + M :=
    nat_add_le_add h12 (hmax (i + 2))
  rw [← nat_add_assoc M M M] at h123
  exact h123

/-! ## 4. `TIER-1` Metadynamics Escape, Barycenter & Connection Holonomy -/

/-- **Headline Theorem 12 (`metadynamics_deflation_forces_escape`, `TIER-1`)**:
Scalar finite-step barrier deflation: visiting an exhausted point `k = base₀` times with
linear barrier weight `lam ≥ 1` gives `base₀ < base₁ + k * lam` for ANY `base₁ ≥ 1`,
plus the concrete witness `base₀ = 5, base₁ = 1, lam = 1, k = 5`. -/
theorem metadynamics_deflation_forces_escape (base₀ base₁ lam : Nat)
    (hlam : 1 ≤ lam) (hb1 : 1 ≤ base₁) :
    (∃ k : Nat, base₀ < base₁ + k * lam ∧ (k = base₀)) ∧
    (5 < 1 + 5 * 1) := by
  refine ⟨⟨base₀, ?_, rfl⟩, Nat.le.refl⟩
  have hm : base₀ ≤ base₀ * lam := by
    have h := nat_mul_le_mul_left base₀ hlam
    rw [nat_mul_one] at h
    exact h
  have h1 : base₀ + 1 ≤ base₀ * lam + base₁ := nat_add_le_add hm hb1
  rw [nat_add_comm (base₀ * lam) base₁] at h1
  exact h1

/-- Total mass `∑ mᵢ` of weighted verified peaks `(mass, coord)`. -/
def totalMass : List (Nat × Nat) → Nat
  | [] => 0
  | (m, _) :: ps => m + totalMass ps

/-- First mass moment `∑ mᵢ * xᵢ` of weighted verified peaks. -/
def massMoment : List (Nat × Nat) → Nat
  | [] => 0
  | (m, x) :: ps => m * x + massMoment ps

/-- Translate all peak coordinates by `+c`. -/
def shiftPeaks (c : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (m, x) :: ps => (m, x + c) :: shiftPeaks c ps

/-- **Headline Theorem 13 (`weighted_barycenter_equivariant_and_confined`, `TIER-1`)**:
Denominator-free gravitational center of mass obeys exact non-negative translation equivariance
AND convex-hull confinement inside `[lo, hi]` (vacuous `0 ≤ 0 ≤ 0` when `totalMass = 0`). -/
theorem weighted_barycenter_equivariant_and_confined (ps : List (Nat × Nat)) (c lo hi : Nat)
    (hlo : ∀ p ∈ ps, lo ≤ p.2)
    (hhi : ∀ p ∈ ps, p.2 ≤ hi) :
    totalMass (shiftPeaks c ps) = totalMass ps ∧
    massMoment (shiftPeaks c ps) = massMoment ps + c * totalMass ps ∧
    lo * totalMass ps ≤ massMoment ps ∧
    massMoment ps ≤ hi * totalMass ps := by
  induction ps with
  | nil =>
    refine ⟨rfl, ?_, Nat.le.refl, Nat.le.refl⟩
    change 0 = 0 + c * 0; rw [nat_mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m, x⟩
    have hlo_hd : lo ≤ x := hlo (m, x) (.head _)
    have hhi_hd : x ≤ hi := hhi (m, x) (.head _)
    have hlo_tl : ∀ p ∈ tl, lo ≤ p.2 := fun p hp => hlo p (.tail _ hp)
    have hhi_tl : ∀ p ∈ tl, p.2 ≤ hi := fun p hp => hhi p (.tail _ hp)
    rcases ih hlo_tl hhi_tl with ⟨imass, imom, ilo, ihi⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change m + totalMass (shiftPeaks c tl) = m + totalMass tl; rw [imass]
    · change m * (x + c) + massMoment (shiftPeaks c tl) =
        (m * x + massMoment tl) + c * (m + totalMass tl)
      rw [imom, nat_mul_add m x c, nat_mul_add c m (totalMass tl), nat_mul_comm m c]
      rw [nat_add_assoc (m * x) (c * m) (massMoment tl + c * totalMass tl),
          nat_add_left_comm (c * m) (massMoment tl) (c * totalMass tl),
          ← nat_add_assoc (m * x) (massMoment tl) (c * m + c * totalMass tl)]
    · change lo * (m + totalMass tl) ≤ m * x + massMoment tl
      rw [nat_mul_add lo m (totalMass tl), nat_mul_comm lo m]
      exact nat_add_le_add (nat_mul_le_mul_left m hlo_hd) ilo
    · change m * x + massMoment tl ≤ hi * (m + totalMass tl)
      rw [nat_mul_add hi m (totalMass tl), nat_mul_comm hi m]
      exact nat_add_le_add (nat_mul_le_mul_left m hhi_hd) ihi

/-- Gauge-transformed edge connection `A'(i, j) = A(i, j) + (χ j - χ i)`. -/
def gaugeTransform (A : Nat → Nat → Int) (χ : Nat → Int) (i j : Nat) : Int :=
  A i j + (χ j + (-χ i))

/-- 3-peak connection holonomy flux `F(p, q, r) = A(p, q) + A(q, r) + A(r, p)`. -/
def holonomy3 (A : Nat → Nat → Int) (p q r : Nat) : Int :=
  A p q + A q r + A r p

/-- Concrete twisted 3-peak unit connection witnessing `holonomy3 = 3 ≠ 0`. -/
def twistedUnitConn : Nat → Nat → Int
  | 0, 1 => 1
  | 1, 2 => 1
  | 2, 0 => 1
  | _, _ => 0

/-- **Headline Theorem 14 (`connection_holonomy_gauge_invariant`, `TIER-1`)**:
Exact `Int` gauge invariance of the 3-peak parallel-transport holonomy flux under ANY
local chart gauge shift `χ`, impossibility of collapsing nonzero holonomy to ANY flat
scalar potential `A(i, j) = V(j) - V(i)`, plus concrete witness `holonomy3 twistedUnitConn 0 1 2 = 3 ≠ 0`. -/
theorem connection_holonomy_gauge_invariant (A : Nat → Nat → Int) (χ : Nat → Int) (p q r : Nat) :
    holonomy3 (gaugeTransform A χ) p q r = holonomy3 A p q r ∧
    (holonomy3 A p q r ≠ 0 → ¬ ∃ V : Nat → Int, ∀ i j : Nat, A i j = V j + (-V i)) ∧
    holonomy3 twistedUnitConn 0 1 2 = 3 ∧
    holonomy3 twistedUnitConn 0 1 2 ≠ 0 := by
  have hcancel : ∀ x y z : Int,
      (y + (-x)) + (z + (-y)) + (x + (-z)) = 0 := by
    intro x y z
    calc
      (y + (-x)) + (z + (-y)) + (x + (-z))
        = (y + ((-x) + z + (-y))) + (x + (-z)) := by
          rw [int_add_assoc_c y (-x) (z + (-y)), ← int_add_assoc_c (-x) z (-y)]
      _ = (y + (z + (-x)) + (-y)) + (x + (-z)) := by
          rw [int_add_comm_c (-x) z, ← int_add_assoc_c y (z + (-x)) (-y)]
      _ = (y + (-y) + (z + (-x))) + (x + (-z)) := by
          rw [int_add_assoc_c y (z + (-x)) (-y), int_add_comm_c (z + (-x)) (-y),
              ← int_add_assoc_c y (-y) (z + (-x))]
      _ = (z + (-x)) + (x + (-z)) := by rw [int_add_neg_self_c, int_zero_add_c]
      _ = z + ((-x) + x) + (-z) := by
          rw [int_add_assoc_c z (-x) (x + (-z)), ← int_add_assoc_c (-x) x (-z),
              ← int_add_assoc_c z ((-x) + x) (-z)]
      _ = 0 := by rw [int_neg_add_self_c, int_add_zero_c, int_add_neg_self_c]
  refine ⟨?_, ?_, rfl, ?_⟩
  · unfold holonomy3 gaugeTransform
    calc
      (A p q + (χ q + (-χ p))) + (A q r + (χ r + (-χ q))) + (A r p + (χ p + (-χ r)))
        = (A p q + A q r + ((χ q + (-χ p)) + (χ r + (-χ q)))) + (A r p + (χ p + (-χ r))) := by
          rw [int_add_assoc_c (A p q) (χ q + (-χ p)) (A q r + (χ r + (-χ q))),
              ← int_add_assoc_c (χ q + (-χ p)) (A q r) (χ r + (-χ q)),
              int_add_comm_c (χ q + (-χ p)) (A q r),
              int_add_assoc_c (A q r) (χ q + (-χ p)) (χ r + (-χ q)),
              ← int_add_assoc_c (A p q) (A q r) _]
      _ = (A p q + A q r + A r p) + (((χ q + (-χ p)) + (χ r + (-χ q))) + (χ p + (-χ r))) := by
          rw [int_add_assoc_c (A p q + A q r) _ (A r p + (χ p + (-χ r))),
              ← int_add_assoc_c _ (A r p) (χ p + (-χ r)),
              int_add_comm_c _ (A r p),
              int_add_assoc_c (A r p) _ (χ p + (-χ r)),
              ← int_add_assoc_c (A p q + A q r) (A r p) _]
      _ = A p q + A q r + A r p := by
          rw [hcancel (χ p) (χ q) (χ r), int_add_zero_c]
  · intro hne ⟨V, hV⟩
    have hzero : holonomy3 A p q r = 0 := by
      unfold holonomy3
      rw [hV p q, hV q r, hV r p]
      exact hcancel (V p) (V q) (V r)
    exact hne hzero
  · intro h; cases h

/-- Constructive horizon truncation `capMin a B` avoiding `propext` from `Nat.min`. -/
def capMin (a B : Nat) : Nat := if Nat.ble a B then a else B

private theorem capMin_of_le {a B : Nat} (h : a ≤ B) : capMin a B = a := by
  unfold capMin
  have hble : Nat.ble a B = true := by
    induction a generalizing B with
    | zero => rfl
    | succ a ih =>
      cases B with
      | zero => exact False.elim (Nat.not_succ_le_zero a h)
      | succ B => exact ih (Nat.le_of_succ_le_succ h)
  rw [hble]
  rfl

private theorem capMin_of_ge {a B : Nat} (h : B ≤ a) : capMin a B = B := by
  unfold capMin
  cases hb : Nat.ble a B with
  | false => rfl
  | true => exact Nat.le_antisymm (ble_to_le_c a B hb) h

/-- **Headline Theorem 15 (`truncated_horizon_lipschitz_pinch`, `TIER-1`)**:
Inspired by `Xinghan-Project/Truncate.lean`: capping any 1-Lipschitz distance/elevation
field at horizon `B` preserves 1-Lipschitzness across every edge (`natDist ≤ 1`) AND
matches the exact field inside the horizon (`d u ≤ B`). -/
theorem truncated_horizon_lipschitz_pinch {α : Type} (d : α → Nat) (B : Nat)
    (u v : α) (hlip : natDist (d u) (d v) ≤ 1) :
    natDist (capMin (d u) B) (capMin (d v) B) ≤ 1 ∧
    (d u ≤ B → capMin (d u) B = d u) := by
  have hmin_lip : ∀ a b : Nat, natDist (capMin a B) (capMin b B) ≤ natDist a b := by
    intro a b
    match nat_le_total a B, nat_le_total b B with
    | Or.inl ha, Or.inl hb =>
      rw [capMin_of_le ha, capMin_of_le hb]
      exact Nat.le.refl
    | Or.inr ha, Or.inr hb =>
      rw [capMin_of_ge ha, capMin_of_ge hb, natDist_self]
      exact Nat.zero_le _
    | Or.inl ha, Or.inr hb =>
      rw [capMin_of_le ha, capMin_of_ge hb, natDist_of_le ha, natDist_of_le (Nat.le_trans ha hb)]
      exact nat_sub_le_sub_right hb a
    | Or.inr ha, Or.inl hb =>
      rw [capMin_of_ge ha, capMin_of_le hb, natDist_of_ge hb, natDist_of_ge (Nat.le_trans hb ha)]
      exact nat_sub_le_sub_right ha b
  exact ⟨Nat.le_trans (hmin_lip (d u) (d v)) hlip, fun hu => capMin_of_le hu⟩

/-! ## 5. Literal Zero-Axiom Audit (`[]`) -/

#print axioms dual_flip_trajectory_iso
#print axioms naive_local_trap_witness
#print axioms ridge_occludes_valley_universal
#print axioms peak_sees_taller_peak_unoccluded
#print axioms upper_envelope_dominates_terrain
#print axioms interior_trapped_point_excluded_from_envelope
#print axioms supporting_dual_certifies_global_peak
#print axioms heat_step_preserves_mass
#print axioms heat_step_damps_alternating_forest_noise
#print axioms heat_step_tv_bounded_ring
#print axioms heat_step_max_principle_ring
#print axioms metadynamics_deflation_forces_escape
#print axioms weighted_barycenter_equivariant_and_confined
#print axioms connection_holonomy_gauge_invariant
#print axioms truncated_horizon_lipschitz_pinch

end DAS.MathToolkit.M28
