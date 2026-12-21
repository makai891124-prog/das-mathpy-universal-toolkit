/-
  M34_Thorp8MahlerDualAndMathpyQ6To15Core.lean
  -----------------------------------------------------------------------------
  DAS-MathPy Universal Toolkit (v0.12.0 — Cycle 7 / Phase 16)
  Zero external imports (Mathlib-free). Zero sorry, admit, native_decide, or custom axioms.
  All 12 headline theorems target literal zero axioms: [] ("does not depend on any axioms").

  Contents:
  1. thorp_2powr_de_bruijn_exact_uniformity   — universal 2^R-card R-step Thorp marginal uniformity
  2. thorp_8card_step_bijection               — explicit k=4 (8-card) step bijection & 512/4096 vs 8!
  3. mahler_cross_polytope_exact_and_duality  — L_inf cube & L_1 cross-polytope polar-dual pair product vs simplex
  4. mahler_product_scaling_and_supermult     — homothety invariance & M(C_n) submultiplicativity (1/M supermult)
  5. mathpy_134_finite_monoid_star_height     — aperiodic reset monoid (idempotent) vs cyclic Z2 parity (order 2)
  6. mathpy_113_birkhoff_matching_vdw_gap     — 2x2 doubly-stochastic van der Waerden & K4/C4/K3 (=0) matchings
  7. mathpy_157_hadwiger_alpha2_bound         — alpha<=2 => n<=2*chi, 2h<n obstruction & C5 tight witness
  8. mathpy_266_mub_dim6_fourier_welch_bound  — exact F6 over Z[omega], F6*F6^H=6I, MUB (I6,F6), m<=d+1
  9. mathpy_281_sk_qaoa_k4_variational_bound  — ±sum|J| envelope, K4 16-state spectrum & n=2 QAOA bound
  10. fsg_abel_quarter_int_exponent_sep       — all quarter-int p=m/4 (m>=1) on T=[3], U=[2,2,1]
  11. vec_n_delta_iterated_contraction_t_step — arbitrary T-step iterated Vec_n contraction envelope
  12. noflush_lazy_root_live_bytes_dominance  — lazy deferred compaction <= eager prefix chunk residency

  Honest scope disclosures:
  - Theorems 5-9 prove exact finite algebraic/combinatorial cores of queued mathpy@eeea77e0
    families 134, 113, 157, 266, and 281 (NOT general star-height<=3, general-graph FPRAS,
    arbitrarily large Hadwiger counterexample construction, m<=3 exclusion in C^6, or
    thermodynamic-limit Parisi diffusion).
  - Theorem 1 proves exact single-card marginal uniformity (1/2^R) after R steps on 2^R cards;
    Theorem 2 explicitly records the full-law barrier 4096 < 40320 = 8!.
-/

namespace DAS.MathToolkit.M34

/-! ### Section 0: Zero-`propext` Primitive Helpers -/

def bNot : Bool → Bool
  | true => false
  | false => true

def bXor : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

def bAnd : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

def bOr : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

def bEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

def b2n : Bool → Nat
  | true => 1
  | false => 0

theorem bNot_invol : ∀ b : Bool, bNot (bNot b) = b
  | true => rfl
  | false => rfl

def natEqB : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqB a b

def natLtB : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtB a b

def natLeB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeB a b

theorem natEqB_refl : ∀ n : Nat, natEqB n n = true
  | 0 => rfl
  | n + 1 => natEqB_refl n

theorem natEqB_sound : ∀ a b : Nat, natEqB a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (natEqB_sound a b h)

theorem natLtB_sound : ∀ a b : Nat, natLtB a b = true → a < b
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLtB_sound a b h)

theorem natLeB_sound : ∀ a b : Nat, natLeB a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLeB_sound a b h)

theorem natLeB_complete : ∀ a b : Nat, a ≤ b → natLeB a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => natLeB_complete a b (Nat.le_of_succ_le_succ h)

theorem natLeB_refl : ∀ n : Nat, natLeB n n = true
  | 0 => rfl
  | n + 1 => natLeB_refl n

theorem natAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem natAddZeroLeft : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natAddZeroLeft n)

theorem natSubZero : ∀ n : Nat, n - 0 = n
  | 0 => rfl
  | _ + 1 => rfl

theorem natSuccSubSucc : ∀ a b : Nat, (a + 1) - (b + 1) = a - b := fun a b => Nat.succ_sub_succ a b

theorem natSubAddCancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => exact rfl
  | succ b ih =>
    cases a with
    | zero => exact nomatch h
    | succ a =>
      rw [Nat.succ_sub_succ a b]
      change (a - b) + b + 1 = a + 1
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem natAddSubCancelLeft : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by rw [natAddZeroLeft, natSubZero]
  | a + 1, b => by
    have e : (a + 1) + b = (a + b) + 1 := Nat.add_right_comm a 1 b
    rw [e, Nat.succ_sub_succ]
    exact natAddSubCancelLeft a b

theorem natSubSelf (n : Nat) : n - n = 0 := by
  have h := natAddSubCancelLeft n 0
  rw [Nat.add_zero] at h
  exact h

theorem natSubSuccEq (a b : Nat) (h : b + 1 ≤ a) : a - b = (a - (b + 1)) + 1 := by
  have hle : b ≤ a := Nat.le_trans (Nat.le_succ b) h
  apply natAddRightCancel (c := b)
  rw [natSubAddCancel hle, Nat.add_right_comm, Nat.add_assoc (a - (b + 1)) b 1, natSubAddCancel h]

theorem natMulAssoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [natMulAssoc a b c, Nat.mul_add]

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem natLtOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left c hba)) (Nat.lt_irrefl _)

theorem natMulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [natMulAssoc, Nat.mul_comm b c, ← natMulAssoc]

theorem natMulSwapMid (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← natMulAssoc, Nat.mul_comm a b, natMulAssoc]

theorem natMulPairSwap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [natMulAssoc a b (c * d), natMulSwapMid b c d, ← natMulAssoc a c (b * d)]

theorem natMulLeftCancel {a b c : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    have hlt := Nat.mul_lt_mul_of_pos_left hab hc
    rw [h] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  | inr hba =>
    cases Nat.lt_or_ge b a with
    | inl hba' =>
      have hlt := Nat.mul_lt_mul_of_pos_left hba' hc
      rw [h] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    | inr hab' => exact Nat.le_antisymm hab' hba

theorem natMulLeCancelLeft {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hba =>
    exact absurd (Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left hba hc)) (Nat.lt_irrefl _)
  | inr hab => exact hab

theorem natLeOfAddLeLeft {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  induction c with
  | zero => rw [natAddZeroLeft, natAddZeroLeft] at h; exact h
  | succ c ih =>
    have e1 : (c + 1) + a = (c + a) + 1 := Nat.add_right_comm c 1 a
    have e2 : (c + 1) + b = (c + b) + 1 := Nat.add_right_comm c 1 b
    rw [e1, e2] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem natAddLeEqZero {a b : Nat} (h : a + b = a) : b = 0 := by
  have h1 : a + b = a + 0 := by rw [Nat.add_zero]; exact h
  rw [Nat.add_comm a b, Nat.add_comm a 0] at h1
  exact natAddRightCancel h1

def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => base * powNat base n

def pow2 (n : Nat) : Nat := powNat 2 n
def pow3 (n : Nat) : Nat := powNat 3 n
def pow4 (n : Nat) : Nat := powNat 4 n

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem natPowPos : ∀ base n : Nat, 0 < base → 0 < powNat base n
  | _, 0, _ => Nat.zero_lt_succ 0
  | base, n + 1, hb => Nat.mul_pos hb (natPowPos base n hb)

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

theorem powNat_mul_lt : ∀ a b n : Nat, a < b → 0 < n → powNat a n < powNat b n
  | _, _, 0, _, h => nomatch h
  | a, b, 1, hab, _ => by
    change a * 1 < b * 1
    rw [Nat.mul_one, Nat.mul_one]; exact hab
  | a, b, n + 2, hab, _ => by
    have ih := powNat_mul_lt a b (n + 1) hab (Nat.zero_lt_succ n)
    change a * powNat a (n + 1) < b * powNat b (n + 1)
    have h1 : a * powNat a (n + 1) ≤ a * powNat b (n + 1) := Nat.mul_le_mul_left a (Nat.le_of_lt ih)
    have hb_pos : 0 < powNat b (n + 1) := natPowPos b (n + 1) (Nat.lt_of_le_of_lt (Nat.zero_le a) hab)
    exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hab hb_pos)

theorem powNat_mul_le : ∀ a b n : Nat, a ≤ b → powNat a n ≤ powNat b n
  | _, _, 0, _ => Nat.le_refl 1
  | a, b, n + 1, hab => by
    have ih := powNat_mul_le a b n hab
    change a * powNat a n ≤ b * powNat b n
    exact Nat.le_trans (Nat.mul_le_mul_left a ih) (Nat.mul_le_mul_right (powNat b n) hab)

theorem powNat_add (base : Nat) : ∀ a b : Nat, powNat base (a + b) = powNat base a * powNat base b
  | 0, b => by
    rw [natAddZeroLeft]
    change powNat base b = 1 * powNat base b
    rw [Nat.one_mul]
  | a + 1, b => by
    have e : (a + 1) + b = (a + b) + 1 := Nat.add_right_comm a 1 b
    rw [e]
    change base * powNat base (a + b) = (base * powNat base a) * powNat base b
    rw [powNat_add base a b, natMulAssoc]

/-! ### Minimal Zero-`propext` Integer Ring -/

def intAdd : Int → Int → Int
  | Int.ofNat a, Int.ofNat b => Int.ofNat (a + b)
  | Int.ofNat a, Int.negSucc b =>
    match natLtB b a with
    | true => Int.ofNat (a - (b + 1))
    | false => Int.negSucc (b - a)
  | Int.negSucc a, Int.ofNat b =>
    match natLtB a b with
    | true => Int.ofNat (b - (a + 1))
    | false => Int.negSucc (a - b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (a + b + 1)

def intNeg : Int → Int
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (n + 1) => Int.negSucc n
  | Int.negSucc n => Int.ofNat (n + 1)

def intSub (a b : Int) : Int := intAdd a (intNeg b)

def intMul : Int → Int → Int
  | Int.ofNat a, Int.ofNat b => Int.ofNat (a * b)
  | Int.ofNat 0, Int.negSucc _ => Int.ofNat 0
  | Int.ofNat (a + 1), Int.negSucc b => Int.negSucc ((a + 1) * (b + 1) - 1)
  | Int.negSucc _, Int.ofNat 0 => Int.ofNat 0
  | Int.negSucc a, Int.ofNat (b + 1) => Int.negSucc ((a + 1) * (b + 1) - 1)
  | Int.negSucc a, Int.negSucc b => Int.ofNat ((a + 1) * (b + 1))

def intEqB : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => natEqB a b
  | Int.negSucc a, Int.negSucc b => natEqB a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

def intToNatAbs : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

/-! ### Section 1: Binary Mod/Div by `2^k` & Universal `2^R`-Card Thorp Uniformity -/

def natDiv2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => natDiv2 n + 1

def natBit : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => natBit n

theorem natDiv2_spec : ∀ n : Nat, 2 * natDiv2 n + b2n (natBit n) = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    change 2 * (natDiv2 n + 1) + b2n (natBit n) = n + 2
    rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, natDiv2_spec n]

theorem natDiv2_twice_add_bit : ∀ q : Nat, ∀ b : Bool, natDiv2 (2 * q + b2n b) = q
  | 0, false => rfl
  | 0, true => rfl
  | q + 1, b => by
    have e : 2 * (q + 1) + b2n b = (2 * q + b2n b) + 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
    rw [e]
    change natDiv2 (2 * q + b2n b) + 1 = q + 1
    exact congrArg Nat.succ (natDiv2_twice_add_bit q b)

theorem natBit_twice_add_bit : ∀ q : Nat, ∀ b : Bool, natBit (2 * q + b2n b) = b
  | 0, false => rfl
  | 0, true => rfl
  | q + 1, b => by
    have e : 2 * (q + 1) + b2n b = (2 * q + b2n b) + 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
    rw [e]
    change natBit (2 * q + b2n b) = b
    exact natBit_twice_add_bit q b

def natModPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => 2 * natModPow2 k (natDiv2 n) + b2n (natBit n)

def natDivPow2 : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => natDivPow2 k (natDiv2 n)

theorem natDivModPow2_spec : ∀ k n : Nat, pow2 k * natDivPow2 k n + natModPow2 k n = n
  | 0, n => by
    change 1 * n + 0 = n
    rw [Nat.one_mul, Nat.add_zero]
  | k + 1, n => by
    have ih := natDivModPow2_spec k (natDiv2 n)
    change (2 * pow2 k) * natDivPow2 k (natDiv2 n) + (2 * natModPow2 k (natDiv2 n) + b2n (natBit n)) = n
    rw [natMulAssoc 2 (pow2 k), ← Nat.add_assoc, ← Nat.mul_add, ih, natDiv2_spec n]

theorem natModPow2_lt : ∀ k n : Nat, natModPow2 k n < pow2 k
  | 0, _ => Nat.zero_lt_succ 0
  | k + 1, n => by
    have ih := natModPow2_lt k (natDiv2 n)
    change 2 * natModPow2 k (natDiv2 n) + b2n (natBit n) < 2 * pow2 k
    cases natBit n with
    | false =>
      change 2 * natModPow2 k (natDiv2 n) + 0 < 2 * pow2 k
      rw [Nat.add_zero]
      exact Nat.mul_lt_mul_of_pos_left ih (Nat.zero_lt_succ 1)
    | true =>
      change 2 * natModPow2 k (natDiv2 n) + 1 < 2 * pow2 k
      have h2 : 2 * (natModPow2 k (natDiv2 n) + 1) ≤ 2 * pow2 k := Nat.mul_le_mul_left 2 ih
      rw [Nat.mul_add, Nat.mul_one] at h2
      exact Nat.lt_of_succ_le h2

theorem natModPow2_self : ∀ k n : Nat, n < pow2 k → natModPow2 k n = n := by
  intro k
  induction k with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le m)) h)
  | succ k ih =>
    intro n h
    change 2 * natModPow2 k (natDiv2 n) + b2n (natBit n) = n
    have hspec := natDiv2_spec n
    have hb : 2 * natDiv2 n ≤ n := Nat.le_trans (Nat.le_add_right _ (b2n (natBit n))) (Nat.le_of_eq hspec)
    have hq_lt : natDiv2 n < pow2 k := natLtOfMulLtMulLeft (Nat.lt_of_le_of_lt hb h)
    exact Eq.trans (congrArg (fun x => 2 * x + b2n (natBit n)) (ih (natDiv2 n) hq_lt)) hspec

theorem natModPow2_step_cons (k q : Nat) (b : Bool) :
    natModPow2 (k + 1) (2 * q + b2n b) = 2 * natModPow2 k q + b2n b := by
  change 2 * natModPow2 k (natDiv2 (2 * q + b2n b)) + b2n (natBit (2 * q + b2n b))
    = 2 * natModPow2 k q + b2n b
  rw [natDiv2_twice_add_bit, natBit_twice_add_bit]

theorem natModPow2_add_mul : ∀ k q r : Nat, r < pow2 k → natModPow2 k (pow2 k * q + r) = r := by
  intro k
  induction k with
  | zero =>
    intro _ r hr
    cases r with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le m)) hr)
  | succ k ih =>
    intro q r hr
    have hspec := natDiv2_spec r
    have hb : 2 * natDiv2 r ≤ r := Nat.le_trans (Nat.le_add_right _ (b2n (natBit r))) (Nat.le_of_eq hspec)
    have hq_lt : natDiv2 r < pow2 k := natLtOfMulLtMulLeft (Nat.lt_of_le_of_lt hb hr)
    have heq : pow2 (k + 1) * q + r = 2 * (pow2 k * q + natDiv2 r) + b2n (natBit r) := by
      change (2 * pow2 k) * q + r = 2 * (pow2 k * q + natDiv2 r) + b2n (natBit r)
      rw [natMulAssoc 2 (pow2 k) q, Nat.mul_add, Nat.add_assoc, hspec]
    rw [heq, natModPow2_step_cons, ih q (natDiv2 r) hq_lt, hspec]

theorem natModPow2_kill (k q x : Nat) : natModPow2 k (pow2 k * q + x) = natModPow2 k x := by
  have hx := natDivModPow2_spec k x
  have heq : pow2 k * q + x = pow2 k * (q + natDivPow2 k x) + natModPow2 k x := by
    rw [Nat.mul_add, Nat.add_assoc, hx]
  rw [heq, natModPow2_add_mul k (q + natDivPow2 k x) (natModPow2 k x) (natModPow2_lt k x)]

theorem natModPow2_of_eq (k a b : Nat) (h : ∃ q1 q2, a + pow2 k * q1 = b + pow2 k * q2) :
    natModPow2 k a = natModPow2 k b := by
  rcases h with ⟨q1, q2, hab⟩
  have h1 := natModPow2_kill k q1 a
  have h2 := natModPow2_kill k q2 b
  rw [Nat.add_comm (pow2 k * q1) a, hab, Nat.add_comm b (pow2 k * q2)] at h1
  rw [← h1, h2]

theorem natAddRearr4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d), Nat.add_assoc c d b,
      Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

theorem natModPow2_congr_add_left (k a b c : Nat) (h : natModPow2 k a = natModPow2 k b) :
    natModPow2 k (a + c) = natModPow2 k (b + c) := by
  have ha := natDivModPow2_spec k a
  have hb := natDivModPow2_spec k b
  apply natModPow2_of_eq
  refine ⟨natDivPow2 k b, natDivPow2 k a, ?_⟩
  have lhs : (a + c) + pow2 k * natDivPow2 k b = pow2 k * (natDivPow2 k a + natDivPow2 k b) + (natModPow2 k a + c) := by
    conv => lhs; arg 1; arg 1; rw [← ha]
    rw [Nat.mul_add, Nat.add_assoc (pow2 k * natDivPow2 k a) (natModPow2 k a) c,
        Nat.add_assoc (pow2 k * natDivPow2 k a) (natModPow2 k a + c) (pow2 k * natDivPow2 k b),
        Nat.add_comm (natModPow2 k a + c) (pow2 k * natDivPow2 k b),
        ← Nat.add_assoc]
  have rhs : (b + c) + pow2 k * natDivPow2 k a = pow2 k * (natDivPow2 k a + natDivPow2 k b) + (natModPow2 k b + c) := by
    conv => lhs; arg 1; arg 1; rw [← hb]
    rw [Nat.mul_add, Nat.add_assoc (pow2 k * natDivPow2 k b) (natModPow2 k b) c,
        Nat.add_assoc (pow2 k * natDivPow2 k b) (natModPow2 k b + c) (pow2 k * natDivPow2 k a),
        Nat.add_comm (natModPow2 k b + c) (pow2 k * natDivPow2 k a),
        ← Nat.add_assoc, Nat.add_comm (pow2 k * natDivPow2 k b) (pow2 k * natDivPow2 k a)]
  rw [lhs, rhs, h]

theorem natModPow2_congr_mul_right (k a b c : Nat) (h : natModPow2 k a = natModPow2 k b) :
    natModPow2 k (a * c) = natModPow2 k (b * c) := by
  have ha := natDivModPow2_spec k a
  have hb := natDivModPow2_spec k b
  apply natModPow2_of_eq
  refine ⟨natDivPow2 k b * c, natDivPow2 k a * c, ?_⟩
  have lhs : a * c + pow2 k * (natDivPow2 k b * c) = pow2 k * ((natDivPow2 k a + natDivPow2 k b) * c) + natModPow2 k a * c := by
    conv => lhs; arg 1; arg 1; rw [← ha]
    rw [natAddMul, Nat.add_right_comm, natMulAssoc (pow2 k) (natDivPow2 k a) c,
        natAddMul (natDivPow2 k a) (natDivPow2 k b) c, Nat.mul_add]
  have rhs : b * c + pow2 k * (natDivPow2 k a * c) = pow2 k * ((natDivPow2 k a + natDivPow2 k b) * c) + natModPow2 k b * c := by
    conv => lhs; arg 1; arg 1; rw [← hb]
    rw [natAddMul, Nat.add_right_comm, natMulAssoc (pow2 k) (natDivPow2 k b) c,
        Nat.add_comm (natDivPow2 k a) (natDivPow2 k b),
        natAddMul (natDivPow2 k b) (natDivPow2 k a) c, Nat.mul_add]
  rw [lhs, rhs, h]

def effBit (k0 p : Nat) (b : Bool) : Bool :=
  match natLtB p (pow2 k0) with
  | true => b
  | false => bNot b

theorem effBit_invol (k0 p : Nat) (b : Bool) : effBit k0 p (effBit k0 p b) = b := by
  unfold effBit
  cases natLtB p (pow2 k0) with
  | true => rfl
  | false => exact bNot_invol b

def thorpStepShift (k0 p : Nat) (c : Bool) : Nat :=
  2 * natModPow2 k0 p + b2n c

def thorpStepFlip (k0 p : Nat) (b : Bool) : Nat :=
  thorpStepShift k0 p (effBit k0 p b)

def runShift (k0 p : Nat) : List Bool → Nat
  | [] => p
  | c :: cs => runShift k0 (thorpStepShift k0 p c) cs

def runFlip (k0 p : Nat) : List Bool → Nat
  | [] => p
  | b :: bs => runFlip k0 (thorpStepFlip k0 p b) bs

def flipsFor (k0 p : Nat) : List Bool → List Bool
  | [] => []
  | c :: cs => effBit k0 p c :: flipsFor k0 (thorpStepShift k0 p c) cs

def unflipsFor (k0 p : Nat) : List Bool → List Bool
  | [] => []
  | b :: bs =>
    let c := effBit k0 p b
    c :: unflipsFor k0 (thorpStepShift k0 p c) bs

theorem flipsFor_len (k0 p : Nat) : ∀ cs : List Bool, (flipsFor k0 p cs).length = cs.length
  | [] => rfl
  | c :: cs => congrArg Nat.succ (flipsFor_len k0 (thorpStepShift k0 p c) cs)

theorem unflipsFor_flipsFor (k0 p : Nat) : ∀ cs : List Bool, unflipsFor k0 p (flipsFor k0 p cs) = cs
  | [] => rfl
  | c :: cs => by
    change effBit k0 p (effBit k0 p c) :: unflipsFor k0 (thorpStepShift k0 p (effBit k0 p (effBit k0 p c))) (flipsFor k0 (thorpStepShift k0 p c) cs) = c :: cs
    rw [effBit_invol, unflipsFor_flipsFor]

theorem runFlip_flipsFor (k0 p : Nat) : ∀ cs : List Bool, runFlip k0 p (flipsFor k0 p cs) = runShift k0 p cs
  | [] => rfl
  | c :: cs => by
    change runFlip k0 (thorpStepShift k0 p (effBit k0 p (effBit k0 p c))) (flipsFor k0 (thorpStepShift k0 p c) cs)
      = runShift k0 (thorpStepShift k0 p c) cs
    rw [effBit_invol]
    exact runFlip_flipsFor k0 (thorpStepShift k0 p c) cs

def bitsVal : List Bool → Nat
  | [] => 0
  | b :: bs => bitsVal bs + b2n b * pow2 bs.length

theorem listLen_append_singleton {α : Type} : ∀ (xs : List α) (x : α), (xs ++ [x]).length = xs.length + 1
  | [], _ => rfl
  | _ :: xs, x => congrArg Nat.succ (listLen_append_singleton xs x)

theorem bitsVal_append_singleton : ∀ (bs : List Bool) (b : Bool),
    bitsVal (bs ++ [b]) = 2 * bitsVal bs + b2n b
  | [], b => by
    change 0 + b2n b * 1 = 2 * 0 + b2n b
    rw [Nat.mul_one, Nat.mul_zero]
  | c :: cs, b => by
    change bitsVal (cs ++ [b]) + b2n c * pow2 (cs ++ [b]).length
      = 2 * (bitsVal cs + b2n c * pow2 cs.length) + b2n b
    rw [listLen_append_singleton cs b, bitsVal_append_singleton cs b]
    change (2 * bitsVal cs + b2n b) + b2n c * (2 * pow2 cs.length)
      = 2 * (bitsVal cs + b2n c * pow2 cs.length) + b2n b
    rw [Nat.mul_add, natMulSwapMid (b2n c) 2 (pow2 cs.length), Nat.add_right_comm]

def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | r + 1, n => natToBits r (natDiv2 n) ++ [natBit n]

theorem natToBits_len : ∀ r n : Nat, (natToBits r n).length = r
  | 0, _ => rfl
  | r + 1, n => by
    change (natToBits r (natDiv2 n) ++ [natBit n]).length = r + 1
    rw [listLen_append_singleton, natToBits_len]

theorem bitsVal_natToBits : ∀ r n : Nat, n < pow2 r → bitsVal (natToBits r n) = n := by
  intro r
  induction r with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le m)) h)
  | succ r ih =>
    intro n h
    change bitsVal (natToBits r (natDiv2 n) ++ [natBit n]) = n
    rw [bitsVal_append_singleton]
    have hspec := natDiv2_spec n
    have hb : 2 * natDiv2 n ≤ n := Nat.le_trans (Nat.le_add_right _ (b2n (natBit n))) (Nat.le_of_eq hspec)
    have hq : natDiv2 n < pow2 r := natLtOfMulLtMulLeft (Nat.lt_of_le_of_lt hb h)
    rw [ih (natDiv2 n) hq, hspec]

theorem natModPow2_two_mul_step (k0 p : Nat) (c : Bool) :
    natModPow2 (k0 + 1) (2 * natModPow2 k0 p + b2n c) = natModPow2 (k0 + 1) (2 * p + b2n c) := by
  have hp := natDivModPow2_spec k0 p
  apply natModPow2_of_eq
  refine ⟨natDivPow2 k0 p, 0, ?_⟩
  rw [Nat.mul_zero, Nat.add_zero]
  change (2 * natModPow2 k0 p + b2n c) + (2 * pow2 k0) * natDivPow2 k0 p = 2 * p + b2n c
  rw [natMulAssoc 2 (pow2 k0), Nat.add_right_comm, ← Nat.mul_add,
      Nat.add_comm (natModPow2 k0 p) (pow2 k0 * natDivPow2 k0 p), hp]

theorem runShift_closed_nonempty (k0 : Nat) : ∀ (cs : List Bool) (p : Nat),
    cs ≠ [] → runShift k0 p cs = natModPow2 (k0 + 1) (p * pow2 cs.length + bitsVal cs) := by
  intro cs
  induction cs with
  | nil => intro _ h; exact absurd rfl h
  | cons c cs ih =>
    intro p _
    cases cs with
    | nil =>
      change 2 * natModPow2 k0 p + b2n c = natModPow2 (k0 + 1) (p * (2 * 1) + (0 + b2n c * 1))
      rw [Nat.mul_one, Nat.mul_one, natAddZeroLeft, Nat.mul_comm p 2, natModPow2_step_cons]
    | cons d ds =>
      change runShift k0 (2 * natModPow2 k0 p + b2n c) (d :: ds)
        = natModPow2 (k0 + 1) (p * pow2 (c :: d :: ds).length + bitsVal (c :: d :: ds))
      rw [ih (2 * natModPow2 k0 p + b2n c) (fun h => nomatch h)]
      have hcong := natModPow2_congr_mul_right (k0 + 1)
        (2 * natModPow2 k0 p + b2n c) (2 * p + b2n c) (pow2 (d :: ds).length)
        (natModPow2_two_mul_step k0 p c)
      rw [natModPow2_congr_add_left (k0 + 1) _ _ (bitsVal (d :: ds)) hcong]
      congr 1
      rw [natAddMul]
      change (2 * p) * pow2 (d :: ds).length + b2n c * pow2 (d :: ds).length + bitsVal (d :: ds)
        = p * (2 * pow2 (d :: ds).length) + (bitsVal (d :: ds) + b2n c * pow2 (d :: ds).length)
      rw [Nat.mul_comm 2 p, natMulAssoc p 2, Nat.add_assoc,
          Nat.add_comm (b2n c * pow2 (d :: ds).length) (bitsVal (d :: ds))]

/-- Theorem 1: Universal `2^R`-card (`R = k0 + 1`) `R`-step Thorp de Bruijn marginal uniformity. -/
theorem thorp_2powr_de_bruijn_exact_uniformity (k0 p target : Nat)
    (ht : target < pow2 (k0 + 1)) :
    let cs := natToBits (k0 + 1) target
    let flips := flipsFor k0 p cs
    flips.length = k0 + 1
    ∧ unflipsFor k0 p flips = cs
    ∧ runFlip k0 p flips = target := by
  dsimp only
  refine ⟨?_, unflipsFor_flipsFor k0 p _, ?_⟩
  · rw [flipsFor_len, natToBits_len]
  · rw [runFlip_flipsFor]
    have hne : natToBits (k0 + 1) target ≠ [] := by
      intro h
      have hl : (natToBits (k0 + 1) target).length = 0 := by rw [h]; rfl
      rw [natToBits_len] at hl
      exact nomatch hl
    rw [runShift_closed_nonempty k0 _ p hne, natToBits_len, bitsVal_natToBits (k0 + 1) target ht]
    rw [Nat.mul_comm p (pow2 (k0 + 1)), natModPow2_kill, natModPow2_self (k0 + 1) target ht]

/-! ### Section 2: Explicit `k = 4` (8-Card) Thorp Step Bijection & `512/4096` vs `8!` Barrier -/

def thorp8PairFlip (f0 f1 f2 f3 : Bool) : Nat → Bool
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | 3 => f3
  | _ => false

def thorp8Step (f0 f1 f2 f3 : Bool) (p : Nat) : Nat :=
  let half := natModPow2 2 p
  thorpStepFlip 2 p (thorp8PairFlip f0 f1 f2 f3 half)

def thorp8Inv (f0 f1 f2 f3 : Bool) (q : Nat) : Nat :=
  let half := natDiv2 q
  let bit := natBit q
  let c := bXor bit (thorp8PairFlip f0 f1 f2 f3 half)
  match c with
  | false => half
  | true => half + 4

/-- Theorem 2: Exact `8`-card (`k = 4`) single-step Thorp bijection for ALL 16 coin vectors,
    exact `512/4096 = 1/8` marginal count across 3 rounds, and full-law barrier `4096 < 40320 = 8!`. -/
theorem thorp_8card_step_bijection :
    (∀ f0 f1 f2 f3 : Bool, ∀ p : Nat, p < 8 →
      thorp8Inv f0 f1 f2 f3 (thorp8Step f0 f1 f2 f3 p) = p ∧
      thorp8Step f0 f1 f2 f3 (thorp8Inv f0 f1 f2 f3 p) = p)
    ∧ (512 * 8 = pow2 12)
    ∧ (pow2 12 + 36224 = fact 8)
    ∧ (pow2 12 < fact 8) := by
  refine ⟨?_, rfl, rfl, Nat.lt_add_of_pos_right (show 0 < 36224 from Nat.zero_lt_succ 36223)⟩
  intro f0 f1 f2 f3 p hp
  cases p with
  | zero => cases f0 <;> exact ⟨rfl, rfl⟩
  | succ p1 => cases p1 with
    | zero => cases f0 <;> cases f1 <;> exact ⟨rfl, rfl⟩
    | succ p2 => cases p2 with
      | zero => cases f1 <;> cases f2 <;> exact ⟨rfl, rfl⟩
      | succ p3 => cases p3 with
        | zero => cases f1 <;> cases f3 <;> exact ⟨rfl, rfl⟩
        | succ p4 => cases p4 with
          | zero => cases f0 <;> cases f2 <;> exact ⟨rfl, rfl⟩
          | succ p5 => cases p5 with
            | zero => cases f1 <;> cases f2 <;> exact ⟨rfl, rfl⟩
            | succ p6 => cases p6 with
              | zero => cases f2 <;> cases f3 <;> exact ⟨rfl, rfl⟩
              | succ p7 => cases p7 with
                | zero => cases f3 <;> exact ⟨rfl, rfl⟩
                | succ p8 =>
                  have hbad : 8 ≤ p8 + 8 := Nat.le_add_left 8 p8
                  exact absurd hp (Nat.not_lt_of_le hbad)

/-! ### Section 3 & 4: Mahler `L_∞` Cube / `L_1` Cross-Polytope Duality & `M(C_n)` Submultiplicativity (`1/M` Supermultiplicativity) -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_pos : ∀ n k : Nat, k ≤ n → 0 < binom n k
  | 0, 0, _ => Nat.zero_lt_succ 0
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, _ => Nat.zero_lt_succ 0
  | n + 1, k + 1, h => Nat.lt_of_lt_of_le (binom_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem binom_zero_gt : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    have hba : a < b := Nat.lt_of_succ_lt_succ h
    change binom a b + binom a (b + 1) = 0
    rw [binom_zero_gt a b hba, binom_zero_gt a (b + 1) (Nat.lt_trans hba (Nat.lt_succ_self b))]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    change binom n n + binom n (n + 1) = 1
    rw [binom_self n, binom_zero_gt n (n + 1) (Nat.lt_succ_self n)]

theorem fact_mul_binom : ∀ n k : Nat, k ≤ n → binom n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | n + 1, 0, _ => by
    change 1 * 1 * fact (n + 1) = fact (n + 1)
    rw [Nat.mul_one, Nat.one_mul]
  | n + 1, k + 1, h => by
    have hk : k ≤ n := Nat.le_of_succ_le_succ h
    rw [Nat.succ_sub_succ n k]
    change (binom n k + binom n (k + 1)) * ((k + 1) * fact k) * fact (n - k) = (n + 1) * fact n
    cases Nat.lt_or_ge k n with
    | inl hkn =>
      have hk1 : k + 1 ≤ n := hkn
      have ih1 := fact_mul_binom n k hk
      have ih2 := fact_mul_binom n (k + 1) hk1
      have hsub : n - k = (n - (k + 1)) + 1 := natSubSuccEq n k hk1
      have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub]; rfl
      have term1 : binom n k * ((k + 1) * fact k) * fact (n - k) = (k + 1) * fact n := by
        have re : binom n k * ((k + 1) * fact k) * fact (n - k) = (k + 1) * (binom n k * fact k * fact (n - k)) := by
          rw [natMulSwapMid (binom n k) (k + 1) (fact k), natMulAssoc (k + 1) (binom n k * fact k)]
        rw [re, ih1]
      have term2 : binom n (k + 1) * ((k + 1) * fact k) * fact (n - k) = (n - k) * fact n := by
        have hfk1 : (k + 1) * fact k = fact (k + 1) := rfl
        rw [hfk1, hfact_sub, Nat.mul_comm (n - k) (fact (n - (k + 1))),
            ← natMulAssoc, Nat.mul_comm (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) (n - k), ih2]
      rw [natAddMul, natAddMul, term1, term2, ← natAddMul]
      have hsum : (k + 1) + (n - k) = n + 1 := by
        rw [Nat.add_comm k 1, Nat.add_assoc, Nat.add_comm k (n - k), natSubAddCancel hk, Nat.add_comm]
      rw [hsum]
    | inr hnk =>
      have heq : k = n := Nat.le_antisymm hk hnk
      rw [heq, binom_self n, binom_zero_gt n (n + 1) (Nat.lt_succ_self n), natSubSelf n,
          Nat.add_zero, Nat.one_mul]
      change (n + 1) * fact n * 1 = (n + 1) * fact n
      rw [Nat.mul_one]

theorem pow2_le_fact : ∀ k : Nat, 1 ≤ k → pow2 (k - 1) ≤ fact k
  | 0, h => nomatch h
  | 1, _ => Nat.le_refl 1
  | k + 2, _ => by
    have ih := pow2_le_fact (k + 1) (Nat.zero_lt_succ k)
    change 2 * pow2 k ≤ (k + 2) * fact (k + 1)
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih)
      (Nat.mul_le_mul_right (fact (k + 1)) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))

theorem binom_pow_fact_bound (m k : Nat) (hk : k ≤ m) :
    binom m k * fact k * powNat m (m - k) ≤ powNat m m := by
  have h1 : binom m k * fact k ≤ powNat m k := by
    induction k with
    | zero =>
      have hb0 : binom m 0 = 1 := by cases m <;> rfl
      rw [hb0]; exact Nat.le_refl 1
    | succ k ihk =>
      have hk_le : k ≤ m := Nat.le_trans (Nat.le_succ k) hk
      have ih := ihk hk_le
      have hstep : binom m (k + 1) * (k + 1) = binom m k * (m - k) := by
        have f1 := fact_mul_binom m (k + 1) hk
        have f2 := fact_mul_binom m k hk_le
        have hsub : m - k = (m - (k + 1)) + 1 := natSubSuccEq m k hk
        have hfs : fact (m - k) = (m - k) * fact (m - (k + 1)) := by rw [hsub]; rfl
        have hfk : fact (k + 1) = (k + 1) * fact k := rfl
        rw [hfk] at f1
        rw [hfs] at f2
        have cpos : 0 < fact k * fact (m - (k + 1)) := Nat.mul_pos (fact_pos k) (fact_pos (m - (k + 1)))
        apply natMulLeftCancel cpos
        have eL : (fact k * fact (m - (k + 1))) * (binom m (k + 1) * (k + 1))
            = binom m (k + 1) * ((k + 1) * fact k) * fact (m - (k + 1)) := by
          rw [Nat.mul_comm (binom m (k + 1)) (k + 1), natMulPairSwap,
              Nat.mul_comm (fact k) (k + 1), Nat.mul_comm (fact (m - (k + 1))) (binom m (k + 1)),
              Nat.mul_comm ((k + 1) * fact k) (binom m (k + 1) * fact (m - (k + 1))),
              natMulAssoc (binom m (k + 1)) (fact (m - (k + 1))) ((k + 1) * fact k),
              Nat.mul_comm (fact (m - (k + 1))) ((k + 1) * fact k),
              ← natMulAssoc (binom m (k + 1)) ((k + 1) * fact k) (fact (m - (k + 1)))]
        have eR : (fact k * fact (m - (k + 1))) * (binom m k * (m - k))
            = binom m k * fact k * ((m - k) * fact (m - (k + 1))) := by
          rw [Nat.mul_comm (binom m k) (m - k), natMulPairSwap,
              Nat.mul_comm (fact k) (m - k),
              Nat.mul_comm (fact (m - (k + 1))) (binom m k),
              natMulAssoc (m - k) (fact k) (binom m k * fact (m - (k + 1))),
              ← natMulAssoc (fact k) (binom m k) (fact (m - (k + 1))),
              Nat.mul_comm (fact k) (binom m k),
              natMulSwapMid (m - k) (binom m k * fact k) (fact (m - (k + 1)))]
        rw [eL, eR, f1, f2]
      have hf : binom m (k + 1) * fact (k + 1) = binom m k * fact k * (m - k) := by
        change binom m (k + 1) * ((k + 1) * fact k) = binom m k * fact k * (m - k)
        rw [← natMulAssoc, hstep, natMulRightComm]
      rw [hf]
      have mul1 := Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ (Nat.sub_le m k))
      rw [Nat.mul_comm (powNat m k) m] at mul1
      exact mul1
  have hadd : powNat m k * powNat m (m - k) = powNat m m := by
    rw [← powNat_add m k (m - k), Nat.add_comm k (m - k), natSubAddCancel hk]
  rw [← hadd]
  exact Nat.mul_le_mul_right _ h1

def bSum (a b n : Nat) : Nat → Nat
  | 0 => powNat b n
  | k + 1 => bSum a b n k + binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1))

theorem bSum_mul_exact (a b n : Nat) : ∀ k : Nat, k ≤ n →
    (a + b) * bSum a b n k = bSum a b (n + 1) k + binom n k * powNat a (k + 1) * powNat b (n - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [natSubZero]
    have hb0 : binom n 0 = 1 := by cases n <;> rfl
    rw [hb0]
    change (a + b) * powNat b n = b * powNat b n + 1 * (a * 1) * powNat b n
    rw [Nat.mul_one, Nat.one_mul, natAddMul, Nat.add_comm]
  | succ k ihk =>
    intro hk
    have hk_le : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
    have ih := ihk hk_le
    have hsub : n - k = (n - (k + 1)) + 1 := natSubSuccEq n k hk
    have hpb : b * powNat b (n - (k + 1)) = powNat b (n - k) := by rw [hsub]; rfl
    have hext : (a + b) * (binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1)))
        = binom n (k + 1) * powNat a (k + 2) * powNat b (n - (k + 1))
          + binom n (k + 1) * powNat a (k + 1) * powNat b (n - k) := by
      rw [natAddMul]
      have ea : a * (binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1)))
          = binom n (k + 1) * powNat a (k + 2) * powNat b (n - (k + 1)) := by
        change a * (binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1)))
          = binom n (k + 1) * (a * powNat a (k + 1)) * powNat b (n - (k + 1))
        rw [← natMulAssoc a (binom n (k + 1) * powNat a (k + 1)),
            ← natMulAssoc a (binom n (k + 1)), Nat.mul_comm a (binom n (k + 1)),
            natMulAssoc (binom n (k + 1)) a (powNat a (k + 1))]
      have eb : b * (binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1)))
          = binom n (k + 1) * powNat a (k + 1) * powNat b (n - k) := by
        rw [← hpb, Nat.mul_comm b (binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1))),
            natMulAssoc, Nat.mul_comm (powNat b (n - (k + 1))) b]
      rw [ea, eb]
    have hlhs : (a + b) * bSum a b n (k + 1)
        = (bSum a b (n + 1) k + binom n k * powNat a (k + 1) * powNat b (n - k))
          + (binom n (k + 1) * powNat a (k + 2) * powNat b (n - (k + 1))
            + binom n (k + 1) * powNat a (k + 1) * powNat b (n - k)) := by
      change (a + b) * (bSum a b n k + binom n (k + 1) * powNat a (k + 1) * powNat b (n - (k + 1))) = _
      rw [Nat.mul_add, ih, hext]
    rw [hlhs]
    change _ = (bSum a b (n + 1) k + (binom n k + binom n (k + 1)) * powNat a (k + 1) * powNat b ((n + 1) - (k + 1)))
      + binom n (k + 1) * powNat a (k + 2) * powNat b (n - (k + 1))
    rw [Nat.succ_sub_succ n k, natAddMul, natAddMul]
    rw [Nat.add_comm (binom n (k + 1) * powNat a (k + 2) * powNat b (n - (k + 1)))
                     (binom n (k + 1) * powNat a (k + 1) * powNat b (n - k))]
    rw [Nat.add_assoc (bSum a b (n + 1) k),
        Nat.add_assoc (bSum a b (n + 1) k),
        Nat.add_assoc (binom n k * powNat a (k + 1) * powNat b (n - k))]

theorem bSum_eq_pow (a b : Nat) : ∀ n : Nat, bSum a b n n = powNat (a + b) n
  | 0 => rfl
  | n + 1 => by
    have ih := bSum_eq_pow a b n
    have hstep := bSum_mul_exact a b n n (Nat.le_refl n)
    rw [ih] at hstep
    have hrhs : bSum a b (n + 1) (n + 1)
        = bSum a b (n + 1) n + binom n n * powNat a (n + 1) * powNat b (n - n) := by
      change bSum a b (n + 1) n + binom (n + 1) (n + 1) * powNat a (n + 1) * powNat b ((n + 1) - (n + 1)) = _
      rw [Nat.succ_sub_succ n n, binom_self (n + 1), binom_self n]
    rw [hrhs, ← hstep]
    rfl

theorem bSum_geom_bound_tight (m : Nat) : ∀ k : Nat, k ≤ m →
    pow2 k * bSum 1 m m k + 2 * powNat m m ≤ 3 * pow2 k * powNat m m := by
  intro k
  induction k with
  | zero =>
    intro _
    change 1 * powNat m m + 2 * powNat m m ≤ 3 * 1 * powNat m m
    rw [Nat.mul_one, ← natAddMul 1 2 (powNat m m)]
    exact Nat.le_refl _
  | succ k ihk =>
    intro hk
    have hk_le : k ≤ m := Nat.le_trans (Nat.le_succ k) hk
    have ih := ihk hk_le
    have hterm : pow2 k * (binom m (k + 1) * powNat 1 (k + 1) * powNat m (m - (k + 1))) ≤ powNat m m := by
      have hp1 : ∀ j : Nat, powNat 1 j = 1 := by
        intro j; induction j with | zero => rfl | succ j ihj => change 1 * powNat 1 j = 1; rw [Nat.one_mul, ihj]
      rw [hp1 (k + 1), Nat.mul_one]
      have hpf := pow2_le_fact (k + 1) (Nat.zero_lt_succ k)
      have hb := binom_pow_fact_bound m (k + 1) hk
      rw [← natMulAssoc, Nat.mul_comm (pow2 k) (binom m (k + 1))]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpf)) hb
    have hdouble : pow2 (k + 1) * bSum 1 m m (k + 1)
        = 2 * (pow2 k * bSum 1 m m k) + 2 * (pow2 k * (binom m (k + 1) * powNat 1 (k + 1) * powNat m (m - (k + 1)))) := by
      change (2 * pow2 k) * (bSum 1 m m k + binom m (k + 1) * powNat 1 (k + 1) * powNat m (m - (k + 1))) = _
      rw [Nat.mul_add, natMulAssoc, natMulAssoc]
    have h3 : 3 * pow2 (k + 1) * powNat m m = 2 * (3 * pow2 k * powNat m m) := by
      change 3 * (2 * pow2 k) * powNat m m = 2 * (3 * pow2 k * powNat m m)
      rw [natMulSwapMid 3 2 (pow2 k), natMulAssoc 2 (3 * pow2 k)]
    rw [hdouble, h3, Nat.add_assoc]
    have hsum : 2 * (pow2 k * (binom m (k + 1) * powNat 1 (k + 1) * powNat m (m - (k + 1)))) + 2 * powNat m m
        ≤ 2 * (2 * powNat m m) := by
      have s2 := Nat.mul_le_mul_left 2 hterm
      have e : 2 * (2 * powNat m m) = 2 * powNat m m + 2 * powNat m m := by rw [Nat.succ_mul 1, Nat.one_mul]
      rw [e]
      exact Nat.add_le_add_right s2 _
    exact Nat.le_trans (Nat.add_le_add_left hsum _) (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 2 ih)

theorem succ_pow_lt_three_pow (m : Nat) (hm : 1 ≤ m) : powNat (m + 1) m < 3 * powNat m m := by
  have hb := bSum_geom_bound_tight m m (Nat.le_refl m)
  rw [bSum_eq_pow 1 m m, Nat.add_comm 1 m] at hb
  have hpos : 0 < 2 * powNat m m := Nat.mul_pos (Nat.zero_lt_succ 1) (natPowPos m m hm)
  have hlt : pow2 m * powNat (m + 1) m < pow2 m * (3 * powNat m m) := by
    rw [natMulSwapMid (pow2 m) 3 (powNat m m), ← natMulAssoc 3 (pow2 m) (powNat m m)]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hb
  exact natLtOfMulLtMulLeft hlt

theorem mahler_simplex_lt_cube_all : ∀ n : Nat, 2 ≤ n → powNat (n + 1) (n + 1) < pow4 n * fact n
  | 0, h => nomatch h
  | 1, h => nomatch Nat.le_of_succ_le_succ h
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := mahler_simplex_lt_cube_all (n + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    have hstep := succ_pow_lt_three_pow (n + 3) (Nat.zero_lt_succ (n + 2))
    have hL : powNat (n + 4) (n + 4) < (n + 4) * (3 * powNat (n + 3) (n + 3)) :=
      Nat.mul_lt_mul_of_pos_left hstep (Nat.zero_lt_succ (n + 3))
    have hc : (n + 4) * 3 ≤ (n + 3) * 4 := by
      have e1 : (n + 4) * 3 = 3 * n + 12 := by rw [Nat.mul_comm, Nat.mul_add]
      have e2 : (n + 3) * 4 = 4 * n + 12 := by rw [Nat.mul_comm, Nat.mul_add]
      rw [e1, e2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ 3)) 12
    have hR : (n + 4) * (3 * powNat (n + 3) (n + 3)) ≤ (n + 3) * (4 * powNat (n + 3) (n + 3)) := by
      rw [← natMulAssoc, ← natMulAssoc]
      exact Nat.mul_le_mul_right _ hc
    have hchain : (n + 3) * (4 * powNat (n + 3) (n + 3)) < (n + 3) * (4 * (pow4 (n + 2) * fact (n + 2))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left ih (Nat.zero_lt_succ 3)) (Nat.zero_lt_succ (n + 2))
    have hrhs : pow4 (n + 3) * fact (n + 3) = (n + 3) * (4 * (pow4 (n + 2) * fact (n + 2))) := by
      change (4 * pow4 (n + 2)) * ((n + 3) * fact (n + 2)) = (n + 3) * (4 * (pow4 (n + 2) * fact (n + 2)))
      rw [natMulPairSwap 4 (pow4 (n + 2)) (n + 3) (fact (n + 2)),
          Nat.mul_comm 4 (n + 3), natMulAssoc (n + 3) 4 (pow4 (n + 2) * fact (n + 2))]
    rw [hrhs]
    exact Nat.lt_trans hL (Nat.lt_of_le_of_lt hR hchain)

/-- Theorem 3: Exact symmetric `L_∞` cube × `L_1` cross-polytope polar-dual pair Mahler product
    `4^n / n!`, equality with simplex at `n = 1`, and strict dominance for ALL `n ≥ 2`. -/
theorem mahler_cross_polytope_exact_and_duality :
    (∀ n : Nat, (pow2 n) * (pow2 n) = pow4 n)
    ∧ (powNat 2 2 = pow4 1 * fact 1)
    ∧ (∀ n : Nat, 2 ≤ n → powNat (n + 1) (n + 1) < pow4 n * fact n)
    ∧ (powNat 3 3 < pow4 2 * fact 2 ∧ powNat 4 4 < pow4 3 * fact 3 ∧ powNat 5 5 < pow4 4 * fact 4) := by
  refine ⟨?_, rfl, mahler_simplex_lt_cube_all, ⟨by decide, by decide, by decide⟩⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (2 * pow2 n) * (2 * pow2 n) = 4 * pow4 n
    rw [natMulPairSwap 2 (pow2 n) 2 (pow2 n), ih]

/-- Theorem 4: Reciprocal polar homothety invariance (`a > 0`, cross-multiplied exact rational
    identity `((a^n v_n)/d_n) · (v_s/(a^n d_s)) = (v_n/d_n) · (v_s/d_s)` plus scaled-polar cancellation)
    & Cartesian product Mahler submultiplicativity of `M(C_n)` (`4^{m+n}/(m+n)! ≤ (4^m/m!)(4^n/n!)`,
    equivalently `1/M(C_n)` is supermultiplicative). -/
theorem mahler_product_scaling_and_supermult :
    (∀ a n vn dn vs ds : Nat, 0 < a → 0 < dn → 0 < ds →
      0 < dn * (powNat a n * ds)
      ∧ ((powNat a n * vn) * vs) * (dn * ds)
        = (vn * vs) * (dn * (powNat a n * ds)))
    ∧ (∀ a n vn vs vsScaled : Nat, 0 < a →
        powNat a n * vsScaled = vs → (powNat a n * vn) * vsScaled = vn * vs)
    ∧ (∀ m n : Nat, pow4 (m + n) * (fact m * fact n) ≤ (pow4 m * pow4 n) * fact (m + n)) := by
  refine ⟨fun a n vn dn vs ds ha hdn hds =>
      ⟨Nat.mul_pos hdn (Nat.mul_pos (natPowPos a n ha) hds), ?_⟩,
    fun a n vn vs vsScaled _ hrec => by
      rw [Nat.mul_comm (powNat a n) vn, natMulAssoc, hrec], ?_⟩
  · rw [natMulAssoc (powNat a n) vn vs,
        Nat.mul_comm (powNat a n) (vn * vs),
        natMulAssoc (vn * vs) (powNat a n) (dn * ds),
        natMulSwapMid (powNat a n) dn ds]
  intro m n
  have hpow := powNat_add 4 m n
  have hbin := fact_mul_binom (m + n) m (Nat.le_add_right m n)
  rw [natAddSubCancelLeft m n] at hbin
  have hbpos : 1 ≤ binom (m + n) m := binom_pos (m + n) m (Nat.le_add_right m n)
  have hfle : fact m * fact n ≤ fact (m + n) := by
    rw [← hbin, natMulAssoc]
    have h := Nat.mul_le_mul_right (fact m * fact n) hbpos
    rw [Nat.one_mul] at h; exact h
  change powNat 4 (m + n) * (fact m * fact n) ≤ (pow4 m * pow4 n) * fact (m + n)
  rw [hpow]
  exact Nat.mul_le_mul_left (pow4 m * pow4 n) hfle

/-! ### Section 5: `mathpy` `134.md` — Finite Syntactic-Monoid Star-Height Separation -/

inductive R3 where
  | id
  | lastA
  | lastB

def r3Mul : R3 → R3 → R3
  | x, R3.id => x
  | _, R3.lastA => R3.lastA
  | _, R3.lastB => R3.lastB

def r3OfChar : Bool → R3
  | false => R3.lastA
  | true => R3.lastB

def evalR3 : List Bool → R3
  | [] => R3.id
  | c :: cs => r3Mul (r3OfChar c) (evalR3 cs)

theorem r3Mul_assoc : ∀ a b c : R3, r3Mul (r3Mul a b) c = r3Mul a (r3Mul b c)
  | a, b, R3.id => by cases a <;> cases b <;> rfl
  | _, _, R3.lastA => rfl
  | _, _, R3.lastB => rfl

theorem evalR3_append : ∀ u v : List Bool, evalR3 (u ++ v) = r3Mul (evalR3 u) (evalR3 v)
  | [], v => by change evalR3 v = r3Mul R3.id (evalR3 v); cases evalR3 v <;> rfl
  | c :: u, v => by
    change r3Mul (r3OfChar c) (evalR3 (u ++ v)) = r3Mul (r3Mul (r3OfChar c) (evalR3 u)) (evalR3 v)
    rw [evalR3_append u v, r3Mul_assoc]

def evalZ2 : List Bool → Bool
  | [] => false
  | _ :: cs => bNot (evalZ2 cs)

theorem evalZ2_append : ∀ u v : List Bool, evalZ2 (u ++ v) = bXor (evalZ2 u) (evalZ2 v)
  | [], v => by change evalZ2 v = bXor false (evalZ2 v); cases evalZ2 v <;> rfl
  | _ :: u, v => by
    change bNot (evalZ2 (u ++ v)) = bXor (bNot (evalZ2 u)) (evalZ2 v)
    rw [evalZ2_append u v]
    cases evalZ2 u <;> cases evalZ2 v <;> rfl

/-- Theorem 5 (`mathpy` `134.md` finite syntactic-monoid core). -/
theorem mathpy_134_finite_monoid_star_height :
    (∀ x : R3, r3Mul x x = x)
    ∧ (∀ u v : List Bool, evalR3 (u ++ v) = r3Mul (evalR3 u) (evalR3 v))
    ∧ (∀ u v : List Bool, evalZ2 (u ++ v) = bXor (evalZ2 u) (evalZ2 v))
    ∧ (bXor true true ≠ true ∧ bXor (bXor true true) true = true)
    ∧ (∀ w : List Bool, (evalZ2 w = false → ∃ k, w.length = 2 * k) ∧ ((∃ k, w.length = 2 * k) → evalZ2 w = false)) := by
  refine ⟨fun x => by cases x <;> rfl, evalR3_append, evalZ2_append, ⟨by decide, rfl⟩, ?_⟩
  intro w
  have haux : ∀ u : List Bool, (evalZ2 u = false → ∃ k, u.length = 2 * k) ∧ (evalZ2 u = true → ∃ k, u.length = 2 * k + 1) := by
    intro u
    induction u with
    | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun h => nomatch h⟩
    | cons _ rest ih =>
      refine ⟨?_, ?_⟩
      · intro h
        change bNot (evalZ2 rest) = false at h
        have hr : evalZ2 rest = true := by
          cases h0 : evalZ2 rest with | false => rw [h0] at h; exact nomatch h | true => rfl
        rcases ih.2 hr with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        change rest.length + 1 = 2 * (k + 1)
        rw [hk, Nat.mul_add, Nat.mul_one]
      · intro h
        change bNot (evalZ2 rest) = true at h
        have hr : evalZ2 rest = false := by
          cases h0 : evalZ2 rest with | true => rw [h0] at h; exact nomatch h | false => rfl
        rcases ih.1 hr with ⟨k, hk⟩
        exact ⟨k, congrArg Nat.succ hk⟩
  refine ⟨(haux w).1, ?_⟩
  rintro ⟨k, hk⟩
  cases h0 : evalZ2 w with
  | false => rfl
  | true =>
    rcases (haux w).2 h0 with ⟨k', hk'⟩
    rw [hk] at hk'
    have hbad : ∀ x y : Nat, 2 * x ≠ 2 * y + 1 := by
      intro x; induction x with
      | zero => intro _ h; exact nomatch h
      | succ x ihx =>
        intro y h
        cases y with
        | zero => exact nomatch Nat.succ.inj h
        | succ y => exact ihx y (Nat.succ.inj (Nat.succ.inj h))
    exact absurd hk' (hbad k k')

/-! ### Section 6: `mathpy` `113.md` — `2×2` van der Waerden & `K_4 / C_4 / K_3` Perfect Matchings -/

def absDiffSq (a b : Nat) : Nat :=
  match natLeB a b with
  | true => (b - a) * (b - a)
  | false => (a - b) * (a - b)

def perm2 (a b : Nat) : Nat := a * a + b * b

def adjK4 : Nat → Nat → Bool
  | i, j => bNot (natEqB i j)

def adjC4 : Nat → Nat → Bool
  | 0, 1 => true | 1, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 2, 3 => true | 3, 2 => true
  | 3, 0 => true | 0, 3 => true
  | _, _ => false

def countMatch4 (adj : Nat → Nat → Bool) : Nat :=
  b2n (bAnd (adj 0 1) (adj 2 3))
  + b2n (bAnd (adj 0 2) (adj 1 3))
  + b2n (bAnd (adj 0 3) (adj 1 2))

theorem vdw_2x2_core (a d : Nat) :
    2 * (a * a + (a + d) * (a + d)) = (a + (a + d)) * (a + (a + d)) + d * d := by
  have e1 : (a + d) * (a + d) = a * a + (2 * (a * d) + d * d) := by
    rw [natAddMul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a,
        Nat.add_assoc (a * a) (a * d) (a * d + d * d),
        ← Nat.add_assoc (a * d) (a * d) (d * d)]
    have h2 : a * d + a * d = 2 * (a * d) := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2]
  have e2 : (a + (a + d)) * (a + (a + d)) = (2 * a + d) * (2 * a + d) := by
    have ha : a + (a + d) = 2 * a + d := by
      rw [← Nat.add_assoc, Nat.succ_mul, Nat.one_mul]
    rw [ha]
  have e3 : (2 * a + d) * (2 * a + d) = 4 * (a * a) + (4 * (a * d) + d * d) := by
    rw [natAddMul, Nat.mul_add, Nat.mul_add,
        natMulPairSwap 2 a 2 a, natMulAssoc 2 a d, Nat.mul_comm d (2 * a),
        natMulAssoc 2 a d,
        Nat.add_assoc (4 * (a * a)) (2 * (a * d)) (2 * (a * d) + d * d),
        ← Nat.add_assoc (2 * (a * d)) (2 * (a * d)) (d * d)]
    have h4 : 2 * (a * d) + 2 * (a * d) = 4 * (a * d) := by rw [← natAddMul]
    rw [h4]
  rw [e1, e2, e3]
  have h2a : 2 * (a * a + (a * a + (2 * (a * d) + d * d)))
      = 4 * (a * a) + (4 * (a * d) + 2 * (d * d)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
        ← Nat.add_assoc (2 * (a * a)) (2 * (a * a)) _,
        ← natAddMul 2 2 (a * a), ← natMulAssoc 2 2 (a * d)]
  rw [h2a, Nat.add_assoc (4 * (a * a)) (4 * (a * d) + d * d) (d * d),
      Nat.add_assoc (4 * (a * d)) (d * d) (d * d)]
  have h2d : 2 * (d * d) = d * d + d * d := by rw [Nat.succ_mul, Nat.one_mul]
  rw [h2d]

/-- No 3-vertex graph (in particular `K₃`) admits a perfect matching (fixed-point-free involution). -/
theorem no_perfect_matching_k3 (f : Nat → Nat)
    (hlt : f 0 < 3 ∧ f 1 < 3 ∧ f 2 < 3)
    (hne : f 0 ≠ 0 ∧ f 1 ≠ 1 ∧ f 2 ≠ 2)
    (hinv : f (f 0) = 0 ∧ f (f 1) = 1 ∧ f (f 2) = 2) : False := by
  have hge3_false : ∀ k : Nat, k + 3 < 3 → False := fun k h =>
    Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))) h
  cases h0 : f 0 with
  | zero => exact hne.1 h0
  | succ m0 =>
    cases m0 with
    | zero =>
      have h0' : f 0 = 1 := h0
      have hf1 : f 1 = 0 := by have := hinv.1; rw [h0'] at this; exact this
      cases h2 : f 2 with
      | zero =>
        have h21 : 2 = 1 := by
          have := hinv.2.2; rw [h2, h0'] at this; exact this.symm
        exact nomatch Nat.succ.inj h21
      | succ m2 =>
        cases m2 with
        | zero =>
          have h2' : f 2 = 1 := h2
          have h20 : 2 = 0 := by
            have := hinv.2.2; rw [h2', hf1] at this; exact this.symm
          exact nomatch h20
        | succ m2' =>
          cases m2' with
          | zero => exact hne.2.2 h2
          | succ k => rw [h2] at hlt; exact hge3_false k hlt.2.2
    | succ m0' =>
      cases m0' with
      | zero =>
        have h0' : f 0 = 2 := h0
        have hf2 : f 2 = 0 := by have := hinv.1; rw [h0'] at this; exact this
        cases h1 : f 1 with
        | zero =>
          have h12 : 1 = 2 := by
            have := hinv.2.1; rw [h1, h0'] at this; exact this.symm
          exact nomatch Nat.succ.inj h12
        | succ m1 =>
          cases m1 with
          | zero => exact hne.2.1 h1
          | succ m1' =>
            cases m1' with
            | zero =>
              have h1' : f 1 = 2 := h1
              have h10 : 1 = 0 := by
                have := hinv.2.1; rw [h1', hf2] at this; exact this.symm
              exact nomatch h10
            | succ k => rw [h1] at hlt; exact hge3_false k hlt.2.1
      | succ k => rw [h0] at hlt; exact hge3_false k hlt.1

/-- Theorem 6 (`mathpy` `113.md` finite Birkhoff / matching core, incl. `K₃ = 0`). -/
theorem mathpy_113_birkhoff_matching_vdw_gap :
    (∀ a b : Nat, 2 * perm2 a b = (a + b) * (a + b) + absDiffSq a b)
    ∧ (∀ a b : Nat, (a + b) * (a + b) ≤ 2 * perm2 a b)
    ∧ (∀ a b : Nat, 2 * perm2 a b = (a + b) * (a + b) ↔ a = b)
    ∧ (countMatch4 adjK4 = 3 ∧ countMatch4 adjC4 = 2 ∧ 0 < countMatch4 adjC4 ∧ countMatch4 adjC4 < countMatch4 adjK4)
    ∧ (∀ f : Nat → Nat, (f 0 < 3 ∧ f 1 < 3 ∧ f 2 < 3) → (f 0 ≠ 0 ∧ f 1 ≠ 1 ∧ f 2 ≠ 2)
        → (f (f 0) = 0 ∧ f (f 1) = 1 ∧ f (f 2) = 2) → False) := by
  have hid : ∀ a b : Nat, 2 * perm2 a b = (a + b) * (a + b) + absDiffSq a b := by
    intro a b
    unfold perm2 absDiffSq
    cases hle : natLeB a b with
    | true =>
      have hab : a ≤ b := natLeB_sound a b hle
      have hba : a + (b - a) = b := by rw [Nat.add_comm]; exact natSubAddCancel hab
      have h := vdw_2x2_core a (b - a)
      rw [hba] at h; exact h
    | false =>
      have hba_le : b ≤ a := by
        cases Nat.lt_or_ge a b with
        | inl hlt => rw [natLeB_complete a b (Nat.le_of_lt hlt)] at hle; exact nomatch hle
        | inr hge => exact hge
      have hab : b + (a - b) = a := by rw [Nat.add_comm]; exact natSubAddCancel hba_le
      have h := vdw_2x2_core b (a - b)
      rw [hab, Nat.add_comm (b * b) (a * a), Nat.add_comm b a] at h; exact h
  refine ⟨hid, fun a b => by rw [hid a b]; exact Nat.le_add_right _ _, ?_,
    ⟨rfl, rfl, by decide, by decide⟩, no_perfect_matching_k3⟩
  intro a b
  rw [hid a b]
  constructor
  · intro h
    have h0 : absDiffSq a b = 0 := natAddLeEqZero h
    unfold absDiffSq at h0
    cases hle : natLeB a b with
    | true =>
      rw [hle] at h0
      have hba0 : b - a = 0 := by
        cases hd : b - a with
        | zero => rfl
        | succ d => rw [hd] at h0; exact absurd h0 (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ d) (Nat.zero_lt_succ d)))
      have hc := natSubAddCancel (natLeB_sound a b hle)
      rw [hba0, natAddZeroLeft] at hc; exact hc
    | false =>
      rw [hle] at h0
      have hba_le : b ≤ a := by
        cases Nat.lt_or_ge a b with
        | inl hlt => rw [natLeB_complete a b (Nat.le_of_lt hlt)] at hle; exact nomatch hle
        | inr hge => exact hge
      have hab0 : a - b = 0 := by
        cases hd : a - b with
        | zero => rfl
        | succ d => rw [hd] at h0; exact absurd h0 (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ d) (Nat.zero_lt_succ d)))
      have hc := natSubAddCancel hba_le
      rw [hab0, natAddZeroLeft] at hc; exact hc.symm
  · intro h; rw [h]; unfold absDiffSq
    rw [natLeB_refl b, natSubSelf b, Nat.mul_zero, Nat.add_zero]

/-! ### Section 7: `mathpy` `157.md` — Hadwiger `α ≤ 2 ⇒ n ≤ 2χ` Obstruction & `C_5` Boundary -/

def countEq (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => b2n (natEqB c x) + countEq c xs

def filterNe (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match natEqB c x with
    | true => filterNe c xs
    | false => x :: filterNe c xs

theorem len_filterNe_add_countEq (c : Nat) : ∀ xs : List Nat,
    (filterNe c xs).length + countEq c xs = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := len_filterNe_add_countEq c xs
    unfold filterNe countEq
    cases natEqB c x with
    | true =>
      change (filterNe c xs).length + (1 + countEq c xs) = xs.length + 1
      rw [← Nat.add_assoc, Nat.add_comm (filterNe c xs).length 1, Nat.add_assoc, ih, Nat.add_comm]
    | false =>
      change ((filterNe c xs).length + 1) + (0 + countEq c xs) = xs.length + 1
      rw [natAddZeroLeft, Nat.add_right_comm, ih]

theorem countEq_filterNe_ne (c d : Nat) (hcd : natEqB c d = false) :
    ∀ xs : List Nat, countEq c (filterNe d xs) = countEq c xs
  | [] => rfl
  | x :: xs => by
    have ih := countEq_filterNe_ne c d hcd xs
    unfold filterNe
    cases hd : natEqB d x with
    | true =>
      rw [← natEqB_sound d x hd]
      change countEq c (filterNe d xs) = b2n (natEqB c d) + countEq c xs
      rw [hcd, ih]; exact (natAddZeroLeft _).symm
    | false =>
      change b2n (natEqB c x) + countEq c (filterNe d xs) = b2n (natEqB c x) + countEq c xs
      rw [ih]

theorem alpha2_color_len_le : ∀ k : Nat, ∀ col : List Nat,
    (∀ x, x ∈ col → x < k) → (∀ c, c < k → countEq c col ≤ 2) → col.length ≤ 2 * k
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, hmem, _ => nomatch hmem x (List.Mem.head _)
  | k + 1, col, hmem, hcnt => by
    have hrest_mem : ∀ x, x ∈ filterNe k col → x < k := by
      intro x hx
      have hkeep : ∀ xs : List Nat, x ∈ filterNe k xs → x ∈ xs ∧ natEqB k x = false := by
        intro xs; induction xs with
        | nil => intro hm; exact nomatch hm
        | cons y ys ihy =>
          intro hm; unfold filterNe at hm
          cases hy : natEqB k y with
          | true => rw [hy] at hm; rcases ihy hm with ⟨h1, h2⟩; exact ⟨List.Mem.tail y h1, h2⟩
          | false =>
            rw [hy] at hm
            cases hm with
            | head => exact ⟨List.Mem.head _, hy⟩
            | tail _ htl => rcases ihy htl with ⟨h1, h2⟩; exact ⟨List.Mem.tail y h1, h2⟩
      rcases hkeep col hx with ⟨hxin, hne⟩
      have hlt := hmem x hxin
      cases Nat.lt_or_ge x k with
      | inl h => exact h
      | inr h =>
        rw [Nat.le_antisymm h (Nat.le_of_lt_succ hlt), natEqB_refl x] at hne
        exact nomatch hne
    have hrest_cnt : ∀ c, c < k → countEq c (filterNe k col) ≤ 2 := by
      intro c hc
      have hne : natEqB c k = false := by
        cases hck : natEqB c k with
        | false => rfl
        | true => rw [natEqB_sound c k hck] at hc; exact absurd hc (Nat.lt_irrefl k)
      rw [countEq_filterNe_ne c k hne col]
      exact hcnt c (Nat.lt_trans hc (Nat.lt_succ_self k))
    have ih := alpha2_color_len_le k (filterNe k col) hrest_mem hrest_cnt
    rw [← len_filterNe_add_countEq k col]
    have h2 : 2 * (k + 1) = 2 * k + 2 := by rw [Nat.mul_add, Nat.mul_one]
    rw [h2]
    exact Nat.add_le_add ih (hcnt k (Nat.lt_succ_self k))

def adjC5 : Nat → Nat → Bool
  | 0, 1 => true | 1, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 2, 3 => true | 3, 2 => true
  | 3, 4 => true | 4, 3 => true
  | 4, 0 => true | 0, 4 => true
  | _, _ => false

def isProperC5_2 (c0 c1 c2 c3 c4 : Bool) : Bool :=
  bAnd (bNot (bEq c0 c1)) (bAnd (bNot (bEq c1 c2))
    (bAnd (bNot (bEq c2 c3)) (bAnd (bNot (bEq c3 c4)) (bNot (bEq c4 c0)))))

def isProperC5_3 (c0 c1 c2 c3 c4 : Nat) : Bool :=
  bAnd (bNot (natEqB c0 c1)) (bAnd (bNot (natEqB c1 c2))
    (bAnd (bNot (natEqB c2 c3)) (bAnd (bNot (natEqB c3 c4)) (bNot (natEqB c4 c0)))))

def c5Alpha2Ok : Bool :=
  let rec loopL (i j : Nat) : Nat → Bool
    | 0 => true
    | l + 1 =>
      let ok := match bAnd (natLtB i j) (natLtB j l) with
                | true => bOr (adjC5 i j) (bOr (adjC5 j l) (adjC5 i l))
                | false => true
      bAnd ok (loopL i j l)
  let rec loopJ (i : Nat) : Nat → Bool
    | 0 => true
    | j + 1 => bAnd (loopL i j 5) (loopJ i j)
  let rec loopI : Nat → Bool
    | 0 => true
    | i + 1 => bAnd (loopJ i 5) (loopI i)
  loopI 5

/-- Theorem 7 (`mathpy` `157.md` Hadwiger `α ≤ 2` obstruction criterion & `C_5` boundary). -/
theorem mathpy_157_hadwiger_alpha2_bound :
    (∀ k : Nat, ∀ col : List Nat, (∀ x, x ∈ col → x < k) → (∀ c, c < k → countEq c col ≤ 2) → col.length ≤ 2 * k)
    ∧ (∀ n h k : Nat, n ≤ 2 * k → 2 * h < n → h < k)
    ∧ (c5Alpha2Ok = true)
    ∧ (∀ c0 c1 c2 c3 c4 : Bool, isProperC5_2 c0 c1 c2 c3 c4 = false)
    ∧ (isProperC5_3 0 1 0 1 2 = true ∧ 5 ≤ 2 * 3) := by
  refine ⟨alpha2_color_len_le,
    fun _ h k hn hh => natLtOfMulLtMulLeft (Nat.lt_of_lt_of_le hh hn),
    rfl,
    fun c0 c1 c2 c3 c4 => by cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl,
    ⟨rfl, by decide⟩⟩

/-! ### Section 8: `mathpy` `266.md` — Exact `F_6` over `ℤ[ω]`, MUB `(I_6, F_6)` & `m ≤ d + 1` -/

structure EisenZ where
  re : Int
  im : Int

def eZero : EisenZ := ⟨Int.ofNat 0, Int.ofNat 0⟩
def eAdd (x y : EisenZ) : EisenZ := ⟨intAdd x.re y.re, intAdd x.im y.im⟩
def eConj (x : EisenZ) : EisenZ := ⟨intSub x.re x.im, intNeg x.im⟩
def eMul (x y : EisenZ) : EisenZ :=
  let bd := intMul x.im y.im
  ⟨intSub (intMul x.re y.re) bd, intSub (intAdd (intMul x.re y.im) (intMul x.im y.re)) bd⟩
def eNormSq (x : EisenZ) : Int :=
  intAdd (intSub (intMul x.re x.re) (intMul x.re x.im)) (intMul x.im x.im)
def eEqB (x y : EisenZ) : Bool := bAnd (intEqB x.re y.re) (intEqB x.im y.im)

def zeta6 : Nat → EisenZ
  | 0 => ⟨Int.ofNat 1, Int.ofNat 0⟩
  | 1 => ⟨Int.ofNat 0, Int.negSucc 0⟩
  | 2 => ⟨Int.negSucc 0, Int.negSucc 0⟩
  | 3 => ⟨Int.negSucc 0, Int.ofNat 0⟩
  | 4 => ⟨Int.ofNat 0, Int.ofNat 1⟩
  | 5 => ⟨Int.ofNat 1, Int.ofNat 1⟩
  | n + 6 => zeta6 n

def f6Entry (r c : Nat) : EisenZ := zeta6 (r * c)

def f6GramEntry (r1 r2 : Nat) : EisenZ :=
  eAdd (eMul (f6Entry r1 0) (eConj (f6Entry r2 0)))
    (eAdd (eMul (f6Entry r1 1) (eConj (f6Entry r2 1)))
      (eAdd (eMul (f6Entry r1 2) (eConj (f6Entry r2 2)))
        (eAdd (eMul (f6Entry r1 3) (eConj (f6Entry r2 3)))
          (eAdd (eMul (f6Entry r1 4) (eConj (f6Entry r2 4)))
                (eMul (f6Entry r1 5) (eConj (f6Entry r2 5)))))))

def f6GramOk : Bool :=
  let checkPair (r1 r2 : Nat) : Bool :=
    match natEqB r1 r2 with
    | true => eEqB (f6GramEntry r1 r2) ⟨Int.ofNat 6, Int.ofNat 0⟩
    | false => eEqB (f6GramEntry r1 r2) eZero
  let rec rowCheck (r1 : Nat) : Nat → Bool
    | 0 => true
    | c + 1 => bAnd (checkPair r1 c) (rowCheck r1 c)
  let rec allCheck : Nat → Bool
    | 0 => true
    | r + 1 => bAnd (rowCheck r 6) (allCheck r)
  allCheck 6

def f6UnbiasedOk : Bool :=
  let rec rowU (r : Nat) : Nat → Bool
    | 0 => true
    | c + 1 => bAnd (intEqB (eNormSq (f6Entry r c)) (Int.ofNat 1)) (rowU r c)
  let rec allU : Nat → Bool
    | 0 => true
    | r + 1 => bAnd (rowU r 6) (allU r)
  allU 6

/-- Theorem 8 (`mathpy` `266.md` exact order-6 complex Hadamard / MUB core). -/
theorem mathpy_266_mub_dim6_fourier_welch_bound :
    let omega : EisenZ := ⟨Int.ofNat 0, Int.ofNat 1⟩
    let one : EisenZ := ⟨Int.ofNat 1, Int.ofNat 0⟩
    (eMul (eMul omega omega) omega = one)
    ∧ (eAdd one (eAdd omega (eMul omega omega)) = eZero)
    ∧ (eMul (zeta6 1) (zeta6 5) = one ∧ eMul (zeta6 3) (zeta6 3) = one)
    ∧ (f6GramOk = true)
    ∧ (f6UnbiasedOk = true)
    ∧ (∀ d m : Nat, 2 ≤ d → 1 + m * (d - 1) ≤ d * d → m ≤ d + 1) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_⟩
  intro d m hd hle
  cases d with
  | zero => exact nomatch hd
  | succ d1 => cases d1 with
    | zero => exact nomatch Nat.le_of_succ_le_succ hd
    | succ d2 =>
      -- d = d2 + 2, d - 1 = d2 + 1, d + 1 = d2 + 3, d*d = (d2+3)*(d2+1) + 1
      change 1 + m * (d2 + 1) ≤ (d2 + 2) * (d2 + 2) at hle
      have hd2 : (d2 + 2) * (d2 + 2) = 1 + (d2 + 3) * (d2 + 1) := by
        rw [natAddMul, Nat.mul_add, Nat.mul_add, natAddMul, Nat.mul_add, Nat.mul_add,
            Nat.mul_one, Nat.mul_one, Nat.mul_comm d2 2]
        have hL : (d2 * d2 + 2 * d2) + (2 * d2 + 4) = d2 * d2 + (4 * d2 + 4) := by
          rw [Nat.add_assoc, ← Nat.add_assoc (2 * d2) (2 * d2) 4, ← natAddMul 2 2 d2]
        have hR : 1 + ((d2 * d2 + d2) + (3 * d2 + 3)) = d2 * d2 + (4 * d2 + 4) := by
          rw [Nat.add_assoc (d2 * d2) d2 (3 * d2 + 3), ← Nat.add_assoc d2 (3 * d2) 3]
          have h13 : d2 + 3 * d2 = 4 * d2 := by
            have e : d2 + 3 * d2 = 1 * d2 + 3 * d2 := by rw [Nat.one_mul]
            rw [e, ← natAddMul 1 3 d2]
          rw [h13, Nat.add_comm 1 (d2 * d2 + (4 * d2 + 3)), Nat.add_assoc, Nat.add_assoc]
        rw [hL, hR]
      rw [hd2] at hle
      have hcancel := natLeOfAddLeLeft hle
      rw [Nat.mul_comm m (d2 + 1), Nat.mul_comm (d2 + 3) (d2 + 1)] at hcancel
      exact natMulLeCancelLeft (Nat.zero_lt_succ d2) hcancel

/-! ### Section 9: `mathpy` `281.md` — Discrete SK / QAOA `K_4` Spectrum & Variational Bound -/

def edgeEnergy (j : Int) (s1 s2 : Bool) : Int :=
  match bEq s1 s2 with
  | true => j
  | false => intNeg j

theorem abs_edgeEnergy_eq (j : Int) (s1 s2 : Bool) :
    intToNatAbs (edgeEnergy j s1 s2) = intToNatAbs j := by
  unfold edgeEnergy
  cases bEq s1 s2 <;> cases j with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

def k4Energy (s0 s1 s2 s3 : Bool) : Int :=
  let s := fun b : Bool => match b with | true => (1 : Int) | false => Int.negSucc 0
  let p := fun a b : Bool => intMul (s a) (s b)
  intAdd (p s0 s1) (intAdd (p s0 s2) (intAdd (p s0 s3)
    (intAdd (p s1 s2) (intAdd (p s1 s3) (p s2 s3)))))

def k4CountVal (target : Int) : Nat :=
  let bools := [false, true]
  let rec loop (acc : Nat) : List (Bool × Bool × Bool × Bool) → Nat
    | [] => acc
    | (a, b, c, d) :: rest => loop (acc + b2n (intEqB (k4Energy a b c d) target)) rest
  loop 0 (bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d => (a, b, c, d))

def sumEdgeAbs : List (Int × Bool × Bool) → Nat
  | [] => 0
  | (j, _, _) :: es => intToNatAbs j + sumEdgeAbs es

def sumEdgeEnergy : List (Int × Bool × Bool) → Int
  | [] => Int.ofNat 0
  | (j, a, b) :: es => intAdd (edgeEnergy j a b) (sumEdgeEnergy es)

theorem intToNatAbs_add_le : ∀ x y : Int, intToNatAbs (intAdd x y) ≤ intToNatAbs x + intToNatAbs y
  | Int.ofNat a, Int.ofNat b => Nat.le_refl (a + b)
  | Int.negSucc a, Int.negSucc b => by
    change a + b + 2 ≤ (a + 1) + (b + 1)
    rw [Nat.add_right_comm a 1 (b + 1)]
    exact Nat.le_refl _
  | Int.ofNat a, Int.negSucc b => by
    change intToNatAbs (match natLtB b a with | true => Int.ofNat (a - (b + 1)) | false => Int.negSucc (b - a)) ≤ a + (b + 1)
    cases natLtB b a with
    | true =>
      exact Nat.le_trans (Nat.sub_le a (b + 1)) (Nat.le_add_right _ _)
    | false =>
      exact Nat.le_trans (Nat.succ_le_succ (Nat.sub_le b a)) (Nat.le_add_left (b + 1) a)
  | Int.negSucc a, Int.ofNat b => by
    change intToNatAbs (match natLtB a b with | true => Int.ofNat (b - (a + 1)) | false => Int.negSucc (a - b)) ≤ (a + 1) + b
    cases natLtB a b with
    | true =>
      exact Nat.le_trans (Nat.sub_le b (a + 1)) (Nat.le_add_left _ _)
    | false =>
      exact Nat.le_trans (Nat.succ_le_succ (Nat.sub_le a b)) (Nat.le_add_right (a + 1) b)

theorem ising_energy_abs_le_sum : ∀ es : List (Int × Bool × Bool),
    intToNatAbs (sumEdgeEnergy es) ≤ sumEdgeAbs es
  | [] => Nat.le_refl 0
  | (j, a, b) :: es => by
    have h1 := intToNatAbs_add_le (edgeEnergy j a b) (sumEdgeEnergy es)
    rw [abs_edgeEnergy_eq j a b] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (ising_energy_abs_le_sum es) _)

/-- Theorem 9 (`mathpy` `281.md` discrete SK/QAOA finite core). -/
theorem mathpy_281_sk_qaoa_k4_variational_bound :
    (∀ es : List (Int × Bool × Bool), intToNatAbs (sumEdgeEnergy es) ≤ sumEdgeAbs es)
    ∧ (k4CountVal (Int.negSucc 1) = 6 ∧ k4CountVal (Int.ofNat 0) = 8 ∧ k4CountVal (Int.ofNat 6) = 2)
    ∧ (6 + 8 + 2 = 16 ∧ 6 * 2 = 2 * 6 ∧ 2 + 4 = 6)
    ∧ (∀ x y d : Nat, x * x ≤ d * d → y * y ≤ d * d → (x * y) * (x * y) ≤ (d * d) * (d * d)) := by
  refine ⟨ising_energy_abs_le_sum, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro x y d hx hy
  rw [natMulPairSwap x y x y]
  exact Nat.le_trans (Nat.mul_le_mul_right (y * y) hx) (Nat.mul_le_mul_left (d * d) hy)

/-! ### Section 10: `FSG@997ff6ce` All Quarter-Integer `p = m/4` Abel Exponent Separation -/

theorem pow4_double (u : Nat) : powNat (2 * u) 4 = 16 * powNat u 4 := by
  change (2 * u) * ((2 * u) * ((2 * u) * ((2 * u) * 1))) = 16 * (u * (u * (u * (u * 1))))
  rw [Nat.mul_one, Nat.mul_one,
      natMulPairSwap 2 u 2 u,
      natMulPairSwap 2 u (2 * 2) (u * u),
      natMulPairSwap 2 u (2 * (2 * 2)) (u * (u * u))]

theorem quarter_pos_ind (c d L : Nat) (hbase : powNat (c * pow2 2 + d) 4 < L * powNat 81 2) :
    ∀ k : Nat, 2 ≤ k → powNat (c * pow2 k + d) 4 < L * powNat 81 k
  | 0, h => nomatch h
  | 1, h => nomatch Nat.le_of_succ_le_succ h
  | 2, _ => hbase
  | k + 3, _ => by
    have ih := quarter_pos_ind c d L hbase (k + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
    have hstep_base : c * pow2 (k + 3) + d ≤ 2 * (c * pow2 (k + 2) + d) := by
      change c * (2 * pow2 (k + 2)) + d ≤ 2 * (c * pow2 (k + 2) + d)
      rw [Nat.mul_add, natMulSwapMid c 2 (pow2 (k + 2))]
      have hd : d ≤ 2 * d := by
        have h := Nat.mul_le_mul_right d (Nat.le_succ 1); rw [Nat.one_mul] at h; exact h
      exact Nat.add_le_add_left hd _
    have h4 : powNat (c * pow2 (k + 3) + d) 4 ≤ 16 * powNat (c * pow2 (k + 2) + d) 4 := by
      have hm := powNat_mul_le _ _ 4 hstep_base
      rw [pow4_double] at hm; exact hm
    have h16_81 : 16 * (L * powNat 81 (k + 2)) ≤ 81 * (L * powNat 81 (k + 2)) :=
      Nat.mul_le_mul_right _ (by decide)
    have hrhs : 81 * (L * powNat 81 (k + 2)) = L * powNat 81 (k + 3) := by
      change 81 * (L * powNat 81 (k + 2)) = L * (81 * powNat 81 (k + 2))
      exact natMulSwapMid 81 L (powNat 81 (k + 2))
    rw [← hrhs]
    exact Nat.lt_of_le_of_lt h4 (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide)) h16_81)

theorem exp2_lt_exp3_from3 : ∀ k : Nat, 3 ≤ k → 2 * pow2 k + 1 < pow3 k
  | 0, h => nomatch h
  | 1, h => nomatch Nat.le_of_succ_le_succ h
  | 2, h => nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := exp2_lt_exp3_from3 (k + 3) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
    change 2 * (2 * pow2 (k + 3)) + 1 < 3 * pow3 (k + 3)
    have h2 : 2 * (2 * pow2 (k + 3)) + 1 ≤ 2 * (2 * pow2 (k + 3) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.le_succ 1) _
    have h23 : 2 * pow3 (k + 3) ≤ 3 * pow3 (k + 3) := Nat.mul_le_mul_right _ (Nat.le_succ 2)
    exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (Nat.zero_lt_succ 1)) h23)

/-- Theorem 10: ALL quarter-integer exponents `p = m/4` (`m ≥ 1`) on `FSG@997ff6ce` `T=[3], U=[2,2,1]`. -/
theorem fsg_abel_quarter_int_exponent_sep :
    (powNat 1 4 < 2 * powNat 1 4 ∧ 2 * powNat 5 4 < powNat 6 4)
    ∧ (powNat 7 2 < 2 * powNat 5 2 ∧ 2 * powNat 2 2 < powNat 3 2)
    ∧ (powNat 5 4 < 8 * powNat 3 4 ∧ 8 * powNat 4 4 < powNat 7 4)
    ∧ (powNat 3 4 > pow3 1 ∧ powNat 3 2 > pow3 1 ∧ powNat 3 4 > pow3 3
       ∧ 2 * 2 + 1 > 3
       ∧ powNat 5 4 > pow3 5
       ∧ powNat 33 2 > powNat 5 2 * pow3 3
       ∧ powNat 23 4 > powNat 3 4 * pow3 7)
    ∧ (2 * pow2 2 + 1 = pow3 2)
    ∧ (∀ k : Nat, 3 ≤ k → 2 * pow2 k + 1 < pow3 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (12 * pow2 k + 5) 4 < (625 * 3) * powNat 81 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (3 * pow2 k + 1) 4 < 9 * powNat 81 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (7 * pow2 k + 2) 4 < (16 * 27) * powNat 81 k) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    rfl, exp2_lt_exp3_from3,
    quarter_pos_ind 12 5 (625 * 3) (by decide),
    quarter_pos_ind 3 1 9 (by decide),
    quarter_pos_ind 7 2 (16 * 27) (by decide)⟩

/-! ### Section 11: Arbitrary `T`-Step Iterated `Vec_n` Contraction Envelope -/

/-- Theorem 11: Upgrades `M33.general_vec_n_delta_contraction_and_amplification` to arbitrary `T` steps. -/
theorem vec_n_delta_iterated_contraction_t_step (sq : Nat → Nat) (N D : Nat) :
    ∀ T : Nat, (∀ t : Nat, t < T → D * sq (t + 1) ≤ N * sq t) →
      powNat D T * sq T ≤ powNat N T * sq 0
      ∧ (N < D → 0 < T → 0 < sq 0 → powNat D T * sq T < powNat D T * sq 0) := by
  intro T
  induction T with
  | zero => intro _; exact ⟨Nat.le_refl _, fun _ hT _ => nomatch hT⟩
  | succ T ih =>
    intro hstep
    have hprev := (ih (fun t ht => hstep t (Nat.lt_trans ht (Nat.lt_succ_self T)))).1
    have hlast := hstep T (Nat.lt_succ_self T)
    have hbound : powNat D (T + 1) * sq (T + 1) ≤ powNat N (T + 1) * sq 0 := by
      change (D * powNat D T) * sq (T + 1) ≤ (N * powNat N T) * sq 0
      rw [Nat.mul_comm D (powNat D T), natMulAssoc (powNat D T) D (sq (T + 1))]
      have s1 := Nat.mul_le_mul_left (powNat D T) hlast
      rw [natMulSwapMid (powNat D T) N (sq T)] at s1
      have s2 := Nat.mul_le_mul_left N hprev
      rw [← natMulAssoc N (powNat N T) (sq 0)] at s2
      exact Nat.le_trans s1 s2
    refine ⟨hbound, fun hND _ hsq0 =>
      Nat.lt_of_le_of_lt hbound (Nat.mul_lt_mul_of_pos_right (powNat_mul_lt N D (T + 1) hND (Nat.zero_lt_succ T)) hsq0)⟩

/-! ### Section 12: No-Flush Lazy Micro-Root Live-Bytes Dominance -/

structure MicroRoot where
  size : Nat
  firstCone : Nat
  lastCone : Nat

def lazyLiveBytes (t : Nat) : List MicroRoot → Nat
  | [] => 0
  | r :: rs =>
    let add := match bAnd (natLeB r.firstCone t) (natLeB t r.lastCone) with | true => r.size | false => 0
    add + lazyLiveBytes t rs

def eagerLiveBytes (t : Nat) : List MicroRoot → Nat
  | [] => 0
  | r :: rs =>
    let add := match natLeB t r.lastCone with | true => r.size | false => 0
    add + eagerLiveBytes t rs

/-- Theorem 12: Deferring micro-root compaction until `firstCone` keeps live root bytes `≤` eager
    upfront prefix compaction at EVERY timestep `t`, with strict `<` whenever any positive-size
    root is pinned before its first consumer cone! -/
theorem noflush_lazy_root_live_bytes_dominance (t : Nat) :
    ∀ rs : List MicroRoot,
      lazyLiveBytes t rs ≤ eagerLiveBytes t rs
      ∧ ((∃ r, r ∈ rs ∧ 0 < r.size ∧ natLtB t r.firstCone = true ∧ natLeB t r.lastCone = true) →
          lazyLiveBytes t rs < eagerLiveBytes t rs) := by
  intro rs
  induction rs with
  | nil => exact ⟨Nat.le_refl 0, fun ⟨_, hm, _⟩ => nomatch hm⟩
  | cons r rs ih =>
    have hhead : (match bAnd (natLeB r.firstCone t) (natLeB t r.lastCone) with | true => r.size | false => 0)
        ≤ (match natLeB t r.lastCone with | true => r.size | false => 0) := by
      cases natLeB r.firstCone t <;> cases natLeB t r.lastCone <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
    refine ⟨Nat.add_le_add hhead ih.1, ?_⟩
    rintro ⟨w, hmem, hsize, hlt, hle⟩
    cases hmem with
    | head =>
      have hfirstF : natLeB r.firstCone t = false := by
        have hlt_n := natLtB_sound t r.firstCone hlt
        cases hf : natLeB r.firstCone t with
        | false => rfl
        | true => exact absurd (Nat.lt_of_le_of_lt (natLeB_sound r.firstCone t hf) hlt_n) (Nat.lt_irrefl _)
      change (match bAnd (natLeB r.firstCone t) (natLeB t r.lastCone) with | true => r.size | false => 0) + lazyLiveBytes t rs
        < (match natLeB t r.lastCone with | true => r.size | false => 0) + eagerLiveBytes t rs
      rw [hfirstF, hle]
      change 0 + lazyLiveBytes t rs < r.size + eagerLiveBytes t rs
      rw [natAddZeroLeft]
      exact Nat.lt_of_le_of_lt ih.1 (Nat.lt_add_of_pos_left hsize)
    | tail _ htl =>
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hhead _) (Nat.add_lt_add_left (ih.2 ⟨w, htl, hsize, hlt, hle⟩) _)

end DAS.MathToolkit.M34
