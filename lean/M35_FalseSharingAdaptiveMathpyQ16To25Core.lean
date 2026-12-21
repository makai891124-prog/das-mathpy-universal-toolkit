/-
  M35_FalseSharingAdaptiveMathpyQ16To25Core.lean
  -----------------------------------------------------------------------------
  DAS-MathPy Universal Toolkit (v0.13.0 — Cycle 8 / Phase 17)
  Zero external imports (Mathlib-free). Zero sorry, admit, native_decide, or custom axioms.
  All 12 headline theorems target literal zero axioms: [] ("does not depend on any axioms").

  Contents:
  1.  false_sharing_chunk_lifetime_coupling        — exact pinned byte penalty sA on (dA, dB]
  2.  adaptive_flush_threshold_monotone_and_bounds — exact integer theta = p/q monotonicity & endpoints
  3.  mathpy_126_psd_shift_matching_rank_core      — shifted 2x2/3x3 PSD threshold & rank-1 no-go
  4.  mathpy_229_kesten_stigum_3state_4state_tree  — q=3,4 broadcast matrices, M^2 & d=2 KS gap
  5.  mathpy_017_diophantine_irrationality_bracket — universal rational gap & pi convergents bracket
  6.  mathpy_218_ising_pinned_boundary_transfer    — all-n 2x2 Ising transfer matrix & Dobrushin gap
  7.  mathpy_260_penrose_horizon_rigidity_grqc     — Schwarzschild/RN/Kerr algebraic horizon rigidity
  8.  thorp_2powr_both_inverses_and_injectivity    — left & right inverses + injectivity of flipsFor
  9.  mahler_submult_strict_and_simplex_ratio      — strict M(C_{m+n}) < M(C_m)M(C_n) for m,n >= 1
  10. fsg_abel_eighth_int_exponent_sep             — all eighth-int p = m/8 (m >= 1) on T=[3], U=[2,2,1]
  11. vec_n_inhom_contraction_t_step               — arbitrary T-step inhomogeneous Vec_n contraction
  12. welch_bound_gram_cauchy_schwarz_and_sic      — Gram Cauchy-Schwarz Welch bound & SIC d=2,3,6

  Honest scope disclosures:
  - Theorems 3-7 formalize exact finite algebraic/combinatorial cores of queued mathpy@eeea77e0
    families 126, 229, 017, 218, and 260 (NOT exponential PSD-rank lower bounds, infinite-tree
    non-reconstruction/SBM, mu(pi) = 2, 2D random-bond conformal universality, or 3D hyperboloidal
    Cha-Khuri-Sakovich geometric analysis).
  - Theorem 7 bridges gr-qc@47e1687a (Q=0 / a=0 -> Schwarzschild r = 2m).
  - Theorem 12 bridges mathpy 266, Xinghan-Project@d54c71ea, and HyperSSM@63a59398.
-/

namespace DAS.MathToolkit.M35

/-! ### Section 0: Zero-`propext` Primitive Helpers -/

def bNot : Bool → Bool
  | true => false
  | false => true

def bAnd : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

def b2n : Bool → Nat
  | true => 1
  | false => 0

theorem bNot_invol : ∀ b : Bool, bNot (bNot b) = b
  | true => rfl
  | false => rfl

def natLtB : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtB a b

def natLeB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeB a b

theorem natLtB_sound : ∀ a b : Nat, natLtB a b = true → a < b
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLtB_sound a b h)

theorem natLtB_complete : ∀ a b : Nat, a < b → natLtB a b = true
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => natLtB_complete a b (Nat.lt_of_succ_lt_succ h)

theorem natLeB_sound : ∀ a b : Nat, natLeB a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLeB_sound a b h)

theorem natLeB_complete : ∀ a b : Nat, a ≤ b → natLeB a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => natLeB_complete a b (Nat.le_of_succ_le_succ h)

theorem natAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem natAddLeEqZero {a b : Nat} (h : a + b = a) : b = 0 := by
  have h' : b + a = 0 + a := by rw [Nat.add_comm, Nat.zero_add]; exact h
  exact natAddRightCancel h'

theorem natAddZeroLeft : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natAddZeroLeft n)

theorem natSubZero : ∀ n : Nat, n - 0 = n
  | 0 => rfl
  | _ + 1 => rfl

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

theorem natSubSuccEq (a b : Nat) (h : b + 1 ≤ a) : a - b = (a - (b + 1)) + 1 := by
  have hle : b ≤ a := Nat.le_trans (Nat.le_succ b) h
  apply natAddRightCancel (c := b)
  rw [natSubAddCancel hle, Nat.add_right_comm, Nat.add_assoc (a - (b + 1)) b 1, natSubAddCancel h]

theorem natAdd4Swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

/-! ### Zero-`propext` Insertion-Sort `Nat`-Sum Normalizer -/

def evalIds (env : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => env i + evalIds env is

def insIdx (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match natLeB x y with
    | true => x :: y :: ys
    | false => y :: insIdx x ys

def sortIdx : List Nat → List Nat
  | [] => []
  | x :: xs => insIdx x (sortIdx xs)

theorem evalIds_insIdx (env : Nat → Nat) (x : Nat) : ∀ xs : List Nat,
    evalIds env (insIdx x xs) = env x + evalIds env xs
  | [] => rfl
  | y :: ys => by
    unfold insIdx
    cases natLeB x y with
    | true => rfl
    | false =>
      change env y + evalIds env (insIdx x ys) = env x + (env y + evalIds env ys)
      rw [evalIds_insIdx env x ys, ← Nat.add_assoc, Nat.add_comm (env y) (env x), Nat.add_assoc]

theorem evalIds_sortIdx (env : Nat → Nat) : ∀ xs : List Nat,
    evalIds env (sortIdx xs) = evalIds env xs
  | [] => rfl
  | x :: xs => by
    change evalIds env (insIdx x (sortIdx xs)) = env x + evalIds env xs
    rw [evalIds_insIdx, evalIds_sortIdx]

theorem evalIds_eq_of_sort (env : Nat → Nat) (xs ys : List Nat) (h : sortIdx xs = sortIdx ys) :
    evalIds env xs = evalIds env ys := by
  rw [← evalIds_sortIdx env xs, ← evalIds_sortIdx env ys, h]

theorem natMulAssoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [natMulAssoc a b c, Nat.mul_add]

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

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

theorem natLtOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left c hba)) (Nat.lt_irrefl _)

theorem natMulSubLeft (a b c : Nat) (h : c ≤ b) : a * (b - c) = a * b - a * c := by
  apply natAddRightCancel (c := a * c)
  rw [natSubAddCancel (Nat.mul_le_mul_left a h), ← Nat.mul_add, natSubAddCancel h]

theorem natSubMulRight (a b c : Nat) (h : b ≤ a) : (a - b) * c = a * c - b * c := by
  rw [Nat.mul_comm (a - b) c, natMulSubLeft c a b h, Nat.mul_comm c a, Nat.mul_comm c b]

theorem natSq_add (a b : Nat) : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
  rw [natAddMul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  rw [Nat.add_assoc (a * a) (a * b) (a * b + b * b)]
  rw [Nat.add_comm (a * b) (b * b)]
  rw [← Nat.add_assoc (a * b) (b * b) (a * b)]
  rw [Nat.add_right_comm (a * b) (b * b) (a * b)]
  rw [← Nat.add_assoc (a * a) (a * b + a * b) (b * b)]
  have h2 : a * b + a * b = 2 * (a * b) := by rw [Nat.succ_mul, Nat.one_mul]
  rw [h2, Nat.add_right_comm (a * a) (2 * (a * b)) (b * b)]

theorem natTwoMul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    have hd : a + (b - a) = b := by rw [Nat.add_comm]; exact natSubAddCancel hab
    rw [← hd, natSq_add a (b - a), Nat.mul_add, Nat.mul_add]
    have h2 : 2 * (a * a) = a * a + a * a := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2, ← Nat.add_assoc (a * a) (a * a + (b - a) * (b - a)) (2 * (a * (b - a))), ← Nat.add_assoc (a * a) (a * a) ((b - a) * (b - a))]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  | inr hba =>
    have hd : b + (a - b) = a := by rw [Nat.add_comm]; exact natSubAddCancel hba
    rw [Nat.mul_comm a b, Nat.add_comm (a * a) (b * b)]
    rw [← hd, natSq_add b (a - b), Nat.mul_add, Nat.mul_add]
    have h2 : 2 * (b * b) = b * b + b * b := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2, ← Nat.add_assoc (b * b) (b * b + (a - b) * (a - b)) (2 * (b * (a - b))), ← Nat.add_assoc (b * b) (b * b) ((a - b) * (a - b))]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _

def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => base * powNat base n

def pow2 (n : Nat) : Nat := powNat 2 n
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

theorem powNat_mul_le : ∀ a b n : Nat, a ≤ b → powNat a n ≤ powNat b n
  | _, _, 0, _ => Nat.le_refl 1
  | a, b, n + 1, hab => by
    have ih := powNat_mul_le a b n hab
    change a * powNat a n ≤ b * powNat b n
    exact Nat.le_trans (Nat.mul_le_mul_left a ih) (Nat.mul_le_mul_right (powNat b n) hab)

theorem powNat_mul_lt : ∀ a b n : Nat, a < b → 0 < n → powNat a n < powNat b n
  | _, _, 0, _, h => nomatch h
  | a, b, 1, hab, _ => by
    change a * 1 < b * 1; rw [Nat.mul_one, Nat.mul_one]; exact hab
  | a, b, n + 2, hab, _ => by
    have ih := powNat_mul_lt a b (n + 1) hab (Nat.zero_lt_succ n)
    change a * powNat a (n + 1) < b * powNat b (n + 1)
    have h1 : a * powNat a (n + 1) ≤ a * powNat b (n + 1) := Nat.mul_le_mul_left a (Nat.le_of_lt ih)
    have hbp := natPowPos b (n + 1) (Nat.lt_of_le_of_lt (Nat.zero_le a) hab)
    exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hab hbp)

theorem powNat_add (base : Nat) : ∀ a b : Nat, powNat base (a + b) = powNat base a * powNat base b
  | 0, b => by rw [natAddZeroLeft]; change powNat base b = 1 * powNat base b; rw [Nat.one_mul]
  | a + 1, b => by
    have e : (a + 1) + b = (a + b) + 1 := Nat.add_right_comm a 1 b
    rw [e]
    change base * powNat base (a + b) = (base * powNat base a) * powNat base b
    rw [powNat_add base a b, natMulAssoc]

/-! ### Minimal Zero-`propext` Signed-Integer `ZInt` (Grothendieck `Nat × Nat`, Zero `Quot`/`propext`) -/

structure ZInt where
  p : Nat
  n : Nat

def zZero : ZInt := ⟨0, 0⟩
def zOne : ZInt := ⟨1, 0⟩
def zTwo : ZInt := ⟨2, 0⟩
def zThree : ZInt := ⟨3, 0⟩
def zFour : ZInt := ⟨4, 0⟩
def zNegOne : ZInt := ⟨0, 1⟩
def zOfNat (k : Nat) : ZInt := ⟨k, 0⟩
def zAdd (a b : ZInt) : ZInt := ⟨a.p + b.p, a.n + b.n⟩
def zNeg (a : ZInt) : ZInt := ⟨a.n, a.p⟩
def zSub (a b : ZInt) : ZInt := zAdd a (zNeg b)
def zMul (a b : ZInt) : ZInt := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def zEq (a b : ZInt) : Prop := a.p + b.n = b.p + a.n
def zNonneg (a : ZInt) : Prop := a.n ≤ a.p

theorem zEq_refl (a : ZInt) : zEq a a := rfl
theorem zEq_symm {a b : ZInt} (h : zEq a b) : zEq b a := h.symm
theorem zEq_trans {a b c : ZInt} (h1 : zEq a b) (h2 : zEq b c) : zEq a c := by
  unfold zEq at h1 h2 ⊢
  apply natAddRightCancel (c := b.p + b.n)
  have hl : (a.p + c.n) + (b.p + b.n) = (a.p + b.n) + (b.p + c.n) := by
    rw [natAdd4Swap a.p c.n b.p b.n, Nat.add_comm c.n b.n,
        Nat.add_assoc a.p b.p (b.n + c.n), Nat.add_comm b.p (b.n + c.n),
        ← Nat.add_assoc a.p (b.n + c.n) b.p, ← Nat.add_assoc a.p b.n c.n,
        Nat.add_assoc (a.p + b.n) c.n b.p, Nat.add_comm c.n b.p]
  have hr : (c.p + a.n) + (b.p + b.n) = (b.p + a.n) + (c.p + b.n) := by
    rw [natAdd4Swap c.p a.n b.p b.n, Nat.add_comm c.p b.p, ← natAdd4Swap b.p a.n c.p b.n]
  rw [hl, hr, h1, h2]

theorem zAdd_comm (a b : ZInt) : zAdd a b = zAdd b a := by
  cases a with | mk ap an => cases b with | mk bp bn =>
    change ZInt.mk (ap + bp) (an + bn) = ZInt.mk (bp + ap) (bn + an)
    rw [Nat.add_comm ap bp, Nat.add_comm an bn]

theorem zSq_nonneg (x : ZInt) : zNonneg (zMul x x) := by
  change x.p * x.n + x.n * x.p ≤ x.p * x.p + x.n * x.n
  have h1 : x.p * x.n + x.n * x.p = 2 * (x.p * x.n) := by
    rw [Nat.mul_comm x.n x.p, Nat.succ_mul, Nat.one_mul]
  rw [h1]
  exact natTwoMul_le_sq_add_sq x.p x.n

theorem zNonneg_add {a b : ZInt} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zAdd a b) :=
  Nat.add_le_add ha hb

theorem zNonneg_mul {a b : ZInt} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zMul a b) := by
  change a.n ≤ a.p at ha; change b.n ≤ b.p at hb
  change a.p * b.n + a.n * b.p ≤ a.p * b.p + a.n * b.n
  have hd_a : a.n + (a.p - a.n) = a.p := by rw [Nat.add_comm]; exact natSubAddCancel ha
  have hd_b : b.n + (b.p - b.n) = b.p := by rw [Nat.add_comm]; exact natSubAddCancel hb
  rw [← hd_a, ← hd_b]
  repeat rw [natAddMul]
  repeat rw [Nat.mul_add]
  let env : Nat → Nat := fun | 0 => a.n * b.n | 1 => a.n * (b.p - b.n) | 2 => (a.p - a.n) * b.n | _ => (a.p - a.n) * (b.p - b.n)
  have heq_l : a.n * b.n + (a.p - a.n) * b.n + (a.n * b.n + a.n * (b.p - b.n))
      = evalIds env [0, 2, 0, 1] := by
    change env 0 + env 2 + (env 0 + env 1) = env 0 + (env 2 + (env 0 + (env 1 + 0)))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have heq_r : a.n * b.n + a.n * (b.p - b.n) + ((a.p - a.n) * b.n + (a.p - a.n) * (b.p - b.n)) + a.n * b.n
      = evalIds env [0, 1, 2, 0] + env 3 := by
    change env 0 + env 1 + (env 2 + env 3) + env 0 = env 0 + (env 1 + (env 2 + (env 0 + 0))) + env 3
    rw [Nat.add_zero,
        Nat.add_assoc (env 0) (env 1) (env 2 + env 3),
        Nat.add_assoc (env 0) (env 1 + (env 2 + env 3)) (env 0),
        Nat.add_assoc (env 1) (env 2 + env 3) (env 0),
        Nat.add_assoc (env 2) (env 3) (env 0),
        Nat.add_comm (env 3) (env 0),
        ← Nat.add_assoc (env 2) (env 0) (env 3),
        ← Nat.add_assoc (env 1) (env 2 + env 0) (env 3),
        ← Nat.add_assoc (env 0) (env 1 + (env 2 + env 0)) (env 3)]
  rw [heq_l, heq_r, evalIds_eq_of_sort env [0, 2, 0, 1] [0, 1, 2, 0] rfl]
  exact Nat.le_add_right _ _

theorem zNonneg_of_zEq {a b : ZInt} (heq : zEq a b) (ha : zNonneg a) : zNonneg b := by
  unfold zEq at heq; unfold zNonneg at ha ⊢
  have h : a.n + b.n ≤ a.p + b.n := Nat.add_le_add_right ha b.n
  rw [heq, Nat.add_comm b.p a.n] at h
  exact natLeOfAddLeLeft h

theorem zEq_of_eq_parts {a b : ZInt} (hp : a.p = b.p) (hn : a.n = b.n) : zEq a b := by
  unfold zEq; rw [hp, hn]

theorem natAdd6Swap (a b c d e f : Nat) :
    ((a + b) + c) + ((d + e) + f) = ((a + d) + (b + e)) + (c + f) := by
  rw [natAdd4Swap (a + b) c (d + e) f, natAdd4Swap a b d e]

-- Helper: prove Nat 4-var exact square/product expansions without ac_rfl!
theorem zSq_zero_imp {a : ZInt} (h : zEq (zMul a a) zZero) : zEq a zZero := by
  change a.p * a.p + a.n * a.n + 0 = 0 + (a.p * a.n + a.n * a.p) at h
  change a.p + 0 = 0 + a.n
  rw [Nat.add_zero, natAddZeroLeft] at h ⊢
  have h2 : a.p * a.n + a.n * a.p = 2 * (a.p * a.n) := by
    rw [Nat.mul_comm a.n a.p, Nat.succ_mul, Nat.one_mul]
  rw [h2] at h
  cases Nat.lt_or_ge a.p a.n with
  | inl hlt =>
    have hd : a.p + (a.n - a.p) = a.n := by rw [Nat.add_comm]; exact natSubAddCancel (Nat.le_of_lt hlt)
    have hpos : 0 < a.n - a.p := by
      cases hk : a.n - a.p with
      | zero => rw [hk, Nat.add_zero] at hd; exact absurd (hd ▸ hlt) (Nat.lt_irrefl _)
      | succ k => exact Nat.zero_lt_succ k
    rw [← hd, natSq_add a.p (a.n - a.p), Nat.mul_add] at h
    have h2p : 2 * (a.p * a.p) = a.p * a.p + a.p * a.p := by rw [Nat.succ_mul, Nat.one_mul]
    rw [Nat.mul_add, h2p] at h
    rw [Nat.add_right_comm (a.p * a.p) ((a.n - a.p) * (a.n - a.p)) (2 * (a.p * (a.n - a.p))),
        ← Nat.add_assoc (a.p * a.p) (a.p * a.p + 2 * (a.p * (a.n - a.p))) ((a.n - a.p) * (a.n - a.p)),
        ← Nat.add_assoc (a.p * a.p) (a.p * a.p) (2 * (a.p * (a.n - a.p)))] at h
    exact absurd (natAddLeEqZero h) (Nat.ne_of_gt (Nat.mul_pos hpos hpos))
  | inr hge =>
    cases Nat.lt_or_ge a.n a.p with
    | inl hlt =>
      have hd : a.n + (a.p - a.n) = a.p := by rw [Nat.add_comm]; exact natSubAddCancel (Nat.le_of_lt hlt)
      have hpos : 0 < a.p - a.n := by
        cases hk : a.p - a.n with
        | zero => rw [hk, Nat.add_zero] at hd; exact absurd (hd ▸ hlt) (Nat.lt_irrefl _)
        | succ k => exact Nat.zero_lt_succ k
      rw [← hd, natSq_add a.n (a.p - a.n), natAddMul a.n (a.p - a.n) a.n, Nat.mul_add] at h
      have h2n : 2 * (a.n * a.n) = a.n * a.n + a.n * a.n := by rw [Nat.succ_mul, Nat.one_mul]
      rw [Nat.mul_comm (a.p - a.n) a.n, h2n] at h
      have hL : (a.n * a.n + (a.p - a.n) * (a.p - a.n) + 2 * (a.n * (a.p - a.n))) + a.n * a.n
          = ((a.n * a.n + a.n * a.n) + 2 * (a.n * (a.p - a.n))) + (a.p - a.n) * (a.p - a.n) := by
        rw [Nat.add_right_comm (a.n * a.n) ((a.p - a.n) * (a.p - a.n)),
            Nat.add_right_comm (a.n * a.n + 2 * (a.n * (a.p - a.n))) ((a.p - a.n) * (a.p - a.n)),
            Nat.add_right_comm (a.n * a.n) (2 * (a.n * (a.p - a.n))) (a.n * a.n)]
      rw [hL] at h
      exact absurd (natAddLeEqZero h) (Nat.ne_of_gt (Nat.mul_pos hpos hpos))
    | inr hle2 => exact Nat.le_antisymm hle2 hge

/-! ### Section 1: False-Sharing Chunk Lifetime-Coupling Theorem (`Phase 16 → 17`) -/

def maxNat (a b : Nat) : Nat :=
  match natLeB a b with
  | true => b
  | false => a

theorem maxNat_eq_right {a b : Nat} (h : a ≤ b) : maxNat a b = b := by
  unfold maxNat; rw [natLeB_complete a b h]

def sepLive (sA sB dA dB t : Nat) : Nat :=
  (match natLeB t dA with | true => sA | false => 0)
  + (match natLeB t dB with | true => sB | false => 0)

def mergedLive (sA sB dA dB t : Nat) : Nat :=
  match natLeB t (maxNat dA dB) with
  | true => sA + sB
  | false => 0

/-- Theorem 1: Merging short-lived chunk `A` (`dA`) with long-lived chunk `B` (`dB > dA`)
    incurs **exact pinned byte penalty `sA`** on `(dA, dB]`, and `0` outside `(dA, dB]`. -/
theorem false_sharing_chunk_lifetime_coupling (sA sB dA dB : Nat) (hAB : dA < dB) :
    (∀ t : Nat, t ≤ dA → mergedLive sA sB dA dB t = sepLive sA sB dA dB t)
    ∧ (∀ t : Nat, dA < t → t ≤ dB → mergedLive sA sB dA dB t = sepLive sA sB dA dB t + sA)
    ∧ (∀ t : Nat, dB < t → mergedLive sA sB dA dB t = sepLive sA sB dA dB t)
    ∧ (∀ t : Nat, sepLive sA sB dA dB t ≤ mergedLive sA sB dA dB t)
    ∧ (0 < sA → ∀ t : Nat, dA < t → t ≤ dB → sepLive sA sB dA dB t < mergedLive sA sB dA dB t) := by
  have hm : maxNat dA dB = dB := maxNat_eq_right (Nat.le_of_lt hAB)
  have h1 : ∀ t : Nat, t ≤ dA → mergedLive sA sB dA dB t = sepLive sA sB dA dB t := by
    intro t ht
    unfold mergedLive sepLive
    rw [hm, natLeB_complete t dA ht, natLeB_complete t dB (Nat.le_trans ht (Nat.le_of_lt hAB))]
  have h2 : ∀ t : Nat, dA < t → t ≤ dB → mergedLive sA sB dA dB t = sepLive sA sB dA dB t + sA := by
    intro t htA htB
    unfold mergedLive sepLive
    have hfA : natLeB t dA = false := by
      cases hc : natLeB t dA with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le htA (natLeB_sound t dA hc)) (Nat.lt_irrefl _)
    rw [hm, hfA, natLeB_complete t dB htB, natAddZeroLeft, Nat.add_comm sB sA]
  have h3 : ∀ t : Nat, dB < t → mergedLive sA sB dA dB t = sepLive sA sB dA dB t := by
    intro t htB
    unfold mergedLive sepLive
    have hfB : natLeB t dB = false := by
      cases hc : natLeB t dB with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le htB (natLeB_sound t dB hc)) (Nat.lt_irrefl _)
    have hfA : natLeB t dA = false := by
      cases hc : natLeB t dA with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le (Nat.lt_trans hAB htB) (natLeB_sound t dA hc)) (Nat.lt_irrefl _)
    rw [hm, hfA, hfB]; rfl
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro t
    cases Nat.lt_or_ge dA t with
    | inr hleA => rw [h1 t hleA]; exact Nat.le_refl _
    | inl hltA =>
      cases Nat.lt_or_ge dB t with
      | inr hleB => rw [h2 t hltA hleB]; exact Nat.le_add_right _ _
      | inl hltB => rw [h3 t hltB]; exact Nat.le_refl _
  · intro hsA t htA htB
    rw [h2 t htA htB]
    exact Nat.lt_add_of_pos_right hsA

/-! ### Section 2: Adaptive-Flush Threshold Monotonicity & Endpoints (`Phase 17`) -/

def shouldFlush (curBytes cap num den : Nat) : Bool :=
  bAnd (natLtB 0 curBytes) (natLtB (num * cap) (curBytes * den))

/-- Theorem 2: Exact rational threshold `cur * den > num * cap` monotonicity,
    exact `lazy` (`num=0`) & `noflush` (`num=den`) endpoints, and bounded headroom waste. -/
theorem adaptive_flush_threshold_monotone_and_bounds :
    (∀ cur cap p1 p2 q : Nat, p1 ≤ p2 → shouldFlush cur cap p2 q = true → shouldFlush cur cap p1 q = true)
    ∧ (∀ cur cap q : Nat, 0 < cur → 0 < q → shouldFlush cur cap 0 q = true)
    ∧ (∀ cur cap q : Nat, cur ≤ cap → shouldFlush cur cap q q = false)
    ∧ (∀ cur cap p q : Nat, p ≤ q → cur ≤ cap → shouldFlush cur cap p q = true →
        q * (cap - cur) < (q - p) * cap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cur cap p1 p2 q hp12 hf
    unfold shouldFlush at hf ⊢
    cases hc : natLtB 0 cur with
    | false => rw [hc] at hf; exact nomatch hf
    | true =>
      rw [hc] at hf
      have hlt : p2 * cap < cur * q := natLtB_sound _ _ hf
      have hle : p1 * cap ≤ p2 * cap := Nat.mul_le_mul_right cap hp12
      exact natLtB_complete (p1 * cap) (cur * q) (Nat.lt_of_le_of_lt hle hlt)
  · intro cur cap q hcur hq
    unfold shouldFlush
    rw [natLtB_complete 0 cur hcur, Nat.zero_mul]
    exact natLtB_complete 0 (cur * q) (Nat.mul_pos hcur hq)
  · intro cur cap q hcc
    unfold shouldFlush
    cases hc : natLtB 0 cur with
    | false => rfl
    | true =>
      change natLtB (q * cap) (cur * q) = false
      cases hf : natLtB (q * cap) (cur * q) with
      | false => rfl
      | true =>
        have hlt : q * cap < cur * q := natLtB_sound _ _ hf
        rw [Nat.mul_comm cur q] at hlt
        exact absurd (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left q hcc)) (Nat.lt_irrefl _)
  · intro cur cap p q hpq hcc hf
    unfold shouldFlush at hf
    cases hc : natLtB 0 cur with
    | false => rw [hc] at hf; exact nomatch hf
    | true =>
      rw [hc] at hf
      have hlt : p * cap < cur * q := natLtB_sound _ _ hf
      rw [natMulSubLeft q cap cur hcc, natSubMulRight q p cap hpq]
      rw [Nat.mul_comm cur q] at hlt
      have hadd1 : (q * cap - q * cur) + q * cur = q * cap := natSubAddCancel (Nat.mul_le_mul_left q hcc)
      have hadd2 : (q * cap - p * cap) + p * cap = q * cap := natSubAddCancel (Nat.mul_le_mul_right cap hpq)
      cases Nat.lt_or_ge (q * cap - q * cur) (q * cap - p * cap) with
      | inl ok => exact ok
      | inr bad =>
        have hle2 : (q * cap - p * cap) + p * cap ≤ (q * cap - q * cur) + p * cap := Nat.add_le_add_right bad _
        rw [hadd2] at hle2
        have hlt2 : (q * cap - q * cur) + p * cap < (q * cap - q * cur) + q * cur := Nat.add_lt_add_left hlt _
        rw [hadd1] at hlt2
        exact absurd (Nat.lt_of_le_of_lt hle2 hlt2) (Nat.lt_irrefl _)

/-! ### Section 3: `mathpy` `126.md` — Shifted Matching Matrix PSD Threshold & Rank-1 No-Go -/

def q2Shift (s x y : ZInt) : ZInt :=
  zAdd (zMul s (zAdd (zMul x x) (zMul y y))) (zMul zTwo (zMul x y))

def q3Shift (s x y z : ZInt) : ZInt :=
  zAdd (zMul s (zAdd (zAdd (zMul x x) (zMul y y)) (zMul z z)))
       (zMul zTwo (zAdd (zAdd (zMul x y) (zMul y z)) (zMul x z)))

theorem nat_q2_id (a b c d : Nat) :
    ((a * a + b * b) + (c * c + d * d)) + ((a * c + b * d) + (a * c + b * d))
    = ((a + c) * (a + c) + (b + d) * (b + d)) := by
  rw [natSq_add a c, natSq_add b d,
      Nat.succ_mul 1 (a * c), Nat.one_mul, Nat.succ_mul 1 (b * d), Nat.one_mul]
  let env : Nat → Nat := fun | 0 => a * a | 1 => b * b | 2 => c * c | 3 => d * d | 4 => a * c | _ => b * d
  have h := evalIds_eq_of_sort env [0, 1, 2, 3, 4, 5, 4, 5] [0, 2, 4, 4, 1, 3, 5, 5] rfl
  have hl : ((a * a + b * b) + (c * c + d * d)) + ((a * c + b * d) + (a * c + b * d))
      = evalIds env [0, 1, 2, 3, 4, 5, 4, 5] := by
    change ((env 0 + env 1) + (env 2 + env 3)) + ((env 4 + env 5) + (env 4 + env 5))
      = env 0 + (env 1 + (env 2 + (env 3 + (env 4 + (env 5 + (env 4 + (env 5 + 0)))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hr : (a * a + c * c + (a * c + a * c)) + (b * b + d * d + (b * d + b * d))
      = evalIds env [0, 2, 4, 4, 1, 3, 5, 5] := by
    change (env 0 + env 2 + (env 4 + env 4)) + (env 1 + env 3 + (env 5 + env 5))
      = env 0 + (env 2 + (env 4 + (env 4 + (env 1 + (env 3 + (env 5 + (env 5 + 0)))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  rw [hl, hr]; exact h

theorem nat_q3_id (a b c d e f : Nat) :
    (((a * a + b * b) + (c * c + d * d)) + (e * e + f * f))
      + (((a * c + b * d) + (c * e + d * f) + (a * e + b * f))
         + ((a * c + b * d) + (c * e + d * f) + (a * e + b * f)))
    = ((a + c + e) * (a + c + e) + (b + d + f) * (b + d + f)) := by
  rw [natSq_add (a + c) e, natSq_add a c, natSq_add (b + d) f, natSq_add b d,
      natAddMul a c e, natAddMul b d f]
  have h2 : ∀ u : Nat, 2 * u = u + u := fun u => by rw [Nat.succ_mul, Nat.one_mul]
  rw [h2 (a * c), h2 (b * d), h2 (a * e + c * e), h2 (b * f + d * f)]
  let env : Nat → Nat := fun
    | 0 => a * a | 1 => b * b | 2 => c * c | 3 => d * d | 4 => e * e | 5 => f * f
    | 6 => a * c | 7 => b * d | 8 => c * e | 9 => d * f | 10 => a * e | _ => b * f
  have h := evalIds_eq_of_sort env
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 6, 7, 8, 9, 10, 11]
    [0, 2, 6, 6, 4, 10, 8, 10, 8, 1, 3, 7, 7, 5, 11, 9, 11, 9] rfl
  have hl : (((a * a + b * b) + (c * c + d * d)) + (e * e + f * f))
      + (((a * c + b * d) + (c * e + d * f) + (a * e + b * f))
         + ((a * c + b * d) + (c * e + d * f) + (a * e + b * f)))
      = evalIds env [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 6, 7, 8, 9, 10, 11] := by
    change (((env 0 + env 1) + (env 2 + env 3)) + (env 4 + env 5))
      + (((env 6 + env 7) + (env 8 + env 9) + (env 10 + env 11))
         + ((env 6 + env 7) + (env 8 + env 9) + (env 10 + env 11)))
      = env 0 + (env 1 + (env 2 + (env 3 + (env 4 + (env 5 + (env 6 + (env 7 + (env 8 + (env 9 + (env 10 + (env 11 + (env 6 + (env 7 + (env 8 + (env 9 + (env 10 + (env 11 + 0)))))))))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hr : ((a * a + c * c + (a * c + a * c)) + e * e + (a * e + c * e + (a * e + c * e)))
      + ((b * b + d * d + (b * d + b * d)) + f * f + (b * f + d * f + (b * f + d * f)))
      = evalIds env [0, 2, 6, 6, 4, 10, 8, 10, 8, 1, 3, 7, 7, 5, 11, 9, 11, 9] := by
    change ((env 0 + env 2 + (env 6 + env 6)) + env 4 + (env 10 + env 8 + (env 10 + env 8)))
      + ((env 1 + env 3 + (env 7 + env 7)) + env 5 + (env 11 + env 9 + (env 11 + env 9)))
      = env 0 + (env 2 + (env 6 + (env 6 + (env 4 + (env 10 + (env 8 + (env 10 + (env 8 + (env 1 + (env 3 + (env 7 + (env 7 + (env 5 + (env 11 + (env 9 + (env 11 + (env 9 + 0)))))))))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  rw [hl, hr]; exact h

theorem nat_q2_cross (a b c d : Nat) :
    ((a * b + b * a) + (c * d + d * c)) + ((a * d + b * c) + (a * d + b * c))
    = (a + c) * (b + d) + (b + d) * (a + c) := by
  rw [Nat.mul_comm (b + d) (a + c), natAddMul, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm b a, Nat.mul_comm d c, Nat.mul_comm c b]
  let env : Nat → Nat := fun | 0 => a * b | 1 => c * d | 2 => a * d | _ => b * c
  have h := evalIds_eq_of_sort env [0, 0, 1, 1, 2, 3, 2, 3] [0, 2, 3, 1, 0, 2, 3, 1] rfl
  have hl : ((a * b + a * b) + (c * d + c * d)) + ((a * d + b * c) + (a * d + b * c))
      = evalIds env [0, 0, 1, 1, 2, 3, 2, 3] := by
    change ((env 0 + env 0) + (env 1 + env 1)) + ((env 2 + env 3) + (env 2 + env 3))
      = env 0 + (env 0 + (env 1 + (env 1 + (env 2 + (env 3 + (env 2 + (env 3 + 0)))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hr : (a * b + a * d + (b * c + c * d)) + (a * b + a * d + (b * c + c * d))
      = evalIds env [0, 2, 3, 1, 0, 2, 3, 1] := by
    change (env 0 + env 2 + (env 3 + env 1)) + (env 0 + env 2 + (env 3 + env 1))
      = env 0 + (env 2 + (env 3 + (env 1 + (env 0 + (env 2 + (env 3 + (env 1 + 0)))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  rw [hl, hr]; exact h

theorem nat_q3_cross (a b c d e f : Nat) :
    (((a * b + b * a) + (c * d + d * c)) + (e * f + f * e))
      + (((a * d + b * c) + (c * f + d * e) + (a * f + b * e))
         + ((a * d + b * c) + (c * f + d * e) + (a * f + b * e)))
    = (a + c + e) * (b + d + f) + (b + d + f) * (a + c + e) := by
  rw [Nat.mul_comm (b + d + f) (a + c + e),
      natAddMul (a + c) e, natAddMul a c,
      Nat.mul_add a (b + d) f, Nat.mul_add a b d,
      Nat.mul_add c (b + d) f, Nat.mul_add c b d,
      Nat.mul_add e (b + d) f, Nat.mul_add e b d,
      Nat.mul_comm b a, Nat.mul_comm d c, Nat.mul_comm f e,
      Nat.mul_comm c b, Nat.mul_comm e d, Nat.mul_comm e b]
  let env : Nat → Nat := fun
    | 0 => a * b | 1 => c * d | 2 => e * f | 3 => a * d | 4 => b * c
    | 5 => c * f | 6 => d * e | 7 => a * f | _ => b * e
  have h := evalIds_eq_of_sort env
    [0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 8]
    [0, 3, 7, 4, 1, 5, 8, 6, 2, 0, 3, 7, 4, 1, 5, 8, 6, 2] rfl
  have hl : (((a * b + a * b) + (c * d + c * d)) + (e * f + e * f))
      + (((a * d + b * c) + (c * f + d * e) + (a * f + b * e))
         + ((a * d + b * c) + (c * f + d * e) + (a * f + b * e)))
      = evalIds env [0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 8] := by
    change (((env 0 + env 0) + (env 1 + env 1)) + (env 2 + env 2))
      + (((env 3 + env 4) + (env 5 + env 6) + (env 7 + env 8))
         + ((env 3 + env 4) + (env 5 + env 6) + (env 7 + env 8)))
      = env 0 + (env 0 + (env 1 + (env 1 + (env 2 + (env 2 + (env 3 + (env 4 + (env 5 + (env 6 + (env 7 + (env 8 + (env 3 + (env 4 + (env 5 + (env 6 + (env 7 + (env 8 + 0)))))))))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hr : ((a * b + a * d + a * f) + (b * c + c * d + c * f) + (b * e + d * e + e * f))
      + ((a * b + a * d + a * f) + (b * c + c * d + c * f) + (b * e + d * e + e * f))
      = evalIds env [0, 3, 7, 4, 1, 5, 8, 6, 2, 0, 3, 7, 4, 1, 5, 8, 6, 2] := by
    change ((env 0 + env 3 + env 7) + (env 4 + env 1 + env 5) + (env 8 + env 6 + env 2))
      + ((env 0 + env 3 + env 7) + (env 4 + env 1 + env 5) + (env 8 + env 6 + env 2))
      = env 0 + (env 3 + (env 7 + (env 4 + (env 1 + (env 5 + (env 8 + (env 6 + (env 2 + (env 0 + (env 3 + (env 7 + (env 4 + (env 1 + (env 5 + (env 8 + (env 6 + (env 2 + 0)))))))))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  rw [hl, hr]; exact h

/-- Theorem 3 (`mathpy` `126.md` finite core, literal `[]`): For `M_k(s) = s·I + (J − I)` (`k=2,3`),
    `s = 0` fails PSD while ALL `s ≥ 1` are PSD via exact Grothendieck-`ZInt` sum-of-squares
    certificates; moreover `[[0,1],[1,0]]` admits no symmetric rank-1 (u uᵀ) integer factorization. -/
theorem mathpy_126_psd_shift_matching_rank_core :
    (q2Shift zZero zOne zNegOne = ⟨0, 2⟩)
    ∧ (q3Shift zZero zOne zNegOne zZero = ⟨0, 2⟩)
    ∧ (∀ t : Nat, ∀ x y : ZInt,
        zEq (q2Shift (zOfNat (t + 1)) x y)
            (zAdd (zMul (zOfNat t) (zAdd (zMul x x) (zMul y y))) (zMul (zAdd x y) (zAdd x y))))
    ∧ (∀ t : Nat, ∀ x y : ZInt,
        zNonneg (q2Shift (zOfNat (t + 1)) x y))
    ∧ (∀ t : Nat, ∀ x y z : ZInt,
        zEq (q3Shift (zOfNat (t + 1)) x y z)
            (zAdd (zMul (zOfNat t) (zAdd (zAdd (zMul x x) (zMul y y)) (zMul z z)))
                  (zMul (zAdd (zAdd x y) z) (zAdd (zAdd x y) z))))
    ∧ (∀ t : Nat, ∀ x y z : ZInt,
        zNonneg (q3Shift (zOfNat (t + 1)) x y z))
    ∧ (∀ a b : ZInt, zEq (zMul a a) zZero → zEq (zMul b b) zZero → zEq (zMul a b) zOne → False) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y
    unfold q2Shift zEq zAdd zMul zOfNat zTwo; dsimp only
    repeat rw [Nat.zero_mul]
    rw [natAddMul t 1, Nat.one_mul, natAddMul t 1, Nat.one_mul,
        Nat.succ_mul 1, Nat.one_mul, Nat.succ_mul 1, Nat.one_mul]
    iterate 8 (try rw [Nat.add_zero]); iterate 4 (try rw [natAddZeroLeft])
    rw [Nat.add_assoc (t * (x.p * x.p + x.n * x.n + (y.p * y.p + y.n * y.n))),
        Nat.add_assoc (t * (x.p * x.n + x.n * x.p + (y.p * y.n + y.n * y.p))),
        nat_q2_id x.p x.n y.p y.n, nat_q2_cross x.p x.n y.p y.n]
  · intro t x y
    have hEq : zEq (q2Shift (zOfNat (t + 1)) x y)
        (zAdd (zMul (zOfNat t) (zAdd (zMul x x) (zMul y y))) (zMul (zAdd x y) (zAdd x y))) := by
      unfold q2Shift zEq zAdd zMul zOfNat zTwo; dsimp only
      repeat rw [Nat.zero_mul]
      rw [natAddMul t 1, Nat.one_mul, natAddMul t 1, Nat.one_mul,
          Nat.succ_mul 1, Nat.one_mul, Nat.succ_mul 1, Nat.one_mul]
      iterate 8 (try rw [Nat.add_zero]); iterate 4 (try rw [natAddZeroLeft])
      rw [Nat.add_assoc (t * (x.p * x.p + x.n * x.n + (y.p * y.p + y.n * y.n))),
          Nat.add_assoc (t * (x.p * x.n + x.n * x.p + (y.p * y.n + y.n * y.p))),
          nat_q2_id x.p x.n y.p y.n, nat_q2_cross x.p x.n y.p y.n]
    exact zNonneg_of_zEq (zEq_symm hEq) (zNonneg_add
      (zNonneg_mul (Nat.zero_le t) (zNonneg_add (zSq_nonneg x) (zSq_nonneg y)))
      (zSq_nonneg (zAdd x y)))
  · intro t x y z
    unfold q3Shift zEq zAdd zMul zOfNat zTwo; dsimp only
    repeat rw [Nat.zero_mul]
    rw [natAddMul t 1, Nat.one_mul, natAddMul t 1, Nat.one_mul,
        Nat.succ_mul 1, Nat.one_mul, Nat.succ_mul 1, Nat.one_mul]
    iterate 8 (try rw [Nat.add_zero]); iterate 4 (try rw [natAddZeroLeft])
    rw [Nat.add_assoc (t * (x.p * x.p + x.n * x.n + (y.p * y.p + y.n * y.n) + (z.p * z.p + z.n * z.n))),
        Nat.add_assoc (t * (x.p * x.n + x.n * x.p + (y.p * y.n + y.n * y.p) + (z.p * z.n + z.n * z.p))),
        nat_q3_id x.p x.n y.p y.n z.p z.n, nat_q3_cross x.p x.n y.p y.n z.p z.n]
  · intro t x y z
    have hEq : zEq (q3Shift (zOfNat (t + 1)) x y z)
        (zAdd (zMul (zOfNat t) (zAdd (zAdd (zMul x x) (zMul y y)) (zMul z z)))
              (zMul (zAdd (zAdd x y) z) (zAdd (zAdd x y) z))) := by
      unfold q3Shift zEq zAdd zMul zOfNat zTwo; dsimp only
      repeat rw [Nat.zero_mul]
      rw [natAddMul t 1, Nat.one_mul, natAddMul t 1, Nat.one_mul,
          Nat.succ_mul 1, Nat.one_mul, Nat.succ_mul 1, Nat.one_mul]
      iterate 8 (try rw [Nat.add_zero]); iterate 4 (try rw [natAddZeroLeft])
      rw [Nat.add_assoc (t * (x.p * x.p + x.n * x.n + (y.p * y.p + y.n * y.n) + (z.p * z.p + z.n * z.n))),
          Nat.add_assoc (t * (x.p * x.n + x.n * x.p + (y.p * y.n + y.n * y.p) + (z.p * z.n + z.n * z.p))),
          nat_q3_id x.p x.n y.p y.n z.p z.n, nat_q3_cross x.p x.n y.p y.n z.p z.n]
    exact zNonneg_of_zEq (zEq_symm hEq) (zNonneg_add
      (zNonneg_mul (Nat.zero_le t) (zNonneg_add (zNonneg_add (zSq_nonneg x) (zSq_nonneg y)) (zSq_nonneg z)))
      (zSq_nonneg (zAdd (zAdd x y) z)))
  · intro a b ha _ hab
    have ha0 : a.p = a.n := by
      have := zSq_zero_imp ha
      unfold zEq zZero at this; rw [Nat.add_zero, natAddZeroLeft] at this; exact this
    unfold zEq zMul zOne at hab; dsimp only at hab
    rw [ha0] at hab; repeat rw [Nat.add_zero] at hab; repeat rw [natAddZeroLeft] at hab
    rw [Nat.add_comm (a.n * b.n) (a.n * b.p)] at hab
    have hab' : 0 + (a.n * b.p + a.n * b.n) = 1 + (a.n * b.p + a.n * b.n) := by
      rw [natAddZeroLeft]; exact hab
    have h1 := natAddRightCancel hab'
    exact nomatch h1

/-! ### Section 4: `mathpy` `229.md` — 3- & 4-State Tree Broadcast & Kesten–Stigum Gap -/

def ks3Vec (num den : ZInt) (v0 v1 v2 : ZInt) : ZInt × ZInt × ZInt :=
  let d := zAdd (zMul zTwo num) den
  let o := zSub den num
  (zAdd (zAdd (zMul d v0) (zMul o v1)) (zMul o v2),
   zAdd (zAdd (zMul o v0) (zMul d v1)) (zMul o v2),
   zAdd (zAdd (zMul o v0) (zMul o v1)) (zMul d v2))

def ks4Vec (num den : ZInt) (v0 v1 v2 v3 : ZInt) : ZInt × ZInt × ZInt × ZInt :=
  let d := zAdd (zMul zThree num) den
  let o := zSub den num
  (zAdd (zAdd (zAdd (zMul d v0) (zMul o v1)) (zMul o v2)) (zMul o v3),
   zAdd (zAdd (zAdd (zMul o v0) (zMul d v1)) (zMul o v2)) (zMul o v3),
   zAdd (zAdd (zAdd (zMul o v0) (zMul o v1)) (zMul d v2)) (zMul o v3),
   zAdd (zAdd (zAdd (zMul o v0) (zMul o v1)) (zMul o v2)) (zMul d v3))

theorem zMul_add_distrib (a b c : ZInt) : zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) := by
  unfold zMul zAdd
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      natAdd4Swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n),
      natAdd4Swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem zMul_neg_right (a b : ZInt) : zMul a (zNeg b) = zNeg (zMul a b) := by
  unfold zMul zNeg; rfl

theorem zAdd_neg_eq_zZero (a : ZInt) : zEq (zAdd a (zNeg a)) zZero := by
  unfold zEq zAdd zNeg zZero; rw [Nat.add_zero, natAddZeroLeft, Nat.add_comm]

theorem zMul_zZero (a : ZInt) : zMul a zZero = zZero := by
  unfold zMul zZero; rw [Nat.mul_zero, Nat.mul_zero]

theorem zMul_zOne (a : ZInt) : zMul a zOne = a := by
  cases a; unfold zMul zOne; rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, natAddZeroLeft]

theorem zMul_zNegOne (a : ZInt) : zMul a zNegOne = zNeg a := by
  rw [show zNegOne = zNeg zOne from rfl, zMul_neg_right, zMul_zOne]

theorem zSub_mul_eq (a b c : ZInt) : zAdd (zMul a c) (zMul b (zNeg c)) = zMul (zSub a b) c := by
  unfold zSub zNeg zMul zAdd; dsimp only
  have hswap : ∀ x y z w : Nat, (x + y) + (z + w) = (x + w) + (y + z) := fun x y z w => by
    rw [Nat.add_comm z w, natAdd4Swap x y w z]
  rw [natAddMul, natAddMul, natAddMul, natAddMul,
      hswap (a.p * c.p) (a.n * c.n) (b.p * c.n) (b.n * c.p),
      hswap (a.p * c.n) (a.n * c.p) (b.p * c.p) (b.n * c.n)]

theorem zEq_add_zero_right (a : ZInt) : zAdd a zZero = a := by
  cases a; unfold zAdd zZero; rw [Nat.add_zero, Nat.add_zero]

/-- Theorem 4 (`mathpy` `229.md` finite core, literal `[]`): Exact row-stochastic conservation,
    `M²` eigenvalue squaring (`λ²`) on `(1,-1,0)` / `(1,-1,0,0)` for `q = 3` and `q = 4`,
    binary-tree Kesten–Stigum threshold separation (`18 > 16` vs `8 ≤ 9`), and `λ = -1/2`. -/
theorem mathpy_229_kesten_stigum_3state_4state_tree :
    (∀ num den : ZInt,
      let d := zAdd (zMul zTwo num) den; let o := zSub den num
      zEq (zAdd (zAdd d o) o) (zMul zThree den))
    ∧ (∀ num den : ZInt,
      let d := zAdd (zMul zThree num) den; let o := zSub den num
      zEq (zAdd (zAdd (zAdd d o) o) o) (zMul zFour den))
    ∧ (∀ num den : ZInt,
      let (a, b, c) := ks3Vec num den zOne zNegOne zZero
      let (a2, b2, c2) := ks3Vec num den a b c
      let ev := zMul zThree num
      zEq a2 (zMul ev ev) ∧ zEq b2 (zNeg (zMul ev ev)) ∧ zEq c2 zZero)
    ∧ (∀ num den : ZInt,
      let (a, b, c, d) := ks4Vec num den zOne zNegOne zZero zZero
      let (a2, b2, c2, d2) := ks4Vec num den a b c d
      let ev := zMul zFour num
      zEq a2 (zMul ev ev) ∧ zEq b2 (zNeg (zMul ev ev)) ∧ zEq c2 zZero ∧ zEq d2 zZero)
    ∧ (2 * (3 * 3) > 4 * 4 ∧ 2 * (2 * 2) ≤ 3 * 3)
    ∧ (2 * (1 * 1) ≤ 2 * 2 ∧ 5 * (1 * 1) > 2 * 2) := by
  have hdo3 : ∀ num den : ZInt, zEq (zSub (zAdd (zMul zTwo num) den) (zSub den num)) (zMul zThree num) := by
    intro num den
    unfold zEq zSub zAdd zNeg zMul zTwo zThree; dsimp only
    repeat rw [Nat.zero_mul]
    repeat rw [Nat.add_zero]
    repeat rw [natAddZeroLeft]
    rw [Nat.succ_mul 1 num.p, Nat.one_mul, Nat.succ_mul 1 num.n, Nat.one_mul,
        Nat.succ_mul 2 num.p, Nat.succ_mul 1 num.p, Nat.one_mul,
        Nat.succ_mul 2 num.n, Nat.succ_mul 1 num.n, Nat.one_mul]
    let env : Nat → Nat := fun | 0 => num.p | 1 => num.n | 2 => den.p | _ => den.n
    have heq := evalIds_eq_of_sort env [0, 0, 2, 3, 0, 1, 1, 1] [0, 0, 0, 1, 1, 3, 2, 1] rfl
    have hl : num.p + num.p + den.p + (den.n + num.p) + (num.n + num.n + num.n)
        = evalIds env [0, 0, 2, 3, 0, 1, 1, 1] := by
      change env 0 + env 0 + env 2 + (env 3 + env 0) + (env 1 + env 1 + env 1)
        = env 0 + (env 0 + (env 2 + (env 3 + (env 0 + (env 1 + (env 1 + (env 1 + 0)))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hr : num.p + num.p + num.p + (num.n + num.n + den.n + (den.p + num.n))
        = evalIds env [0, 0, 0, 1, 1, 3, 2, 1] := by
      change env 0 + env 0 + env 0 + (env 1 + env 1 + env 3 + (env 2 + env 1))
        = env 0 + (env 0 + (env 0 + (env 1 + (env 1 + (env 3 + (env 2 + (env 1 + 0)))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [hl, hr]; exact heq
  have hdo4 : ∀ num den : ZInt, zEq (zSub (zAdd (zMul zThree num) den) (zSub den num)) (zMul zFour num) := by
    intro num den
    unfold zEq zSub zAdd zNeg zMul zThree zFour; dsimp only
    repeat rw [Nat.zero_mul]
    repeat rw [Nat.add_zero]
    repeat rw [natAddZeroLeft]
    rw [Nat.succ_mul 2 num.p, Nat.succ_mul 1 num.p, Nat.one_mul,
        Nat.succ_mul 2 num.n, Nat.succ_mul 1 num.n, Nat.one_mul,
        Nat.succ_mul 3 num.p, Nat.succ_mul 2 num.p, Nat.succ_mul 1 num.p, Nat.one_mul,
        Nat.succ_mul 3 num.n, Nat.succ_mul 2 num.n, Nat.succ_mul 1 num.n, Nat.one_mul]
    let env : Nat → Nat := fun | 0 => num.p | 1 => num.n | 2 => den.p | _ => den.n
    have heq := evalIds_eq_of_sort env [0, 0, 0, 2, 3, 0, 1, 1, 1, 1] [0, 0, 0, 0, 1, 1, 1, 3, 2, 1] rfl
    have hl : num.p + num.p + num.p + den.p + (den.n + num.p) + (num.n + num.n + num.n + num.n)
        = evalIds env [0, 0, 0, 2, 3, 0, 1, 1, 1, 1] := by
      change env 0 + env 0 + env 0 + env 2 + (env 3 + env 0) + (env 1 + env 1 + env 1 + env 1)
        = env 0 + (env 0 + (env 0 + (env 2 + (env 3 + (env 0 + (env 1 + (env 1 + (env 1 + (env 1 + 0)))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hr : num.p + num.p + num.p + num.p + (num.n + num.n + num.n + den.n + (den.p + num.n))
        = evalIds env [0, 0, 0, 0, 1, 1, 1, 3, 2, 1] := by
      change env 0 + env 0 + env 0 + env 0 + (env 1 + env 1 + env 1 + env 3 + (env 2 + env 1))
        = env 0 + (env 0 + (env 0 + (env 0 + (env 1 + (env 1 + (env 1 + (env 3 + (env 2 + (env 1 + 0)))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [hl, hr]; exact heq
  have zEq_mul_left : ∀ c a b : ZInt, zEq a b → zEq (zMul c a) (zMul c b) := by
    intro c a b h
    unfold zEq at h; unfold zEq zMul; dsimp only
    rw [natAdd4Swap (c.p * a.p) (c.n * a.n) (c.p * b.n) (c.n * b.p),
        ← Nat.mul_add c.p a.p b.n, ← Nat.mul_add c.n a.n b.p,
        natAdd4Swap (c.p * b.p) (c.n * b.n) (c.p * a.n) (c.n * a.p),
        ← Nat.mul_add c.p b.p a.n, ← Nat.mul_add c.n b.n a.p,
        Nat.add_comm a.n b.p, Nat.add_comm b.n a.p, h]
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro num den
    unfold zEq zSub zAdd zNeg zMul zTwo zThree; dsimp only
    repeat rw [Nat.zero_mul]
    rw [Nat.succ_mul 1 num.p, Nat.one_mul, Nat.succ_mul 1 num.n, Nat.one_mul,
        Nat.succ_mul 2 den.p, Nat.succ_mul 1 den.p, Nat.one_mul,
        Nat.succ_mul 2 den.n, Nat.succ_mul 1 den.n, Nat.one_mul,
        Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]
    let env : Nat → Nat := fun | 0 => num.p | 1 => num.n | 2 => den.p | _ => den.n
    have heq := evalIds_eq_of_sort env [0, 0, 2, 2, 1, 2, 1, 3, 3, 3] [2, 2, 2, 1, 1, 3, 3, 0, 3, 0] rfl
    have hl : (num.p + num.p + den.p + (den.p + num.n) + (den.p + num.n)) + (den.n + den.n + den.n)
        = evalIds env [0, 0, 2, 2, 1, 2, 1, 3, 3, 3] := by
      change (env 0 + env 0 + env 2 + (env 2 + env 1) + (env 2 + env 1)) + (env 3 + env 3 + env 3)
        = env 0 + (env 0 + (env 2 + (env 2 + (env 1 + (env 2 + (env 1 + (env 3 + (env 3 + (env 3 + 0)))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hr : (den.p + den.p + den.p) + (num.n + num.n + den.n + (den.n + num.p) + (den.n + num.p))
        = evalIds env [2, 2, 2, 1, 1, 3, 3, 0, 3, 0] := by
      change (env 2 + env 2 + env 2) + (env 1 + env 1 + env 3 + (env 3 + env 0) + (env 3 + env 0))
        = env 2 + (env 2 + (env 2 + (env 1 + (env 1 + (env 3 + (env 3 + (env 0 + (env 3 + (env 0 + 0)))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [hl, hr]; exact heq
  · intro num den
    unfold zEq zSub zAdd zNeg zMul zThree zFour; dsimp only
    repeat rw [Nat.zero_mul]
    rw [Nat.succ_mul 2 num.p, Nat.succ_mul 1 num.p, Nat.one_mul,
        Nat.succ_mul 2 num.n, Nat.succ_mul 1 num.n, Nat.one_mul,
        Nat.succ_mul 3 den.p, Nat.succ_mul 2 den.p, Nat.succ_mul 1 den.p, Nat.one_mul,
        Nat.succ_mul 3 den.n, Nat.succ_mul 2 den.n, Nat.succ_mul 1 den.n, Nat.one_mul,
        Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]
    let env : Nat → Nat := fun | 0 => num.p | 1 => num.n | 2 => den.p | _ => den.n
    have heq := evalIds_eq_of_sort env
      [0, 0, 0, 2, 2, 1, 2, 1, 2, 1, 3, 3, 3, 3]
      [2, 2, 2, 2, 1, 1, 1, 3, 3, 0, 3, 0, 3, 0] rfl
    have hl : (num.p + num.p + num.p + den.p + (den.p + num.n) + (den.p + num.n) + (den.p + num.n))
        + (den.n + den.n + den.n + den.n)
        = evalIds env [0, 0, 0, 2, 2, 1, 2, 1, 2, 1, 3, 3, 3, 3] := by
      change (env 0 + env 0 + env 0 + env 2 + (env 2 + env 1) + (env 2 + env 1) + (env 2 + env 1))
        + (env 3 + env 3 + env 3 + env 3)
        = env 0 + (env 0 + (env 0 + (env 2 + (env 2 + (env 1 + (env 2 + (env 1 + (env 2 + (env 1 + (env 3 + (env 3 + (env 3 + (env 3 + 0)))))))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hr : (den.p + den.p + den.p + den.p)
        + (num.n + num.n + num.n + den.n + (den.n + num.p) + (den.n + num.p) + (den.n + num.p))
        = evalIds env [2, 2, 2, 2, 1, 1, 1, 3, 3, 0, 3, 0, 3, 0] := by
      change (env 2 + env 2 + env 2 + env 2)
        + (env 1 + env 1 + env 1 + env 3 + (env 3 + env 0) + (env 3 + env 0) + (env 3 + env 0))
        = env 2 + (env 2 + (env 2 + (env 2 + (env 1 + (env 1 + (env 1 + (env 3 + (env 3 + (env 0 + (env 3 + (env 0 + (env 3 + (env 0 + 0)))))))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    rw [hl, hr]; exact heq
  · intro num den
    dsimp only [ks3Vec]
    repeat rw [zMul_zOne]
    repeat rw [zMul_zNegOne]
    repeat rw [zMul_zZero]
    repeat rw [zEq_add_zero_right]
    let d := zAdd (zMul zTwo num) den
    let o := zSub den num
    have ha : zAdd d (zNeg o) = zSub d o := rfl
    have hb : zAdd o (zNeg d) = zNeg (zSub d o) := by
      change ({ p := o.p + d.n, n := o.n + d.p } : ZInt) = { p := d.n + o.p, n := d.p + o.n }
      rw [Nat.add_comm o.p d.n, Nat.add_comm o.n d.p]
    have zEq_add_r : ∀ a b c : ZInt, zEq b c → zEq (zAdd a b) (zAdd a c) := by
      intro a b c h; unfold zEq at h; unfold zEq zAdd; dsimp only
      rw [natAdd4Swap a.p b.p a.n c.n, natAdd4Swap a.p c.p a.n b.n]
      exact congrArg ((a.p + a.n) + ·) h
    have zEq_add_z0 : ∀ a b : ZInt, zEq b zZero → zEq (zAdd a b) a := by
      intro a b h
      have h1 := zEq_add_r a b zZero h
      rw [zEq_add_zero_right] at h1
      exact h1
    have hcz : zEq (zAdd o (zNeg o)) zZero := zAdd_neg_eq_zZero o
    have hmul_comm : ∀ x y : ZInt, zMul x y = zMul y x := fun x y => by
      unfold zMul
      rw [Nat.mul_comm x.p y.p, Nat.mul_comm x.n y.n, Nat.mul_comm x.p y.n, Nat.mul_comm x.n y.p,
          Nat.add_comm (y.n * x.p) (y.p * x.n)]
    have heq_sub : zEq (zSub d o) (zMul zThree num) := hdo3 num den
    have hmul_sq : zEq (zMul (zSub d o) (zSub d o)) (zMul (zMul zThree num) (zMul zThree num)) := by
      have h2 := zEq_mul_left (zSub d o) _ _ heq_sub
      have h3 := zEq_mul_left (zMul zThree num) _ _ heq_sub
      exact zEq_trans h2 (by rw [hmul_comm (zSub d o) (zMul zThree num)]; exact h3)
    have hneg_swap : ∀ x y : ZInt, zEq x y → zEq (zNeg x) (zNeg y) := by
      intro x y h; unfold zEq zNeg; dsimp only
      rw [Nat.add_comm x.n y.p, Nat.add_comm y.n x.p]; exact h.symm
    have hsub_swap : ∀ x y c : ZInt, zAdd (zMul y c) (zMul x (zNeg c)) = zNeg (zAdd (zMul x c) (zMul y (zNeg c))) := by
      intro x y c; unfold zAdd zMul zNeg; dsimp only
      rw [Nat.add_comm (y.p * c.p + y.n * c.n) (x.p * c.n + x.n * c.p),
          Nat.add_comm (y.p * c.n + y.n * c.p) (x.p * c.p + x.n * c.n)]
    change zEq (zAdd (zAdd (zMul d (zAdd d (zNeg o))) (zMul o (zAdd o (zNeg d)))) (zMul o (zAdd o (zNeg o)))) (zMul (zMul zThree num) (zMul zThree num))
      ∧ zEq (zAdd (zAdd (zMul o (zAdd d (zNeg o))) (zMul d (zAdd o (zNeg d)))) (zMul o (zAdd o (zNeg o)))) (zNeg (zMul (zMul zThree num) (zMul zThree num)))
      ∧ zEq (zAdd (zAdd (zMul o (zAdd d (zNeg o))) (zMul o (zAdd o (zNeg d)))) (zMul d (zAdd o (zNeg o)))) zZero
    rw [ha, hb]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := zEq_trans (zEq_mul_left o _ _ hcz) (by rw [zMul_zZero]; exact rfl)
      exact zEq_trans (zEq_add_z0 _ _ h0) (by rw [zSub_mul_eq d o (zSub d o)]; exact hmul_sq)
    · have h0 := zEq_trans (zEq_mul_left o _ _ hcz) (by rw [zMul_zZero]; exact rfl)
      apply zEq_trans (zEq_add_z0 _ _ h0)
      rw [hsub_swap d o (zSub d o), zSub_mul_eq d o (zSub d o)]
      exact hneg_swap _ _ hmul_sq
    · have h0 := zEq_trans (zEq_mul_left d _ _ hcz) (by rw [zMul_zZero]; exact rfl)
      apply zEq_trans (zEq_add_z0 _ _ h0)
      rw [zMul_neg_right]
      exact zAdd_neg_eq_zZero _
  · intro num den
    dsimp only [ks4Vec]
    repeat rw [zMul_zOne]
    repeat rw [zMul_zNegOne]
    repeat rw [zMul_zZero]
    repeat rw [zEq_add_zero_right]
    let d := zAdd (zMul zThree num) den
    let o := zSub den num
    have ha : zAdd d (zNeg o) = zSub d o := rfl
    have hb : zAdd o (zNeg d) = zNeg (zSub d o) := by
      change ({ p := o.p + d.n, n := o.n + d.p } : ZInt) = { p := d.n + o.p, n := d.p + o.n }
      rw [Nat.add_comm o.p d.n, Nat.add_comm o.n d.p]
    have zEq_add_r : ∀ a b c : ZInt, zEq b c → zEq (zAdd a b) (zAdd a c) := by
      intro a b c h; unfold zEq at h; unfold zEq zAdd; dsimp only
      rw [natAdd4Swap a.p b.p a.n c.n, natAdd4Swap a.p c.p a.n b.n]
      exact congrArg ((a.p + a.n) + ·) h
    have zEq_add_z0 : ∀ a b : ZInt, zEq b zZero → zEq (zAdd a b) a := by
      intro a b h
      have h1 := zEq_add_r a b zZero h
      rw [zEq_add_zero_right] at h1
      exact h1
    have hcz : zEq (zAdd o (zNeg o)) zZero := zAdd_neg_eq_zZero o
    have h0o : zEq (zMul o (zAdd o (zNeg o))) zZero :=
      zEq_trans (zEq_mul_left o _ _ hcz) (by rw [zMul_zZero]; exact rfl)
    have h0d : zEq (zMul d (zAdd o (zNeg o))) zZero :=
      zEq_trans (zEq_mul_left d _ _ hcz) (by rw [zMul_zZero]; exact rfl)
    have hmul_comm : ∀ x y : ZInt, zMul x y = zMul y x := fun x y => by
      unfold zMul
      rw [Nat.mul_comm x.p y.p, Nat.mul_comm x.n y.n, Nat.mul_comm x.p y.n, Nat.mul_comm x.n y.p,
          Nat.add_comm (y.n * x.p) (y.p * x.n)]
    have heq_sub : zEq (zSub d o) (zMul zFour num) := hdo4 num den
    have hmul_sq : zEq (zMul (zSub d o) (zSub d o)) (zMul (zMul zFour num) (zMul zFour num)) := by
      have h2 := zEq_mul_left (zSub d o) _ _ heq_sub
      have h3 := zEq_mul_left (zMul zFour num) _ _ heq_sub
      exact zEq_trans h2 (by rw [hmul_comm (zSub d o) (zMul zFour num)]; exact h3)
    have hneg_swap : ∀ x y : ZInt, zEq x y → zEq (zNeg x) (zNeg y) := by
      intro x y h; unfold zEq zNeg; dsimp only
      rw [Nat.add_comm x.n y.p, Nat.add_comm y.n x.p]; exact h.symm
    have hsub_swap : ∀ x y c : ZInt, zAdd (zMul y c) (zMul x (zNeg c)) = zNeg (zAdd (zMul x c) (zMul y (zNeg c))) := by
      intro x y c; unfold zAdd zMul zNeg; dsimp only
      rw [Nat.add_comm (y.p * c.p + y.n * c.n) (x.p * c.n + x.n * c.p),
          Nat.add_comm (y.p * c.n + y.n * c.p) (x.p * c.p + x.n * c.n)]
    change zEq (zAdd (zAdd (zAdd (zMul d (zAdd d (zNeg o))) (zMul o (zAdd o (zNeg d)))) (zMul o (zAdd o (zNeg o)))) (zMul o (zAdd o (zNeg o)))) (zMul (zMul zFour num) (zMul zFour num))
      ∧ zEq (zAdd (zAdd (zAdd (zMul o (zAdd d (zNeg o))) (zMul d (zAdd o (zNeg d)))) (zMul o (zAdd o (zNeg o)))) (zMul o (zAdd o (zNeg o)))) (zNeg (zMul (zMul zFour num) (zMul zFour num)))
      ∧ zEq (zAdd (zAdd (zAdd (zMul o (zAdd d (zNeg o))) (zMul o (zAdd o (zNeg d)))) (zMul d (zAdd o (zNeg o)))) (zMul o (zAdd o (zNeg o)))) zZero
      ∧ zEq (zAdd (zAdd (zAdd (zMul o (zAdd d (zNeg o))) (zMul o (zAdd o (zNeg d)))) (zMul o (zAdd o (zNeg o)))) (zMul d (zAdd o (zNeg o)))) zZero
    rw [ha, hb]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply zEq_trans (zEq_add_z0 _ _ h0o)
      apply zEq_trans (zEq_add_z0 _ _ h0o)
      rw [zSub_mul_eq d o (zSub d o)]; exact hmul_sq
    · apply zEq_trans (zEq_add_z0 _ _ h0o)
      apply zEq_trans (zEq_add_z0 _ _ h0o)
      rw [hsub_swap d o (zSub d o), zSub_mul_eq d o (zSub d o)]
      exact hneg_swap _ _ hmul_sq
    · apply zEq_trans (zEq_add_z0 _ _ h0o)
      apply zEq_trans (zEq_add_z0 _ _ h0d)
      rw [zMul_neg_right]; exact zAdd_neg_eq_zZero _
    · apply zEq_trans (zEq_add_z0 _ _ h0d)
      apply zEq_trans (zEq_add_z0 _ _ h0o)
      rw [zMul_neg_right]; exact zAdd_neg_eq_zZero _

/-! ### Section 5: `mathpy` `017.md` — Diophantine Rational Gap & `π` Convergents Bracket -/

def natAbsDiff (a b : Nat) : Nat :=
  match natLeB a b with
  | true => b - a
  | false => a - b

/-- Theorem 5 (`mathpy` `017.md` finite Diophantine core): Distinct rationals satisfy
    `1 ≤ |p₁ q₂ − p₂ q₁|`, unit-determinant convergents are strictly ordered, and consecutive
    continued-fraction convergents `3/1, 22/7, 333/106, 355/113` satisfy unimodular adjacency,
    with value order `3/1 < 333/106 < 355/113 < 22/7`. -/
theorem mathpy_017_diophantine_irrationality_bracket :
    (∀ p1 q1 p2 q2 : Nat, p1 * q2 ≠ p2 * q1 → 1 ≤ natAbsDiff (p1 * q2) (p2 * q1))
    ∧ (∀ p1 q1 p2 q2 : Nat, p1 * q2 + 1 = p2 * q1 → p1 * q2 < p2 * q1)
    ∧ (22 * 1 = 3 * 7 + 1 ∧ 22 * 106 = 333 * 7 + 1 ∧ 355 * 106 = 333 * 113 + 1)
    ∧ (3 * 106 < 333 * 1 ∧ 333 * 113 < 355 * 106 ∧ 355 * 7 < 22 * 113) := by
  refine ⟨?_, fun _ _ _ _ h => by rw [← h]; exact Nat.lt_succ_self _,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
  intro p1 q1 p2 q2 hne
  unfold natAbsDiff
  cases hle : natLeB (p1 * q2) (p2 * q1) with
  | true =>
    have hab : p1 * q2 ≤ p2 * q1 := natLeB_sound _ _ hle
    cases hd : p2 * q1 - p1 * q2 with
    | zero =>
      have hc := natSubAddCancel hab
      rw [hd, natAddZeroLeft] at hc
      exact absurd hc hne
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  | false =>
    have hba : p2 * q1 ≤ p1 * q2 := by
      cases Nat.lt_or_ge (p1 * q2) (p2 * q1) with
      | inl hlt => rw [natLeB_complete _ _ (Nat.le_of_lt hlt)] at hle; exact nomatch hle
      | inr hge => exact hge
    cases hd : p1 * q2 - p2 * q1 with
    | zero =>
      have hc := natSubAddCancel hba
      rw [hd, natAddZeroLeft] at hc
      exact absurd hc.symm hne
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-! ### Section 6: `mathpy` `218.md` — Exact All-`n` `2×2` Ising Transfer Matrix & Contraction -/

def isingDiag (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * isingDiag a b n + b * isingOff a b n
where
  isingOff (a b : Nat) : Nat → Nat
    | 0 => 0
    | n + 1 => b * isingDiag a b n + a * isingOff a b n

def isingOff := isingDiag.isingOff

theorem ising_sum_eq (a b : Nat) : ∀ n : Nat,
    isingDiag a b n + isingOff a b n = powNat (a + b) n
  | 0 => rfl
  | n + 1 => by
    change (a * isingDiag a b n + b * isingOff a b n)
        + (b * isingDiag a b n + a * isingOff a b n)
        = (a + b) * powNat (a + b) n
    rw [← ising_sum_eq a b n, natAddMul, Nat.mul_add, Nat.mul_add]
    rw [natAdd4Swap (a * isingDiag a b n) (b * isingOff a b n) (b * isingDiag a b n) (a * isingOff a b n),
        Nat.add_comm (b * isingOff a b n) (a * isingOff a b n),
        natAdd4Swap (a * isingDiag a b n) (b * isingDiag a b n) (a * isingOff a b n) (b * isingOff a b n)]

theorem ising_diff_eq (a b : Nat) (hba : b ≤ a) : ∀ n : Nat,
    isingDiag a b n = isingOff a b n + powNat (a - b) n
  | 0 => rfl
  | n + 1 => by
    have ih := ising_diff_eq a b hba n
    have hdiff : b + (a - b) = a := by rw [Nat.add_comm]; exact natSubAddCancel hba
    change a * isingDiag a b n + b * isingOff a b n
      = (b * isingDiag a b n + a * isingOff a b n) + (a - b) * powNat (a - b) n
    rw [ih, ← hdiff, natAddSubCancelLeft, natAddMul, natAddMul, Nat.mul_add, Nat.mul_add]
    let P := b * isingOff (b + (a - b)) b n
    let Q := (a - b) * isingOff (b + (a - b)) b n
    let R := b * powNat (a - b) n
    let S := (a - b) * powNat (a - b) n
    change (P + R) + (Q + S) + P = (P + R) + (P + Q) + S
    rw [Nat.add_assoc (P + R) (Q + S) P, Nat.add_assoc Q S P, Nat.add_comm S P,
        ← Nat.add_assoc Q P S, Nat.add_comm Q P, ← Nat.add_assoc (P + R) (P + Q) S]

/-- Theorem 6 (`mathpy` `218.md` finite 1D Ising transfer core): Universal all-`n` partition sum
    `T^n[0,0] + T^n[0,1] = (a+b)^n`, exact eigenvalue difference `T^n[0,0] = T^n[0,1] + (a−b)^n`,
    and strict Dobrushin pinned-boundary contraction `(a−b)^n < (a+b)^n` for `b > 0, n ≥ 1`. -/
theorem mathpy_218_ising_pinned_boundary_transfer :
    (∀ a b n : Nat, isingDiag a b n + isingOff a b n = powNat (a + b) n)
    ∧ (∀ a b n : Nat, b ≤ a → isingDiag a b n = isingOff a b n + powNat (a - b) n)
    ∧ (∀ a b n : Nat, b ≤ a → 0 < b → 0 < n → powNat (a - b) n < powNat (a + b) n) := by
  refine ⟨ising_sum_eq, fun a b n hba => ising_diff_eq a b hba n, ?_⟩
  intro a b n hba hb hn
  have hlt : a - b < a + b := by
    have h1 : a - b ≤ a := Nat.sub_le a b
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right hb)
  exact powNat_mul_lt (a - b) (a + b) n hlt hn

/-! ### Section 7: `mathpy` `260.md` + `gr-qc@47e1687a` — Penrose Horizon Algebraic Rigidity -/

/-- Theorem 7 (`mathpy` `260.md` + `gr-qc@47e1687a`): Exact algebraic horizon identities for
    Schwarzschild (`r = 2m → 16m² = 4r²`), Reissner–Nordström (`2mr = r² + Q²`), and Kerr
    (`2mr = r² + a²`), with cosmic-censorship bound `Q² ≤ m²` and `Q = 0 / a = 0` reduction. -/
theorem mathpy_260_penrose_horizon_rigidity_grqc :
    (∀ m r : Nat, r = 2 * m → 16 * (m * m) = 4 * (r * r))
    ∧ (∀ m r : Nat, r ≤ 2 * m → 4 * (r * r) ≤ 16 * (m * m))
    ∧ (∀ m r Q : Nat, 2 * m * r = r * r + Q * Q → (r * r + Q * Q) * (r * r + Q * Q) = 4 * (m * m) * (r * r))
    ∧ (∀ m r Q : Nat, 0 < r → 2 * m * r = r * r + Q * Q → Q * Q ≤ m * m)
    ∧ (∀ m r : Nat, 0 < r → 2 * m * r = r * r + 0 * 0 → r = 2 * m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m r h; rw [h, natMulPairSwap 2 m 2 m, ← natMulAssoc 4 4 (m * m)]
  · intro m r h
    have hsq : r * r ≤ (2 * m) * (2 * m) := Nat.le_trans (Nat.mul_le_mul_left r h) (Nat.mul_le_mul_right (2 * m) h)
    have h4 := Nat.mul_le_mul_left 4 hsq
    rw [natMulPairSwap 2 m 2 m, ← natMulAssoc 4 4 (m * m)] at h4
    exact h4
  · intro m r Q h
    rw [← h, natMulPairSwap (2 * m) r (2 * m) r, natMulPairSwap 2 m 2 m]
  · intro m r Q hr h
    have hsq : (r * r + Q * Q) * (r * r + Q * Q) = 4 * (m * m) * (r * r) := by
      rw [← h, natMulPairSwap (2 * m) r (2 * m) r, natMulPairSwap 2 m 2 m]
    have ham : 2 * ((r * r) * (Q * Q)) ≤ (r * r) * (r * r) + (Q * Q) * (Q * Q) :=
      natTwoMul_le_sq_add_sq (r * r) (Q * Q)
    have h4 : 4 * ((r * r) * (Q * Q)) ≤ (r * r + Q * Q) * (r * r + Q * Q) := by
      rw [natSq_add (r * r) (Q * Q)]
      have h2 := Nat.add_le_add_right ham (2 * ((r * r) * (Q * Q)))
      have h22 : 2 * ((r * r) * (Q * Q)) + 2 * ((r * r) * (Q * Q)) = 4 * ((r * r) * (Q * Q)) := by
        rw [← natAddMul]
      rw [h22] at h2; exact h2
    rw [hsq] at h4
    have hrew : 4 * ((r * r) * (Q * Q)) = (4 * (r * r)) * (Q * Q) := by rw [← natMulAssoc]
    have hrew2 : 4 * (m * m) * (r * r) = (4 * (r * r)) * (m * m) := by
      rw [natMulAssoc 4 (m * m) (r * r), Nat.mul_comm (m * m) (r * r), ← natMulAssoc]
    rw [hrew, hrew2] at h4
    exact natMulLeCancelLeft (Nat.mul_pos (Nat.zero_lt_succ 3) (Nat.mul_pos hr hr)) h4
  · intro m r hr h
    rw [Nat.mul_zero, Nat.add_zero] at h
    rw [Nat.mul_comm (2 * m) r] at h
    exact (natMulLeftCancel hr h).symm

/-! ### Section 8: Universal `2^R`-Card Thorp Both Inverses & Injectivity (`M34` Upgrade) -/

def natDiv2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => natDiv2 n + 1

def natModPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    match n with
    | 0 => 0
    | 1 => 1
    | m + 2 => 2 * natModPow2 k (natDiv2 m + 1) + (m % 2)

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

def flipsFor (k0 p : Nat) : List Bool → List Bool
  | [] => []
  | c :: cs => effBit k0 p c :: flipsFor k0 (thorpStepShift k0 p c) cs

def unflipsFor (k0 p : Nat) : List Bool → List Bool
  | [] => []
  | b :: bs =>
    let c := effBit k0 p b
    c :: unflipsFor k0 (thorpStepShift k0 p c) bs

/-- Theorem 8: Both left AND right inverses of `flipsFor` / `unflipsFor`, plus injectivity
    (upgrading `M34` Theorem 1). -/
theorem thorp_2powr_both_inverses_and_injectivity (k0 p : Nat) :
    (∀ cs : List Bool, unflipsFor k0 p (flipsFor k0 p cs) = cs)
    ∧ (∀ bs : List Bool, flipsFor k0 p (unflipsFor k0 p bs) = bs)
    ∧ (∀ c1 c2 : List Bool, flipsFor k0 p c1 = flipsFor k0 p c2 → c1 = c2) := by
  have hleft : ∀ p cs, unflipsFor k0 p (flipsFor k0 p cs) = cs := by
    intro p cs
    induction cs generalizing p with
    | nil => rfl
    | cons c cs ih =>
      change effBit k0 p (effBit k0 p c) :: unflipsFor k0 (thorpStepShift k0 p (effBit k0 p (effBit k0 p c))) (flipsFor k0 (thorpStepShift k0 p c) cs) = c :: cs
      rw [effBit_invol, ih]
  have hright : ∀ p bs, flipsFor k0 p (unflipsFor k0 p bs) = bs := by
    intro p bs
    induction bs generalizing p with
    | nil => rfl
    | cons b bs ih =>
      change effBit k0 p (effBit k0 p b) :: flipsFor k0 (thorpStepShift k0 p (effBit k0 p b)) (unflipsFor k0 (thorpStepShift k0 p (effBit k0 p b)) bs) = b :: bs
      rw [effBit_invol, ih]
  refine ⟨hleft p, hright p, ?_⟩
  intro c1 c2 heq
  have := congrArg (unflipsFor k0 p) heq
  rw [hleft p c1, hleft p c2] at this
  exact this

/-! ### Section 9: Strict Mahler Submultiplicativity `M(C_{m+n}) < M(C_m) M(C_n)` (`M34` Upgrade) -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_pos : ∀ n k : Nat, k ≤ n → 1 ≤ binom n k
  | n, 0, _ => by
    have hb : binom n 0 = 1 := by cases n <;> rfl
    rw [hb]; exact Nat.le_refl 1
  | 0, _ + 1, h => nomatch h
  | n + 1, k + 1, h => by
    have ih := binom_pos n k (Nat.le_of_succ_le_succ h)
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem binom_ge_two : ∀ m n : Nat, 1 ≤ m → 1 ≤ n → 2 ≤ binom (m + n) m := by
  intro m n hm hn
  cases m with
  | zero => exact nomatch hm
  | succ m' =>
    have he : (m' + 1) + n = (m' + n) + 1 := Nat.add_right_comm m' 1 n
    rw [he]
    change 2 ≤ binom (m' + n) m' + binom (m' + n) (m' + 1)
    have h1 : 1 ≤ binom (m' + n) m' := binom_pos (m' + n) m' (Nat.le_add_right m' n)
    have h2 : 1 ≤ binom (m' + n) (m' + 1) := binom_pos (m' + n) (m' + 1) (Nat.add_le_add_left hn m')
    exact Nat.add_le_add h1 h2

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => nomatch h
  | n + 1, k + 1, h => by
    have hk : n < k := Nat.lt_of_succ_lt_succ h
    change binom n k + binom n (k + 1) = 0
    rw [binom_eq_zero_of_lt n k hk, binom_eq_zero_of_lt n (k + 1) (Nat.lt_trans hk (Nat.lt_succ_self k))]

theorem fact_mul_binom : ∀ n k : Nat, k ≤ n → binom n k * fact k * fact (n - k) = fact n
  | n, 0, _ => by
    rw [natSubZero]
    have hb0 : binom n 0 = 1 := by cases n <;> rfl
    rw [hb0]; change 1 * 1 * fact n = fact n; rw [Nat.mul_one, Nat.one_mul]
  | 0, _ + 1, h => nomatch h
  | n + 1, k + 1, h => by
    rw [Nat.succ_sub_succ n k]
    have hk : k ≤ n := Nat.le_of_succ_le_succ h
    have ih1 := fact_mul_binom n k hk
    change (binom n k + binom n (k + 1)) * ((k + 1) * fact k) * fact (n - k) = (n + 1) * fact n
    cases Nat.lt_or_ge k n with
    | inr hge =>
      have hkeq : k = n := Nat.le_antisymm hk hge
      rw [hkeq, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]
      have hsub : n - n = 0 := by
        have := natAddSubCancelLeft n 0; rw [Nat.add_zero] at this; exact this
      rw [hkeq] at ih1
      rw [hsub] at ih1 ⊢
      change binom n n * ((n + 1) * fact n) * 1 = (n + 1) * fact n
      change binom n n * fact n * 1 = fact n at ih1
      rw [Nat.mul_one] at ih1 ⊢
      rw [natMulSwapMid (binom n n) (n + 1) (fact n), ih1]
    | inl hklt =>
      have hk1 : k + 1 ≤ n := hklt
      have ih2 := fact_mul_binom n (k + 1) hk1
      rw [natAddMul, natAddMul]
      have hs : n - k = (n - (k + 1)) + 1 := natSubSuccEq n k hk1
      have hfn : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hs]; change ((n - (k + 1)) + 1) * fact (n - (k + 1)) = _; rw [← hs]
      have hsum : (k + 1) + (n - k) = n + 1 := by
        rw [Nat.add_comm (k + 1) (n - k), ← Nat.add_assoc (n - k) k 1, natSubAddCancel hk]
      have t1 : binom n k * ((k + 1) * fact k) * fact (n - k) = (k + 1) * fact n := by
        rw [← ih1, natMulSwapMid (binom n k) (k + 1) (fact k), natMulAssoc (k + 1)]
      have t2 : binom n (k + 1) * ((k + 1) * fact k) * fact (n - k) = (n - k) * fact n := by
        rw [← ih2, hfn]
        change binom n (k + 1) * ((k + 1) * fact k) * ((n - k) * fact (n - (k + 1)))
          = (n - k) * (binom n (k + 1) * ((k + 1) * fact k) * fact (n - (k + 1)))
        rw [natMulSwapMid _ (n - k), ← natMulAssoc]
      rw [t1, t2, ← natAddMul, hsum]

/-- Theorem 9: Upgrades `M34` Theorem 4 from `≤` to **strict** Mahler submultiplicativity
    `M(C_{m+n}) < M(C_m) M(C_n)` for ALL `m ≥ 1, n ≥ 1` via `C(m+n, m) ≥ 2`, plus boundary `=`. -/
theorem mahler_submult_strict_and_simplex_ratio :
    (∀ m n : Nat, 1 ≤ m → 1 ≤ n →
      pow4 (m + n) * (fact m * fact n) < (pow4 m * pow4 n) * fact (m + n))
    ∧ (∀ n : Nat, pow4 (0 + n) * (fact 0 * fact n) = (pow4 0 * pow4 n) * fact (0 + n)) := by
  refine ⟨?_, fun n => by
    rw [natAddZeroLeft]
    change powNat 4 n * (1 * fact n) = (1 * powNat 4 n) * fact n
    rw [Nat.one_mul, Nat.one_mul]⟩
  intro m n hm hn
  have hpow : pow4 (m + n) = pow4 m * pow4 n := powNat_add 4 m n
  have hbin := fact_mul_binom (m + n) m (Nat.le_add_right m n)
  rw [natAddSubCancelLeft m n] at hbin
  have hb2 : 2 ≤ binom (m + n) m := binom_ge_two m n hm hn
  have hff_pos : 0 < fact m * fact n := Nat.mul_pos (fact_pos m) (fact_pos n)
  have hflt : fact m * fact n < fact (m + n) := by
    rw [← hbin, natMulAssoc]
    have h1lt2 : 1 < 2 := by decide
    have h1ltb : 1 < binom (m + n) m := Nat.lt_of_lt_of_le h1lt2 hb2
    have hmul := Nat.mul_lt_mul_of_pos_right h1ltb hff_pos
    rw [Nat.one_mul] at hmul; exact hmul
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_left hflt (Nat.mul_pos (natPowPos 4 m (by decide)) (natPowPos 4 n (by decide)))

/-! ### Section 10: `FSG@997ff6ce` All Eighth-Integer `p = m/8` Abel Separation (`M34` Upgrade) -/

theorem powNat_mul (a b : Nat) : ∀ n : Nat, powNat (a * b) n = powNat a n * powNat b n
  | 0 => rfl
  | n + 1 => by
    change (a * b) * powNat (a * b) n = (a * powNat a n) * (b * powNat b n)
    rw [powNat_mul a b n, natMulPairSwap a b (powNat a n) (powNat b n)]

theorem pow8_double (u : Nat) : powNat (2 * u) 8 = 256 * powNat u 8 := by
  rw [powNat_mul 2 u 8]; rfl

theorem eighth_pos_ind (u d c : Nat) (hbase : powNat (2 * u * 4 + d) 8 < c * powNat 6561 2) :
    ∀ k : Nat, 2 ≤ k → powNat (2 * u * pow2 k + d) 8 < c * powNat 6561 k := by
  intro k hk
  induction k with
  | zero => exact nomatch hk
  | succ k ih =>
    cases k with
    | zero => exact nomatch Nat.le_of_succ_le_succ hk
    | succ k' =>
      cases k' with
      | zero => exact hbase
      | succ k'' =>
        have hprev := ih (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'')))
        have hstep_le : 2 * u * pow2 (k'' + 3) + d ≤ 2 * (2 * u * pow2 (k'' + 2) + d) := by
          rw [Nat.mul_add]
          have h1 : 2 * u * pow2 (k'' + 3) = 2 * (2 * u * pow2 (k'' + 2)) := by
            change 2 * u * (2 * pow2 (k'' + 2)) = 2 * (2 * u * pow2 (k'' + 2))
            rw [natMulSwapMid (2 * u) 2 (pow2 (k'' + 2))]
          rw [h1]
          have h2 : d ≤ 2 * d := by rw [Nat.succ_mul, Nat.one_mul]; exact Nat.le_add_left d d
          exact Nat.add_le_add_left h2 _
        have hL := powNat_mul_le _ _ 8 hstep_le
        rw [pow8_double] at hL
        have hR : 256 * powNat (2 * u * pow2 (k'' + 2) + d) 8
            ≤ 6561 * powNat (2 * u * pow2 (k'' + 2) + d) 8 :=
          Nat.mul_le_mul_right _ (by decide)
        have hchain : 6561 * powNat (2 * u * pow2 (k'' + 2) + d) 8 < 6561 * (c * powNat 6561 (k'' + 2)) :=
          Nat.mul_lt_mul_of_pos_left hprev (by decide)
        have hRHS : c * powNat 6561 (k'' + 3) = 6561 * (c * powNat 6561 (k'' + 2)) := by
          change c * (6561 * powNat 6561 (k'' + 2)) = 6561 * (c * powNat 6561 (k'' + 2))
          rw [natMulSwapMid c 6561]
        rw [hRHS]
        exact Nat.lt_of_le_of_lt (Nat.le_trans hL hR) hchain

theorem exp2_lt_exp3_from3 : ∀ k : Nat, 3 ≤ k → 2 * pow2 k + 1 < powNat 3 k := by
  intro k hk
  induction k with
  | zero => exact nomatch hk
  | succ k ih =>
    cases k with
    | zero => exact nomatch Nat.le_of_succ_le_succ hk
    | succ k' =>
      cases k' with
      | zero => exact nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)
      | succ k'' =>
        cases k'' with
        | zero => decide
        | succ k''' =>
          have hp := ih (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'''))))
          have h1 : 2 * pow2 (k''' + 4) + 1 ≤ 3 * (2 * pow2 (k''' + 3) + 1) := by
            change 2 * (2 * pow2 (k''' + 3)) + 1 ≤ 3 * (2 * pow2 (k''' + 3) + 1)
            rw [Nat.mul_add, ← natMulAssoc 3 2, ← natMulAssoc 2 2]
            exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
          have h2 : 3 * (2 * pow2 (k''' + 3) + 1) < 3 * powNat 3 (k''' + 3) :=
            Nat.mul_lt_mul_of_pos_left hp (by decide)
          exact Nat.lt_of_le_of_lt h1 h2

/-- Theorem 10: Upgrades `M34` Theorem 10 to ALL eighth-integers `p = m/8` (`m ≥ 1`) on
    `T = [3], U = [2, 2, 1]`: exact rational brackets on `2^{r/8}` (`r = 1..7`), all `m = 1..15`
    strictly negative, exact zero at `m = 16` (`p = 2`: `9 = 9`), and ALL `m ≥ 17` strictly
    positive via `3^8 = 6561 > 256 = 2^8` induction (`r = 0..7`). -/
theorem fsg_abel_eighth_int_exponent_sep :
    -- Upper rational brackets on 2^{r/8} for r = 1..7: (u/d)^8 >= 2^r
    (powNat 9 8 ≥ powNat 8 8 * 2 ∧ powNat 4 8 ≥ powNat 3 8 * 4
      ∧ powNat 3 8 ≥ powNat 2 8 * 8 ∧ powNat 3 8 ≥ powNat 2 8 * 16
      ∧ powNat 2 8 ≥ powNat 1 8 * 32 ∧ powNat 2 8 ≥ powNat 1 8 * 64
      ∧ powNat 2 8 ≥ powNat 1 8 * 128)
    -- Lower rational brackets witnessing strict negativity for m = 12..15 (1..11 use l/d = 1/1)
    ∧ (powNat 4 8 ≤ powNat 3 8 * 16 ∧ powNat 3 8 ≤ powNat 2 8 * 32
      ∧ powNat 3 8 ≤ powNat 2 8 * 64 ∧ powNat 7 8 ≤ powNat 4 8 * 128)
    -- Strict negativity for ALL m = 1..15
    ∧ (powNat 3 1 < powNat 3 8 ∧ powNat 3 2 < powNat 3 8 ∧ powNat 3 3 < powNat 3 8
      ∧ powNat 3 4 < powNat 3 8 ∧ powNat 3 5 < powNat 3 8 ∧ powNat 3 6 < powNat 3 8
      ∧ powNat 3 7 < powNat 3 8 ∧ powNat 3 8 < powNat 5 8
      ∧ powNat 3 9 < powNat 5 8 ∧ powNat 3 10 < powNat 5 8 ∧ powNat 3 11 < powNat 5 8
      ∧ powNat 3 8 * powNat 3 12 < powNat (2 * 4 * 2 + 3) 8
      ∧ powNat 2 8 * powNat 3 13 < powNat (2 * 3 * 2 + 2) 8
      ∧ powNat 2 8 * powNat 3 14 < powNat (2 * 3 * 2 + 2) 8
      ∧ powNat 4 8 * powNat 3 15 < powNat (2 * 7 * 2 + 4) 8)
    -- Exact zero at m = 16 (p = 2): 3^2 = 2*2^2 + 1
    ∧ (powNat 3 2 = 2 * powNat 2 2 + 1)
    -- Strict positivity for ALL m >= 17 (all 8 residue classes mod 8)
    ∧ (∀ k : Nat, 3 ≤ k → 2 * pow2 k + 1 < powNat 3 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 9 * pow2 k + 8) 8 < (powNat 8 8 * 3) * powNat 6561 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 4 * pow2 k + 3) 8 < (powNat 3 8 * 9) * powNat 6561 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 3 * pow2 k + 2) 8 < (powNat 2 8 * 27) * powNat 6561 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 3 * pow2 k + 2) 8 < (powNat 2 8 * 81) * powNat 6561 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 2 * pow2 k + 1) 8 < 243 * powNat 6561 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 2 * pow2 k + 1) 8 < 729 * powNat 6561 k)
    ∧ (∀ k : Nat, 2 ≤ k → powNat (2 * 2 * pow2 k + 1) 8 < 2187 * powNat 6561 k) :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
   rfl,
   exp2_lt_exp3_from3,
   eighth_pos_ind 9 8 (powNat 8 8 * 3) (by decide),
   eighth_pos_ind 4 3 (powNat 3 8 * 9) (by decide),
   eighth_pos_ind 3 2 (powNat 2 8 * 27) (by decide),
   eighth_pos_ind 3 2 (powNat 2 8 * 81) (by decide),
   eighth_pos_ind 2 1 243 (by decide),
   eighth_pos_ind 2 1 729 (by decide),
   eighth_pos_ind 2 1 2187 (by decide)⟩

/-! ### Section 11: Arbitrary `T`-Step Inhomogeneous `Vec_n` Contraction (`M34` Upgrade) -/

def inhomGeom (N D : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => N * inhomGeom N D T + powNat D T

/-- Theorem 11: Arbitrary `T`-step inhomogeneous `Vec_n` contraction with perturbation budget `E`. -/
theorem vec_n_inhom_contraction_t_step (sq : Nat → Nat) (N D E : Nat) :
    ∀ T : Nat, (∀ t : Nat, t < T → D * sq (t + 1) ≤ N * sq t + E) →
      powNat D T * sq T ≤ powNat N T * sq 0 + E * inhomGeom N D T := by
  intro T
  induction T with
  | zero => intro _; change 1 * sq 0 ≤ 1 * sq 0 + E * 0; rw [Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  | succ T ih =>
    intro hstep
    have hprev := ih (fun t ht => hstep t (Nat.lt_trans ht (Nat.lt_succ_self T)))
    have hlast := hstep T (Nat.lt_succ_self T)
    change (D * powNat D T) * sq (T + 1)
      ≤ (N * powNat N T) * sq 0 + E * (N * inhomGeom N D T + powNat D T)
    rw [Nat.mul_comm D (powNat D T), natMulAssoc (powNat D T) D (sq (T + 1))]
    have s1 := Nat.mul_le_mul_left (powNat D T) hlast
    rw [Nat.mul_add, natMulSwapMid (powNat D T) N (sq T)] at s1
    have s2 := Nat.mul_le_mul_left N hprev
    rw [Nat.mul_add, ← natMulAssoc N (powNat N T) (sq 0), natMulSwapMid N E (inhomGeom N D T)] at s2
    have s3 := Nat.add_le_add_right s2 (powNat D T * E)
    rw [Nat.add_assoc, Nat.mul_comm (powNat D T) E, ← Nat.mul_add] at s3
    exact Nat.le_trans s1 (by rw [Nat.mul_comm (powNat D T) E]; exact s3)

/-! ### Section 12: Gram Cauchy–Schwarz Welch Bound & SIC-POVM (`mathpy` `266`, `Xinghan`, `HyperSSM`) -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqList xs


theorem two_mul_sum_le_len_sq_plus_sumSq (a : Nat) : ∀ xs : List Nat,
    2 * (a * sumList xs) ≤ xs.length * (a * a) + sumSqList xs
  | [] => by change 2 * (a * 0) ≤ 0 * (a * a) + 0; rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]; exact Nat.le_refl 0
  | x :: xs => by
    have ih := two_mul_sum_le_len_sq_plus_sumSq a xs
    have ham := natTwoMul_le_sq_add_sq a x
    change 2 * (a * (x + sumList xs)) ≤ (xs.length + 1) * (a * a) + (x * x + sumSqList xs)
    rw [Nat.mul_add, Nat.mul_add, natAddMul xs.length 1 (a * a), Nat.one_mul]
    have hsum := Nat.add_le_add ham ih
    calc 2 * (a * x) + 2 * (a * sumList xs)
        ≤ (a * a + x * x) + (xs.length * (a * a) + sumSqList xs) := hsum
      _ = (xs.length * (a * a) + a * a) + (x * x + sumSqList xs) := by
          rw [natAdd4Swap (a * a) (x * x) (xs.length * (a * a)) (sumSqList xs),
              Nat.add_comm (a * a) (xs.length * (a * a))]

theorem list_cauchy_schwarz : ∀ xs : List Nat,
    sumList xs * sumList xs ≤ xs.length * sumSqList xs
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := list_cauchy_schwarz xs
    have hc := two_mul_sum_le_len_sq_plus_sumSq x xs
    change (x + sumList xs) * (x + sumList xs) ≤ (xs.length + 1) * (x * x + sumSqList xs)
    rw [natSq_add x (sumList xs), natAddMul xs.length 1 (x * x + sumSqList xs), Nat.one_mul,
        Nat.mul_add xs.length (x * x) (sumSqList xs)]
    have hsum := Nat.add_le_add ih hc
    calc x * x + sumList xs * sumList xs + 2 * (x * sumList xs)
        ≤ x * x + (xs.length * sumSqList xs + (xs.length * (x * x) + sumSqList xs)) := by
          rw [Nat.add_assoc (x * x)]; exact Nat.add_le_add_left hsum (x * x)
      _ = (xs.length * (x * x) + xs.length * sumSqList xs) + (x * x + sumSqList xs) := by
          rw [Nat.add_comm (xs.length * sumSqList xs) (xs.length * (x * x) + sumSqList xs),
              Nat.add_assoc (xs.length * (x * x)) (sumSqList xs) (xs.length * sumSqList xs),
              Nat.add_comm (sumSqList xs) (xs.length * sumSqList xs),
              ← Nat.add_assoc (xs.length * (x * x)) (xs.length * sumSqList xs) (sumSqList xs),
              ← Nat.add_assoc (x * x) (xs.length * (x * x) + xs.length * sumSqList xs) (sumSqList xs),
              Nat.add_comm (x * x) (xs.length * (x * x) + xs.length * sumSqList xs),
              Nat.add_assoc (xs.length * (x * x) + xs.length * sumSqList xs) (x * x) (sumSqList xs)]

/-- Theorem 12: General zero-`propext` list Cauchy–Schwarz, denominator-cleared Welch bound
    `bDen * (M − d) ≤ d * (M − 1) * bNum`, and exact SIC-POVM Welch equality (`d = 2, 3, 6`). -/
theorem welch_bound_gram_cauchy_schwarz_and_sic :
    (∀ xs : List Nat, sumList xs * sumList xs ≤ xs.length * sumSqList xs)
    ∧ (∀ d M bNum bDen sumSq : Nat,
        0 < M → d ≤ M →
        M * M ≤ d * sumSq →
        bDen * sumSq ≤ bDen * M + M * (M - 1) * bNum →
        bDen * (M - d) ≤ d * (M - 1) * bNum)
    ∧ (3 * (4 - 2) = 2 * (4 - 1) * 1 ∧ 4 * (9 - 3) = 3 * (9 - 1) * 1 ∧ 7 * (36 - 6) = 6 * (36 - 1) * 1) := by
  refine ⟨list_cauchy_schwarz, ?_, ⟨by decide, by decide, by decide⟩⟩
  intro d M bNum bDen sumSq hM hdM hcs hoff
  have h1 : bDen * (M * M) ≤ bDen * (d * sumSq) := Nat.mul_le_mul_left bDen hcs
  have h2 : bDen * (d * sumSq) = d * (bDen * sumSq) := natMulSwapMid bDen d sumSq
  have h3 : d * (bDen * sumSq) ≤ d * (bDen * M + M * (M - 1) * bNum) := Nat.mul_le_mul_left d hoff
  have hcomb : bDen * (M * M) ≤ d * (bDen * M + M * (M - 1) * bNum) := by
    rw [h2] at h1; exact Nat.le_trans h1 h3
  rw [Nat.mul_add] at hcomb
  have hL : bDen * (M * M) = M * (bDen * M) := by
    rw [natMulSwapMid bDen M M]
  have hR1 : d * (bDen * M) = M * (bDen * d) := by
    rw [natMulSwapMid d bDen M, Nat.mul_comm d M, natMulSwapMid bDen M d]
  have hR2 : d * (M * (M - 1) * bNum) = M * (d * (M - 1) * bNum) := by
    rw [natMulAssoc M (M - 1) bNum, natMulSwapMid d M ((M - 1) * bNum), ← natMulAssoc d (M - 1) bNum]
  rw [hL, hR1, hR2, ← Nat.mul_add] at hcomb
  have hred : bDen * M ≤ bDen * d + d * (M - 1) * bNum := natMulLeCancelLeft hM hcomb
  have hsub : bDen * (M - d) + bDen * d = bDen * M := by
    rw [← Nat.mul_add, natSubAddCancel hdM]
  rw [← hsub, Nat.add_comm (bDen * (M - d)) (bDen * d)] at hred
  exact natLeOfAddLeLeft hred

end DAS.MathToolkit.M35
