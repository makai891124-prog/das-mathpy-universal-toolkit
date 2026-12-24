/-!
# M36_LifetimePinningMathpyQ26To30Core.lean

Cycle 9 / Phase 18 (`v0.14.0`) — **100% zero external imports (`Mathlib`-free)**, zero `Quot`,
zero `Int.*`, zero `sorry` / `admit` / `native_decide` / `unsafe` / custom axioms. All user-written
declarations of this module print literal `[]` under `#print axioms` (auto-generated `*.injEq`
lemmas are excluded and never used). 12 headline theorems — each is a *finite / toy core*, not the
full mathematical theory named in the source `mathpy` question:
1. `lifetime_pinning_gap_bound` — pointwise pinning model: blocked (`= sepLive`) if `dB - dA > Δ`;
   if `dB - dA ≤ Δ`, `+sA` exactly on `(dA, dB]`, equal outside, and the summed byte-step excess over
   any horizon `≥ dB + 1` is exactly `sA·(dB − dA) ≤ sA·Δ`;
2. `fine_theta_monotone_interpolation` — exact rational chain `0 < 1/10 < 3/20 < 1/5 < 1/4 < 3/10 < 1`;
3. `mathpy_261_anderson_finite_disorder_gershgorin` — 4-cycle Anderson quadratic form identity
   `⟨x,(−Δ_{C₄} + V + hI)x⟩ = SOS` and its nonnegativity when `h + v_i ≥ 0` (no general Gershgorin theorem);
4. `mathpy_280_voa_conformal_mobius_sl2z_core` — polynomial inequality, `SL(2,ℤ)` closure, `c_m` spot checks;
5. `mathpy_287_free_group_reduced_word_trace_core` — `F₂` generator-level word reduction & trace checks;
6. `mathpy_295_kadison_ringrose_hochschild_m2_core` — non-comm `Mat2Z` `d_X` Leibniz & `δ²(δ¹ f)=0`;
7. `mathpy_317_thomason_globular_nerve_core` — `Δ³` face identities & abstract Eckmann–Hilton;
8. `fsg_abel_sixteenth_int_exponent_sep` — all-`m ≥ 1` `FSG` Abel sep at `p = m/16` (`m=32` exact `0`);
9. `mahler_central_binom_and_product_bounds` — central-binomial sandwich `C(2n,n) ≤ 4^n ≤ (2n+1)·C(2n,n)`;
10. `thorp_2powr_deck_bit_involution_and_conservation` — Thorp pair routing; length & sum conservation;
11. `vec_n_lyapunov_amortized_budget_envelope` — `T`-step `Vec_n` comparison envelope + `BudgetOp` invariant;
12. `welch_tetrahedral_exact_tight_frame` — constructive `ZInt` tetrahedral frame: Welch equality & Parseval.
-/

namespace DAS.MathToolkit.M36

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

theorem zEq_of_eq_parts {a b : ZInt} (hp : a.p = b.p) (hn : a.n = b.n) : zEq a b := by
  unfold zEq; rw [hp, hn]

theorem natAdd6Swap (a b c d e f : Nat) :
    ((a + b) + c) + ((d + e) + f) = ((a + d) + (b + e)) + (c + f) := by
  rw [natAdd4Swap (a + b) c (d + e) f, natAdd4Swap a b d e]

theorem natMulPairAdd (p n : Nat) : p + n = p + n := rfl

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

/-! ### Extra Zero-`propext` `ZInt` Ring Lemmas -/

theorem zEq_add_r {a b c : ZInt} (h : zEq b c) : zEq (zAdd a b) (zAdd a c) := by
  unfold zEq at h; unfold zEq zAdd; dsimp only
  rw [natAdd4Swap a.p b.p a.n c.n, natAdd4Swap a.p c.p a.n b.n]
  exact congrArg ((a.p + a.n) + ·) h

theorem zEq_add_l {a b c : ZInt} (h : zEq a b) : zEq (zAdd a c) (zAdd b c) := by
  rw [zAdd_comm a c, zAdd_comm b c]
  exact zEq_add_r h

theorem zEq_add {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) : zEq (zAdd a c) (zAdd b d) :=
  zEq_trans (zEq_add_l h1) (zEq_add_r h2)

theorem zEq_neg {a b : ZInt} (h : zEq a b) : zEq (zNeg a) (zNeg b) := by
  unfold zEq at h; unfold zEq zNeg; dsimp only
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]; exact h.symm

theorem zEq_sub {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) : zEq (zSub a c) (zSub b d) :=
  zEq_add h1 (zEq_neg h2)

theorem zMul_comm (a b : ZInt) : zMul a b = zMul b a := by
  unfold zMul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n, Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem zEq_mul_left (c : ZInt) {a b : ZInt} (h : zEq a b) : zEq (zMul c a) (zMul c b) := by
  unfold zEq at h; unfold zEq zMul; dsimp only
  rw [natAdd4Swap (c.p * a.p) (c.n * a.n) (c.p * b.n) (c.n * b.p),
      ← Nat.mul_add c.p a.p b.n, ← Nat.mul_add c.n a.n b.p,
      natAdd4Swap (c.p * b.p) (c.n * b.n) (c.p * a.n) (c.n * a.p),
      ← Nat.mul_add c.p b.p a.n, ← Nat.mul_add c.n b.n a.p,
      Nat.add_comm a.n b.p, Nat.add_comm b.n a.p, h]

theorem zEq_mul {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) : zEq (zMul a c) (zMul b d) := by
  apply zEq_trans (zEq_mul_left a h2)
  rw [zMul_comm a d, zMul_comm b d]
  exact zEq_mul_left d h1

theorem zAdd_assoc (a b c : ZInt) : zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  unfold zAdd; dsimp only; rw [Nat.add_assoc, Nat.add_assoc]

theorem zAdd_zero_r (a : ZInt) : zAdd a zZero = a := by
  cases a; unfold zAdd zZero; rw [Nat.add_zero, Nat.add_zero]

theorem zAdd_zero_l (a : ZInt) : zAdd zZero a = a := by
  cases a; unfold zAdd zZero; rw [natAddZeroLeft, natAddZeroLeft]

theorem zSub_self_eq_zero (a : ZInt) : zEq (zSub a a) zZero := by
  unfold zEq zSub zAdd zNeg zZero; dsimp only; rw [Nat.add_zero, natAddZeroLeft, Nat.add_comm]

theorem zAdd_neg_eq_zero (a : ZInt) : zEq (zAdd a (zNeg a)) zZero := zSub_self_eq_zero a

theorem zSub_eq_zero_of_eq {a b : ZInt} (h : zEq a b) : zEq (zSub a b) zZero := by
  exact zEq_trans (zEq_sub h (zEq_refl b)) (zSub_self_eq_zero b)

theorem zMul_add_r (a b c : ZInt) : zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) := by
  unfold zMul zAdd; dsimp only
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      natAdd4Swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n),
      natAdd4Swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem zMul_add_l (a b c : ZInt) : zMul (zAdd a b) c = zAdd (zMul a c) (zMul b c) := by
  rw [zMul_comm (zAdd a b) c, zMul_add_r, zMul_comm c a, zMul_comm c b]

theorem zMul_neg_r (a b : ZInt) : zMul a (zNeg b) = zNeg (zMul a b) := rfl

theorem zMul_neg_l (a b : ZInt) : zMul (zNeg a) b = zNeg (zMul a b) := by
  rw [zMul_comm (zNeg a) b, zMul_neg_r, zMul_comm b a]

theorem zNeg_add (a b : ZInt) : zNeg (zAdd a b) = zAdd (zNeg a) (zNeg b) := rfl

theorem zNeg_neg (a : ZInt) : zNeg (zNeg a) = a := by cases a; rfl

theorem zMul_assoc (a b c : ZInt) : zMul (zMul a b) c = zMul a (zMul b c) := by
  unfold zMul; dsimp only
  repeat rw [natAddMul]
  repeat rw [Nat.mul_add]
  repeat rw [natMulAssoc]
  let env : Nat → Nat := fun
    | 0 => a.p * (b.p * c.p) | 1 => a.n * (b.n * c.p) | 2 => a.p * (b.n * c.n) | 3 => a.n * (b.p * c.n)
    | 4 => a.p * (b.p * c.n) | 5 => a.n * (b.n * c.n) | 6 => a.p * (b.n * c.p) | _ => a.n * (b.p * c.p)
  have hp : (a.p * (b.p * c.p) + a.n * (b.n * c.p)) + (a.p * (b.n * c.n) + a.n * (b.p * c.n))
      = (a.p * (b.p * c.p) + a.p * (b.n * c.n)) + (a.n * (b.p * c.n) + a.n * (b.n * c.p)) := by
    change (env 0 + env 1) + (env 2 + env 3) = (env 0 + env 2) + (env 3 + env 1)
    rw [natAdd4Swap (env 0) (env 1) (env 2) (env 3), Nat.add_comm (env 1) (env 3)]
  have hn : (a.p * (b.p * c.n) + a.n * (b.n * c.n)) + (a.p * (b.n * c.p) + a.n * (b.p * c.p))
      = (a.p * (b.p * c.n) + a.p * (b.n * c.p)) + (a.n * (b.p * c.p) + a.n * (b.n * c.n)) := by
    change (env 4 + env 5) + (env 6 + env 7) = (env 4 + env 6) + (env 7 + env 5)
    rw [natAdd4Swap (env 4) (env 5) (env 6) (env 7), Nat.add_comm (env 5) (env 7)]
  rw [hp, hn]

theorem zMul_zero_r (a : ZInt) : zMul a zZero = zZero := by
  unfold zMul zZero; rw [Nat.mul_zero, Nat.mul_zero]

theorem zMul_one_r (a : ZInt) : zMul a zOne = a := by
  cases a; unfold zMul zOne; rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, natAddZeroLeft]

theorem zMul_one_l (a : ZInt) : zMul zOne a = a := by rw [zMul_comm, zMul_one_r]

theorem zEq_cancel_add_mid (x y z : ZInt) : zEq (zAdd (zAdd x y) (zAdd (zNeg y) z)) (zAdd x z) := by
  rw [zAdd_assoc x y (zAdd (zNeg y) z), ← zAdd_assoc y (zNeg y) z]
  apply zEq_add_r
  exact zEq_trans (zEq_add_l (zAdd_neg_eq_zero y)) (by rw [zAdd_zero_l]; exact zEq_refl z)

theorem zNonneg_of_eq {a b : ZInt} (h : zEq a b) (ha : zNonneg a) : zNonneg b := by
  unfold zEq at h; unfold zNonneg at ha ⊢
  apply natLeOfAddLeLeft (c := a.n)
  rw [Nat.add_comm a.n b.n, Nat.add_comm a.n b.p, ← h, Nat.add_comm b.n a.n]
  exact Nat.add_le_add_right ha b.n

/-! ### Zero-`propext` `ZInt` List-Sum Normalizer (AC-normalisation up to `zEq`) -/

def zEvalIds (env : Nat → ZInt) : List Nat → ZInt
  | [] => zZero
  | i :: is => zAdd (env i) (zEvalIds env is)

theorem zEvalIds_p (env : Nat → ZInt) : ∀ l : List Nat,
    (zEvalIds env l).p = evalIds (fun i => (env i).p) l
  | [] => rfl
  | i :: is => congrArg ((env i).p + ·) (zEvalIds_p env is)

theorem zEvalIds_n (env : Nat → ZInt) : ∀ l : List Nat,
    (zEvalIds env l).n = evalIds (fun i => (env i).n) l
  | [] => rfl
  | i :: is => congrArg ((env i).n + ·) (zEvalIds_n env is)

theorem zEvalIds_eq_of_sort (env : Nat → ZInt) (xs ys : List Nat) (h : sortIdx xs = sortIdx ys) :
    zEq (zEvalIds env xs) (zEvalIds env ys) := by
  unfold zEq
  rw [zEvalIds_p env xs, zEvalIds_n env xs, zEvalIds_p env ys, zEvalIds_n env ys,
      evalIds_eq_of_sort (fun i => (env i).p) xs ys h, evalIds_eq_of_sort (fun i => (env i).n) xs ys h]

/-! ### Section 1: Lifetime-Aware Chunk Pinning Gap Bound (`Phase 18`) -/

def maxNat (a b : Nat) : Nat :=
  match natLeB a b with | true => b | false => a

def sepLive (sA sB dA dB t : Nat) : Nat :=
  (match natLeB t dA with | true => sA | false => 0)
  + (match natLeB t dB with | true => sB | false => 0)

def mergedLive (sA sB dA dB t : Nat) : Nat :=
  match natLeB t (maxNat dA dB) with | true => sA + sB | false => 0

def pinnedLive (sA sB dA dB Δ t : Nat) : Nat :=
  match natLeB (dB - dA) Δ with
  | true => mergedLive sA sB dA dB t
  | false => sepLive sA sB dA dB t

theorem maxNat_eq_right {a b : Nat} (h : a ≤ b) : maxNat a b = b := by
  unfold maxNat; rw [natLeB_complete a b h]

theorem natLeB_false_of_lt {a b : Nat} (h : b < a) : natLeB a b = false := by
  cases hc : natLeB a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (natLeB_sound a b hc)) (Nat.lt_irrefl _)

/-- `sumUpTo f n = f 0 + f 1 + … + f (n − 1)` (byte-steps over the horizon `[0, n)`). -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

theorem pinned_eq_sep_outside (sA sB dA dB Δ : Nat) (hAB : dA < dB) (hle : dB - dA ≤ Δ)
    (t : Nat) (ht : t ≤ dA ∨ dB < t) : pinnedLive sA sB dA dB Δ t = sepLive sA sB dA dB t := by
  unfold pinnedLive mergedLive sepLive
  rw [natLeB_complete (dB - dA) Δ hle, maxNat_eq_right (Nat.le_of_lt hAB)]
  cases ht with
  | inl htA =>
    rw [natLeB_complete t dA htA, natLeB_complete t dB (Nat.le_trans htA (Nat.le_of_lt hAB))]
  | inr htB =>
    rw [natLeB_false_of_lt (Nat.lt_trans hAB htB), natLeB_false_of_lt htB]
    rfl

theorem pinned_eq_sep_add_inside (sA sB dA dB Δ : Nat) (hAB : dA < dB) (hle : dB - dA ≤ Δ)
    (t : Nat) (htA : dA < t) (htB : t ≤ dB) :
    pinnedLive sA sB dA dB Δ t = sepLive sA sB dA dB t + sA := by
  unfold pinnedLive mergedLive sepLive
  rw [natLeB_complete (dB - dA) Δ hle, maxNat_eq_right (Nat.le_of_lt hAB),
      natLeB_false_of_lt htA, natLeB_complete t dB htB, natAddZeroLeft, Nat.add_comm sB sA]

theorem sumUpTo_pinned_excess (sA sB dA dB Δ : Nat) (hAB : dA < dB) (hle : dB - dA ≤ Δ) :
    ∀ n : Nat, sumUpTo (pinnedLive sA sB dA dB Δ) (dB + 1 + n)
      = sumUpTo (sepLive sA sB dA dB) (dB + 1 + n) + sA * (dB - dA) := by
  have step1 : ∀ n : Nat, n ≤ dA + 1 →
      sumUpTo (pinnedLive sA sB dA dB Δ) n = sumUpTo (sepLive sA sB dA dB) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      change sumUpTo (pinnedLive sA sB dA dB Δ) n + pinnedLive sA sB dA dB Δ n
           = sumUpTo (sepLive sA sB dA dB) n + sepLive sA sB dA dB n
      rw [ih (Nat.le_trans (Nat.le_succ n) hn),
          pinned_eq_sep_outside sA sB dA dB Δ hAB hle n (Or.inl (Nat.le_of_succ_le_succ hn))]
  have step2 : ∀ k : Nat, k ≤ dB - dA →
      sumUpTo (pinnedLive sA sB dA dB Δ) (dA + 1 + k)
        = sumUpTo (sepLive sA sB dA dB) (dA + 1 + k) + sA * k := by
    intro k
    induction k with
    | zero => intro _; exact step1 (dA + 1) (Nat.le_refl _)
    | succ k ih =>
      intro hk
      have ht : dA + 1 + k ≤ dB := by
        have h1 := Nat.add_le_add_left hk dA
        rw [Nat.add_comm dA (dB - dA), natSubAddCancel (Nat.le_of_lt hAB), ← Nat.add_assoc,
            Nat.add_right_comm dA k 1] at h1
        exact h1
      have htA : dA < dA + 1 + k :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self dA) (Nat.le_add_right (dA + 1) k)
      change sumUpTo (pinnedLive sA sB dA dB Δ) (dA + 1 + k) + pinnedLive sA sB dA dB Δ (dA + 1 + k)
           = (sumUpTo (sepLive sA sB dA dB) (dA + 1 + k) + sepLive sA sB dA dB (dA + 1 + k))
             + (sA * k + sA)
      rw [ih (Nat.le_trans (Nat.le_succ k) hk),
          pinned_eq_sep_add_inside sA sB dA dB Δ hAB hle _ htA ht]
      exact natAdd4Swap _ _ _ _
  have e : dA + 1 + (dB - dA) = dB + 1 := by
    rw [Nat.add_right_comm dA 1 (dB - dA), Nat.add_comm dA (dB - dA),
        natSubAddCancel (Nat.le_of_lt hAB)]
  have base : sumUpTo (pinnedLive sA sB dA dB Δ) (dB + 1)
      = sumUpTo (sepLive sA sB dA dB) (dB + 1) + sA * (dB - dA) := by
    rw [← e]; exact step2 (dB - dA) (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    have htB : dB < dB + 1 + n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self dB) (Nat.le_add_right (dB + 1) n)
    change sumUpTo (pinnedLive sA sB dA dB Δ) (dB + 1 + n) + pinnedLive sA sB dA dB Δ (dB + 1 + n)
         = (sumUpTo (sepLive sA sB dA dB) (dB + 1 + n) + sepLive sA sB dA dB (dB + 1 + n))
           + sA * (dB - dA)
    rw [ih, pinned_eq_sep_outside sA sB dA dB Δ hAB hle _ (Or.inr htB)]
    exact Nat.add_right_comm _ _ _

/-- Theorem 1 (`Phase 18`): Lifetime-aware chunk pinning model generalizing `M35` (a pointwise
    live-bytes model, not the full scheduler). If `dB − dA > Δ`, pinning is blocked and the
    pinned profile equals `sepLive` at every `t`. If `dB − dA ≤ Δ`, the pinned profile is exactly
    `sepLive + sA` on `(dA, dB]` and exactly `sepLive` outside it, so the summed byte-step excess
    over any horizon `[0, dB + 1 + n)` is exactly `sA · (dB − dA) ≤ sA · Δ`. In all cases the
    pinned profile is sandwiched between `sepLive` and `mergedLive`. -/
theorem lifetime_pinning_gap_bound (sA sB dA dB Δ : Nat) (hAB : dA < dB) :
    (Δ < dB - dA → ∀ t : Nat, pinnedLive sA sB dA dB Δ t = sepLive sA sB dA dB t)
    ∧ (dB - dA ≤ Δ →
        (∀ t : Nat, dA < t → t ≤ dB → pinnedLive sA sB dA dB Δ t = sepLive sA sB dA dB t + sA)
        ∧ (∀ t : Nat, (t ≤ dA ∨ dB < t) → pinnedLive sA sB dA dB Δ t = sepLive sA sB dA dB t)
        ∧ (∀ n : Nat, sumUpTo (pinnedLive sA sB dA dB Δ) (dB + 1 + n)
            = sumUpTo (sepLive sA sB dA dB) (dB + 1 + n) + sA * (dB - dA))
        ∧ sA * (dB - dA) ≤ sA * Δ)
    ∧ (∀ t : Nat, sepLive sA sB dA dB t ≤ pinnedLive sA sB dA dB Δ t)
    ∧ (∀ t : Nat, pinnedLive sA sB dA dB Δ t ≤ mergedLive sA sB dA dB t) := by
  have hsep_le_merg : ∀ t : Nat, sepLive sA sB dA dB t ≤ mergedLive sA sB dA dB t := by
    intro t; unfold sepLive mergedLive; rw [maxNat_eq_right (Nat.le_of_lt hAB)]
    cases hA : natLeB t dA with
    | true =>
      have htB : t ≤ dB := Nat.le_trans (natLeB_sound t dA hA) (Nat.le_of_lt hAB)
      rw [natLeB_complete t dB htB]; exact Nat.le_refl _
    | false =>
      cases hB : natLeB t dB with
      | true => rw [natAddZeroLeft]; exact Nat.le_add_left sB sA
      | false => exact Nat.le_refl 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hgt t; unfold pinnedLive
    cases hc : natLeB (dB - dA) Δ with
    | false => rfl
    | true => exact absurd (Nat.lt_of_lt_of_le hgt (natLeB_sound _ _ hc)) (Nat.lt_irrefl _)
  · intro hle
    exact ⟨pinned_eq_sep_add_inside sA sB dA dB Δ hAB hle,
      pinned_eq_sep_outside sA sB dA dB Δ hAB hle,
      sumUpTo_pinned_excess sA sB dA dB Δ hAB hle,
      Nat.mul_le_mul_left sA hle⟩
  · intro t; unfold pinnedLive
    cases natLeB (dB - dA) Δ with
    | true => exact hsep_le_merg t
    | false => exact Nat.le_refl _
  · intro t; unfold pinnedLive
    cases natLeB (dB - dA) Δ with
    | true => exact Nat.le_refl _
    | false => exact hsep_le_merg t

/-! ### Section 2: Fine Rational `θ` Monotone Interpolation Chain (`Phase 18`) -/

def shouldFlush (cur cap p q : Nat) : Bool :=
  bAnd (natLtB 0 cur) (natLtB (p * cap) (cur * q))

theorem natMulLtMulLeft {a b c : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  cases c with
  | zero => exact nomatch hc
  | succ k =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_of_lt h)) h

theorem shouldFlush_mono {cur cap p1 q1 p2 q2 : Nat} (hq1 : 0 < q1)
    (hfrac : p1 * q2 ≤ p2 * q1) (hf : shouldFlush cur cap p2 q2 = true) :
    shouldFlush cur cap p1 q1 = true := by
  unfold shouldFlush at hf ⊢
  cases hc : natLtB 0 cur with
  | false => rw [hc] at hf; exact nomatch hf
  | true =>
    rw [hc] at hf
    change natLtB (p2 * cap) (cur * q2) = true at hf
    change natLtB (p1 * cap) (cur * q1) = true
    have hlt2 : p2 * cap < cur * q2 := natLtB_sound _ _ hf
    have hs1 : (p1 * cap) * q2 ≤ (p2 * cap) * q1 := by
      rw [natMulRightComm p1 cap q2, natMulRightComm p2 cap q1]
      exact Nat.mul_le_mul_right cap hfrac
    have hs2 : (p2 * cap) * q1 < (cur * q2) * q1 := by
      rw [Nat.mul_comm (p2 * cap) q1, Nat.mul_comm (cur * q2) q1]
      exact natMulLtMulLeft hq1 hlt2
    have hs3 : (cur * q2) * q1 = (cur * q1) * q2 := natMulRightComm cur q2 q1
    have hcomb : q2 * (p1 * cap) < q2 * (cur * q1) := by
      rw [Nat.mul_comm q2 (p1 * cap), Nat.mul_comm q2 (cur * q1), ← hs3]
      exact Nat.lt_of_le_of_lt hs1 hs2
    exact natLtB_complete (p1 * cap) (cur * q1) (natLtOfMulLtMulLeft hcomb)

/-- Theorem 2 (`Phase 18`): Exact rational ordering `0/1 < 1/10 < 3/20 < 1/5 < 1/4 < 3/10 < 1/1`,
    exact cross-multiplication equivalences `1/5 = 2/10` and `1/4 = 5/20`, and full
    `shouldFlush` monotone implication chain over all `cur, cap : Nat`. -/
theorem fine_theta_monotone_interpolation :
    (0 * 10 < 1 * 1 ∧ 1 * 20 < 3 * 10 ∧ 3 * 5 < 1 * 20 ∧ 1 * 4 < 1 * 5
      ∧ 1 * 10 < 3 * 4 ∧ 3 * 1 < 1 * 10)
    ∧ (1 * 10 = 2 * 5 ∧ 1 * 20 = 5 * 4)
    ∧ (∀ cur cap : Nat,
        (shouldFlush cur cap 1 1 = true → shouldFlush cur cap 3 10 = true)
        ∧ (shouldFlush cur cap 3 10 = true → shouldFlush cur cap 1 4 = true)
        ∧ (shouldFlush cur cap 1 4 = true → shouldFlush cur cap 1 5 = true)
        ∧ (shouldFlush cur cap 1 5 = true → shouldFlush cur cap 3 20 = true)
        ∧ (shouldFlush cur cap 3 20 = true → shouldFlush cur cap 1 10 = true)
        ∧ (shouldFlush cur cap 1 10 = true → shouldFlush cur cap 0 1 = true)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, fun cur cap => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact shouldFlush_mono (by decide) (by decide)
  · exact shouldFlush_mono (by decide) (by decide)
  · exact shouldFlush_mono (by decide) (by decide)
  · exact shouldFlush_mono (by decide) (by decide)
  · exact shouldFlush_mono (by decide) (by decide)
  · exact shouldFlush_mono (by decide) (by decide)

/-! ### Section 3: `mathpy` `261.md` — Finite Anderson Disorder Gershgorin & Shifted PSD Cycle -/

theorem zMul_two_l (x : ZInt) : zMul (zOfNat 2) x = zAdd x x := by
  unfold zMul zOfNat zAdd; dsimp only
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
      Nat.succ_mul 1, Nat.one_mul, Nat.succ_mul 1, Nat.one_mul]

theorem zSq_sub (a b : ZInt) :
    zEq (zMul (zAdd a (zNeg b)) (zAdd a (zNeg b)))
        (zAdd (zAdd (zMul a a) (zMul b b)) (zMul (zOfNat 2) (zNeg (zMul a b)))) := by
  rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_neg_r, zMul_neg_l, zMul_neg_l, zMul_neg_r,
      zNeg_neg, zMul_comm b a, zMul_two_l]
  unfold zEq zAdd zNeg; dsimp only
  let env : Nat → Nat := fun
    | 0 => (zMul a a).p | 1 => (zMul a a).n | 2 => (zMul b b).p | 3 => (zMul b b).n
    | 4 => (zMul a b).p | _ => (zMul a b).n
  have heq := evalIds_eq_of_sort env
    [0, 5, 5, 2, 1, 3, 4, 4]
    [0, 2, 5, 5, 1, 4, 4, 3] rfl
  have hl : ((env 0 + env 5) + (env 5 + env 2)) + ((env 1 + env 3) + (env 4 + env 4))
      = evalIds env [0, 5, 5, 2, 1, 3, 4, 4] := by
    change ((env 0 + env 5) + (env 5 + env 2)) + ((env 1 + env 3) + (env 4 + env 4))
      = env 0 + (env 5 + (env 5 + (env 2 + (env 1 + (env 3 + (env 4 + (env 4 + 0)))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hr : ((env 0 + env 2) + (env 5 + env 5)) + ((env 1 + env 4) + (env 4 + env 3))
      = evalIds env [0, 2, 5, 5, 1, 4, 4, 3] := by
    change ((env 0 + env 2) + (env 5 + env 5)) + ((env 1 + env 4) + (env 4 + env 3))
      = env 0 + (env 2 + (env 5 + (env 5 + (env 1 + (env 4 + (env 4 + (env 3 + 0)))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  exact (by rw [hl, hr]; exact heq :
    ((env 0 + env 5) + (env 5 + env 2)) + ((env 1 + env 3) + (env 4 + env 4))
    = ((env 0 + env 2) + (env 5 + env 5)) + ((env 1 + env 4) + (env 4 + env 3)))

def cyc4Op (h v0 v1 v2 v3 x0 x1 x2 x3 : ZInt) : ZInt :=
  zAdd
    (zAdd (zAdd (zMul (zAdd (zOfNat 2) (zAdd h v0)) (zMul x0 x0))
                (zMul (zAdd (zOfNat 2) (zAdd h v1)) (zMul x1 x1)))
          (zAdd (zMul (zAdd (zOfNat 2) (zAdd h v2)) (zMul x2 x2))
                (zMul (zAdd (zOfNat 2) (zAdd h v3)) (zMul x3 x3))))
    (zAdd (zAdd (zMul (zOfNat 2) (zNeg (zMul x0 x1)))
                (zMul (zOfNat 2) (zNeg (zMul x1 x2))))
          (zAdd (zMul (zOfNat 2) (zNeg (zMul x2 x3)))
                (zMul (zOfNat 2) (zNeg (zMul x3 x0)))))

def cyc4SOS (h v0 v1 v2 v3 x0 x1 x2 x3 : ZInt) : ZInt :=
  zAdd
    (zAdd (zAdd (zMul (zSub x0 x1) (zSub x0 x1)) (zMul (zSub x1 x2) (zSub x1 x2)))
          (zAdd (zMul (zSub x2 x3) (zSub x2 x3)) (zMul (zSub x3 x0) (zSub x3 x0))))
    (zAdd (zAdd (zMul (zAdd h v0) (zMul x0 x0)) (zMul (zAdd h v1) (zMul x1 x1)))
          (zAdd (zMul (zAdd h v2) (zMul x2 x2)) (zMul (zAdd h v3) (zMul x3 x3))))

theorem cyc4_op_eq_sos (h v0 v1 v2 v3 x0 x1 x2 x3 : ZInt) :
    zEq (cyc4Op h v0 v1 v2 v3 x0 x1 x2 x3) (cyc4SOS h v0 v1 v2 v3 x0 x1 x2 x3) := by
  let X0 := zMul x0 x0; let X1 := zMul x1 x1; let X2 := zMul x2 x2; let X3 := zMul x3 x3
  let H0 := zMul (zAdd h v0) X0; let H1 := zMul (zAdd h v1) X1
  let H2 := zMul (zAdd h v2) X2; let H3 := zMul (zAdd h v3) X3
  let C01 := zMul (zOfNat 2) (zNeg (zMul x0 x1)); let C12 := zMul (zOfNat 2) (zNeg (zMul x1 x2))
  let C23 := zMul (zOfNat 2) (zNeg (zMul x2 x3)); let C30 := zMul (zOfNat 2) (zNeg (zMul x3 x0))
  let env : Nat → ZInt := fun
    | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3
    | 4 => H0 | 5 => H1 | 6 => H2 | 7 => H3
    | 8 => C01 | 9 => C12 | 10 => C23 | _ => C30
  have hop : cyc4Op h v0 v1 v2 v3 x0 x1 x2 x3
      = zEvalIds env [0, 0, 4, 1, 1, 5, 2, 2, 6, 3, 3, 7, 8, 9, 10, 11] := by
    unfold cyc4Op
    rw [zMul_add_l (zOfNat 2) (zAdd h v0), zMul_add_l (zOfNat 2) (zAdd h v1),
        zMul_add_l (zOfNat 2) (zAdd h v2), zMul_add_l (zOfNat 2) (zAdd h v3),
        zMul_two_l X0, zMul_two_l X1, zMul_two_l X2, zMul_two_l X3]
    change zAdd (zAdd (zAdd (zAdd (zAdd (env 0) (env 0)) (env 4))
                            (zAdd (zAdd (env 1) (env 1)) (env 5)))
                      (zAdd (zAdd (zAdd (env 2) (env 2)) (env 6))
                            (zAdd (zAdd (env 3) (env 3)) (env 7))))
                (zAdd (zAdd (env 8) (env 9)) (zAdd (env 10) (env 11)))
         = zAdd (env 0) (zAdd (env 0) (zAdd (env 4) (zAdd (env 1) (zAdd (env 1) (zAdd (env 5)
           (zAdd (env 2) (zAdd (env 2) (zAdd (env 6) (zAdd (env 3) (zAdd (env 3) (zAdd (env 7)
           (zAdd (env 8) (zAdd (env 9) (zAdd (env 10) (zAdd (env 11) zZero)))))))))))))))
    rw [zAdd_zero_r]; repeat rw [zAdd_assoc]
  have hsos_exp : zEq (cyc4SOS h v0 v1 v2 v3 x0 x1 x2 x3)
      (zAdd (zAdd (zAdd (zAdd (zAdd X0 X1) C01) (zAdd (zAdd X1 X2) C12))
                  (zAdd (zAdd (zAdd X2 X3) C23) (zAdd (zAdd X3 X0) C30)))
            (zAdd (zAdd H0 H1) (zAdd H2 H3))) := by
    unfold cyc4SOS zSub
    exact zEq_add_l (zEq_add (zEq_add (zSq_sub x0 x1) (zSq_sub x1 x2))
                             (zEq_add (zSq_sub x2 x3) (zSq_sub x3 x0)))
  have hsos_list :
      zAdd (zAdd (zAdd (zAdd (zAdd X0 X1) C01) (zAdd (zAdd X1 X2) C12))
                 (zAdd (zAdd (zAdd X2 X3) C23) (zAdd (zAdd X3 X0) C30)))
           (zAdd (zAdd H0 H1) (zAdd H2 H3))
      = zEvalIds env [0, 1, 8, 1, 2, 9, 2, 3, 10, 3, 0, 11, 4, 5, 6, 7] := by
    change zAdd (zAdd (zAdd (zAdd (zAdd (env 0) (env 1)) (env 8))
                            (zAdd (zAdd (env 1) (env 2)) (env 9)))
                      (zAdd (zAdd (zAdd (env 2) (env 3)) (env 10))
                            (zAdd (zAdd (env 3) (env 0)) (env 11))))
                (zAdd (zAdd (env 4) (env 5)) (zAdd (env 6) (env 7)))
         = zAdd (env 0) (zAdd (env 1) (zAdd (env 8) (zAdd (env 1) (zAdd (env 2) (zAdd (env 9)
           (zAdd (env 2) (zAdd (env 3) (zAdd (env 10) (zAdd (env 3) (zAdd (env 0) (zAdd (env 11)
           (zAdd (env 4) (zAdd (env 5) (zAdd (env 6) (zAdd (env 7) zZero)))))))))))))))
    rw [zAdd_zero_r]; repeat rw [zAdd_assoc]
  rw [hop]
  apply zEq_trans _ (zEq_symm hsos_exp)
  rw [hsos_list]
  exact zEvalIds_eq_of_sort env
    [0, 0, 4, 1, 1, 5, 2, 2, 6, 3, 3, 7, 8, 9, 10, 11]
    [0, 1, 8, 1, 2, 9, 2, 3, 10, 3, 0, 11, 4, 5, 6, 7] rfl

/-- Theorem 3 (`mathpy` `261.md` finite core): Discrete 4-cycle and 1D dimer shifted Anderson
    quadratic forms over `ZInt` with shift **`2 + h`** (NOT `4 + h`):
    1. Exact operator-to-SOS identity `cyc4Op = cyc4SOS` for `⟨x, (−Δ_{C₄} + V + hI)x⟩` (diagonal `2+h+v_i`,
       off-diagonal `-1` on each edge of `C₄`);
    2. Exact 1D dimer over-shifted identity with shift `2 + h` (yielding `(x₀−x₁)² + (x₀²+x₁²) + ∑(h+v_i)x_i²`);
    3. Both `cyc4SOS` and `cyc4Op` are nonnegative whenever `h + v_i ≥ 0` (a Gershgorin-type lower bound
       for the degree-2 4-cycle; no general matrix Gershgorin theorem is formalized here). -/
theorem mathpy_261_anderson_finite_disorder_gershgorin :
    (∀ h v0 v1 v2 v3 x0 x1 x2 x3 : ZInt,
        zEq (cyc4Op h v0 v1 v2 v3 x0 x1 x2 x3) (cyc4SOS h v0 v1 v2 v3 x0 x1 x2 x3))
    ∧ (∀ h v0 v1 x0 x1 : ZInt,
        zEq (zAdd (zAdd (zMul (zAdd (zOfNat 2) (zAdd h v0)) (zMul x0 x0))
                        (zMul (zAdd (zOfNat 2) (zAdd h v1)) (zMul x1 x1)))
                  (zMul (zOfNat 2) (zNeg (zMul x0 x1))))
            (zAdd (zAdd (zMul (zAdd x0 (zNeg x1)) (zMul (zAdd x0 (zNeg x1)) zOne))
                        (zAdd (zMul x0 x0) (zMul x1 x1)))
                  (zAdd (zMul (zAdd h v0) (zMul x0 x0))
                        (zMul (zAdd h v1) (zMul x1 x1)))))
    ∧ (∀ h v0 v1 v2 v3 x0 x1 x2 x3 : ZInt,
        zNonneg (zAdd h v0) → zNonneg (zAdd h v1) → zNonneg (zAdd h v2) → zNonneg (zAdd h v3) →
        zNonneg (cyc4SOS h v0 v1 v2 v3 x0 x1 x2 x3)
        ∧ zNonneg (cyc4Op h v0 v1 v2 v3 x0 x1 x2 x3)) := by
  refine ⟨cyc4_op_eq_sos, ?_, ?_⟩
  · intro h v0 v1 x0 x1
    rw [zMul_one_r, zMul_add_l (zOfNat 2) (zAdd h v0), zMul_add_l (zOfNat 2) (zAdd h v1)]
    let X0 := zMul x0 x0
    let X1 := zMul x1 x1
    let C := zMul (zOfNat 2) (zNeg (zMul x0 x1))
    let H0 := zMul (zAdd h v0) X0
    let H1 := zMul (zAdd h v1) X1
    have hrhs : zEq (zAdd (zAdd (zMul (zAdd x0 (zNeg x1)) (zAdd x0 (zNeg x1))) (zAdd X0 X1)) (zAdd H0 H1))
                    (zAdd (zAdd (zAdd (zAdd X0 X1) C) (zAdd X0 X1)) (zAdd H0 H1)) :=
      zEq_add_l (zEq_add_l (zSq_sub x0 x1))
    apply zEq_symm; apply zEq_trans hrhs
    rw [zMul_two_l X0, zMul_two_l X1]
    change zEq (zAdd (zAdd (zAdd (zAdd X0 X1) C) (zAdd X0 X1)) (zAdd H0 H1))
               (zAdd (zAdd (zAdd (zAdd X0 X0) H0) (zAdd (zAdd X1 X1) H1)) C)
    unfold zEq zAdd; dsimp only
    let env : Nat → Nat := fun
      | 0 => X0.p | 1 => X0.n | 2 => X1.p | 3 => X1.n | 4 => C.p | 5 => C.n
      | 6 => H0.p | 7 => H0.n | 8 => H1.p | _ => H1.n
    have heq := evalIds_eq_of_sort env
      [0, 2, 4, 0, 2, 6, 8, 1, 1, 7, 3, 3, 9, 5]
      [0, 0, 6, 2, 2, 8, 4, 1, 3, 5, 1, 3, 7, 9] rfl
    have hl : ((((env 0 + env 2) + env 4) + (env 0 + env 2)) + (env 6 + env 8))
            + (((env 1 + env 1) + env 7) + ((env 3 + env 3) + env 9) + env 5)
        = evalIds env [0, 2, 4, 0, 2, 6, 8, 1, 1, 7, 3, 3, 9, 5] := by
      change ((((env 0 + env 2) + env 4) + (env 0 + env 2)) + (env 6 + env 8))
           + (((env 1 + env 1) + env 7) + ((env 3 + env 3) + env 9) + env 5)
        = env 0 + (env 2 + (env 4 + (env 0 + (env 2 + (env 6 + (env 8 + (env 1 + (env 1 + (env 7 + (env 3 + (env 3 + (env 9 + (env 5 + 0)))))))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hr : (((env 0 + env 0) + env 6) + ((env 2 + env 2) + env 8) + env 4)
            + ((((env 1 + env 3) + env 5) + (env 1 + env 3)) + (env 7 + env 9))
        = evalIds env [0, 0, 6, 2, 2, 8, 4, 1, 3, 5, 1, 3, 7, 9] := by
      change (((env 0 + env 0) + env 6) + ((env 2 + env 2) + env 8) + env 4)
           + ((((env 1 + env 3) + env 5) + (env 1 + env 3)) + (env 7 + env 9))
        = env 0 + (env 0 + (env 6 + (env 2 + (env 2 + (env 8 + (env 4 + (env 1 + (env 3 + (env 5 + (env 1 + (env 3 + (env 7 + (env 9 + 0)))))))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    change ((((env 0 + env 2) + env 4) + (env 0 + env 2)) + (env 6 + env 8))
         + (((env 1 + env 1) + env 7) + ((env 3 + env 3) + env 9) + env 5)
         = (((env 0 + env 0) + env 6) + ((env 2 + env 2) + env 8) + env 4)
         + ((((env 1 + env 3) + env 5) + (env 1 + env 3)) + (env 7 + env 9))
    rw [hl, hr]; exact heq
  · intro h v0 v1 v2 v3 x0 x1 x2 x3 h0 h1 h2 h3
    have hsos : zNonneg (cyc4SOS h v0 v1 v2 v3 x0 x1 x2 x3) := by
      unfold cyc4SOS
      exact zNonneg_add
        (zNonneg_add
          (zNonneg_add (zSq_nonneg _) (zSq_nonneg _))
          (zNonneg_add (zSq_nonneg _) (zSq_nonneg _)))
        (zNonneg_add
          (zNonneg_add (zNonneg_mul h0 (zSq_nonneg _)) (zNonneg_mul h1 (zSq_nonneg _)))
          (zNonneg_add (zNonneg_mul h2 (zSq_nonneg _)) (zNonneg_mul h3 (zSq_nonneg _))))
    exact ⟨hsos, zNonneg_of_eq (zEq_symm (cyc4_op_eq_sos h v0 v1 v2 v3 x0 x1 x2 x3)) hsos⟩

/-! ### Section 4: `mathpy` `280.md` — VOA Energy, `SL(2,ℤ)` Möbius Closure & Unitary `c_m` -/

structure Mat2Z where
  a : ZInt
  b : ZInt
  c : ZInt
  d : ZInt

def m2Add (X Y : Mat2Z) : Mat2Z := ⟨zAdd X.a Y.a, zAdd X.b Y.b, zAdd X.c Y.c, zAdd X.d Y.d⟩
def m2Neg (X : Mat2Z) : Mat2Z := ⟨zNeg X.a, zNeg X.b, zNeg X.c, zNeg X.d⟩
def m2Sub (X Y : Mat2Z) : Mat2Z := m2Add X (m2Neg Y)
def m2Mul (X Y : Mat2Z) : Mat2Z :=
  ⟨zAdd (zMul X.a Y.a) (zMul X.b Y.c), zAdd (zMul X.a Y.b) (zMul X.b Y.d),
   zAdd (zMul X.c Y.a) (zMul X.d Y.c), zAdd (zMul X.c Y.b) (zMul X.d Y.d)⟩
def m2Det (X : Mat2Z) : ZInt := zSub (zMul X.a X.d) (zMul X.b X.c)
def m2Adj (X : Mat2Z) : Mat2Z := ⟨X.d, zNeg X.b, zNeg X.c, X.a⟩
def m2Eq (X Y : Mat2Z) : Prop := zEq X.a Y.a ∧ zEq X.b Y.b ∧ zEq X.c Y.c ∧ zEq X.d Y.d

theorem zDet_mul_eq (X Y : Mat2Z) : zEq (m2Det (m2Mul X Y)) (zMul (m2Det X) (m2Det Y)) := by
  unfold m2Det m2Mul zEq zSub zAdd zNeg zMul; dsimp only
  have hL : zSub (zMul (zAdd (zMul X.a Y.a) (zMul X.b Y.c)) (zAdd (zMul X.c Y.b) (zMul X.d Y.d)))
                 (zMul (zAdd (zMul X.a Y.b) (zMul X.b Y.d)) (zAdd (zMul X.c Y.a) (zMul X.d Y.c)))
      = zAdd (zAdd (zAdd (zMul (zMul X.a Y.a) (zMul X.c Y.b)) (zMul (zMul X.a Y.a) (zMul X.d Y.d)))
                   (zAdd (zMul (zMul X.b Y.c) (zMul X.c Y.b)) (zMul (zMul X.b Y.c) (zMul X.d Y.d))))
             (zNeg (zAdd (zAdd (zMul (zMul X.a Y.b) (zMul X.c Y.a)) (zMul (zMul X.a Y.b) (zMul X.d Y.c)))
                         (zAdd (zMul (zMul X.b Y.d) (zMul X.c Y.a)) (zMul (zMul X.b Y.d) (zMul X.d Y.c))))) := by
    unfold zSub; rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_add_l, zMul_add_r, zMul_add_r]
  change zEq (zSub (zMul (zAdd (zMul X.a Y.a) (zMul X.b Y.c)) (zAdd (zMul X.c Y.b) (zMul X.d Y.d)))
                   (zMul (zAdd (zMul X.a Y.b) (zMul X.b Y.d)) (zAdd (zMul X.c Y.a) (zMul X.d Y.c))))
             (zMul (zSub (zMul X.a X.d) (zMul X.b X.c)) (zSub (zMul Y.a Y.d) (zMul Y.b Y.c)))
  rw [hL]
  have h1 : zMul (zMul X.a Y.a) (zMul X.c Y.b) = zMul (zMul X.a Y.b) (zMul X.c Y.a) := by
    rw [zMul_assoc, zMul_assoc]; congr 1
    rw [← zMul_assoc Y.a X.c Y.b, zMul_comm Y.a X.c, zMul_assoc X.c Y.a Y.b,
        zMul_comm Y.a Y.b, ← zMul_assoc X.c Y.b Y.a, zMul_comm X.c Y.b,
        zMul_assoc Y.b X.c Y.a]
  have h2 : zMul (zMul X.b Y.c) (zMul X.d Y.d) = zMul (zMul X.b Y.d) (zMul X.d Y.c) := by
    rw [zMul_assoc, zMul_assoc]; congr 1
    rw [← zMul_assoc Y.c X.d Y.d, zMul_comm Y.c X.d, zMul_assoc X.d Y.c Y.d,
        zMul_comm Y.c Y.d, ← zMul_assoc X.d Y.d Y.c, zMul_comm X.d Y.d,
        zMul_assoc Y.d X.d Y.c]
  have h3 : zMul (zMul X.a Y.a) (zMul X.d Y.d) = zMul (zMul X.a X.d) (zMul Y.a Y.d) := by
    rw [zMul_assoc, zMul_assoc]; congr 1
    rw [← zMul_assoc Y.a X.d Y.d, zMul_comm Y.a X.d, zMul_assoc X.d Y.a Y.d]
  have h4 : zMul (zMul X.b Y.c) (zMul X.c Y.b) = zMul (zMul X.b X.c) (zMul Y.b Y.c) := by
    rw [zMul_assoc, zMul_assoc]; congr 1
    rw [← zMul_assoc Y.c X.c Y.b, zMul_comm Y.c X.c, zMul_assoc X.c Y.c Y.b, zMul_comm Y.c Y.b]
  have h5 : zMul (zMul X.a Y.b) (zMul X.d Y.c) = zMul (zMul X.a X.d) (zMul Y.b Y.c) := by
    rw [zMul_assoc, zMul_assoc]; congr 1
    rw [← zMul_assoc Y.b X.d Y.c, zMul_comm Y.b X.d, zMul_assoc X.d Y.b Y.c]
  have h6 : zMul (zMul X.b Y.d) (zMul X.c Y.a) = zMul (zMul X.b X.c) (zMul Y.a Y.d) := by
    rw [zMul_assoc, zMul_assoc]; congr 1
    rw [← zMul_assoc Y.d X.c Y.a, zMul_comm Y.d X.c, zMul_assoc X.c Y.d Y.a, zMul_comm Y.d Y.a]
  rw [h1, h2, h3, h4, h5, h6]
  unfold zSub; rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_neg_r, zMul_neg_l, zMul_neg_l, zMul_neg_r, zNeg_neg]
  let P1 := zMul (zMul X.a X.d) (zMul Y.a Y.d)
  let P2 := zMul (zMul X.b X.c) (zMul Y.b Y.c)
  let N1 := zMul (zMul X.a X.d) (zMul Y.b Y.c)
  let N2 := zMul (zMul X.b X.c) (zMul Y.a Y.d)
  let C1 := zMul (zMul X.a Y.b) (zMul X.c Y.a)
  let C2 := zMul (zMul X.b Y.d) (zMul X.d Y.c)
  rw [zNeg_add, zNeg_add, zNeg_add]
  unfold zEq zAdd zNeg; dsimp only
  let envD : Nat → Nat := fun
    | 0 => C1.p | 1 => P1.p | 2 => P2.p | 3 => C2.p
    | 4 => C1.n | 5 => N1.n | 6 => N2.n | 7 => C2.n
    | 8 => P1.n | 9 => N1.p | 10 => N2.p | _ => P2.n
  have hD := evalIds_eq_of_sort envD
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    [1, 5, 6, 2, 4, 8, 11, 7, 0, 9, 10, 3] rfl
  have hlD : ((envD 0 + envD 1) + (envD 2 + envD 3)) + ((envD 4 + envD 5) + (envD 6 + envD 7))
           + ((envD 8 + envD 9) + (envD 10 + envD 11))
      = evalIds envD [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by
    change ((envD 0 + envD 1) + (envD 2 + envD 3)) + ((envD 4 + envD 5) + (envD 6 + envD 7))
         + ((envD 8 + envD 9) + (envD 10 + envD 11))
      = envD 0 + (envD 1 + (envD 2 + (envD 3 + (envD 4 + (envD 5 + (envD 6 + (envD 7 + (envD 8 + (envD 9 + (envD 10 + (envD 11 + 0)))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hrD : ((envD 1 + envD 5) + (envD 6 + envD 2))
           + (((envD 4 + envD 8) + (envD 11 + envD 7)) + ((envD 0 + envD 9) + (envD 10 + envD 3)))
      = evalIds envD [1, 5, 6, 2, 4, 8, 11, 7, 0, 9, 10, 3] := by
    change ((envD 1 + envD 5) + (envD 6 + envD 2))
         + (((envD 4 + envD 8) + (envD 11 + envD 7)) + ((envD 0 + envD 9) + (envD 10 + envD 3)))
      = envD 1 + (envD 5 + (envD 6 + (envD 2 + (envD 4 + (envD 8 + (envD 11 + (envD 7 + (envD 0 + (envD 9 + (envD 10 + (envD 3 + 0)))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  exact (by rw [hlD, hrD]; exact hD :
    ((envD 0 + envD 1) + (envD 2 + envD 3)) + ((envD 4 + envD 5) + (envD 6 + envD 7))
    + ((envD 8 + envD 9) + (envD 10 + envD 11))
    = ((envD 1 + envD 5) + (envD 6 + envD 2))
    + (((envD 4 + envD 8) + (envD 11 + envD 7)) + ((envD 0 + envD 9) + (envD 10 + envD 3))))

/-- Theorem 4 (`mathpy` `280.md` finite core): Polynomial inequality `c·(n+1)^k ≤ c·(n+2)^k`,
    `SL(2,ℤ)` closure (`det(XY) = 1`, `X · adj(X) = I`) over `ZInt`, and unitary Virasoro
    discrete-series rational central-charge formula `c_m = 1 − 6/((m+2)(m+3)) ∈ (0,1)` (shifted
    index `k = m + 2 ≥ 3`, standard `1 − 6/(k(k+1))`; spot checks `m = 1..3`: `1/2, 7/10, 4/5`). -/
theorem mathpy_280_voa_conformal_mobius_sl2z_core :
    (∀ c n k : Nat, c * powNat (n + 1) k ≤ c * powNat (n + 2) k)
    ∧ (∀ X Y : Mat2Z, zEq (m2Det X) zOne → zEq (m2Det Y) zOne → zEq (m2Det (m2Mul X Y)) zOne)
    ∧ (∀ X : Mat2Z, zEq (m2Det X) zOne → m2Eq (m2Mul X (m2Adj X)) ⟨zOne, zZero, zZero, zOne⟩)
    ∧ (∀ m : Nat, 1 ≤ m → 0 < (m + 2) * (m + 3) - 6 ∧ (m + 2) * (m + 3) - 6 < (m + 2) * (m + 3))
    ∧ ((1 + 2) * (1 + 3) - 6 = 6 ∧ (1 + 2) * (1 + 3) = 12
      ∧ (2 + 2) * (2 + 3) - 6 = 14 ∧ (2 + 2) * (2 + 3) = 20
      ∧ (3 + 2) * (3 + 3) - 6 = 24 ∧ (3 + 2) * (3 + 3) = 30) := by
  refine ⟨fun c n k => Nat.mul_le_mul_left c (powNat_mul_le (n + 1) (n + 2) k (Nat.le_succ _)),
    ?_, ?_, ?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  · intro X Y hX hY
    exact zEq_trans (zDet_mul_eq X Y) (zEq_trans (zEq_mul hX hY) (by rw [zMul_one_r]; exact zEq_refl zOne))
  · intro X hX
    unfold m2Eq m2Mul m2Adj; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [zMul_neg_r]; exact hX
    · rw [zMul_neg_r, zMul_comm X.b X.a]; exact zAdd_neg_eq_zero _
    · rw [zMul_neg_r, zMul_comm X.d X.c]; exact zAdd_neg_eq_zero _
    · rw [zMul_neg_r, zAdd_comm, zMul_comm X.c X.b, zMul_comm X.d X.a]; exact hX
  · intro m hm
    have hge : 12 ≤ (m + 2) * (m + 3) := by
      have h1 : 3 ≤ m + 2 := Nat.add_le_add_right hm 2
      have h2 : 4 ≤ m + 3 := Nat.add_le_add_right hm 3
      exact Nat.le_trans (Nat.mul_le_mul_right 4 h1) (Nat.mul_le_mul_left (m + 2) h2)
    have hgt6 : 6 < (m + 2) * (m + 3) := Nat.lt_of_lt_of_le (by decide : 6 < 12) hge
    constructor
    · cases hd : (m + 2) * (m + 3) - 6 with
      | zero =>
        have := natSubAddCancel (Nat.le_of_lt hgt6)
        rw [hd, natAddZeroLeft] at this
        exact absurd (this ▸ hgt6) (Nat.lt_irrefl _)
      | succ k => exact Nat.zero_lt_succ k
    · have := natSubAddCancel (Nat.le_of_lt hgt6)
      rw [← this]; exact Nat.lt_add_of_pos_right (by decide : 0 < 6)

/-! ### Section 5: `mathpy` `287.md` — Free Group `F₂` Reduced Word, Trace & Factor Scaling -/

inductive F2Gen | a | aInv | b | bInv deriving DecidableEq

def f2Inv : F2Gen → F2Gen
  | .a => .aInv | .aInv => .a | .b => .bInv | .bInv => .b

def isInvPair : F2Gen → F2Gen → Bool
  | .a, .a => false | .a, .aInv => true | .a, .b => false | .a, .bInv => false
  | .aInv, .a => true | .aInv, .aInv => false | .aInv, .b => false | .aInv, .bInv => false
  | .b, .a => false | .b, .aInv => false | .b, .b => false | .b, .bInv => true
  | .bInv, .a => false | .bInv, .aInv => false | .bInv, .b => true | .bInv, .bInv => false

def f2Cons (x : F2Gen) : List F2Gen → List F2Gen
  | [] => [x]
  | y :: ys => match isInvPair x y with | true => ys | false => x :: y :: ys

def f2Reduce : List F2Gen → List F2Gen
  | [] => []
  | x :: xs => f2Cons x (f2Reduce xs)

def f2WordInv : List F2Gen → List F2Gen
  | [] => []
  | x :: xs => f2WordInv xs ++ [f2Inv x]

def f2Trace (w : List F2Gen) : Nat :=
  match f2Reduce w with | [] => 1 | _ :: _ => 0

theorem f2Cons_len_le (x : F2Gen) (ys : List F2Gen) : (f2Cons x ys).length ≤ ys.length + 1 := by
  cases ys with
  | nil => exact Nat.le_refl 1
  | cons y tl =>
    cases x <;> cases y
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ tl.length) (Nat.le_succ (tl.length + 1))
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ tl.length) (Nat.le_succ (tl.length + 1))
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ tl.length) (Nat.le_succ (tl.length + 1))
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ tl.length) (Nat.le_succ (tl.length + 1))
    · exact Nat.le_refl _

theorem f2Reduce_len_le : ∀ w : List F2Gen, (f2Reduce w).length ≤ w.length
  | [] => Nat.le_refl 0
  | x :: xs => Nat.le_trans (f2Cons_len_le x (f2Reduce xs)) (Nat.succ_le_succ (f2Reduce_len_le xs))

/-- Theorem 5 (`mathpy` `287.md` finite core): Free group `F₂` generator involution,
    non-increasing reduced-word length, generator-level trace checks `τ(g·g⁻¹) = τ(g⁻¹·g) = 1` &
    `τ(g₁·g₂) = τ(g₂·g₁)` for ALL `g, g₁, g₂ : F2Gen` (full faithfulness is not proved), plus
    the elementary scaling arithmetic `t·(r − 1) = s − 1` (`t > 0, r > 1 → s > 1`). -/
theorem mathpy_287_free_group_reduced_word_trace_core :
    (∀ g : F2Gen, f2Inv (f2Inv g) = g)
    ∧ (∀ w : List F2Gen, (f2Reduce w).length ≤ w.length)
    ∧ (∀ g : F2Gen, f2Trace [g, f2Inv g] = 1 ∧ f2Trace [f2Inv g, g] = 1)
    ∧ (∀ g1 g2 : F2Gen, f2Trace [g1, g2] = f2Trace [g2, g1])
    ∧ (∀ t r s : Nat, 0 < t → 1 < r → t * (r - 1) = s - 1 → 1 < s) := by
  refine ⟨fun g => by cases g <;> rfl, f2Reduce_len_le, ?_, ?_, ?_⟩
  · intro g; cases g <;> decide
  · intro g1 g2; cases g1 <;> cases g2 <;> decide
  · intro t r s ht hr heq
    have hrm : 0 < r - 1 := by
      cases hk : r - 1 with
      | zero =>
        have := natSubAddCancel (Nat.le_of_lt hr)
        rw [hk, natAddZeroLeft] at this
        exact absurd (this ▸ hr) (Nat.lt_irrefl _)
      | succ k => exact Nat.zero_lt_succ k
    have hpos : 0 < s - 1 := by rw [← heq]; exact Nat.mul_pos ht hrm
    cases hs : s with
    | zero => rw [hs] at hpos; exact nomatch hpos
    | succ k =>
      cases k with
      | zero => rw [hs] at hpos; exact nomatch hpos
      | succ m => exact Nat.succ_lt_succ (Nat.zero_lt_succ m)

/-! ### Section 6: `mathpy` `295.md` — Kadison–Ringrose Hochschild `δ²(δ¹ f) = 0` & `Mat2Z` Derivations -/

def m2Comm (X A : Mat2Z) : Mat2Z := m2Sub (m2Mul X A) (m2Mul A X)

def hochschildD1 (f : ZInt → ZInt) (a b : ZInt) : ZInt :=
  zAdd (zSub (zMul a (f b)) (f (zMul a b))) (zMul (f a) b)

def hochschildD2 (g : ZInt → ZInt → ZInt) (a b c : ZInt) : ZInt :=
  zAdd (zSub (zMul a (g b c)) (g (zMul a b) c))
       (zSub (g a (zMul b c)) (zMul (g a b) c))

theorem m2Mul_add_r (X A B : Mat2Z) : m2Mul X (m2Add A B) = m2Add (m2Mul X A) (m2Mul X B) := by
  unfold m2Mul m2Add; dsimp only
  congr 1 <;> (rw [zMul_add_r, zMul_add_r,
    zAdd_assoc, zAdd_assoc]; congr 1; rw [← zAdd_assoc, zAdd_comm (zMul _ _) (zMul _ _), zAdd_assoc])

theorem m2Mul_add_l (A B X : Mat2Z) : m2Mul (m2Add A B) X = m2Add (m2Mul A X) (m2Mul B X) := by
  unfold m2Mul m2Add; dsimp only
  congr 1 <;> (rw [zMul_add_l, zMul_add_l,
    zAdd_assoc, zAdd_assoc]; congr 1; rw [← zAdd_assoc, zAdd_comm (zMul _ _) (zMul _ _), zAdd_assoc])

theorem m2Mul_assoc (A B C : Mat2Z) : m2Mul (m2Mul A B) C = m2Mul A (m2Mul B C) := by
  unfold m2Mul; dsimp only
  congr 1 <;> (
    repeat rw [zMul_add_l]
    repeat rw [zMul_add_r]
    repeat rw [zMul_assoc]
    rw [zAdd_assoc, zAdd_assoc]
    congr 1
    rw [← zAdd_assoc, zAdd_comm (zMul _ _) (zMul _ _), zAdd_assoc])

/-- Theorem 6 (`mathpy` `295.md` finite core): Universal Hochschild coboundary identity
    `δ²(δ¹ f)(a, b, c) = 0` for ALL `f : ZInt → ZInt`, non-commutative inner-derivation
    Leibniz rule `d_X(AB) = d_X(A)B + A d_X(B)` on ALL `X, A, B : Mat2Z`, and `δ¹(id)(a,b) = a·b`. -/
theorem mathpy_295_kadison_ringrose_hochschild_m2_core :
    (∀ f : ZInt → ZInt, ∀ a b c : ZInt, zEq (hochschildD2 (hochschildD1 f) a b c) zZero)
    ∧ (∀ X A B : Mat2Z, m2Eq (m2Comm X (m2Mul A B)) (m2Add (m2Mul (m2Comm X A) B) (m2Mul A (m2Comm X B))))
    ∧ (∀ a b : ZInt, zEq (hochschildD1 (fun x => x) a b) (zMul a b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f a b c
    unfold hochschildD2 hochschildD1 zSub
    rw [zMul_add_r, zMul_add_r, zNeg_add, zNeg_add, zMul_add_l, zMul_add_l, zNeg_add, zNeg_add,
        zMul_neg_r, zMul_neg_l, zNeg_neg, zNeg_neg,
        ← zMul_assoc a b c, ← zMul_assoc (f a) b c, ← zMul_assoc a (f b) c, ← zMul_assoc a b (f c)]
    let T1 := zMul (zMul a b) (f c)
    let T2 := zMul a (f (zMul b c))
    let T3 := zMul (zMul a (f b)) c
    let T4 := f (zMul (zMul a b) c)
    let T5 := zMul (f (zMul a b)) c
    let T6 := zMul (zMul (f a) b) c
    unfold zEq zAdd zNeg zZero; dsimp only
    rw [natAddZeroLeft, Nat.add_zero]
    let env : Nat → Nat := fun
      | 0 => T1.p | 1 => T1.n | 2 => T2.p | 3 => T2.n | 4 => T3.p | 5 => T3.n
      | 6 => T4.p | 7 => T4.n | 8 => T5.p | 9 => T5.n | 10 => T6.p | _ => T6.n
    have heq := evalIds_eq_of_sort env
      [0, 3, 4, 1, 6, 9, 2, 7, 10, 5, 8, 11]
      [1, 2, 5, 0, 7, 8, 3, 6, 11, 4, 9, 10] rfl
    have hl : (((env 0 + env 3) + env 4) + ((env 1 + env 6) + env 9))
        + (((env 2 + env 7) + env 10) + ((env 5 + env 8) + env 11))
        = evalIds env [0, 3, 4, 1, 6, 9, 2, 7, 10, 5, 8, 11] := by
      change (((env 0 + env 3) + env 4) + ((env 1 + env 6) + env 9))
        + (((env 2 + env 7) + env 10) + ((env 5 + env 8) + env 11))
        = env 0 + (env 3 + (env 4 + (env 1 + (env 6 + (env 9 + (env 2 + (env 7 + (env 10 + (env 5 + (env 8 + (env 11 + 0)))))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    have hr : (((env 1 + env 2) + env 5) + ((env 0 + env 7) + env 8))
        + (((env 3 + env 6) + env 11) + ((env 4 + env 9) + env 10))
        = evalIds env [1, 2, 5, 0, 7, 8, 3, 6, 11, 4, 9, 10] := by
      change (((env 1 + env 2) + env 5) + ((env 0 + env 7) + env 8))
        + (((env 3 + env 6) + env 11) + ((env 4 + env 9) + env 10))
        = env 1 + (env 2 + (env 5 + (env 0 + (env 7 + (env 8 + (env 3 + (env 6 + (env 11 + (env 4 + (env 9 + (env 10 + 0)))))))))))
      rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
    exact (by rw [hl, hr]; exact heq :
      (((env 0 + env 3) + env 4) + ((env 1 + env 6) + env 9))
      + (((env 2 + env 7) + env 10) + ((env 5 + env 8) + env 11))
      = (((env 1 + env 2) + env 5) + ((env 0 + env 7) + env 8))
      + (((env 3 + env 6) + env 11) + ((env 4 + env 9) + env 10)))
  · intro X A B
    have m2Mul_neg_l' : ∀ U V : Mat2Z, m2Mul (m2Neg U) V = m2Neg (m2Mul U V) := by
      intro U V; unfold m2Mul m2Neg
      congr 1 <;> (rw [zMul_neg_l, zMul_neg_l]; rfl)
    have m2Mul_neg_r' : ∀ U V : Mat2Z, m2Mul U (m2Neg V) = m2Neg (m2Mul U V) := by
      intro U V; unfold m2Mul m2Neg
      congr 1 <;> (rw [zMul_neg_r, zMul_neg_r]; rfl)
    unfold m2Comm m2Sub m2Eq
    have hlhs := m2Mul_assoc X A B
    have hd : m2Add (m2Mul (m2Add (m2Mul X A) (m2Neg (m2Mul A X))) B)
                    (m2Mul A (m2Add (m2Mul X B) (m2Neg (m2Mul B X))))
            = m2Add (m2Add (m2Mul (m2Mul X A) B) (m2Neg (m2Mul (m2Mul A X) B)))
                    (m2Add (m2Mul (m2Mul A X) B) (m2Neg (m2Mul (m2Mul A B) X))) := by
      rw [m2Mul_add_l, m2Mul_add_r, m2Mul_neg_l', m2Mul_neg_r', m2Mul_assoc A X B, m2Mul_assoc A B X]
    rw [hd, ← hlhs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply zEq_symm; exact zEq_cancel_add_mid (m2Mul (m2Mul X A) B).a (zNeg (m2Mul (m2Mul A X) B).a) (zNeg (m2Mul (m2Mul A B) X).a) |> fun h => by rwa [zNeg_neg] at h
    · apply zEq_symm; exact zEq_cancel_add_mid (m2Mul (m2Mul X A) B).b (zNeg (m2Mul (m2Mul A X) B).b) (zNeg (m2Mul (m2Mul A B) X).b) |> fun h => by rwa [zNeg_neg] at h
    · apply zEq_symm; exact zEq_cancel_add_mid (m2Mul (m2Mul X A) B).c (zNeg (m2Mul (m2Mul A X) B).c) (zNeg (m2Mul (m2Mul A B) X).c) |> fun h => by rwa [zNeg_neg] at h
    · apply zEq_symm; exact zEq_cancel_add_mid (m2Mul (m2Mul X A) B).d (zNeg (m2Mul (m2Mul A X) B).d) (zNeg (m2Mul (m2Mul A B) X).d) |> fun h => by rwa [zNeg_neg] at h
  · intro a b
    unfold hochschildD1 zSub; dsimp only
    exact zEq_trans (zEq_add_l (zSub_self_eq_zero (zMul a b))) (by rw [zAdd_zero_l]; exact zEq_refl (zMul a b))

/-! ### Section 7: `mathpy` `317.md` — Universal Eckmann–Hilton Interchange & `Δ³` Simplicial Nerve -/

def face3 (i : Nat) (t : Nat × Nat × Nat × Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => (t.2.1, t.2.2.1, t.2.2.2)
  | 1 => (t.1, t.2.2.1, t.2.2.2)
  | 2 => (t.1, t.2.1, t.2.2.2)
  | _ => (t.1, t.2.1, t.2.2.1)

def face2 (i : Nat) (t : Nat × Nat × Nat) : Nat × Nat :=
  match i with
  | 0 => (t.2.1, t.2.2)
  | 1 => (t.1, t.2.2)
  | _ => (t.1, t.2.1)

/-- Theorem 7 (`mathpy` `317.md` finite core): All 6 simplicial face identities
    `∂_i ∂_j = ∂_{j-1} ∂_i` (`0 ≤ i < j ≤ 3`) on `Δ³`, plus universal abstract **Eckmann–Hilton**
    coincidence and commutativity over ANY carrier `α : Type` with two unital binary operations
    sharing a unit `e : α` and obeying interchange (strict 2-categories / Thomason model structure
    are not formalized here). -/
theorem mathpy_317_thomason_globular_nerve_core :
    (∀ (v0 v1 v2 v3 : Nat),
      let s := (v0, v1, v2, v3)
      face2 0 (face3 1 s) = face2 0 (face3 0 s)
      ∧ face2 0 (face3 2 s) = face2 1 (face3 0 s)
      ∧ face2 0 (face3 3 s) = face2 2 (face3 0 s)
      ∧ face2 1 (face3 2 s) = face2 1 (face3 1 s)
      ∧ face2 1 (face3 3 s) = face2 2 (face3 1 s)
      ∧ face2 2 (face3 3 s) = face2 2 (face3 2 s))
    ∧ (∀ (α : Type) (e : α) (h : α → α → α)
        (_ : ∀ a, h e a = a) (_ : ∀ a, h a e = a)
        (vop : α → α → α) (_ : ∀ a, vop e a = a) (_ : ∀ a, vop a e = a)
        (_ : ∀ a1 a2 b1 b2, vop (h a1 b1) (h a2 b2) = h (vop a1 a2) (vop b1 b2))
        (a b : α), h a b = vop a b ∧ vop a b = vop b a) := by
  refine ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro α e h h_id_l h_id_r vop v_id_l v_id_r hint a b
  have h1 : h a b = vop a b := by
    have := hint a e e b
    rw [h_id_r a, h_id_l b, v_id_r a, v_id_l b] at this
    exact this.symm
  have h2 : vop b a = h a b := by
    have := hint e a b e
    rw [h_id_l b, h_id_r a, v_id_l a, v_id_r b] at this
    exact this
  exact ⟨h1, by rw [← h1, ← h2]⟩

/-! ### Section 8: `FSG` Abel Separation at Sixteenth-Integer Resolution (`p = m/16`) -/

theorem powNat_mul (a b : Nat) : ∀ n : Nat, powNat (a * b) n = powNat a n * powNat b n
  | 0 => rfl
  | n + 1 => by
    change (a * b) * powNat (a * b) n = (a * powNat a n) * (b * powNat b n)
    rw [powNat_mul a b n, natMulPairSwap a b (powNat a n) (powNat b n)]

theorem powNat_mul_exp (a m : Nat) : ∀ k : Nat, powNat (powNat a m) k = powNat a (m * k)
  | 0 => by rw [Nat.mul_zero]; rfl
  | k + 1 => by
    rw [Nat.mul_succ, powNat_add a (m * k) m, Nat.mul_comm (powNat a (m * k)) (powNat a m)]
    change powNat a m * powNat (powNat a m) k = powNat a m * powNat a (m * k)
    exact congrArg (powNat a m * ·) (powNat_mul_exp a m k)

theorem natMulLtPos {a b c : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  cases c with
  | zero => exact nomatch hc
  | succ k =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_of_lt h)) h

/-- Rational lower-bound brackets `l/d ≤ 2^{r/16}` for `m = 16 + r ∈ {24..31}`. -/
def neg16Bracket : Nat → Nat × Nat
  | 24 => (4, 3) | 25 => (4, 3) | 26 => (3, 2) | 27 => (3, 2)
  | 28 => (3, 2) | 29 => (5, 3) | 30 => (7, 4) | 31 => (13, 7)
  | _ => (1, 1)

/-- Rational upper-bound brackets `u/d ≥ 2^{r/16}` for `r ∈ {1..15}`. -/
def pos16Bracket : Nat → Nat × Nat
  | 1 => (14, 13) | 2 => (8, 7) | 3 => (5, 4) | 4 => (4, 3) | 5 => (4, 3)
  | 6 => (3, 2) | 7 => (3, 2) | 8 => (3, 2) | 9 => (3, 2)
  | _ => (2, 1)

theorem powNat2_16 : powNat 2 16 = 65536 := rfl
theorem powNat3_16 : powNat 3 16 = 43046721 := rfl

/-- Inductive positivity propagation across `k → k + 1` (`m → m + 16`):
    LHS scales by at most `2^16 = 65536`; RHS scales by `3^16 = 43046721`. -/
theorem sixteenth_pos_ind (u d r : Nat)
    (hbase : powNat (8 * u + d) 16 < powNat d 16 * powNat 3 (32 + r)) :
    ∀ k : Nat, powNat (8 * pow2 k * u + d) 16 < powNat d 16 * powNat 3 (32 + 16 * k + r)
  | 0 => by
    change powNat (8 * 1 * u + d) 16 < powNat d 16 * powNat 3 (32 + 16 * 0 + r)
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    exact hbase
  | k + 1 => by
    have ih := sixteenth_pos_ind u d r hbase k
    have hstep : 8 * pow2 (k + 1) * u + d ≤ 2 * (8 * pow2 k * u + d) := by
      have he : 8 * pow2 (k + 1) * u = 2 * (8 * pow2 k * u) := by
        change 8 * (2 * pow2 k) * u = 2 * (8 * pow2 k * u)
        rw [natMulSwapMid 8 2 (pow2 k), natMulAssoc 2 (8 * pow2 k) u]
      rw [he, Nat.mul_add]
      have hd2 : d ≤ 2 * d := by rw [Nat.succ_mul 1, Nat.one_mul]; exact Nat.le_add_right d d
      exact Nat.add_le_add_left hd2 _
    have hp1 : powNat (8 * pow2 (k + 1) * u + d) 16 ≤ powNat (2 * (8 * pow2 k * u + d)) 16 :=
      powNat_mul_le _ _ 16 hstep
    have hp2 : powNat (2 * (8 * pow2 k * u + d)) 16 = 65536 * powNat (8 * pow2 k * u + d) 16 := by
      rw [powNat_mul 2 _ 16, powNat2_16]
    have hp3 : 65536 * powNat (8 * pow2 k * u + d) 16 < 65536 * (powNat d 16 * powNat 3 (32 + 16 * k + r)) :=
      natMulLtPos (by decide : 0 < 65536) ih
    have hp4 : 65536 * (powNat d 16 * powNat 3 (32 + 16 * k + r))
        ≤ 43046721 * (powNat d 16 * powNat 3 (32 + 16 * k + r)) :=
      Nat.mul_le_mul_right _ (by decide : 65536 ≤ 43046721)
    have hrhs : 43046721 * (powNat d 16 * powNat 3 (32 + 16 * k + r))
        = powNat d 16 * powNat 3 (32 + 16 * (k + 1) + r) := by
      have hexp : 32 + 16 * (k + 1) + r = 16 + (32 + 16 * k + r) := by
        rw [Nat.mul_succ, Nat.add_comm (16 * k) 16, ← Nat.add_assoc 32 16 (16 * k),
            Nat.add_comm 32 16, Nat.add_assoc 16 32 (16 * k), Nat.add_assoc 16 (32 + 16 * k) r]
      rw [hexp, powNat_add 3 16 (32 + 16 * k + r), powNat3_16, natMulSwapMid]
    rw [hp2] at hp1
    rw [← hrhs]
    exact Nat.lt_of_le_of_lt hp1 (Nat.lt_of_lt_of_le hp3 hp4)

theorem abel_int_gt_of_ge3 : ∀ k : Nat, 2 * pow2 (3 + k) + 1 < powNat 3 (3 + k)
  | 0 => by decide
  | k + 1 => by
    have ih := abel_int_gt_of_ge3 k
    have he : 3 + (k + 1) = (3 + k) + 1 := Nat.add_assoc 3 k 1
    rw [he]
    change 2 * (2 * pow2 (3 + k)) + 1 < 3 * powNat 3 (3 + k)
    have h1 : 2 * (2 * pow2 (3 + k)) + 1 ≤ 2 * (2 * pow2 (3 + k) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (by decide : 1 ≤ 2) _
    have h2 : 2 * (2 * pow2 (3 + k) + 1) < 2 * powNat 3 (3 + k) :=
      natMulLtPos (by decide : 0 < 2) ih
    have h3 : 2 * powNat 3 (3 + k) ≤ 3 * powNat 3 (3 + k) :=
      Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-- Helper: exact `Nat` Euclidean division by 16 without `Nat.div` axioms. -/
def divMod16 : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let qr := divMod16 n
    match natLtB qr.2 15 with
    | true => (qr.1, qr.2 + 1)
    | false => (qr.1 + 1, 0)

theorem divMod16_spec : ∀ n : Nat, 16 * (divMod16 n).1 + (divMod16 n).2 = n ∧ (divMod16 n).2 < 16
  | 0 => ⟨rfl, by decide⟩
  | n + 1 => by
    obtain ⟨heq, hlt⟩ := divMod16_spec n
    unfold divMod16; dsimp only
    cases hc : natLtB (divMod16 n).2 15 with
    | true =>
      change 16 * (divMod16 n).1 + ((divMod16 n).2 + 1) = n + 1 ∧ (divMod16 n).2 + 1 < 16
      exact ⟨by rw [← Nat.add_assoc, heq], Nat.succ_lt_succ (natLtB_sound _ _ hc)⟩
    | false =>
      change 16 * ((divMod16 n).1 + 1) + 0 = n + 1 ∧ 0 < 16
      have h15 : (divMod16 n).2 = 15 := by
        cases Nat.lt_or_ge (divMod16 n).2 15 with
        | inl hl => rw [natLtB_complete _ _ hl] at hc; exact nomatch hc
        | inr hge => exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge
      refine ⟨?_, by decide⟩
      rw [Nat.mul_succ, Nat.add_zero]
      change 16 * (divMod16 n).1 + (15 + 1) = n + 1
      rw [← Nat.add_assoc, ← h15, heq]

/-- Theorem 8 (`FSG` Abel separation at `p = m/16` resolution):
    For `T = [3]`, `U = [2, 2, 1]`, and EVERY integer `m ≥ 1` (`p = m/16`):
    - `1 ≤ m ≤ 15`: `3^m < 3^16` (so `3^{m/16} < 3 < 2·2^{m/16} + 1`);
    - `16 ≤ m ≤ 23`: `3^m < 5^16` (so `3^{m/16} < 5 ≤ 2·2^{m/16} + 1`);
    - `24 ≤ m ≤ 31`: certified lower bracket `l/d ≤ 2^{(m-16)/16}` with `d^16 · 3^m < (4l + d)^16`;
    - `m = 32` (`p = 2`): **EXACT ZERO** `3^2 = 2 · 2^2 + 1` (`9 = 9`);
    - `m ≥ 33`: certified upper bracket `u/d ≥ 2^{r/16}` with `(8·2^k·u + d)^16 < d^16 · 3^m`
      (for `r = 0, k ≥ 1`, `2 · 2^{3+k'} + 1 < 3^{3+k'}`).
    Real-root reading: because `x ↦ x^16` is strictly increasing on `ℝ_{>0}`, each integer
    16th-power inequality certifies the corresponding inequality for `p = m/16`. -/
theorem fsg_abel_sixteenth_int_exponent_sep :
    (∀ m : Nat, 1 ≤ m → m ≤ 15 → powNat 3 m < powNat 3 16)
    ∧ (∀ m : Nat, 16 ≤ m → m ≤ 23 → powNat 3 m < powNat 5 16)
    ∧ (∀ m : Nat, 24 ≤ m → m ≤ 31 →
        let ld := neg16Bracket m
        powNat ld.1 16 ≤ powNat ld.2 16 * pow2 (m - 16)
        ∧ powNat ld.2 16 * powNat 3 m < powNat (4 * ld.1 + ld.2) 16)
    ∧ (powNat 3 2 = 2 * pow2 2 + 1)
    ∧ (∀ m : Nat, 33 ≤ m →
        ∃ (k r u d : Nat), m = 32 + 16 * k + r ∧ r < 16 ∧ 0 < d
          ∧ powNat d 16 * pow2 r ≤ powNat u 16
          ∧ powNat (8 * pow2 k * u + d) 16 < powNat d 16 * powNat 3 m) := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro m _ hm15
    have hle : powNat 3 m ≤ powNat 3 15 := by
      have : ∀ a b : Nat, a ≤ b → powNat 3 a ≤ powNat 3 b := fun a b hab => by
        have hd : a + (b - a) = b := by rw [Nat.add_comm]; exact natSubAddCancel hab
        rw [← hd, powNat_add]
        exact Nat.le_mul_of_pos_right _ (natPowPos 3 (b - a) (by decide))
      exact this m 15 hm15
    exact Nat.lt_of_le_of_lt hle (by decide : powNat 3 15 < powNat 3 16)
  · intro m _ hm23
    have hle : powNat 3 m ≤ powNat 3 23 := by
      have : ∀ a b : Nat, a ≤ b → powNat 3 a ≤ powNat 3 b := fun a b hab => by
        have hd : a + (b - a) = b := by rw [Nat.add_comm]; exact natSubAddCancel hab
        rw [← hd, powNat_add]
        exact Nat.le_mul_of_pos_right _ (natPowPos 3 (b - a) (by decide))
      exact this m 23 hm23
    exact Nat.lt_of_le_of_lt hle (by decide : powNat 3 23 < powNat 5 16)
  · intro m h24 h31
    have hcases : m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 := by
      cases Nat.eq_or_lt_of_le h24 with
      | inl e => exact Or.inl e.symm
      | inr h25 => cases Nat.eq_or_lt_of_le h25 with
        | inl e => exact Or.inr (Or.inl e.symm)
        | inr h26 => cases Nat.eq_or_lt_of_le h26 with
          | inl e => exact Or.inr (Or.inr (Or.inl e.symm))
          | inr h27 => cases Nat.eq_or_lt_of_le h27 with
            | inl e => exact Or.inr (Or.inr (Or.inr (Or.inl e.symm)))
            | inr h28 => cases Nat.eq_or_lt_of_le h28 with
              | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))
              | inr h29 => cases Nat.eq_or_lt_of_le h29 with
                | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))))
                | inr h30 => cases Nat.eq_or_lt_of_le h30 with
                  | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))))
                  | inr h31' => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_antisymm h31 h31')))))))
    rcases hcases with h | h | h | h | h | h | h | h <;> (subst h; exact ⟨by decide, by decide⟩)
  · intro m hm33
    have hsplit : m = 32 + (m - 32) := by
      rw [Nat.add_comm]; exact (natSubAddCancel (Nat.le_trans (by decide : 32 ≤ 33) hm33)).symm
    let qr := divMod16 (m - 32)
    have ⟨hdiv, hrlt⟩ := divMod16_spec (m - 32)
    have hmeq : m = 32 + 16 * qr.1 + qr.2 := by
      rw [Nat.add_assoc, hdiv]; exact hsplit
    cases hr : qr.2 with
    | zero =>
      have hkpos : 1 ≤ qr.1 := by
        cases hq : qr.1 with
        | zero =>
          rw [hq, hr] at hmeq; exact absurd (hmeq ▸ hm33) (by decide)
        | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
      refine ⟨qr.1, 0, 1, 1, by rw [hr] at hmeq; exact hmeq, by decide, by decide, by decide, ?_⟩
      rw [hr] at hmeq
      rw [hmeq, Nat.add_zero]
      cases hk : qr.1 with
      | zero => rw [hk] at hkpos; exact nomatch hkpos
      | succ k' =>
        have hlt_base : 2 * pow2 (3 + k') + 1 < powNat 3 (3 + k') := abel_int_gt_of_ge3 k'
        have hlhs_eq : 8 * pow2 (k' + 1) * 1 + 1 = 2 * pow2 (3 + k') + 1 := by
          rw [Nat.mul_one]
          have h8 : 8 * pow2 (k' + 1) = pow2 (3 + (k' + 1)) := by
            unfold pow2; rw [powNat_add 2 3 (k' + 1)]; rfl
          have h2 : 2 * pow2 (3 + k') = pow2 (3 + (k' + 1)) := by
            have : 3 + (k' + 1) = (3 + k') + 1 := Nat.add_assoc 3 k' 1
            rw [this]; rfl
          rw [h8, h2]
        have hrhs_eq : powNat 1 16 * powNat 3 (32 + 16 * (k' + 1)) = powNat (powNat 3 (3 + k')) 16 := by
          have h1 : powNat 1 16 = 1 := rfl
          rw [h1, Nat.one_mul, powNat_mul_exp 3 (3 + k') 16]
          have hexp : 32 + 16 * (k' + 1) = (3 + k') * 16 := by
            rw [Nat.mul_succ, natAddMul 3 k' 16, Nat.mul_comm k' 16]
            rw [Nat.add_comm (16 * k') 16, ← Nat.add_assoc 32 16 (16 * k'), Nat.add_comm 48 (16 * k')]
          rw [hexp]
        rw [show 32 + 16 * (k' + 1) + 0 = 32 + 16 * (k' + 1) from Nat.add_zero _, hlhs_eq, hrhs_eq]
        exact powNat_mul_lt _ _ 16 hlt_base (by decide)
    | succ r0 =>
      let ud := pos16Bracket qr.2
      have hr15 : qr.2 ≤ 15 := Nat.le_of_lt_succ hrlt
      have hr_cases : qr.2 = 1 ∨ qr.2 = 2 ∨ qr.2 = 3 ∨ qr.2 = 4 ∨ qr.2 = 5
          ∨ qr.2 = 6 ∨ qr.2 = 7 ∨ qr.2 = 8 ∨ qr.2 = 9 ∨ qr.2 = 10
          ∨ qr.2 = 11 ∨ qr.2 = 12 ∨ qr.2 = 13 ∨ qr.2 = 14 ∨ qr.2 = 15 := by
        have hpos : 1 ≤ qr.2 := by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le r0)
        cases Nat.eq_or_lt_of_le hpos with | inl e => exact Or.inl e.symm | inr h2 =>
        cases Nat.eq_or_lt_of_le h2 with | inl e => exact Or.inr (Or.inl e.symm) | inr h3 =>
        cases Nat.eq_or_lt_of_le h3 with | inl e => exact Or.inr (Or.inr (Or.inl e.symm)) | inr h4 =>
        cases Nat.eq_or_lt_of_le h4 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inl e.symm))) | inr h5 =>
        cases Nat.eq_or_lt_of_le h5 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))) | inr h6 =>
        cases Nat.eq_or_lt_of_le h6 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))) | inr h7 =>
        cases Nat.eq_or_lt_of_le h7 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))))) | inr h8 =>
        cases Nat.eq_or_lt_of_le h8 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))))) | inr h9 =>
        cases Nat.eq_or_lt_of_le h9 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))))))) | inr h10 =>
        cases Nat.eq_or_lt_of_le h10 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))))))) | inr h11 =>
        cases Nat.eq_or_lt_of_le h11 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))))))))) | inr h12 =>
        cases Nat.eq_or_lt_of_le h12 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))))))))) | inr h13 =>
        cases Nat.eq_or_lt_of_le h13 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))))))))))) | inr h14 =>
        cases Nat.eq_or_lt_of_le h14 with | inl e => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))))))))))) | inr h15' =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_antisymm hr15 h15'))))))))))))))
      have hcert : 0 < ud.2 ∧ powNat ud.2 16 * pow2 qr.2 ≤ powNat ud.1 16
          ∧ powNat (8 * ud.1 + ud.2) 16 < powNat ud.2 16 * powNat 3 (32 + qr.2) := by
        change 0 < (pos16Bracket qr.2).2 ∧ powNat (pos16Bracket qr.2).2 16 * pow2 qr.2 ≤ powNat (pos16Bracket qr.2).1 16
          ∧ powNat (8 * (pos16Bracket qr.2).1 + (pos16Bracket qr.2).2) 16 < powNat (pos16Bracket qr.2).2 16 * powNat 3 (32 + qr.2)
        rcases hr_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          <;> (rw [h]; exact ⟨by decide, by decide, by decide⟩)
      refine ⟨qr.1, qr.2, ud.1, ud.2, hmeq, hrlt, hcert.1, hcert.2.1, ?_⟩
      rw [hmeq]
      exact sixteenth_pos_ind ud.1 ud.2 qr.2 hcert.2.2 qr.1

/-! ### Section 9: Mahler Central Binomial Sandwich & Exact Recurrence -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def sumBinom (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => sumBinom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | _, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    unfold binom
    have hlt : n < k := Nat.lt_of_succ_lt_succ h
    rw [binom_eq_zero_of_lt n k hlt, binom_eq_zero_of_lt n (k + 1) (Nat.lt_trans hlt (Nat.lt_succ_self k))]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold binom
    rw [binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

theorem sumBinom_shift (n : Nat) : ∀ k : Nat, sumBinom (n + 1) (k + 1) = sumBinom n (k + 1) + sumBinom n k
  | 0 => by
    change 1 + (binom n 0 + binom n 1) = (binom n 0 + binom n 1) + binom n 0
    rw [show binom n 0 = 1 from by cases n <;> rfl, Nat.add_comm]
  | k + 1 => by
    change sumBinom (n + 1) (k + 1) + (binom n (k + 1) + binom n (k + 2))
         = (sumBinom n (k + 1) + binom n (k + 2)) + (sumBinom n k + binom n (k + 1))
    rw [sumBinom_shift n k,
        natAdd4Swap (sumBinom n (k + 1)) (sumBinom n k) (binom n (k + 1)) (binom n (k + 2)),
        Nat.add_assoc (sumBinom n (k + 1)) (binom n (k + 1)) (sumBinom n k + binom n (k + 2)),
        Nat.add_assoc (sumBinom n (k + 1)) (binom n (k + 2)) (sumBinom n k + binom n (k + 1))]
    exact congrArg (sumBinom n (k + 1) + ·) (by
      rw [Nat.add_comm (binom n (k + 1)) (sumBinom n k + binom n (k + 2)),
          Nat.add_assoc (sumBinom n k) (binom n (k + 2)) (binom n (k + 1)),
          Nat.add_comm (binom n (k + 2)) (binom n (k + 1)),
          ← Nat.add_assoc (sumBinom n k) (binom n (k + 1)) (binom n (k + 2)),
          Nat.add_comm (sumBinom n k + binom n (k + 1)) (binom n (k + 2))])

theorem sumBinom_row_eq_pow2 : ∀ n : Nat, sumBinom n n = pow2 n
  | 0 => rfl
  | n + 1 => by
    rw [sumBinom_shift n n]
    change (sumBinom n n + binom n (n + 1)) + sumBinom n n = 2 * pow2 n
    rw [binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero, sumBinom_row_eq_pow2 n,
        Nat.succ_mul 1, Nat.one_mul]

theorem binom_mul_step : ∀ m k : Nat, (k + 1) * binom m (k + 1) = (m - k) * binom m k
  | 0, k => by
    change (k + 1) * 0 = (0 - k) * binom 0 k
    rw [Nat.mul_zero, Nat.zero_sub, Nat.zero_mul]
  | m + 1, 0 => by
    change 1 * binom (m + 1) 1 = (m + 1) * 1
    rw [Nat.one_mul, Nat.mul_one]
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold binom
      rw [show binom (m + 1) 0 = 1 from rfl, ih, Nat.add_comm]
  | m + 1, k + 1 => by
    rw [Nat.succ_sub_succ]; change (k + 2) * (binom m (k + 1) + binom m (k + 2)) = (m - k) * (binom m k + binom m (k + 1))
    rw [Nat.mul_add, Nat.mul_add, binom_mul_step m (k + 1), ← binom_mul_step m k]
    cases Nat.lt_or_ge m (k + 1) with
    | inr hle =>
      rw [← natAddMul (k + 2) (m - (k + 1)) (binom m (k + 1)),
          ← natAddMul (k + 1) (m - k) (binom m (k + 1))]
      have h1 : (k + 2) + (m - (k + 1)) = m + 1 := by
        rw [Nat.add_comm, show k + 2 = (k + 1) + 1 from rfl, ← Nat.add_assoc, natSubAddCancel hle]
      have h2 : (k + 1) + (m - k) = m + 1 := by
        rw [Nat.add_comm, natSubSuccEq m k hle, Nat.add_right_comm (m - (k + 1)) 1 (k + 1), natSubAddCancel hle]
      rw [h1, h2]
    | inl hgt =>
      have hlt : m < k + 1 := hgt
      have hz1 : binom m (k + 1) = 0 := binom_eq_zero_of_lt m (k + 1) hlt
      have hz2 : m - (k + 1) = 0 := by
        have sub_zero_of_le : ∀ a b : Nat, a ≤ b → a - b = 0 := fun a => by
          induction a with
          | zero => intro b _; exact Nat.zero_sub b
          | succ a ih =>
            intro b hab; cases b with
            | zero => exact nomatch hab
            | succ b => rw [Nat.succ_sub_succ]; exact ih b (Nat.le_of_succ_le_succ hab)
        exact sub_zero_of_le m (k + 1) (Nat.le_of_lt hlt)
      rw [hz1, hz2, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_zero]

theorem binom_symm_aux (m : Nat) : ∀ k : Nat, k ≤ m → binom m k = binom m (m - k) := by
  induction m with
  | zero => intro k hk; cases k with | zero => rfl | succ _ => exact nomatch hk
  | succ m ih =>
    intro k hk
    cases k with
    | zero => rw [natSubZero, binom_self]; rfl
    | succ k =>
      cases Nat.eq_or_lt_of_le hk with
      | inl he => rw [Nat.succ.inj he, Nat.sub_self, binom_self]; rfl
      | inr hlt =>
        have hkm : k + 1 ≤ m := Nat.le_of_lt_succ hlt
        have hsub : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by
          rw [Nat.succ_sub_succ, natSubSuccEq m k hkm]
        rw [hsub]
        unfold binom
        rw [ih k (Nat.le_trans (Nat.le_succ k) hkm), ih (k + 1) hkm,
            natSubSuccEq m k hkm, Nat.add_comm]

theorem binom_mono_up (n : Nat) : ∀ k : Nat, k ≤ n → binom (2 * n) k ≤ binom (2 * n) n := by
  intro k hk
  have hdiff : ∀ d : Nat, k + d ≤ n → binom (2 * n) k ≤ binom (2 * n) (k + d) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero]; exact Nat.le_refl _
    | succ d ih =>
      intro hle
      have hprev := ih (Nat.le_trans (Nat.le_succ _) hle)
      have hstep : binom (2 * n) (k + d) ≤ binom (2 * n) (k + d + 1) := by
        apply natMulLeCancelLeft (c := k + d + 1) (Nat.zero_lt_succ _)
        rw [binom_mul_step (2 * n) (k + d)]
        have hc : k + d + 1 ≤ 2 * n - (k + d) := by
          apply natLeOfAddLeLeft (c := k + d)
          have hle2n : k + d ≤ 2 * n := Nat.le_trans (Nat.le_of_lt hle) (by
            change n ≤ 2 * n; rw [Nat.succ_mul 1, Nat.one_mul]; exact Nat.le_add_right n n)
          rw [Nat.add_comm (k + d) (2 * n - (k + d)), natSubAddCancel hle2n]
          rw [show (k + d) + (k + d + 1) = (k + d + 1) + (k + d) from Nat.add_comm _ _,
              show 2 * n = n + n from by rw [Nat.succ_mul 1, Nat.one_mul]]
          exact Nat.add_le_add hle (Nat.le_of_lt hle)
        exact Nat.mul_le_mul_right _ hc
      exact Nat.le_trans hprev hstep
  have := hdiff (n - k) (by rw [Nat.add_comm, natSubAddCancel hk]; exact Nat.le_refl _)
  rw [Nat.add_comm k (n - k), natSubAddCancel hk] at this
  exact this

theorem binom_le_central (n k : Nat) : binom (2 * n) k ≤ binom (2 * n) n := by
  cases Nat.lt_or_ge n k with
  | inr hle => exact binom_mono_up n k hle
  | inl hgt =>
    cases Nat.lt_or_ge (2 * n) k with
    | inr h2n =>
      rw [binom_symm_aux (2 * n) k h2n]
      apply binom_mono_up n (2 * n - k)
      apply natLeOfAddLeLeft (c := k)
      rw [Nat.add_comm k (2 * n - k), natSubAddCancel h2n,
          show 2 * n = n + n from by rw [Nat.succ_mul 1, Nat.one_mul]]
      exact Nat.add_le_add_right (Nat.le_of_lt hgt) n
    | inl hgt2 =>
      rw [binom_eq_zero_of_lt (2 * n) k hgt2]; exact Nat.zero_le _

theorem sumBinom_le_mul (n : Nat) : ∀ k : Nat, sumBinom (2 * n) k ≤ (k + 1) * binom (2 * n) n
  | 0 => by
    change binom (2 * n) 0 ≤ 1 * binom (2 * n) n
    rw [Nat.one_mul]; exact binom_le_central n 0
  | k + 1 => by
    change sumBinom (2 * n) k + binom (2 * n) (k + 1) ≤ (k + 2) * binom (2 * n) n
    have h1 := sumBinom_le_mul n k
    have h2 := binom_le_central n (k + 1)
    have h3 : (k + 1) * binom (2 * n) n + binom (2 * n) n = (k + 2) * binom (2 * n) n := by
      rw [Nat.succ_mul (k + 1)]
    exact h3 ▸ Nat.add_le_add h1 h2

theorem binom_le_sumBinom (m : Nat) : ∀ k j : Nat, k ≤ j → binom m k ≤ sumBinom m j
  | k, 0, hk => by cases k with | zero => exact Nat.le_refl _ | succ _ => exact nomatch hk
  | k, j + 1, hk => by
    cases Nat.eq_or_lt_of_le hk with
    | inl he => subst he; exact Nat.le_add_left _ _
    | inr hlt => exact Nat.le_trans (binom_le_sumBinom m k j (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)

theorem pow2_two_mul_eq_pow4 : ∀ n : Nat, pow2 (2 * n) = pow4 n
  | 0 => rfl
  | n + 1 => by
    unfold pow2; rw [Nat.mul_succ, powNat_add 2 (2 * n) 2]
    change pow2 (2 * n) * 4 = 4 * pow4 n
    rw [pow2_two_mul_eq_pow4 n, Nat.mul_comm]

theorem central_binom_recurrence (n : Nat) :
    (n + 1) * binom (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * binom (2 * n) n := by
  have h1 : binom (2 * n + 2) (n + 1) = 2 * binom (2 * n + 1) n := by
    rw [show binom (2 * n + 2) (n + 1) = binom (2 * n + 1) n + binom (2 * n + 1) (n + 1) from rfl]
    have hs : binom (2 * n + 1) (n + 1) = binom (2 * n + 1) n := by
      have hsub : 2 * n + 1 - (n + 1) = n := by
        rw [Nat.succ_sub_succ, show 2 * n = n + n from by rw [Nat.succ_mul 1, Nat.one_mul], natAddSubCancelLeft]
      rw [binom_symm_aux (2 * n + 1) (n + 1) (by
        rw [show 2 * n = n + n from by rw [Nat.succ_mul 1, Nat.one_mul]]
        exact Nat.succ_le_succ (Nat.le_add_right n n)), hsub]
    change binom (2 * n + 1) n + binom (2 * n + 1) (n + 1) = 2 * binom (2 * n + 1) n
    rw [hs]; exact (by rw [Nat.succ_mul 1, Nat.one_mul] : 2 * binom (2 * n + 1) n = binom (2 * n + 1) n + binom (2 * n + 1) n).symm
  rw [h1, natMulSwapMid (n + 1) 2 (binom (2 * n + 1) n), natMulAssoc 2 (2 * n + 1) (binom (2 * n) n)]
  apply congrArg (2 * ·)
  cases n with
  | zero => decide
  | succ k =>
    rw [show binom (2 * (k + 1) + 1) (k + 1) = binom (2 * (k + 1)) k + binom (2 * (k + 1)) (k + 1) from rfl, Nat.mul_add]
    have habs : (k + 2) * binom (2 * (k + 1)) k = (k + 1) * binom (2 * (k + 1)) (k + 1) := by
      have hs := binom_mul_step (2 * (k + 1)) k
      have hsub : 2 * (k + 1) - k = k + 2 := by
        rw [show 2 * (k + 1) = k + (k + 2) from by
          rw [Nat.succ_mul 1, Nat.one_mul, Nat.add_assoc k 1 (k + 1), Nat.add_comm 1 (k + 1)]]
        exact natAddSubCancelLeft k (k + 2)
      rw [hsub] at hs; exact hs.symm
    rw [habs, ← natAddMul (k + 1) (k + 2) (binom (2 * (k + 1)) (k + 1))]
    have hc : (k + 1) + (k + 2) = 2 * (k + 1) + 1 := by
      rw [Nat.succ_mul 1, Nat.one_mul, Nat.add_assoc (k + 1) (k + 1) 1]
    rw [hc]

/-- Theorem 9 (Central-binomial universal sandwich & ratio recurrence):
    For ALL `n : Nat`, `C(2n, n) ≤ 4^n ≤ (2n + 1) · C(2n, n)` and the exact ratio recurrence
    `(n + 1) · C(2n + 2, n + 1) = 2(2n + 1) · C(2n, n)`, plus `n = 0..5` spot-checks. -/
theorem mahler_central_binom_and_product_bounds :
    (∀ n : Nat, binom (2 * n) n ≤ pow4 n ∧ pow4 n ≤ (2 * n + 1) * binom (2 * n) n)
    ∧ (∀ n : Nat, (n + 1) * binom (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * binom (2 * n) n)
    ∧ (binom 0 0 = 1 ∧ binom 2 1 = 2 ∧ binom 4 2 = 6 ∧ binom 6 3 = 20 ∧ binom 8 4 = 70 ∧ binom 10 5 = 252) := by
  refine ⟨fun n => ⟨?_, ?_⟩, central_binom_recurrence, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  · rw [← pow2_two_mul_eq_pow4 n, ← sumBinom_row_eq_pow2 (2 * n)]
    exact binom_le_sumBinom (2 * n) n (2 * n) (by
      rw [Nat.succ_mul 1, Nat.one_mul]; exact Nat.le_add_right n n)
  · rw [← pow2_two_mul_eq_pow4 n, ← sumBinom_row_eq_pow2 (2 * n)]
    exact sumBinom_le_mul n (2 * n)

/-! ### Section 10: Thorp `2^{r+1}`-Card Deck Bit Involution & Conservation -/

def halfNat (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 =>
    match k with
    | 0 => 0
    | m + 1 => halfNat m + 1

def parityB (n : Nat) : Bool :=
  match n with
  | 0 => false
  | k + 1 =>
    match k with
    | 0 => true
    | m + 1 => parityB m

theorem halfNat_two_mul_add (j b : Nat) (hb : b ≤ 1) : halfNat (2 * j + b) = j := by
  induction j with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => cases b with | zero => rfl | succ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hb))
  | succ j ih =>
    have e : 2 * (j + 1) + b = (2 * j + b) + 2 := by
      rw [Nat.mul_succ, Nat.add_right_comm (2 * j) 2 b]
    rw [e]; change halfNat (2 * j + b) + 1 = j + 1; exact congrArg Nat.succ ih

theorem parityB_two_mul_add (j b : Nat) (hb : b ≤ 1) : parityB (2 * j + b) = natLtB 0 b := by
  induction j with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => cases b with | zero => rfl | succ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hb))
  | succ j ih =>
    have e : 2 * (j + 1) + b = (2 * j + b) + 2 := by
      rw [Nat.mul_succ, Nat.add_right_comm (2 * j) 2 b]
    rw [e]; change parityB (2 * j + b) = natLtB 0 b; exact ih

def thorpRoute (c top : Bool) : Nat :=
  match top with | true => b2n c | false => b2n (bNot c)

def thorpPos (j : Nat) (c top : Bool) : Nat := 2 * j + thorpRoute c top

def thorpUnroute (c : Bool) (p : Bool) : Bool :=
  match c, p with
  | true, true => true | true, false => false
  | false, false => true | false, true => false

def thorpPairSwap (c : Bool) (x y : Nat) : Nat × Nat :=
  match c with | true => (y, x) | false => (x, y)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def thorpApplyPairs : List Bool → List Nat → List Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | c :: cs, x :: xs, y :: ys =>
    let p := thorpPairSwap c x y
    p.1 :: p.2 :: thorpApplyPairs cs xs ys

theorem thorpApplyPairs_len_sum : ∀ (cs : List Bool) (xs ys : List Nat),
    cs.length = xs.length → xs.length = ys.length →
    (thorpApplyPairs cs xs ys).length = xs.length + ys.length
    ∧ listSum (thorpApplyPairs cs xs ys) = listSum xs + listSum ys
  | [], [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h
  | c :: cs, x :: xs, y :: ys, h1, h2 => by
    obtain ⟨ihl, ihs⟩ := thorpApplyPairs_len_sum cs xs ys (Nat.succ.inj h1) (Nat.succ.inj h2)
    constructor
    · change (thorpApplyPairs cs xs ys).length + 2 = (xs.length + 1) + (ys.length + 1)
      rw [ihl, Nat.add_right_comm xs.length 1 (ys.length + 1), ← Nat.add_assoc xs.length ys.length 1]
    · cases c with
      | true =>
        change y + (x + listSum (thorpApplyPairs cs xs ys)) = (x + listSum xs) + (y + listSum ys)
        rw [ihs, ← Nat.add_assoc y x _, Nat.add_comm y x, Nat.add_assoc x y _,
            natAdd4Swap x (listSum xs) y (listSum ys), ← Nat.add_assoc x y _]
      | false =>
        change x + (y + listSum (thorpApplyPairs cs xs ys)) = (x + listSum xs) + (y + listSum ys)
        rw [ihs, natAdd4Swap x (listSum xs) y (listSum ys), ← Nat.add_assoc x y _]

/-- Theorem 10 (Thorp pair routing, swap involution & length/sum conservation):
    For ALL `n, j, c, top` (with `2 · 2^r = 2^{r+1}` as a deck-size spot check; mixing is out of scope):
    1. Pair routing is a bijection on `{2j, 2j+1}`, disjoint across `j1 ≠ j2`, and strictly in `< 2n`;
    2. Exact inverse decoding `(halfNat, thorpUnroute c ∘ parityB)` recovers `(j, top)`;
    3. `thorpPairSwap c` is an exact involution with sum conservation;
    4. Full `thorpApplyPairs` conserves list length and total card-label sum only (not full permutation). -/
theorem thorp_2powr_deck_bit_involution_and_conservation :
    (∀ n j : Nat, ∀ c : Bool, j < n →
      thorpPos j c true ≠ thorpPos j c false
      ∧ thorpPos j c true + thorpPos j c false = 4 * j + 1
      ∧ thorpPos j c true < 2 * n ∧ thorpPos j c false < 2 * n)
    ∧ (∀ j1 j2 : Nat, ∀ c1 c2 b1 b2 : Bool, j1 ≠ j2 → thorpPos j1 c1 b1 ≠ thorpPos j2 c2 b2)
    ∧ (∀ j : Nat, ∀ c top : Bool,
        halfNat (thorpPos j c top) = j ∧ thorpUnroute c (parityB (thorpPos j c top)) = top)
    ∧ (∀ c : Bool, ∀ x y : Nat,
        let p := thorpPairSwap c x y
        thorpPairSwap c p.1 p.2 = (x, y) ∧ p.1 + p.2 = x + y)
    ∧ (∀ (cs : List Bool) (xs ys : List Nat), cs.length = xs.length → xs.length = ys.length →
        (thorpApplyPairs cs xs ys).length = xs.length + ys.length
        ∧ listSum (thorpApplyPairs cs xs ys) = listSum xs + listSum ys)
    ∧ (∀ r : Nat, 2 * pow2 r = pow2 (r + 1)) := by
  have hb_le : ∀ c top : Bool, thorpRoute c top ≤ 1 := by
    intro c top; cases c <;> cases top <;> decide
  refine ⟨?_, ?_, ?_, ?_, thorpApplyPairs_len_sum, fun _ => rfl⟩
  · intro n j c hj
    have hlt2 : 2 * j + 1 < 2 * n := by
      rw [show 2 * j = j + j from by rw [Nat.succ_mul 1, Nat.one_mul],
          show 2 * n = n + n from by rw [Nat.succ_mul 1, Nat.one_mul]]
      have h1 : j + j + 1 = (j + 1) + j := Nat.add_right_comm j j 1
      rw [h1]
      exact Nat.add_lt_add_of_le_of_lt hj hj
    cases c with
    | true =>
      refine ⟨fun he => by
        have := natLeOfAddLeLeft (c := 2 * j) (Nat.le_of_eq he)
        exact absurd this (by decide), ?_, hlt2, Nat.lt_trans (Nat.lt_succ_self _) hlt2⟩
      change (2 * j + 1) + (2 * j + 0) = 4 * j + 1
      rw [show (2 * j + 0) = 2 * j from Nat.add_zero _, Nat.add_comm (2 * j) 1, Nat.add_assoc 1 (2 * j) (2 * j), Nat.add_comm 1 (2 * j + 2 * j), ← natAddMul 2 2 j]
    | false =>
      refine ⟨fun he => by
        have := natLeOfAddLeLeft (c := 2 * j) (Nat.le_of_eq he.symm)
        exact absurd this (by decide), ?_, Nat.lt_trans (Nat.lt_succ_self _) hlt2, hlt2⟩
      change (2 * j + 0) + (2 * j + 1) = 4 * j + 1
      rw [Nat.add_zero, ← Nat.add_assoc (2 * j) (2 * j) 1, ← natAddMul 2 2 j]
  · intro j1 j2 c1 c2 b1 b2 hne heq
    have h1 := halfNat_two_mul_add j1 (thorpRoute c1 b1) (hb_le c1 b1)
    have h2 := halfNat_two_mul_add j2 (thorpRoute c2 b2) (hb_le c2 b2)
    change halfNat (thorpPos j1 c1 b1) = j1 at h1
    change halfNat (thorpPos j2 c2 b2) = j2 at h2
    exact hne (by rw [← h1, heq, h2])
  · intro j c top
    refine ⟨halfNat_two_mul_add j (thorpRoute c top) (hb_le c top), ?_⟩
    unfold thorpPos
    rw [parityB_two_mul_add j (thorpRoute c top) (hb_le c top)]
    cases c <;> cases top <;> rfl
  · intro c x y; cases c with
    | true => exact ⟨rfl, Nat.add_comm y x⟩
    | false => exact ⟨rfl, rfl⟩

/-! ### Section 11: Arbitrary-Dimension `VecN` Lyapunov Contraction & `BudgetOp` Trace -/

def vecSqNorm : List ZInt → ZInt
  | [] => zZero
  | x :: xs => zAdd (zMul x x) (vecSqNorm xs)

def vecScale (c : ZInt) : List ZInt → List ZInt
  | [] => []
  | x :: xs => zMul c x :: vecScale c xs

def iterScale (c : ZInt) : Nat → List ZInt → List ZInt
  | 0, v => v
  | t + 1, v => vecScale c (iterScale c t v)

def zPow (c : ZInt) : Nat → ZInt
  | 0 => zOne
  | t + 1 => zMul c (zPow c t)

theorem vecSqNorm_nonneg : ∀ v : List ZInt, zNonneg (vecSqNorm v)
  | [] => Nat.le_refl 0
  | x :: xs => zNonneg_add (zSq_nonneg x) (vecSqNorm_nonneg xs)

theorem vecSqNorm_scale (c : ZInt) : ∀ v : List ZInt,
    zEq (vecSqNorm (vecScale c v)) (zMul (zMul c c) (vecSqNorm v))
  | [] => by change zEq zZero (zMul (zMul c c) zZero); rw [zMul_zero_r]; exact zEq_refl zZero
  | x :: xs => by
    change zEq (zAdd (zMul (zMul c x) (zMul c x)) (vecSqNorm (vecScale c xs)))
               (zMul (zMul c c) (zAdd (zMul x x) (vecSqNorm xs)))
    rw [zMul_add_r]
    have hsq : zMul (zMul c x) (zMul c x) = zMul (zMul c c) (zMul x x) := by
      rw [zMul_assoc c x (zMul c x), ← zMul_assoc x c x, zMul_comm x c,
          zMul_assoc c x x, ← zMul_assoc c c (zMul x x)]
    rw [hsq]
    exact zEq_add_r (vecSqNorm_scale c xs)

theorem vecSqNorm_iterScale (c : ZInt) : ∀ (t : Nat) (v : List ZInt),
    zEq (vecSqNorm (iterScale c t v)) (zMul (zPow (zMul c c) t) (vecSqNorm v))
  | 0, v => by change zEq (vecSqNorm v) (zMul zOne (vecSqNorm v)); rw [zMul_one_l]; exact zEq_refl _
  | t + 1, v => by
    change zEq (vecSqNorm (vecScale c (iterScale c t v)))
               (zMul (zMul (zMul c c) (zPow (zMul c c) t)) (vecSqNorm v))
    rw [zMul_assoc]
    exact zEq_trans (vecSqNorm_scale c (iterScale c t v))
                    (zEq_mul_left (zMul c c) (vecSqNorm_iterScale c t v))

theorem zNonneg_sub_of_le {a b c : ZInt} (h1 : zEq a b) (h2 : zNonneg (zSub c b)) :
    zNonneg (zSub c a) :=
  zNonneg_of_eq (zEq_sub (zEq_refl c) (zEq_symm h1)) h2

theorem zPow_nonneg {x : ZInt} (hx : zNonneg x) : ∀ t : Nat, zNonneg (zPow x t)
  | 0 => Nat.zero_le 1
  | t + 1 => zNonneg_mul hx (zPow_nonneg hx t)

theorem zPow_le_of_le {x y : ZInt} (hx : zNonneg x) (hxy : zNonneg (zSub y x)) :
    ∀ t : Nat, zNonneg (zSub (zPow y t) (zPow x t))
  | 0 => Nat.le_refl 1
  | t + 1 => by
    have ih := zPow_le_of_le hx hxy t
    have hy : zNonneg y := by
      have hsum : zNonneg (zAdd (zSub y x) x) := zNonneg_add hxy hx
      have heq_y : zEq (zAdd (zSub y x) x) y := by
        unfold zEq zSub zAdd zNeg; dsimp only
        rw [Nat.add_assoc y.p x.n x.p, Nat.add_comm x.n x.p,
            Nat.add_assoc y.p (x.p + x.n) y.n, Nat.add_comm (x.p + x.n) y.n,
            ← Nat.add_assoc y.n x.p x.n]
      exact zNonneg_of_eq heq_y hsum
    have hsum := zNonneg_add (zNonneg_mul hxy (zPow_nonneg hx t)) (zNonneg_mul hy ih)
    have heq : zEq (zAdd (zMul (zSub y x) (zPow x t)) (zMul y (zSub (zPow y t) (zPow x t))))
                   (zSub (zMul y (zPow y t)) (zMul x (zPow x t))) := by
      unfold zSub
      rw [zMul_add_l, zMul_add_r, zMul_neg_l, zMul_neg_r]
      rw [zAdd_comm (zMul y (zPow x t)) (zNeg (zMul x (zPow x t)))]
      rw [zAdd_comm (zMul y (zPow y t)) (zNeg (zMul y (zPow x t)))]
      have h := zEq_cancel_add_mid (zNeg (zMul x (zPow x t))) (zMul y (zPow x t)) (zMul y (zPow y t))
      rw [zAdd_comm (zNeg (zMul x (zPow x t))) (zMul y (zPow y t))] at h
      exact h
    exact zNonneg_of_eq heq hsum

inductive BudgetOp
  | spend (k : Nat)
  | refund (k : Nat)

/-- `(balance, totalSpent, totalRefunded)` state step guarding `k ≤ balance`. -/
def stepBudget (st : Nat × Nat × Nat) (op : BudgetOp) : Nat × Nat × Nat :=
  match op with
  | .spend k =>
    match natLeB k st.1 with
    | true => (st.1 - k, st.2.1 + k, st.2.2)
    | false => st
  | .refund k => (st.1 + k, st.2.1, st.2.2 + k)

def runBudget (st : Nat × Nat × Nat) : List BudgetOp → Nat × Nat × Nat
  | [] => st
  | op :: ops => runBudget (stepBudget st op) ops

theorem stepBudget_inv (init : Nat) (st : Nat × Nat × Nat) (op : BudgetOp)
    (h : st.1 + st.2.1 = init + st.2.2) :
    (stepBudget st op).1 + (stepBudget st op).2.1 = init + (stepBudget st op).2.2 := by
  cases op with
  | spend k =>
    unfold stepBudget
    change (match natLeB k st.1 with | true => (st.1 - k, st.2.1 + k, st.2.2) | false => st).1
         + (match natLeB k st.1 with | true => (st.1 - k, st.2.1 + k, st.2.2) | false => st).2.1
         = init + (match natLeB k st.1 with | true => (st.1 - k, st.2.1 + k, st.2.2) | false => st).2.2
    cases hc : natLeB k st.1 with
    | false => exact h
    | true =>
      change (st.1 - k) + (st.2.1 + k) = init + st.2.2
      rw [← Nat.add_assoc, Nat.add_right_comm (st.1 - k) st.2.1 k, natSubAddCancel (natLeB_sound k st.1 hc)]
      exact h
  | refund k =>
    unfold stepBudget; dsimp only
    rw [Nat.add_right_comm st.1 k st.2.1, h, Nat.add_assoc]

theorem runBudget_inv (init : Nat) : ∀ (st : Nat × Nat × Nat) (ops : List BudgetOp),
    st.1 + st.2.1 = init + st.2.2 →
    (runBudget st ops).1 + (runBudget st ops).2.1 = init + (runBudget st ops).2.2
  | _, [], h => h
  | st, op :: ops, h => runBudget_inv init (stepBudget st op) ops (stepBudget_inv init st op h)

/-- Theorem 11 (`VecN` comparison envelope & `BudgetOp` trace invariant; "amortized" is the
    historical name only): For ALL `v : List ZInt`, ALL `c d : ZInt` with `c² ≤ d²`, and ALL `T : Nat`:
    1. `‖v‖² ≥ 0` and `‖c^T · v‖² = (c²)^T · ‖v‖²`;
    2. `‖c^T · v‖² ≤ (d²)^T · ‖v‖²` (comparison envelope; a contraction only when `d² ≤ 1`);
    3. Every guarded `BudgetOp` trace preserves `balance + spent = init + refunded` and `spent ≤ init + refunded`. -/
theorem vec_n_lyapunov_amortized_budget_envelope :
    (∀ v : List ZInt, zNonneg (vecSqNorm v))
    ∧ (∀ (c : ZInt) (T : Nat) (v : List ZInt),
        zEq (vecSqNorm (iterScale c T v)) (zMul (zPow (zMul c c) T) (vecSqNorm v)))
    ∧ (∀ (c d : ZInt) (T : Nat) (v : List ZInt),
        zNonneg (zSub (zMul d d) (zMul c c)) →
        zNonneg (zSub (zMul (zPow (zMul d d) T) (vecSqNorm v)) (vecSqNorm (iterScale c T v))))
    ∧ (∀ (init : Nat) (ops : List BudgetOp),
        let st := runBudget (init, 0, 0) ops
        st.1 + st.2.1 = init + st.2.2 ∧ st.2.1 ≤ init + st.2.2) := by
  refine ⟨vecSqNorm_nonneg, vecSqNorm_iterScale, ?_, ?_⟩
  · intro c d T v hcd
    have hgap := zNonneg_mul (zPow_le_of_le (zSq_nonneg c) hcd T) (vecSqNorm_nonneg v)
    have hdist : zEq (zMul (zSub (zPow (zMul d d) T) (zPow (zMul c c) T)) (vecSqNorm v))
                     (zSub (zMul (zPow (zMul d d) T) (vecSqNorm v)) (zMul (zPow (zMul c c) T) (vecSqNorm v))) := by
      unfold zSub; rw [zMul_add_l, zMul_neg_l]; exact zEq_refl _
    have hsub1 : zNonneg (zSub (zMul (zPow (zMul d d) T) (vecSqNorm v)) (zMul (zPow (zMul c c) T) (vecSqNorm v))) :=
      zNonneg_of_eq hdist hgap
    exact zNonneg_sub_of_le (vecSqNorm_iterScale c T v) hsub1
  · intro init ops
    have h := runBudget_inv init (init, 0, 0) ops rfl
    exact ⟨h, by rw [← h]; exact Nat.le_add_left _ _⟩

/-! ### Section 12: Constructive `ZInt` Tetrahedral Welch Equiangular Tight Frame (`N=4, d=3`) -/

def dot3 (u v : ZInt × ZInt × ZInt) : ZInt :=
  zAdd (zAdd (zMul u.1 v.1) (zMul u.2.1 v.2.1)) (zMul u.2.2 v.2.2)

def tetV (i : Nat) : ZInt × ZInt × ZInt :=
  match i with
  | 0 => (zOne, zOne, zOne)
  | 1 => (zOne, zNegOne, zNegOne)
  | 2 => (zNegOne, zOne, zNegOne)
  | _ => (zNegOne, zNegOne, zOne)

/-- Parallelogram identity over `ZInt` (helper for Theorem 12): `(a+b)² + (a−b)² = 2a² + 2b²`. -/
theorem zParallelogram (a b : ZInt) :
    zEq (zAdd (zMul (zAdd a b) (zAdd a b)) (zMul (zAdd a (zNeg b)) (zAdd a (zNeg b))))
        (zAdd (zAdd (zMul a a) (zMul a a)) (zAdd (zMul b b) (zMul b b))) := by
  rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_add_l, zMul_add_r, zMul_add_r,
      zMul_neg_r, zMul_neg_l, zMul_neg_l, zMul_neg_r, zNeg_neg, zMul_comm b a]
  unfold zEq zAdd zNeg; dsimp only
  let env : Nat → Nat := fun
    | 0 => (zMul a a).p | 1 => (zMul a a).n | 2 => (zMul b b).p | 3 => (zMul b b).n
    | 4 => (zMul a b).p | _ => (zMul a b).n
  have heq := evalIds_eq_of_sort env
    [0, 4, 4, 2, 0, 5, 5, 2, 1, 1, 3, 3]
    [0, 0, 2, 2, 1, 5, 5, 3, 1, 4, 4, 3] rfl
  have hl : ((env 0 + env 4) + (env 4 + env 2)) + ((env 0 + env 5) + (env 5 + env 2))
          + ((env 1 + env 1) + (env 3 + env 3))
      = evalIds env [0, 4, 4, 2, 0, 5, 5, 2, 1, 1, 3, 3] := by
    change ((env 0 + env 4) + (env 4 + env 2)) + ((env 0 + env 5) + (env 5 + env 2))
         + ((env 1 + env 1) + (env 3 + env 3))
      = env 0 + (env 4 + (env 4 + (env 2 + (env 0 + (env 5 + (env 5 + (env 2 + (env 1 + (env 1 + (env 3 + (env 3 + 0)))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have hr : ((env 0 + env 0) + (env 2 + env 2))
          + (((env 1 + env 5) + (env 5 + env 3)) + ((env 1 + env 4) + (env 4 + env 3)))
      = evalIds env [0, 0, 2, 2, 1, 5, 5, 3, 1, 4, 4, 3] := by
    change ((env 0 + env 0) + (env 2 + env 2))
         + (((env 1 + env 5) + (env 5 + env 3)) + ((env 1 + env 4) + (env 4 + env 3)))
      = env 0 + (env 0 + (env 2 + (env 2 + (env 1 + (env 5 + (env 5 + (env 3 + (env 1 + (env 4 + (env 4 + (env 3 + 0)))))))))))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  exact (by rw [hl, hr]; exact heq :
    ((env 0 + env 4) + (env 4 + env 2)) + ((env 0 + env 5) + (env 5 + env 2))
    + ((env 1 + env 1) + (env 3 + env 3))
    = ((env 0 + env 0) + (env 2 + env 2))
    + (((env 1 + env 5) + (env 5 + env 3)) + ((env 1 + env 4) + (env 4 + env 3))))

def tetRow (i : Nat) : ZInt :=
  zAdd (zAdd (zMul (dot3 (tetV i) (tetV 0)) (dot3 (tetV i) (tetV 0)))
             (zMul (dot3 (tetV i) (tetV 1)) (dot3 (tetV i) (tetV 1))))
       (zAdd (zMul (dot3 (tetV i) (tetV 2)) (dot3 (tetV i) (tetV 2)))
             (zMul (dot3 (tetV i) (tetV 3)) (dot3 (tetV i) (tetV 3))))

def tetGramSq : ZInt :=
  zAdd (zAdd (tetRow 0) (tetRow 1)) (zAdd (tetRow 2) (tetRow 3))

/-- Theorem 12 (Welch tetrahedral exact tight frame, `N = 4, d = 3`):
    For the 4 tetrahedral vectors `v₀=(1,1,1), v₁=(1,-1,-1), v₂=(-1,1,-1), v₃=(-1,-1,1)` in `ZInt³`:
    1. All 4 norms satisfy `⟨v_i, v_i⟩ = 3`;
    2. All 6 unordered distinct pairs satisfy `⟨v_i, v_j⟩ = -1` (hence by symmetry all 12 ordered pairs);
    3. Exact frame-tied Welch equality `d · ∑_{i,j} ⟨v_i, v_j⟩² = N² · ⟨v₀, v₀⟩²`
       and off-diagonal equiangular bound `(N−1)·d·⟨v₀,v₁⟩² = (N−d)·⟨v₀,v₀⟩²`;
    4. Exact **Parseval tight-frame identity** `∑_{i=0}^3 ⟨v_i, x⟩² = 4 · (x₁² + x₂² + x₃²)`
       universally over ALL `x = (x₁, x₂, x₃) : ZInt³`. -/
theorem welch_tetrahedral_exact_tight_frame :
    (zEq (dot3 (tetV 0) (tetV 0)) zThree ∧ zEq (dot3 (tetV 1) (tetV 1)) zThree
      ∧ zEq (dot3 (tetV 2) (tetV 2)) zThree ∧ zEq (dot3 (tetV 3) (tetV 3)) zThree)
    ∧ (zEq (dot3 (tetV 0) (tetV 1)) zNegOne ∧ zEq (dot3 (tetV 0) (tetV 2)) zNegOne
      ∧ zEq (dot3 (tetV 0) (tetV 3)) zNegOne ∧ zEq (dot3 (tetV 1) (tetV 2)) zNegOne
      ∧ zEq (dot3 (tetV 1) (tetV 3)) zNegOne ∧ zEq (dot3 (tetV 2) (tetV 3)) zNegOne)
    ∧ (zEq (zMul zThree tetGramSq)
           (zMul (zOfNat 16) (zMul (dot3 (tetV 0) (tetV 0)) (dot3 (tetV 0) (tetV 0))))
      ∧ zEq (zMul (zOfNat 9) (zMul (dot3 (tetV 0) (tetV 1)) (dot3 (tetV 0) (tetV 1))))
            (zMul (dot3 (tetV 0) (tetV 0)) (dot3 (tetV 0) (tetV 0))))
    ∧ (∀ x0 x1 x2 : ZInt,
        let x := (x0, x1, x2)
        zEq (zAdd (zAdd (zMul (dot3 (tetV 0) x) (dot3 (tetV 0) x))
                        (zMul (dot3 (tetV 1) x) (dot3 (tetV 1) x)))
                  (zAdd (zMul (dot3 (tetV 2) x) (dot3 (tetV 2) x))
                        (zMul (dot3 (tetV 3) x) (dot3 (tetV 3) x))))
            (zMul zFour (dot3 x x))) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  intro x0 x1 x2
  have hneg1 : ∀ t : ZInt, zMul zNegOne t = zNeg t := fun t => by
    change zMul (zNeg zOne) t = zNeg t; rw [zMul_neg_l, zMul_one_l]
  have hsq_neg : ∀ u : ZInt, zMul (zNeg u) (zNeg u) = zMul u u := fun u => by
    rw [zMul_neg_l, zMul_neg_r, zNeg_neg]
  have h0 : dot3 (tetV 0) (x0, x1, x2) = zAdd x0 (zAdd x1 x2) := by
    change zAdd (zAdd (zMul zOne x0) (zMul zOne x1)) (zMul zOne x2) = _
    rw [zMul_one_l, zMul_one_l, zMul_one_l, zAdd_assoc]
  have h1 : dot3 (tetV 1) (x0, x1, x2) = zAdd x0 (zNeg (zAdd x1 x2)) := by
    change zAdd (zAdd (zMul zOne x0) (zMul zNegOne x1)) (zMul zNegOne x2) = _
    rw [zMul_one_l, hneg1, hneg1, zAdd_assoc, zNeg_add]
  have h2 : dot3 (tetV 2) (x0, x1, x2) = zNeg (zAdd x0 (zNeg (zAdd x1 (zNeg x2)))) := by
    change zAdd (zAdd (zMul zNegOne x0) (zMul zOne x1)) (zMul zNegOne x2) = _
    rw [hneg1, zMul_one_l, hneg1, zNeg_add, zNeg_neg, zAdd_assoc]
  have h3 : dot3 (tetV 3) (x0, x1, x2) = zNeg (zAdd x0 (zAdd x1 (zNeg x2))) := by
    change zAdd (zAdd (zMul zNegOne x0) (zMul zNegOne x1)) (zMul zOne x2) = _
    rw [hneg1, hneg1, zMul_one_l, zNeg_add, zNeg_add, zNeg_neg, zAdd_assoc]
  have h01 : zEq (zAdd (zMul (dot3 (tetV 0) (x0, x1, x2)) (dot3 (tetV 0) (x0, x1, x2)))
                       (zMul (dot3 (tetV 1) (x0, x1, x2)) (dot3 (tetV 1) (x0, x1, x2))))
                 (zAdd (zAdd (zMul x0 x0) (zMul x0 x0))
                       (zAdd (zMul (zAdd x1 x2) (zAdd x1 x2)) (zMul (zAdd x1 x2) (zAdd x1 x2)))) := by
    rw [h0, h1]; exact zParallelogram x0 (zAdd x1 x2)
  have h23 : zEq (zAdd (zMul (dot3 (tetV 2) (x0, x1, x2)) (dot3 (tetV 2) (x0, x1, x2)))
                       (zMul (dot3 (tetV 3) (x0, x1, x2)) (dot3 (tetV 3) (x0, x1, x2))))
                 (zAdd (zAdd (zMul x0 x0) (zMul x0 x0))
                       (zAdd (zMul (zAdd x1 (zNeg x2)) (zAdd x1 (zNeg x2))) (zMul (zAdd x1 (zNeg x2)) (zAdd x1 (zNeg x2))))) := by
    rw [h2, h3, hsq_neg, hsq_neg, zAdd_comm]
    exact zParallelogram x0 (zAdd x1 (zNeg x2))
  let A0 := zMul x0 x0
  let A1 := zMul x1 x1
  let A2 := zMul x2 x2
  let U := zMul (zAdd x1 x2) (zAdd x1 x2)
  let V := zMul (zAdd x1 (zNeg x2)) (zAdd x1 (zNeg x2))
  have hstep1 := zEq_add h01 h23
  have hmid : zAdd (zAdd (zAdd A0 A0) (zAdd U U)) (zAdd (zAdd A0 A0) (zAdd V V))
            = zAdd (zAdd (zAdd A0 A0) (zAdd A0 A0)) (zAdd (zAdd U V) (zAdd U V)) := by
    have hswap : ∀ p q r t : ZInt, zAdd (zAdd p q) (zAdd r t) = zAdd (zAdd p r) (zAdd q t) := by
      intro p q r t; rw [zAdd_assoc p q (zAdd r t), ← zAdd_assoc q r t, zAdd_comm q r, zAdd_assoc r q t, ← zAdd_assoc]
    rw [hswap (zAdd A0 A0) (zAdd U U) (zAdd A0 A0) (zAdd V V), hswap U U V V]
  have hpm := zParallelogram x1 x2
  have hstep2 : zEq (zAdd (zAdd (zAdd A0 A0) (zAdd A0 A0)) (zAdd (zAdd U V) (zAdd U V)))
                    (zAdd (zAdd (zAdd A0 A0) (zAdd A0 A0))
                          (zAdd (zAdd (zAdd A1 A1) (zAdd A2 A2)) (zAdd (zAdd A1 A1) (zAdd A2 A2)))) :=
    zEq_add_r (zEq_add hpm hpm)
  have hz4 : ∀ t : ZInt, zMul zFour t = zAdd (zAdd t t) (zAdd t t) := by
    intro t; unfold zMul zFour zAdd; dsimp only
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
        show 4 * t.p = (t.p + t.p) + (t.p + t.p) from by
          rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.succ_mul 1, Nat.one_mul,
              Nat.add_assoc (t.p + t.p) t.p t.p, Nat.add_assoc t.p t.p (t.p + t.p)],
        show 4 * t.n = (t.n + t.n) + (t.n + t.n) from by
          rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.succ_mul 1, Nat.one_mul,
              Nat.add_assoc (t.n + t.n) t.n t.n, Nat.add_assoc t.n t.n (t.n + t.n)]]
  have hfin : zAdd (zAdd (zAdd A0 A0) (zAdd A0 A0))
                   (zAdd (zAdd (zAdd A1 A1) (zAdd A2 A2)) (zAdd (zAdd A1 A1) (zAdd A2 A2)))
            = zMul zFour (dot3 (x0, x1, x2) (x0, x1, x2)) := by
    have hswap : ∀ p q r t : ZInt, zAdd (zAdd p q) (zAdd r t) = zAdd (zAdd p r) (zAdd q t) := by
      intro p q r t; rw [zAdd_assoc p q (zAdd r t), ← zAdd_assoc q r t, zAdd_comm q r, zAdd_assoc r q t, ← zAdd_assoc]
    change _ = zMul zFour (zAdd (zAdd A0 A1) A2)
    rw [hz4, hswap (zAdd A0 A1) A2 (zAdd A0 A1) A2, hswap A0 A1 A0 A1,
        hswap (zAdd (zAdd A0 A0) (zAdd A1 A1)) (zAdd A2 A2) (zAdd (zAdd A0 A0) (zAdd A1 A1)) (zAdd A2 A2),
        hswap (zAdd A0 A0) (zAdd A1 A1) (zAdd A0 A0) (zAdd A1 A1),
        hswap (zAdd A1 A1) (zAdd A2 A2) (zAdd A1 A1) (zAdd A2 A2),
        zAdd_assoc (zAdd (zAdd A0 A0) (zAdd A0 A0)) (zAdd (zAdd A1 A1) (zAdd A1 A1)) (zAdd (zAdd A2 A2) (zAdd A2 A2))]
  rw [hmid] at hstep1
  rw [hfin] at hstep2
  exact zEq_trans hstep1 hstep2

end DAS.MathToolkit.M36

