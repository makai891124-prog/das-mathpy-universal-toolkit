/-!
# M37_AdaptiveScaleMathpyQ31To40Core.lean

Cycle 10 / Phase 19 (`v0.15.0`) — **100% zero external imports (`Mathlib`-free)**, zero `Quot`,
zero `Int.*`, zero `sorry` / `admit` / `native_decide` / `unsafe` / `partial` / custom axioms.
All user-written declarations of this module print literal `[]` under `#print axioms`
(auto-generated `*.injEq` lemmas are excluded and never used). 12 headline theorems (each `mathpy`
item is a *finite / algebraic core*, not the full theory named in the source manuscript):
1. `adaptive_scale_selector_monotone` — monotonicity of `selectTheta4` and `selectJoint` in `N`;
2. `held_out_split_disjoint` — universal interval disjointness & `[1..10]` vs `[11..20]` split;
3. `mathpy_020_quartic_local_squarefree_core` — `4 ∤ n⁴+1`, `9 ∤ n⁴+1`, `25 ∤ n⁴+2` + contrast;
4. `mathpy_137_onetape_crossing_exponent_core` — `t⁴ < t⁵` (`t^{2/5} < t^{1/2}`) & crossing sum bound;
5. `mathpy_173_seymour_oriented_graph_core` — sink case, all-27 3-vertex oriented graphs, `C₅²` witness;
6. `mathpy_003_dirichlet_euler_factor_core` — geometric Euler factor identity & `n⁴ < n⁷ < n⁸`;
7. `mathpy_049_stable_coord_triangular_jacobian_core` — triangular invertibility, unitriangular det `= 1`;
8. `fsg_abel_thirtysecond_int_exponent_sep` — all-`m ≥ 1` `FSG` Abel sep at `p = m/32` (`m=64` exact `0`);
9. `mahler_central_binom_sharp_sqrt_sandwich` — `(2n+1)C(2n,n)² ≤ 4^{2n} ≤ (4n+1)C(2n,n)²`;
10. `thorp_2powr_deck_orbit_count_identity` — Burnside orbit count & deck-level round-trip involution;
11. `vec_n_lyapunov_inhom_seq_and_budget_mono` — inhomogeneous `VecN` envelope & `BudgetOp` monotonicity;
12. `welch_mercedes_zsqrt3_exact_tight_frame` — `Z[√3]` Mercedes ETF (`N=3, d=2`) Welch & Parseval.
-/

namespace DAS.MathToolkit.M37

/-! ### Section 0: Zero-`propext` Primitive Helpers -/

def bAnd : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

def bOr : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

def natLtB : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtB a b

def natLeB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeB a b

def natEqB : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqB a b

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

theorem natLeB_false_of_lt {a b : Nat} (h : b < a) : natLeB a b = false := by
  cases hc : natLeB a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (natLeB_sound a b hc)) (Nat.lt_irrefl _)

theorem natAddZeroLeft : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natAddZeroLeft n)

theorem natSubZero : ∀ n : Nat, n - 0 = n
  | 0 => rfl
  | _ + 1 => rfl

theorem natAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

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

theorem natAdd4Swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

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

theorem natMulLtMulLeft {a b c : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  cases c with
  | zero => exact nomatch hc
  | succ k =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_of_lt h)) h

theorem natLtOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left c hba)) (Nat.lt_irrefl _)

theorem natLeOfAddLeLeft {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  induction c with
  | zero => rw [natAddZeroLeft, natAddZeroLeft] at h; exact h
  | succ c ih =>
    have e1 : (c + 1) + a = (c + a) + 1 := Nat.add_right_comm c 1 a
    have e2 : (c + 1) + b = (c + b) + 1 := Nat.add_right_comm c 1 b
    rw [e1, e2] at h
    exact ih (Nat.le_of_succ_le_succ h)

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
    rw [h2, ← Nat.add_assoc (a * a) (a * a + (b - a) * (b - a)) (2 * (a * (b - a))),
        ← Nat.add_assoc (a * a) (a * a) ((b - a) * (b - a))]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  | inr hba =>
    have hd : b + (a - b) = a := by rw [Nat.add_comm]; exact natSubAddCancel hba
    rw [Nat.mul_comm a b, Nat.add_comm (a * a) (b * b)]
    rw [← hd, natSq_add b (a - b), Nat.mul_add, Nat.mul_add]
    have h2 : 2 * (b * b) = b * b + b * b := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2, ← Nat.add_assoc (b * b) (b * b + (a - b) * (a - b)) (2 * (b * (a - b))),
        ← Nat.add_assoc (b * b) (b * b) ((a - b) * (a - b))]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _

/-! ### Insertion-Sort `Nat`-Sum Normalizer (Zero-`propext`) -/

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

/-! ### Powers & Factorial -/

def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => base * powNat base n

def pow2 (n : Nat) : Nat := powNat 2 n
def pow4 (n : Nat) : Nat := powNat 4 n

def pow32 (x : Nat) : Nat :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x16 * x16

theorem natPowPos : ∀ base n : Nat, 0 < base → 0 < powNat base n
  | _, 0, _ => Nat.zero_lt_succ 0
  | base, n + 1, hb => Nat.mul_pos hb (natPowPos base n hb)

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
    have h1 := Nat.mul_le_mul_left a (Nat.le_of_lt ih)
    have hbp := natPowPos b (n + 1) (Nat.lt_of_le_of_lt (Nat.zero_le a) hab)
    exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hab hbp)

theorem powNat_add (base : Nat) : ∀ a b : Nat, powNat base (a + b) = powNat base a * powNat base b
  | 0, b => by rw [natAddZeroLeft]; change powNat base b = 1 * powNat base b; rw [Nat.one_mul]
  | a + 1, b => by
    have e : (a + 1) + b = (a + b) + 1 := Nat.add_right_comm a 1 b
    rw [e]
    change base * powNat base (a + b) = (base * powNat base a) * powNat base b
    rw [powNat_add base a b, natMulAssoc]

theorem powNat_one : ∀ m : Nat, powNat 1 m = 1
  | 0 => rfl
  | m + 1 => by change 1 * powNat 1 m = 1; rw [Nat.one_mul, powNat_one m]

def checkAll (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, k + 1 => bAnd (f lo) (checkAll f (lo + 1) k)

theorem checkAll_sound (f : Nat → Bool) : ∀ (lo k i : Nat),
    checkAll f lo k = true → lo ≤ i → i < lo + k → f i = true
  | _, 0, _, _, hlo, hlt => absurd (Nat.lt_of_le_of_lt hlo hlt) (Nat.lt_irrefl _)
  | lo, k + 1, i, hall, hlo, hlt => by
    unfold checkAll at hall
    cases hf : f lo with
    | false => rw [hf] at hall; exact nomatch hall
    | true =>
      rw [hf] at hall
      change checkAll f (lo + 1) k = true at hall
      cases Nat.eq_or_lt_of_le hlo with
      | inl heq => rw [← heq]; exact hf
      | inr hgt =>
        have hlt' : i < (lo + 1) + k := by
          rw [Nat.add_right_comm lo 1 k]; exact hlt
        exact checkAll_sound f (lo + 1) k i hall hgt hlt'

theorem pow32_eq (x : Nat) : pow32 x = powNat x 32 := by
  unfold pow32
  dsimp only
  have h2 : x * x = powNat x 2 := by change x * x = x * (x * 1); rw [Nat.mul_one]
  rw [h2, ← powNat_add x 2 2, ← powNat_add x 4 4, ← powNat_add x 8 8, ← powNat_add x 16 16]

/-! ### Minimal Zero-`propext` Signed-Integer `ZInt` (Grothendieck `Nat × Nat`) -/

structure ZInt where
  p : Nat
  n : Nat

def zZero : ZInt := ⟨0, 0⟩
def zOne : ZInt := ⟨1, 0⟩
def zTwo : ZInt := ⟨2, 0⟩
def zThree : ZInt := ⟨3, 0⟩
def zSix : ZInt := ⟨6, 0⟩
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

theorem zAdd_assoc (a b c : ZInt) : zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  unfold zAdd; dsimp only; rw [Nat.add_assoc, Nat.add_assoc]

theorem zAdd_zero_r (a : ZInt) : zAdd a zZero = a := by
  cases a; unfold zAdd zZero; rw [Nat.add_zero, Nat.add_zero]

theorem zAdd_zero_l (a : ZInt) : zAdd zZero a = a := by
  cases a; unfold zAdd zZero; rw [natAddZeroLeft, natAddZeroLeft]

theorem zNeg_add (a b : ZInt) : zNeg (zAdd a b) = zAdd (zNeg a) (zNeg b) := rfl
theorem zNeg_neg (a : ZInt) : zNeg (zNeg a) = a := by cases a; rfl

theorem zEq_add_r {a b c : ZInt} (h : zEq b c) : zEq (zAdd a b) (zAdd a c) := by
  unfold zEq at h; unfold zEq zAdd; dsimp only
  rw [natAdd4Swap a.p b.p a.n c.n, natAdd4Swap a.p c.p a.n b.n]
  exact congrArg ((a.p + a.n) + ·) h

theorem zEq_add_l {a b c : ZInt} (h : zEq a b) : zEq (zAdd a c) (zAdd b c) := by
  rw [zAdd_comm a c, zAdd_comm b c]; exact zEq_add_r h

theorem zEq_add {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) : zEq (zAdd a c) (zAdd b d) :=
  zEq_trans (zEq_add_l h1) (zEq_add_r h2)

theorem zEq_neg {a b : ZInt} (h : zEq a b) : zEq (zNeg a) (zNeg b) := by
  unfold zEq at h; unfold zEq zNeg; dsimp only
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]; exact h.symm

theorem zEq_sub {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) : zEq (zSub a c) (zSub b d) :=
  zEq_add h1 (zEq_neg h2)

theorem zSub_self_eq_zero (a : ZInt) : zEq (zSub a a) zZero := by
  unfold zEq zSub zAdd zNeg zZero; dsimp only; rw [Nat.add_zero, natAddZeroLeft, Nat.add_comm]

theorem zAdd_neg_eq_zero (a : ZInt) : zEq (zAdd a (zNeg a)) zZero := zSub_self_eq_zero a

theorem zMul_comm (a b : ZInt) : zMul a b = zMul b a := by
  unfold zMul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n, Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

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

theorem zMul_one_r (a : ZInt) : zMul a zOne = a := by
  cases a; unfold zMul zOne; rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, natAddZeroLeft]
theorem zMul_one_l (a : ZInt) : zMul zOne a = a := by rw [zMul_comm, zMul_one_r]

theorem zMul_zero_r (a : ZInt) : zMul a zZero = zZero := by
  unfold zMul zZero; rw [Nat.mul_zero, Nat.mul_zero]

theorem zMul_zero_l (a : ZInt) : zMul zZero a = zZero := by
  rw [zMul_comm]; exact zMul_zero_r a

theorem zMul_assoc (a b c : ZInt) : zMul (zMul a b) c = zMul a (zMul b c) := by
  unfold zMul; dsimp only
  repeat rw [natAddMul]
  repeat rw [Nat.mul_add]
  repeat rw [natMulAssoc]
  let env : Nat → Nat := fun
    | 0 => a.p * (b.p * c.p) | 1 => a.n * (b.n * c.p) | 2 => a.p * (b.n * c.n) | 3 => a.n * (b.p * c.n)
    | 4 => a.p * (b.p * c.n) | 5 => a.n * (b.n * c.n) | 6 => a.p * (b.n * c.p) | _ => a.n * (b.p * c.p)
  have hp : (env 0 + env 1) + (env 2 + env 3) = (env 0 + env 2) + (env 3 + env 1) := by
    rw [natAdd4Swap (env 0) (env 1) (env 2) (env 3), Nat.add_comm (env 1) (env 3)]
  have hn : (env 4 + env 5) + (env 6 + env 7) = (env 4 + env 6) + (env 7 + env 5) := by
    rw [natAdd4Swap (env 4) (env 5) (env 6) (env 7), Nat.add_comm (env 5) (env 7)]
  change ZInt.mk ((env 0 + env 1) + (env 2 + env 3)) ((env 4 + env 5) + (env 6 + env 7))
       = ZInt.mk ((env 0 + env 2) + (env 3 + env 1)) ((env 4 + env 6) + (env 7 + env 5))
  rw [hp, hn]

theorem zEq_mul_left (c : ZInt) {a b : ZInt} (h : zEq a b) : zEq (zMul c a) (zMul c b) := by
  unfold zEq at h; unfold zEq zMul; dsimp only
  rw [natAdd4Swap (c.p * a.p) (c.n * a.n) (c.p * b.n) (c.n * b.p),
      ← Nat.mul_add c.p a.p b.n, ← Nat.mul_add c.n a.n b.p,
      natAdd4Swap (c.p * b.p) (c.n * b.n) (c.p * a.n) (c.n * a.p),
      ← Nat.mul_add c.p b.p a.n, ← Nat.mul_add c.n b.n a.p,
      Nat.add_comm a.n b.p, Nat.add_comm b.n a.p, h]

theorem zEq_mul {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) : zEq (zMul a c) (zMul b d) := by
  apply zEq_trans (zEq_mul_left a h2)
  rw [zMul_comm a d, zMul_comm b d]; exact zEq_mul_left d h1

theorem zEq_cancel_add_mid (x y z : ZInt) : zEq (zAdd (zAdd x y) (zAdd (zNeg y) z)) (zAdd x z) := by
  rw [zAdd_assoc x y (zAdd (zNeg y) z), ← zAdd_assoc y (zNeg y) z]
  apply zEq_add_r
  exact zEq_trans (zEq_add_l (zAdd_neg_eq_zero y)) (by rw [zAdd_zero_l]; exact zEq_refl z)

theorem zSq_nonneg (x : ZInt) : zNonneg (zMul x x) := by
  change x.p * x.n + x.n * x.p ≤ x.p * x.p + x.n * x.n
  have h1 : x.p * x.n + x.n * x.p = 2 * (x.p * x.n) := by
    rw [Nat.mul_comm x.n x.p, Nat.succ_mul, Nat.one_mul]
  rw [h1]; exact natTwoMul_le_sq_add_sq x.p x.n

theorem zNonneg_add {a b : ZInt} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zAdd a b) :=
  Nat.add_le_add ha hb

theorem zNonneg_of_eq {a b : ZInt} (h : zEq a b) (ha : zNonneg a) : zNonneg b := by
  unfold zEq at h; unfold zNonneg at ha ⊢
  apply natLeOfAddLeLeft (c := a.n)
  rw [Nat.add_comm a.n b.n, Nat.add_comm a.n b.p, ← h, Nat.add_comm b.n a.n]
  exact Nat.add_le_add_right ha b.n

theorem zNonneg_sub_of_le {a b c : ZInt} (h1 : zEq a b) (h2 : zNonneg (zSub c b)) :
    zNonneg (zSub c a) :=
  zNonneg_of_eq (zEq_sub (zEq_refl c) (zEq_symm h1)) h2

theorem zNonneg_mul {a b : ZInt} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zMul a b) := by
  change a.n ≤ a.p at ha; change b.n ≤ b.p at hb
  change a.p * b.n + a.n * b.p ≤ a.p * b.p + a.n * b.n
  have hd_a : a.n + (a.p - a.n) = a.p := by rw [Nat.add_comm]; exact natSubAddCancel ha
  have hd_b : b.n + (b.p - b.n) = b.p := by rw [Nat.add_comm]; exact natSubAddCancel hb
  rw [← hd_a, ← hd_b]
  repeat rw [natAddMul]
  repeat rw [Nat.mul_add]
  let env : Nat → Nat := fun | 0 => a.n * b.n | 1 => a.n * (b.p - b.n) | 2 => (a.p - a.n) * b.n | _ => (a.p - a.n) * (b.p - b.n)
  have heq_l : env 0 + env 2 + (env 0 + env 1) = evalIds env [0, 2, 0, 1] := by
    change env 0 + env 2 + (env 0 + env 1) = env 0 + (env 2 + (env 0 + (env 1 + 0)))
    rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
  have heq_r : env 0 + env 1 + (env 2 + env 3) + env 0 = evalIds env [0, 1, 2, 0] + env 3 := by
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
  change env 0 + env 2 + (env 0 + env 1) ≤ env 0 + env 1 + (env 2 + env 3) + env 0
  rw [heq_l, heq_r, evalIds_eq_of_sort env [0, 2, 0, 1] [0, 1, 2, 0] rfl]
  exact Nat.le_add_right _ _

def zPow (c : ZInt) : Nat → ZInt
  | 0 => zOne
  | t + 1 => zMul c (zPow c t)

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

/-! ### Section 1: Adaptive Scale Selector Monotonicity (`Phase 19`) -/

def shouldFlush (cur cap p q : Nat) : Bool :=
  bAnd (natLtB 0 cur) (natLtB (p * cap) (cur * q))

def jointFlush (cur cap p q gap span : Nat) : Bool :=
  bOr (shouldFlush cur cap p q) (natLtB gap span)

def gapInf : Nat := 1000000

def selectTheta4 (n : Nat) : Nat × Nat :=
  match natLeB n 150 with
  | true => (1, 1)
  | false =>
    match natLeB n 350 with
    | true => (1, 1)
    | false =>
      match natLeB n 750 with
      | true => (1, 4)
      | false => (3, 20)

def selectJoint (n : Nat) : Nat × Nat × Nat :=
  match natLeB n 150 with
  | true => (1, 1, gapInf)
  | false =>
    match natLeB n 350 with
    | true => (1, 1, 2)
    | false => (1, 4, 0)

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
    have hcomb : q2 * (p1 * cap) < q2 * (cur * q1) := by
      rw [Nat.mul_comm q2 (p1 * cap), Nat.mul_comm q2 (cur * q1), ← natMulRightComm cur q2 q1]
      exact Nat.lt_of_le_of_lt hs1 hs2
    exact natLtB_complete (p1 * cap) (cur * q1) (natLtOfMulLtMulLeft hcomb)

theorem jointFlush_mono {cur cap p1 q1 g1 p2 q2 g2 span : Nat} (hq1 : 0 < q1)
    (hfrac : p1 * q2 ≤ p2 * q1) (hgap : g1 ≤ g2)
    (hf : jointFlush cur cap p2 q2 g2 span = true) :
    jointFlush cur cap p1 q1 g1 span = true := by
  unfold jointFlush at hf ⊢
  cases hs : shouldFlush cur cap p2 q2 with
  | true =>
    rw [shouldFlush_mono hq1 hfrac hs]; rfl
  | false =>
    rw [hs] at hf
    change natLtB g2 span = true at hf
    have hlt : g1 < span := Nat.lt_of_le_of_lt hgap (natLtB_sound g2 span hf)
    rw [natLtB_complete g1 span hlt]
    cases shouldFlush cur cap p1 q1 <;> rfl

/-- Theorem 1 (`Phase 19`): Monotonicity of the pre-registered scale-aware selectors
    `selectTheta4` (weakly decreasing `θ`: `1/1 ≥ 1/1 ≥ 1/4 ≥ 3/20`) and `selectJoint`
    (weakly decreasing `θ` AND `Δ`: `(1/1, gapInf) ≥ (1/1, 2) ≥ (1/4, 0)`, `gapInf = 1000000`). Monotonicity of the
    rule table does NOT guarantee empirical generalization (Phase 19 held-out failed). -/
theorem adaptive_scale_selector_monotone :
    ∀ n1 n2 cur cap span : Nat, n1 ≤ n2 →
      (shouldFlush cur cap (selectTheta4 n1).1 (selectTheta4 n1).2 = true →
        shouldFlush cur cap (selectTheta4 n2).1 (selectTheta4 n2).2 = true)
      ∧ (jointFlush cur cap (selectJoint n1).1 (selectJoint n1).2.1 (selectJoint n1).2.2 span = true →
          jointFlush cur cap (selectJoint n2).1 (selectJoint n2).2.1 (selectJoint n2).2.2 span = true) := by
  intro n1 n2 cur cap span hle
  have hgt_of_false : ∀ a b : Nat, natLeB a b = false → b < a := fun a b hf => by
    cases Nat.lt_or_ge b a with
    | inl h => exact h
    | inr h => rw [natLeB_complete a b h] at hf; exact nomatch hf

  constructor
  · have hstep : ∀ a b : Nat, a ≤ b →
        (selectTheta4 b).1 * (selectTheta4 a).2 ≤ (selectTheta4 a).1 * (selectTheta4 b).2
        ∧ 0 < (selectTheta4 b).2 := by
      intro a b hab
      have htb : selectTheta4 b = (1, 1) ∨ selectTheta4 b = (1, 4) ∨ selectTheta4 b = (3, 20) := by
        unfold selectTheta4
        cases natLeB b 150 with
        | true => exact Or.inl rfl
        | false =>
          cases natLeB b 350 with
          | true => exact Or.inl rfl
          | false =>
            cases natLeB b 750 with
            | true => exact Or.inr (Or.inl rfl)
            | false => exact Or.inr (Or.inr rfl)
      cases ha1 : natLeB a 150 with
      | true =>
        have ha : selectTheta4 a = (1, 1) := by unfold selectTheta4; rw [ha1]
        rw [ha]; rcases htb with hb | hb | hb <;> rw [hb] <;> exact ⟨by decide, by decide⟩
      | false =>
        have hb1 : natLeB b 150 = false :=
          natLeB_false_of_lt (Nat.lt_of_lt_of_le (hgt_of_false a 150 ha1) hab)
        cases ha2 : natLeB a 350 with
        | true =>
          have ha : selectTheta4 a = (1, 1) := by unfold selectTheta4; rw [ha1, ha2]
          rw [ha]; rcases htb with hb | hb | hb <;> rw [hb] <;> exact ⟨by decide, by decide⟩
        | false =>
          have hb2 : natLeB b 350 = false :=
            natLeB_false_of_lt (Nat.lt_of_lt_of_le (hgt_of_false a 350 ha2) hab)
          cases ha3 : natLeB a 750 with
          | true =>
            have ha : selectTheta4 a = (1, 4) := by unfold selectTheta4; rw [ha1, ha2, ha3]
            have htb' : selectTheta4 b = (1, 4) ∨ selectTheta4 b = (3, 20) := by
              unfold selectTheta4; rw [hb1, hb2]
              cases natLeB b 750 with
              | true => exact Or.inl rfl
              | false => exact Or.inr rfl
            rw [ha]; rcases htb' with hb | hb <;> rw [hb] <;> exact ⟨by decide, by decide⟩
          | false =>
            have hb3 : natLeB b 750 = false :=
              natLeB_false_of_lt (Nat.lt_of_lt_of_le (hgt_of_false a 750 ha3) hab)
            have ha : selectTheta4 a = (3, 20) := by unfold selectTheta4; rw [ha1, ha2, ha3]
            have hb : selectTheta4 b = (3, 20) := by unfold selectTheta4; rw [hb1, hb2, hb3]
            rw [ha, hb]; exact ⟨by decide, by decide⟩
    have hs := hstep n1 n2 hle
    exact shouldFlush_mono hs.2 hs.1
  · have hstep : ∀ a b : Nat, a ≤ b →
        (selectJoint b).1 * (selectJoint a).2.1 ≤ (selectJoint a).1 * (selectJoint b).2.1
        ∧ (selectJoint b).2.2 ≤ (selectJoint a).2.2
        ∧ 0 < (selectJoint b).2.1 := by
      intro a b hab
      have hjb : selectJoint b = (1, 1, gapInf) ∨ selectJoint b = (1, 1, 2) ∨ selectJoint b = (1, 4, 0) := by
        unfold selectJoint
        cases natLeB b 150 with
        | true => exact Or.inl rfl
        | false =>
          cases natLeB b 350 with
          | true => exact Or.inr (Or.inl rfl)
          | false => exact Or.inr (Or.inr rfl)
      cases ha1 : natLeB a 150 with
      | true =>
        have ha : selectJoint a = (1, 1, gapInf) := by unfold selectJoint; rw [ha1]
        rw [ha]; rcases hjb with hb | hb | hb <;> rw [hb] <;> exact ⟨by decide, by decide, by decide⟩
      | false =>
        have hb1 : natLeB b 150 = false :=
          natLeB_false_of_lt (Nat.lt_of_lt_of_le (hgt_of_false a 150 ha1) hab)
        cases ha2 : natLeB a 350 with
        | true =>
          have ha : selectJoint a = (1, 1, 2) := by unfold selectJoint; rw [ha1, ha2]
          have hjb' : selectJoint b = (1, 1, 2) ∨ selectJoint b = (1, 4, 0) := by
            unfold selectJoint; rw [hb1]
            cases natLeB b 350 with
            | true => exact Or.inl rfl
            | false => exact Or.inr rfl
          rw [ha]; rcases hjb' with hb | hb <;> rw [hb] <;> exact ⟨by decide, by decide, by decide⟩
        | false =>
          have hb2 : natLeB b 350 = false :=
            natLeB_false_of_lt (Nat.lt_of_lt_of_le (hgt_of_false a 350 ha2) hab)
          have ha : selectJoint a = (1, 4, 0) := by unfold selectJoint; rw [ha1, ha2]
          have hb : selectJoint b = (1, 4, 0) := by unfold selectJoint; rw [hb1, hb2]
          rw [ha, hb]; exact ⟨by decide, by decide, by decide⟩
    have hs := hstep n1 n2 hle
    exact jointFlush_mono hs.2.2 hs.1 hs.2.1

/-! ### Section 2: Disjoint Index Split (`Phase 19`, index-only — not a statistical theorem) -/

/-- Theorem 2 (`Phase 19`): Universal disjointness of separated integer intervals plus the
    exact `[1..10]` vs `[11..20]` train/held-out seed-index partition (total `20`). -/
theorem held_out_split_disjoint :
    (∀ a b c d i : Nat, b < c → (a ≤ i ∧ i ≤ b) → ¬(c ≤ i ∧ i ≤ d))
    ∧ (∀ i : Nat, (1 ≤ i ∧ i ≤ 10) → ¬(11 ≤ i ∧ i ≤ 20))
    ∧ (∀ i : Nat, (1 ≤ i ∧ i ≤ 20) → (1 ≤ i ∧ i ≤ 10) ∨ (11 ≤ i ∧ i ≤ 20))
    ∧ (10 + 10 = 20) := by
  have huniv : ∀ a b c d i : Nat, b < c → (a ≤ i ∧ i ≤ b) → ¬(c ≤ i ∧ i ≤ d) :=
    fun _ _ _ _ _ hbc h1 h2 =>
      absurd (Nat.lt_of_le_of_lt h1.2 (Nat.lt_of_lt_of_le hbc h2.1)) (Nat.lt_irrefl _)
  refine ⟨huniv, fun i h1 => huniv 1 10 11 20 i (by decide) h1, ?_, by decide⟩
  intro i hi
  cases Nat.le_total i 10 with
  | inl hle => exact Or.inl ⟨hi.1, hle⟩
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact Or.inl ⟨hi.1, heq ▸ Nat.le_refl 10⟩
    | inr hlt => exact Or.inr ⟨hlt, hi.2⟩

/-! ### Section 3: `mathpy` `020.md` — Quartic Local Squarefree Obstruction Core -/

theorem nat_euclid_decomp (m : Nat) (hm : 0 < m) :
    ∀ n : Nat, ∃ q r : Nat, n = m * q + r ∧ r < m := by
  intro n
  induction n with
  | zero => exact ⟨0, 0, by rw [Nat.mul_zero], hm⟩
  | succ n ih =>
    rcases ih with ⟨q, r, hq, hr⟩
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hr) with
    | inl heq =>
      have heq' : r + 1 = m := heq
      refine ⟨q + 1, 0, ?_, hm⟩
      rw [Nat.mul_succ, hq, Nat.add_assoc, heq', Nat.add_zero]
    | inr hlt =>
      refine ⟨q, r + 1, ?_, hlt⟩
      rw [hq, Nat.add_assoc]

theorem not_mul_eq_of_rem {m Q R : Nat} (hRpos : 0 < R) (hRlt : R < m) :
    ∀ t : Nat, m * t ≠ m * Q + R := by
  intro t h
  cases Nat.lt_or_ge t (Q + 1) with
  | inl hlt =>
    have hle : t ≤ Q := Nat.le_of_lt_succ hlt
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m hle) (Nat.lt_add_of_pos_right hRpos)) h
  | inr hge =>
    have h1 : m * Q + R < m * (Q + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hRlt (m * Q)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left m hge)) h

theorem not_mul_eq_add_mul {m k a : Nat} (hm : 0 < m) (hnd : ∀ t : Nat, m * t ≠ a) :
    ∀ q : Nat, m * q ≠ m * k + a := by
  intro q h
  cases Nat.lt_or_ge q k with
  | inl hlt =>
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (natMulLtMulLeft hm hlt) (Nat.le_add_right _ _)) h
  | inr hge =>
    have hsub : k + (q - k) = q := by rw [Nat.add_comm]; exact natSubAddCancel hge
    have h2 : m * (q - k) + m * k = a + m * k := by
      rw [Nat.add_comm (m * (q - k)), Nat.add_comm a, ← Nat.mul_add, hsub, h]
    exact hnd (q - k) (natAddRightCancel h2)

theorem sq_shift_mul (m q r : Nat) :
    ∃ K : Nat, (m * q + r) * (m * q + r) = m * K + r * r := by
  refine ⟨q * (m * q + r) + r * q, ?_⟩
  rw [natAddMul (m * q) r (m * q + r), natMulAssoc m q (m * q + r),
      Nat.mul_add r (m * q) r, ← Nat.add_assoc, Nat.mul_add m (q * (m * q + r)) (r * q),
      show r * (m * q) = m * (r * q) from by rw [Nat.mul_comm r (m * q), natMulAssoc, Nat.mul_comm q r]]

theorem quartic_shift_mul (m q r : Nat) :
    ∃ K : Nat, (m * q + r) * (m * q + r) * (m * q + r) * (m * q + r) = m * K + r * r * r * r := by
  rcases sq_shift_mul m q r with ⟨K1, h1⟩
  rcases sq_shift_mul m K1 (r * r) with ⟨K2, h2⟩
  refine ⟨K2, ?_⟩
  rw [natMulAssoc ((m * q + r) * (m * q + r)), h1, h2, natMulAssoc (r * r) r r]

private theorem ndvd_const (m Q R v : Nat) (hRpos : 0 < R) (hRlt : R < m) (heq : m * Q + R = v) :
    ∀ t : Nat, m * t ≠ v := fun t h => not_mul_eq_of_rem hRpos hRlt t (h.trans heq.symm)

theorem quartic4_ndvd : ∀ r : Nat, r < 4 → ∀ t : Nat, 4 * t ≠ r * r * r * r + 1
  | 0, _ => ndvd_const 4 0 1 _ (by decide) (by decide) rfl
  | 1, _ => ndvd_const 4 0 2 _ (by decide) (by decide) rfl
  | 2, _ => ndvd_const 4 4 1 _ (by decide) (by decide) rfl
  | 3, _ => ndvd_const 4 20 2 _ (by decide) (by decide) rfl
  | r + 4, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 r) h) (Nat.lt_irrefl _)

theorem quartic9_ndvd : ∀ r : Nat, r < 9 → ∀ t : Nat, 9 * t ≠ r * r * r * r + 1
  | 0, _ => ndvd_const 9 0 1 _ (by decide) (by decide) rfl
  | 1, _ => ndvd_const 9 0 2 _ (by decide) (by decide) rfl
  | 2, _ => ndvd_const 9 1 8 _ (by decide) (by decide) rfl
  | 3, _ => ndvd_const 9 9 1 _ (by decide) (by decide) rfl
  | 4, _ => ndvd_const 9 28 5 _ (by decide) (by decide) rfl
  | 5, _ => ndvd_const 9 69 5 _ (by decide) (by decide) rfl
  | 6, _ => ndvd_const 9 144 1 _ (by decide) (by decide) rfl
  | 7, _ => ndvd_const 9 266 8 _ (by decide) (by decide) rfl
  | 8, _ => ndvd_const 9 455 2 _ (by decide) (by decide) rfl
  | r + 9, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 9 r) h) (Nat.lt_irrefl _)

theorem quartic25_ndvd : ∀ r : Nat, r < 25 → ∀ t : Nat, 25 * t ≠ r * r * r * r + 2
  | 0, _ => ndvd_const 25 0 2 _ (by decide) (by decide) rfl
  | 1, _ => ndvd_const 25 0 3 _ (by decide) (by decide) rfl
  | 2, _ => ndvd_const 25 0 18 _ (by decide) (by decide) rfl
  | 3, _ => ndvd_const 25 3 8 _ (by decide) (by decide) rfl
  | 4, _ => ndvd_const 25 10 8 _ (by decide) (by decide) rfl
  | 5, _ => ndvd_const 25 25 2 _ (by decide) (by decide) rfl
  | 6, _ => ndvd_const 25 51 23 _ (by decide) (by decide) rfl
  | 7, _ => ndvd_const 25 96 3 _ (by decide) (by decide) rfl
  | 8, _ => ndvd_const 25 163 23 _ (by decide) (by decide) rfl
  | 9, _ => ndvd_const 25 262 13 _ (by decide) (by decide) rfl
  | 10, _ => ndvd_const 25 400 2 _ (by decide) (by decide) rfl
  | 11, _ => ndvd_const 25 585 18 _ (by decide) (by decide) rfl
  | 12, _ => ndvd_const 25 829 13 _ (by decide) (by decide) rfl
  | 13, _ => ndvd_const 25 1142 13 _ (by decide) (by decide) rfl
  | 14, _ => ndvd_const 25 1536 18 _ (by decide) (by decide) rfl
  | 15, _ => ndvd_const 25 2025 2 _ (by decide) (by decide) rfl
  | 16, _ => ndvd_const 25 2621 13 _ (by decide) (by decide) rfl
  | 17, _ => ndvd_const 25 3340 23 _ (by decide) (by decide) rfl
  | 18, _ => ndvd_const 25 4199 3 _ (by decide) (by decide) rfl
  | 19, _ => ndvd_const 25 5212 23 _ (by decide) (by decide) rfl
  | 20, _ => ndvd_const 25 6400 2 _ (by decide) (by decide) rfl
  | 21, _ => ndvd_const 25 7779 8 _ (by decide) (by decide) rfl
  | 22, _ => ndvd_const 25 9370 8 _ (by decide) (by decide) rfl
  | 23, _ => ndvd_const 25 11193 18 _ (by decide) (by decide) rfl
  | 24, _ => ndvd_const 25 13271 3 _ (by decide) (by decide) rfl
  | r + 25, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 25 r) h) (Nat.lt_irrefl _)

/-- Theorem 3 (`mathpy` `020.md` finite core): Universal local squarefree non-divisibility
    for ALL `n : Nat` (stated directly via `m * q ≠ n⁴ + c`, zero `Nat.mod`/`propext`):
    `4 ∤ (n⁴ + 1)`, `9 ∤ (n⁴ + 1)`, `25 ∤ (n⁴ + 2)`, contrasted with the uniformly obstructed
    polynomial `4 ∣ 4·(n⁴ + 1)`. Full positive-density sieve is out of scope. -/
theorem mathpy_020_quartic_local_squarefree_core :
    (∀ n q : Nat, 4 * q ≠ n * n * n * n + 1)
    ∧ (∀ n q : Nat, 9 * q ≠ n * n * n * n + 1)
    ∧ (∀ n q : Nat, 25 * q ≠ n * n * n * n + 2)
    ∧ (∀ n : Nat, ∃ q : Nat, 4 * q = 4 * (n * n * n * n + 1)) := by
  refine ⟨?_, ?_, ?_, fun n => ⟨n * n * n * n + 1, rfl⟩⟩
  · intro n q
    rcases nat_euclid_decomp 4 (by decide) n with ⟨k, r, hn, hr⟩
    rcases quartic_shift_mul 4 k r with ⟨K, hK⟩
    rw [hn, hK, Nat.add_assoc]
    exact not_mul_eq_add_mul (by decide) (quartic4_ndvd r hr) q
  · intro n q
    rcases nat_euclid_decomp 9 (by decide) n with ⟨k, r, hn, hr⟩
    rcases quartic_shift_mul 9 k r with ⟨K, hK⟩
    rw [hn, hK, Nat.add_assoc]
    exact not_mul_eq_add_mul (by decide) (quartic9_ndvd r hr) q
  · intro n q
    rcases nat_euclid_decomp 25 (by decide) n with ⟨k, r, hn, hr⟩
    rcases quartic_shift_mul 25 k r with ⟨K, hK⟩
    rw [hn, hK, Nat.add_assoc]
    exact not_mul_eq_add_mul (by decide) (quartic25_ndvd r hr) q

/-! ### Section 4: `mathpy` `137.md` — Two-Fifths Exponent & Crossing-Sequence Averaging -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def memNat (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => bOr (natEqB a x) (memNat a xs)

theorem natEqB_refl : ∀ n : Nat, natEqB n n = true
  | 0 => rfl
  | n + 1 => natEqB_refl n

theorem memNat_self : ∀ (x : Nat) (xs : List Nat), memNat x (x :: xs) = true
  | x, _ => by unfold memNat; rw [natEqB_refl x]; rfl

theorem memNat_of_tail {a x : Nat} {xs : List Nat} (h : memNat a xs = true) :
    memNat a (x :: xs) = true := by
  unfold memNat; rw [h]; cases natEqB a x <;> rfl

theorem length_mul_le_listSum (m : Nat) : ∀ xs : List Nat,
    (∀ x : Nat, memNat x xs = true → m ≤ x) → xs.length * m ≤ listSum xs
  | [], _ => by change 0 * m ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: xs, hall => by
    have hx : m ≤ x := hall x (memNat_self x xs)
    have hih := length_mul_le_listSum m xs (fun y hy => hall y (memNat_of_tail hy))
    change (xs.length + 1) * m ≤ x + listSum xs
    rw [Nat.succ_mul, Nat.add_comm (xs.length * m) m]
    exact Nat.add_le_add hx hih

/-- Theorem 4 (`mathpy` `137.md` finite core): Exact 10th-power separation `t⁴ < t⁵`
    (encoding `t^{2/5} < t^{1/2}` for all `t ≥ 2`) plus universal crossing-sequence averaging:
    if `k` blocks each cost `≥ B` steps inside total budget `T`, then `k · B ≤ T`.
    The full two-fifths-power Turing-machine simulator is out of scope. -/
theorem mathpy_137_onetape_crossing_exponent_core :
    (∀ t : Nat, 2 ≤ t → powNat t 4 < powNat t 5)
    ∧ (∀ (xs : List Nat) (B T : Nat),
        (∀ x : Nat, memNat x xs = true → B ≤ x) → listSum xs ≤ T → xs.length * B ≤ T) := by
  refine ⟨?_, fun xs B T hall hsum => Nat.le_trans (length_mul_le_listSum B xs hall) hsum⟩
  intro t ht
  have hpos : 0 < powNat t 4 := natPowPos t 4 (Nat.lt_of_lt_of_le (by decide : 0 < 2) ht)
  have hstep : 1 * powNat t 4 < t * powNat t 4 :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (by decide : 1 < 2) ht) hpos
  rw [Nat.one_mul] at hstep
  exact hstep

/-! ### Section 5: `mathpy` `173.md` — Finite Oriented Graphs & Seymour Witness Core -/

def countTrue : List Bool → Nat
  | [] => 0
  | true :: bs => countTrue bs + 1
  | false :: bs => countTrue bs

inductive Orient3
  | none | fwd | bwd

def adj3 (e01 e02 e12 : Orient3) (u v : Nat) : Bool :=
  match u with
  | 0 =>
    match v with
    | 0 => false
    | 1 => match e01 with | .fwd => true | .none => false | .bwd => false
    | 2 => match e02 with | .fwd => true | .none => false | .bwd => false
    | _ + 3 => false
  | 1 =>
    match v with
    | 0 => match e01 with | .bwd => true | .none => false | .fwd => false
    | 1 => false
    | 2 => match e12 with | .fwd => true | .none => false | .bwd => false
    | _ + 3 => false
  | 2 =>
    match v with
    | 0 => match e02 with | .bwd => true | .none => false | .fwd => false
    | 1 => match e12 with | .bwd => true | .none => false | .fwd => false
    | _ + 2 => false
  | _ + 3 => false

def isSecondOut (adj : Nat → Nat → Bool) (vs : List Nat) (u w : Nat) : Bool :=
  match natEqB u w with
  | true => false
  | false =>
    match adj u w with
    | true => false
    | false =>
      let rec existsMid : List Nat → Bool
        | [] => false
        | v :: rest => bOr (bAnd (adj u v) (adj v w)) (existsMid rest)
      existsMid vs

def outDegList (adj : Nat → Nat → Bool) (vs : List Nat) (u : Nat) : Nat :=
  let rec go : List Nat → Nat
    | [] => 0
    | w :: rest => (match adj u w with | true => 1 | false => 0) + go rest
  go vs

def secOutDegList (adj : Nat → Nat → Bool) (vs : List Nat) (u : Nat) : Nat :=
  let rec go : List Nat → Nat
    | [] => 0
    | w :: rest => (match isSecondOut adj vs u w with | true => 1 | false => 0) + go rest
  go vs

def hasSeymourOn (adj : Nat → Nat → Bool) (vs : List Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] => false
    | u :: rest => bOr (natLeB (outDegList adj vs u) (secOutDegList adj vs u)) (go rest)
  go vs

def adjC5sq (u v : Nat) : Bool :=
  let d := (v + 5 - u) % 5
  bOr (natEqB d 1) (natEqB d 2)

def verts5 : List Nat := [0, 1, 2, 3, 4]

private theorem lt5_elim (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ u : Nat, u < 5 → P u := by
  intro u hu
  cases u with
  | zero => exact h0
  | succ u => cases u with
    | zero => exact h1
    | succ u => cases u with
      | zero => exact h2
      | succ u => cases u with
        | zero => exact h3
        | succ u => cases u with
          | zero => exact h4
          | succ u => exact False.elim (Nat.not_succ_le_zero u (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hu))))))

/-- Theorem 5 (`mathpy` `173.md` finite core):
    1. Universal sink Seymour property (`outDeg = 0 ⇒ outDeg ≤ secondOutDeg`);
    2. Exhaustive proof for ALL `27` 3-vertex oriented graphs (irreflexive, asymmetric);
    3. Explicit 5-vertex regular tournament `C₅²` verified irreflexive, asymmetric, and
       satisfying exact `|N⁺(u)| = |N⁺⁺(u)| = 2` for every vertex `u < 5`.
    General finite oriented graphs remain out of scope of this zero-import core. -/
theorem mathpy_173_seymour_oriented_graph_core :
    (∀ (adj : Nat → Nat → Bool) (vs : List Nat) (u : Nat),
      outDegList adj vs u = 0 → outDegList adj vs u ≤ secOutDegList adj vs u)
    ∧ (∀ e01 e02 e12 : Orient3,
        hasSeymourOn (adj3 e01 e02 e12) [0, 1, 2] = true)
    ∧ (∀ u : Nat, u < 5 → adjC5sq u u = false)
    ∧ (∀ u v : Nat, u < 5 → v < 5 → adjC5sq u v = true → adjC5sq v u = false)
    ∧ (∀ u : Nat, u < 5 → outDegList adjC5sq verts5 u = 2 ∧ secOutDegList adjC5sq verts5 u = 2) := by
  refine ⟨fun _ _ _ h => by rw [h]; exact Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · intro e01 e02 e12
    cases e01 <;> cases e02 <;> cases e12 <;> rfl
  · exact lt5_elim (fun u => adjC5sq u u = false) rfl rfl rfl rfl rfl
  · intro u v hu hv
    exact lt5_elim (fun u => ∀ v : Nat, v < 5 → adjC5sq u v = true → adjC5sq v u = false)
      (lt5_elim _ (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) (fun h => nomatch h) (fun h => nomatch h))
      (lt5_elim _ (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) (fun h => nomatch h))
      (lt5_elim _ (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl))
      (lt5_elim _ (fun _ => rfl) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl))
      (lt5_elim _ (fun _ => rfl) (fun _ => rfl) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h))
      u hu v hv
  · exact lt5_elim (fun u => outDegList adjC5sq verts5 u = 2 ∧ secOutDegList adjC5sq verts5 u = 2)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-! ### Section 6: `mathpy` `003.md` — Finite Geometric Euler Factor & Strip Ordering -/

def zGeomSum (x : ZInt) : Nat → ZInt
  | 0 => zOne
  | n + 1 => zAdd (zGeomSum x n) (zPow x (n + 1))

def eulerDenProd (ps : List Nat) (k : Nat) : Nat :=
  match ps with
  | [] => 1
  | p :: rest => (powNat p k - 1) * eulerDenProd rest k

theorem natSubPosOfLt {a b : Nat} (h : a < b) : 0 < b - a := by
  cases hd : b - a with
  | zero =>
    have he := natSubAddCancel (Nat.le_of_lt h)
    rw [hd, natAddZeroLeft] at he
    exact absurd (he ▸ h) (Nat.lt_irrefl _)
  | succ k => exact Nat.zero_lt_succ k

theorem eulerDenProd_pos (k : Nat) (hk : 1 ≤ k) : ∀ ps : List Nat,
    (∀ p : Nat, memNat p ps = true → 2 ≤ p) → 0 < eulerDenProd ps k
  | [], _ => Nat.zero_lt_succ 0
  | p :: rest, hall => by
    have hp : 2 ≤ p := hall p (memNat_self p rest)
    have hgt : 1 < powNat p k := by
      have h1 := powNat_mul_lt 1 p k (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp) hk
      rw [powNat_one k] at h1; exact h1
    exact Nat.mul_pos (natSubPosOfLt hgt)
      (eulerDenProd_pos k hk rest (fun q hq => hall q (memNat_of_tail hq)))

theorem zGeom_factor_id (x : ZInt) : ∀ N : Nat,
    zEq (zMul (zSub zOne x) (zGeomSum x N)) (zSub zOne (zPow x (N + 1)))
  | 0 => by
    change zEq (zMul (zSub zOne x) zOne) (zSub zOne (zMul x zOne))
    rw [zMul_one_r, zMul_one_r]; exact zEq_refl _
  | N + 1 => by
    have ih := zGeom_factor_id x N
    change zEq (zMul (zSub zOne x) (zAdd (zGeomSum x N) (zPow x (N + 1))))
               (zSub zOne (zMul x (zPow x (N + 1))))
    rw [zMul_add_r]
    have hterm : zMul (zSub zOne x) (zPow x (N + 1))
        = zAdd (zPow x (N + 1)) (zNeg (zMul x (zPow x (N + 1)))) := by
      unfold zSub; rw [zMul_add_l, zMul_one_l, zMul_neg_l]
    rw [hterm]
    apply zEq_trans (zEq_add_l ih)
    unfold zSub
    have h := zEq_cancel_add_mid zOne (zNeg (zPow x (N + 1))) (zNeg (zMul x (zPow x (N + 1))))
    rw [zNeg_neg] at h
    have h2 : zEq (zAdd (zAdd zOne (zNeg (zPow x (N + 1)))) (zAdd (zPow x (N + 1)) (zNeg (zMul x (zPow x (N + 1))))))
                  (zAdd zOne (zNeg (zMul x (zPow x (N + 1))))) := h
    exact h2

/-- Theorem 6 (`mathpy` `003.md` finite core): Universal finite geometric Euler-factor identity
    `(1 − x)·(∑_{k=0}^N x^k) = 1 − x^{N+1}` over `ZInt`, exact 8th-power critical-strip ordering
    `n⁴ < n⁷ < n⁸` (`1/2 < 7/8 < 1`) for all `n ≥ 2`, and positivity of finite Euler denominators.
    Analytic continuation and zero-free half-planes are out of scope. -/
theorem mathpy_003_dirichlet_euler_factor_core :
    (∀ (x : ZInt) (N : Nat),
      zEq (zMul (zSub zOne x) (zGeomSum x N)) (zSub zOne (zPow x (N + 1))))
    ∧ (∀ n : Nat, 2 ≤ n → powNat n 4 < powNat n 7 ∧ powNat n 7 < powNat n 8)
    ∧ (∀ (ps : List Nat) (k : Nat), 1 ≤ k →
        (∀ p : Nat, memNat p ps = true → 2 ≤ p) → 0 < eulerDenProd ps k) := by
  refine ⟨zGeom_factor_id, ?_, fun ps k hk hall => eulerDenProd_pos k hk ps hall⟩
  intro n hn
  have h1 : 1 < n := Nat.lt_of_lt_of_le (by decide : 1 < 2) hn
  have hp4 : 0 < powNat n 4 := natPowPos n 4 (Nat.lt_of_le_of_lt (Nat.zero_le 1) h1)
  have hp7 : 0 < powNat n 7 := natPowPos n 7 (Nat.lt_of_le_of_lt (Nat.zero_le 1) h1)
  have h47 : powNat n 4 < powNat n 7 := by
    have hlt3 : 1 < powNat n 3 := by
      have := powNat_mul_lt 1 n 3 h1 (by decide)
      change 1 * (1 * (1 * 1)) < powNat n 3 at this
      exact this
    have e : powNat n 7 = powNat n 3 * powNat n 4 := by rw [← powNat_add]
    rw [e]
    have := Nat.mul_lt_mul_of_pos_right hlt3 hp4
    rw [Nat.one_mul] at this; exact this
  have h78 : powNat n 7 < powNat n 8 := by
    have := Nat.mul_lt_mul_of_pos_right h1 hp7
    rw [Nat.one_mul] at this; exact this
  exact ⟨h47, h78⟩

/-! ### Section 7: `mathpy` `049.md` — Triangular Automorphisms & Unitriangular Jacobians -/

def triFwd (f : ZInt → ZInt) (xy : ZInt × ZInt) : ZInt × ZInt := (xy.1, zAdd xy.2 (f xy.1))
def triInv (f : ZInt → ZInt) (xy : ZInt × ZInt) : ZInt × ZInt := (xy.1, zSub xy.2 (f xy.1))

def stabFwd (f : ZInt → ZInt) (xyw : ZInt × ZInt × ZInt) : ZInt × ZInt × ZInt :=
  (xyw.1, zAdd xyw.2.1 (f xyw.1), xyw.2.2)
def stabInv (f : ZInt → ZInt) (xyw : ZInt × ZInt × ZInt) : ZInt × ZInt × ZInt :=
  (xyw.1, zSub xyw.2.1 (f xyw.1), xyw.2.2)

def det2 (a b c d : ZInt) : ZInt := zSub (zMul a d) (zMul b c)
def det3Unitri (a b c : ZInt) : ZInt :=
  zAdd (zSub (zMul zOne (det2 zOne c zZero zOne))
             (zMul a (det2 zZero c zZero zOne)))
       (zMul b (det2 zZero zOne zZero zZero))

/-- Theorem 7 (`mathpy` `049.md` finite core): Universal invertibility of elementary triangular
    maps `(x, y) ↦ (x, y + f(x))` and dummy-variable stable extensions over ALL `f : ZInt → ZInt`,
    plus unitriangular `2×2` and `3×3` Jacobian determinant `= 1`. Non-coordinate counterexamples
    in `ℂ[x₁..x₄]` are out of scope. -/
theorem mathpy_049_stable_coord_triangular_jacobian_core :
    (∀ (f : ZInt → ZInt) (x y : ZInt),
      zEq (triInv f (triFwd f (x, y))).1 x ∧ zEq (triInv f (triFwd f (x, y))).2 y
      ∧ zEq (triFwd f (triInv f (x, y))).1 x ∧ zEq (triFwd f (triInv f (x, y))).2 y)
    ∧ (∀ a : ZInt, zEq (det2 zOne a zZero zOne) zOne)
    ∧ (∀ a b c : ZInt, zEq (det3Unitri a b c) zOne)
    ∧ (∀ (f : ZInt → ZInt) (x y w : ZInt),
        zEq (stabInv f (stabFwd f (x, y, w))).1 x
        ∧ zEq (stabInv f (stabFwd f (x, y, w))).2.1 y
        ∧ zEq (stabInv f (stabFwd f (x, y, w))).2.2 w) := by
  have hcancel_sub : ∀ y t : ZInt, zEq (zSub (zAdd y t) t) y := fun y t => by
    unfold zSub; rw [zAdd_assoc]
    exact zEq_trans (zEq_add_r (zAdd_neg_eq_zero t)) (by rw [zAdd_zero_r]; exact zEq_refl y)
  have hcancel_add : ∀ y t : ZInt, zEq (zAdd (zSub y t) t) y := fun y t => by
    unfold zSub; rw [zAdd_assoc, zAdd_comm (zNeg t) t]
    exact zEq_trans (zEq_add_r (zAdd_neg_eq_zero t)) (by rw [zAdd_zero_r]; exact zEq_refl y)
  refine ⟨fun f x y => ⟨rfl, hcancel_sub y (f x), rfl, hcancel_add y (f x)⟩, ?_, ?_,
    fun f x y w => ⟨rfl, hcancel_sub y (f x), rfl⟩⟩
  · intro a
    unfold det2 zSub
    rw [zMul_one_l, zMul_zero_r, show zNeg zZero = zZero from rfl, zAdd_zero_r]
    exact zEq_refl zOne
  · intro a b c
    unfold det3Unitri det2 zSub
    rw [zMul_one_l, zMul_zero_r, zMul_zero_l, zMul_zero_r, zMul_one_r, zMul_zero_r,
        show zNeg zZero = zZero from rfl,
        zAdd_zero_r, zAdd_zero_r,
        zMul_zero_r, zMul_zero_r,
        show zNeg zZero = zZero from rfl,
        zAdd_zero_r, zAdd_zero_r]
    exact zEq_refl zOne

/-! ### Section 8: `FSG` Abel Separation at `p = m/32` Resolution (Exact Zero at `m = 64`) -/

def neg32Bracket : Nat → Nat × Nat
  | 47 => (4, 3) | 48 => (4, 3) | 49 => (4, 3) | 50 => (4, 3)
  | 51 => (3, 2) | 52 => (3, 2) | 53 => (3, 2) | 54 => (3, 2)
  | 55 => (3, 2) | 56 => (3, 2)
  | 57 => (5, 3) | 58 => (5, 3) | 59 => (5, 3)
  | 60 => (7, 4) | 61 => (9, 5) | 62 => (13, 7) | _ => (27, 14)

def pos32Bracket : Nat → Nat × Nat
  | 1 => (27, 26) | 2 => (14, 13) | 3 => (10, 9) | 4 => (8, 7) | 5 => (6, 5)
  | 6 => (5, 4) | 7 => (5, 4)
  | 8 => (4, 3) | 9 => (4, 3) | 10 => (4, 3)
  | 11 => (3, 2) | 12 => (3, 2) | 13 => (3, 2) | 14 => (3, 2)
  | 15 => (3, 2) | 16 => (3, 2) | 17 => (3, 2) | 18 => (3, 2)
  | _ => (2, 1)

def neg32Prop (i : Nat) : Prop :=
  let ld := neg32Bracket i
  0 < ld.2
  ∧ pow32 ld.1 ≤ pow32 ld.2 * pow2 (i - 32)
  ∧ pow32 ld.2 * powNat 3 i < pow32 (4 * ld.1 + ld.2)

def pos32Prop (i : Nat) : Prop :=
  let ud := pos32Bracket i
  0 < ud.2
  ∧ pow32 ud.2 * pow2 i ≤ pow32 ud.1
  ∧ pow32 (8 * ud.1 + ud.2) < pow32 ud.2 * powNat 3 (64 + i)

theorem checkAll_prop_sound (P : Nat → Prop) : ∀ (lo k i : Nat),
    (∀ j : Nat, j < k → P (lo + j)) → lo ≤ i → i < lo + k → P i := by
  intro lo k i hall hlo hlt
  have hd : i - lo < k := by
    apply natLtOfMulLtMulLeft (c := 1)
    rw [Nat.one_mul, Nat.one_mul]
    cases Nat.lt_or_ge (i - lo) k with
    | inl h => exact h
    | inr h =>
      have hge := Nat.add_le_add_left h lo
      rw [Nat.add_comm lo (i - lo), natSubAddCancel hlo] at hge
      exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl _)
  have heq : lo + (i - lo) = i := by rw [Nat.add_comm]; exact natSubAddCancel hlo
  rw [← heq]; exact hall (i - lo) hd

theorem neg32_ok_47_63 (m : Nat) (h1 : 47 ≤ m) (h2 : m ≤ 63) : neg32Prop m := by
  have hall : ∀ j : Nat, j < 17 → neg32Prop (47 + j) := by
    intro j hj
    match j with
    | 0 => exact ⟨by decide, by decide, by decide⟩
    | 1 => exact ⟨by decide, by decide, by decide⟩
    | 2 => exact ⟨by decide, by decide, by decide⟩
    | 3 => exact ⟨by decide, by decide, by decide⟩
    | 4 => exact ⟨by decide, by decide, by decide⟩
    | 5 => exact ⟨by decide, by decide, by decide⟩
    | 6 => exact ⟨by decide, by decide, by decide⟩
    | 7 => exact ⟨by decide, by decide, by decide⟩
    | 8 => exact ⟨by decide, by decide, by decide⟩
    | 9 => exact ⟨by decide, by decide, by decide⟩
    | 10 => exact ⟨by decide, by decide, by decide⟩
    | 11 => exact ⟨by decide, by decide, by decide⟩
    | 12 => exact ⟨by decide, by decide, by decide⟩
    | 13 => exact ⟨by decide, by decide, by decide⟩
    | 14 => exact ⟨by decide, by decide, by decide⟩
    | 15 => exact ⟨by decide, by decide, by decide⟩
    | 16 => exact ⟨by decide, by decide, by decide⟩
    | _ + 17 =>
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 17 _) hj) (Nat.lt_irrefl _)
  exact checkAll_prop_sound neg32Prop 47 17 m hall h1 (Nat.lt_of_le_of_lt h2 (by decide))

theorem pos32_base_ok (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 31) : pos32Prop r := by
  have hall : ∀ j : Nat, j < 31 → pos32Prop (1 + j) := by
    intro j hj
    match j with
    | 0 => exact ⟨by decide, by decide, by decide⟩
    | 1 => exact ⟨by decide, by decide, by decide⟩
    | 2 => exact ⟨by decide, by decide, by decide⟩
    | 3 => exact ⟨by decide, by decide, by decide⟩
    | 4 => exact ⟨by decide, by decide, by decide⟩
    | 5 => exact ⟨by decide, by decide, by decide⟩
    | 6 => exact ⟨by decide, by decide, by decide⟩
    | 7 => exact ⟨by decide, by decide, by decide⟩
    | 8 => exact ⟨by decide, by decide, by decide⟩
    | 9 => exact ⟨by decide, by decide, by decide⟩
    | 10 => exact ⟨by decide, by decide, by decide⟩
    | 11 => exact ⟨by decide, by decide, by decide⟩
    | 12 => exact ⟨by decide, by decide, by decide⟩
    | 13 => exact ⟨by decide, by decide, by decide⟩
    | 14 => exact ⟨by decide, by decide, by decide⟩
    | 15 => exact ⟨by decide, by decide, by decide⟩
    | 16 => exact ⟨by decide, by decide, by decide⟩
    | 17 => exact ⟨by decide, by decide, by decide⟩
    | 18 => exact ⟨by decide, by decide, by decide⟩
    | 19 => exact ⟨by decide, by decide, by decide⟩
    | 20 => exact ⟨by decide, by decide, by decide⟩
    | 21 => exact ⟨by decide, by decide, by decide⟩
    | 22 => exact ⟨by decide, by decide, by decide⟩
    | 23 => exact ⟨by decide, by decide, by decide⟩
    | 24 => exact ⟨by decide, by decide, by decide⟩
    | 25 => exact ⟨by decide, by decide, by decide⟩
    | 26 => exact ⟨by decide, by decide, by decide⟩
    | 27 => exact ⟨by decide, by decide, by decide⟩
    | 28 => exact ⟨by decide, by decide, by decide⟩
    | 29 => exact ⟨by decide, by decide, by decide⟩
    | 30 => exact ⟨by decide, by decide, by decide⟩
    | _ + 31 =>
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 31 _) hj) (Nat.lt_irrefl _)
  exact checkAll_prop_sound pos32Prop 1 31 r hall h1 (Nat.lt_of_le_of_lt h2 (by decide))

theorem pos32_step_all_k (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    ∀ k : Nat,
      let ud := pos32Bracket r
      powNat (8 * pow2 k * ud.1 + ud.2) 32 < powNat ud.2 32 * powNat 3 (64 + 32 * k + r) := by
  intro k
  have hbase := (pos32_base_ok r hr1 hr2).2.2
  rw [pow32_eq, pow32_eq] at hbase
  induction k with
  | zero =>
    change powNat (8 * 1 * (pos32Bracket r).1 + (pos32Bracket r).2) 32
         < powNat (pos32Bracket r).2 32 * powNat 3 (64 + 0 + r)
    rw [Nat.mul_one, Nat.add_zero]
    exact hbase
  | succ k ih =>
    let u := (pos32Bracket r).1
    let d := (pos32Bracket r).2
    have hmul : 8 * pow2 (k + 1) * u + d ≤ 2 * (8 * pow2 k * u + d) := by
      have e : 8 * pow2 (k + 1) * u = 2 * (8 * pow2 k * u) := by
        change 8 * (2 * pow2 k) * u = 2 * (8 * pow2 k * u)
        rw [natMulSwapMid 8 2 (pow2 k), natMulAssoc 2 (8 * pow2 k) u]
      rw [e, Nat.mul_add]
      exact Nat.add_le_add_left (by rw [Nat.succ_mul 1, Nat.one_mul]; exact Nat.le_add_right d d) _
    have hlhs : powNat (8 * pow2 (k + 1) * u + d) 32 ≤ powNat 2 32 * powNat (8 * pow2 k * u + d) 32 := by
      have h1 := powNat_mul_le _ _ 32 hmul
      have hpowmul : ∀ a b n : Nat, powNat (a * b) n = powNat a n * powNat b n := fun a b n => by
        induction n with
        | zero => rfl
        | succ n ihn =>
          change (a * b) * powNat (a * b) n = (a * powNat a n) * (b * powNat b n)
          rw [ihn, natMulAssoc a b, natMulSwapMid b (powNat a n), ← natMulAssoc a (powNat a n)]
      rw [hpowmul] at h1; exact h1
    have h23 : powNat 2 32 ≤ powNat 3 32 := powNat_mul_le 2 3 32 (by decide)
    have hlt := Nat.lt_of_le_of_lt hlhs (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ h23) (natMulLtMulLeft (natPowPos 3 32 (by decide)) ih))
    have erhs : powNat 3 32 * (powNat d 32 * powNat 3 (64 + 32 * k + r))
        = powNat d 32 * powNat 3 (64 + 32 * (k + 1) + r) := by
      rw [natMulSwapMid (powNat 3 32) (powNat d 32), ← powNat_add 3 32]
      have he : 32 + (64 + 32 * k + r) = 64 + 32 * (k + 1) + r := by
        rw [Nat.mul_succ 32 k]
        let env : Nat → Nat := fun | 0 => 64 | 1 => 32 * k | 2 => 32 | _ => r
        have hl : env 2 + (env 0 + env 1 + env 3) = evalIds env [2, 0, 1, 3] := by
          change env 2 + (env 0 + env 1 + env 3) = env 2 + (env 0 + (env 1 + (env 3 + 0)))
          rw [Nat.add_zero, Nat.add_assoc (env 0) (env 1) (env 3)]
        have hr : env 0 + (env 1 + env 2) + env 3 = evalIds env [0, 1, 2, 3] := by
          change env 0 + (env 1 + env 2) + env 3 = env 0 + (env 1 + (env 2 + (env 3 + 0)))
          rw [Nat.add_zero, Nat.add_assoc, Nat.add_assoc]
        exact (by rw [hl, hr]; exact evalIds_eq_of_sort env _ _ rfl :
          env 2 + (env 0 + env 1 + env 3) = env 0 + (env 1 + env 2) + env 3)
      rw [he]
    rw [erhs] at hlt
    exact hlt

theorem fsg_int_ge3_strict : ∀ j : Nat, 2 * pow2 (3 + j) + 1 < powNat 3 (3 + j)
  | 0 => by decide
  | j + 1 => by
    have ih := fsg_int_ge3_strict j
    have e1 : 3 + (j + 1) = (3 + j) + 1 := Nat.add_assoc 3 j 1
    rw [e1]
    change 2 * (2 * pow2 (3 + j)) + 1 < 3 * powNat 3 (3 + j)
    have h2 : 2 * (2 * pow2 (3 + j)) + 1 ≤ 2 * (2 * pow2 (3 + j) + 1) := by
      rw [Nat.mul_add]; exact Nat.add_le_add_left (by decide : 1 ≤ 2) _
    have h3 : 2 * (2 * pow2 (3 + j) + 1) < 2 * powNat 3 (3 + j) :=
      natMulLtMulLeft (by decide : 0 < 2) ih
    have h4 : 2 * powNat 3 (3 + j) ≤ 3 * powNat 3 (3 + j) :=
      Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)
    exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h3 h4)

/-- Theorem 8 (`FSG` Abel separation at `p = m/32` resolution, `T = [3], U = [2, 2, 1]`):
    For ALL `m ≥ 1` (`p = m/32`):
    - `1 ≤ m ≤ 31`: `3^m < 3^32` (so `3^{m/32} < 3 < 2·2^{m/32} + 1`);
    - `32 ≤ m ≤ 46`: `3^m < 5^32` (note `3^47 > 5^32`, so this cutoff is sharp);
    - `47 ≤ m ≤ 63`: 17 certified lower brackets `l/d ≤ 2^{(m-32)/32}` with `d^32·3^m < (4l+d)^32`;
    - `m = 64` (`p = 2`): **exact zero** `3^2 = 2·2^2 + 1` (`9 = 9`);
    - `m ≥ 65`: for `m = 64 + 32k + r`, `r = 0, k ≥ 1` via `2·2^{3+(k-1)}+1 < 3^{3+(k-1)}`, and
      `1 ≤ r ≤ 31` via 31 certified upper brackets `u/d ≥ 2^{r/32}` for ALL `k : Nat`.
    Real-root reading: because `x ↦ x^32` is strictly increasing on `ℝ_{>0}`, each integer 32nd-power
    inequality certifies the corresponding inequality at `p = m/32`. -/
theorem fsg_abel_thirtysecond_int_exponent_sep :
    (∀ m : Nat, 1 ≤ m → m ≤ 31 → powNat 3 m < pow32 3)
    ∧ (∀ m : Nat, 32 ≤ m → m ≤ 46 → powNat 3 m < pow32 5)
    ∧ (∀ m : Nat, 47 ≤ m → m ≤ 63 →
        let ld := neg32Bracket m
        0 < ld.2
        ∧ pow32 ld.1 ≤ pow32 ld.2 * pow2 (m - 32)
        ∧ pow32 ld.2 * powNat 3 m < pow32 (4 * ld.1 + ld.2))
    ∧ (powNat 3 2 = 2 * pow2 2 + 1)
    ∧ (∀ k : Nat, 2 * pow2 (3 + k) + 1 < powNat 3 (3 + k))
    ∧ (∀ k r : Nat, 1 ≤ r → r ≤ 31 →
        let ud := pos32Bracket r
        0 < ud.2
        ∧ powNat ud.2 32 * pow2 r ≤ powNat ud.1 32
        ∧ powNat (8 * pow2 k * ud.1 + ud.2) 32 < powNat ud.2 32 * powNat 3 (64 + 32 * k + r)) := by
  have pow3_mono : ∀ a b : Nat, a ≤ b → powNat 3 a ≤ powNat 3 b := by
    intro a b hab
    have hd : a + (b - a) = b := by rw [Nat.add_comm]; exact natSubAddCancel hab
    rw [← hd, powNat_add 3 a (b - a)]
    have h1 : 1 ≤ powNat 3 (b - a) := natPowPos 3 (b - a) (by decide)
    have := Nat.mul_le_mul_left (powNat 3 a) h1
    rw [Nat.mul_one] at this; exact this
  refine ⟨?_, ?_, neg32_ok_47_63, by decide, fsg_int_ge3_strict, ?_⟩
  · intro m _ hm
    have h31 : powNat 3 31 < pow32 3 := by decide
    exact Nat.lt_of_le_of_lt (pow3_mono m 31 hm) h31
  · intro m _ hm
    have h46 : powNat 3 46 < pow32 5 := by decide
    exact Nat.lt_of_le_of_lt (pow3_mono m 46 hm) h46
  · intro k r hr1 hr2
    have hb := pos32_base_ok r hr1 hr2
    refine ⟨hb.1, ?_, pos32_step_all_k r hr1 hr2 k⟩
    rw [← pow32_eq, ← pow32_eq]
    exact hb.2.1

/-! ### Section 9: Sharp `Θ(4^n / √n)` Central-Binomial Sandwich (`Mahler` follow-up) -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem natSubSelf : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => by rw [Nat.succ_sub_succ]; exact natSubSelf n

theorem binom_gt_zero : ∀ a b : Nat, a < b → binom a b = 0
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    change binom a b + binom a (b + 1) = 0
    rw [binom_gt_zero a b (Nat.lt_of_succ_lt_succ h),
        binom_gt_zero a (b + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self b))]

theorem binom_self : ∀ m : Nat, binom m m = 1
  | 0 => rfl
  | m + 1 => by
    change binom m m + binom m (m + 1) = 1
    rw [binom_self m, binom_gt_zero m (m + 1) (Nat.lt_succ_self m)]

theorem fact_succ_binom (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      change (k + 2) * (0 + 0) = 1 * 0; rw [Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      change 1 * (1 + binom (n + 1) 1) = (n + 2) * 1
      have h1 := ih 0
      have hb0 : binom n 0 = 1 := by cases n <;> rfl
      change 1 * binom (n + 1) 1 = (n + 1) * binom n 0 at h1
      rw [hb0] at h1
      rw [Nat.one_mul, Nat.mul_one] at h1
      rw [Nat.one_mul, Nat.mul_one, h1]
      change 1 + (n + 1) = n + 2
      rw [Nat.add_comm]
    | succ k =>
      change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2))
           = (n + 2) * (binom n k + binom n (k + 1))
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.mul_add, h2, Nat.succ_mul (k + 1) (binom (n + 1) (k + 1)), h1]
      change ((n + 1) * binom n k + (binom n k + binom n (k + 1))) + (n + 1) * binom n (k + 1)
           = (n + 2) * (binom n k + binom n (k + 1))
      rw [Nat.mul_add (n + 2), Nat.succ_mul (n + 1) (binom n k), Nat.succ_mul (n + 1) (binom n (k + 1))]
      let env : Nat → Nat := fun
        | 0 => (n + 1) * binom n k | 1 => binom n k | 2 => binom n (k + 1) | _ => (n + 1) * binom n (k + 1)
      have hl : (env 0 + (env 1 + env 2)) + env 3 = evalIds env [0, 1, 2, 3] := by
        change (env 0 + (env 1 + env 2)) + env 3 = env 0 + (env 1 + (env 2 + (env 3 + 0)))
        rw [Nat.add_zero, Nat.add_assoc, Nat.add_assoc]
      have hr : (env 0 + env 1) + (env 3 + env 2) = evalIds env [0, 1, 3, 2] := by
        change (env 0 + env 1) + (env 3 + env 2) = env 0 + (env 1 + (env 3 + (env 2 + 0)))
        rw [Nat.add_zero, Nat.add_assoc]
      exact (by rw [hl, hr]; exact evalIds_eq_of_sort env _ _ rfl :
        (env 0 + (env 1 + env 2)) + env 3 = (env 0 + env 1) + (env 3 + env 2))

theorem binom_symm : ∀ n k : Nat, k ≤ n → binom n k = binom n (n - k)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | n + 1, 0, _ => by
    change 1 = binom (n + 1) (n + 1); exact (binom_self (n + 1)).symm
  | n + 1, k + 1, h => by
    rw [Nat.succ_sub_succ n k]
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with
    | inl heq =>
      rw [heq, natSubSelf n]
      exact binom_self (n + 1)
    | inr hlt =>
      have hpos : n - k = (n - (k + 1)) + 1 := by
        apply natAddRightCancel (c := k)
        rw [natSubAddCancel (Nat.le_of_lt hlt), Nat.add_right_comm,
            Nat.add_assoc (n - (k + 1)) k 1, natSubAddCancel hlt]
      change binom n k + binom n (k + 1) = binom (n + 1) (n - k)
      rw [hpos]
      change binom n k + binom n (k + 1) = binom n (n - (k + 1)) + binom n ((n - (k + 1)) + 1)
      rw [← hpos, binom_symm n k (Nat.le_of_lt hlt), binom_symm n (k + 1) hlt, Nat.add_comm]

theorem central_binom_recurrence (n : Nat) :
    (n + 1) * binom (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * binom (2 * n) n := by
  have h1 := fact_succ_binom (2 * n + 1) n
  have h2 := fact_succ_binom (2 * n) n
  have hsym : binom (2 * n) (n + 1) = binom (2 * n) n -> True := fun _ => trivial
  -- Use (n+1) * C(2n+2, n+1) = (2n+2) * C(2n+1, n) and (n+1) * C(2n+1, n+1) = (2n+1) * C(2n, n)
  -- plus C(2n+1, n) = C(2n+1, n+1)!
  have heq : binom (2 * n + 1) n = binom (2 * n + 1) (n + 1) := by
    have hle : n ≤ 2 * n + 1 := Nat.le_trans (by rw [Nat.succ_mul 1, Nat.one_mul]; exact Nat.le_add_right n n) (Nat.le_succ _)
    rw [binom_symm (2 * n + 1) n hle]
    have hsub : 2 * n + 1 - n = n + 1 := by
      apply natAddRightCancel (c := n)
      rw [natSubAddCancel hle, Nat.add_right_comm n 1 n, Nat.succ_mul 1, Nat.one_mul]
    rw [hsub]
  have e2n2 : 2 * n + 2 = (2 * n + 1) + 1 := rfl
  rw [h1, heq]
  have hl : (2 * n + 2) * binom (2 * n + 1) (n + 1) = 2 * ((n + 1) * binom (2 * n + 1) (n + 1)) := by
    have h2n : 2 * n + 2 = 2 * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [h2n, natMulAssoc]
  rw [hl, h2, ← natMulAssoc]

/-- Theorem 9 (Sharp `Θ(4^n / √n)` central-binomial sandwich):
    For ALL `n : Nat`, `(2n + 1) · C(2n, n)² ≤ 4^{2n} ≤ (4n + 1) · C(2n, n)²`!
    Both inductive steps collapse to exact polynomial gaps `3 ≤ 4` and `4 ≤ 5`. -/
theorem mahler_central_binom_sharp_sqrt_sandwich :
    ∀ n : Nat,
      (2 * n + 1) * (binom (2 * n) n * binom (2 * n) n) ≤ pow4 (2 * n)
      ∧ pow4 (2 * n) ≤ (4 * n + 1) * (binom (2 * n) n * binom (2 * n) n) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    let C := binom (2 * n) n
    let C1 := binom (2 * n + 2) (n + 1)
    have hrec : (n + 1) * C1 = 2 * (2 * n + 1) * C := central_binom_recurrence n
    have hsq : ((n + 1) * (n + 1)) * (C1 * C1) = 4 * ((2 * n + 1) * (2 * n + 1)) * (C * C) := by
      have hl : ((n + 1) * (n + 1)) * (C1 * C1) = ((n + 1) * C1) * ((n + 1) * C1) := by
        rw [natMulAssoc (n + 1) (n + 1), natMulSwapMid (n + 1) C1 C1, ← natMulAssoc]
      have hr : (2 * (2 * n + 1) * C) * (2 * (2 * n + 1) * C)
          = 4 * ((2 * n + 1) * (2 * n + 1)) * (C * C) := by
        rw [natMulAssoc (2 * (2 * n + 1)) C, natMulSwapMid C (2 * (2 * n + 1)) C,
            ← natMulAssoc (2 * (2 * n + 1)) (2 * (2 * n + 1)),
            natMulAssoc 2 (2 * n + 1) (2 * (2 * n + 1)),
            natMulSwapMid (2 * n + 1) 2 (2 * n + 1),
            ← natMulAssoc 2 2 ((2 * n + 1) * (2 * n + 1))]
      rw [hl, hrec, hr]
    have hp4_step : pow4 (2 * (n + 1)) = 16 * pow4 (2 * n) := by
      unfold pow4
      have e : 2 * (n + 1) = 2 + 2 * n := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [e, powNat_add]; rfl
    have hpos_sq : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)
    have hmul_cancel_le : ∀ a b c : Nat, 0 < c → c * a ≤ c * b → a ≤ b := by
      intro a b c hc hle
      cases Nat.lt_or_ge b a with
      | inl hlt => exact absurd (Nat.lt_of_le_of_lt hle (natMulLtMulLeft hc hlt)) (Nat.lt_irrefl _)
      | inr h => exact h
    have he2n2 : binom (2 * (n + 1)) (n + 1) = C1 := by
      change binom (2 * (n + 1)) (n + 1) = binom (2 * n + 2) (n + 1)
      rw [Nat.mul_succ 2 n]
    constructor
    · apply hmul_cancel_le _ _ ((n + 1) * (n + 1)) hpos_sq
      rw [he2n2, natMulSwapMid ((n + 1) * (n + 1)) (2 * (n + 1) + 1) (C1 * C1)]
      rw [hsq, hp4_step]
      have hpoly : 4 * (2 * (n + 1) + 1) * (2 * n + 1) ≤ 16 * ((n + 1) * (n + 1)) := by
        have h1 : 4 * (2 * (n + 1) + 1) * (2 * n + 1) = 4 * (4 * (n * n) + 8 * n + 3) := by
          rw [natMulAssoc]; congr 1
          have e1 : 2 * (n + 1) + 1 = 2 * n + 3 := by rw [Nat.mul_add, Nat.mul_one]
          rw [e1, natAddMul, Nat.mul_add, Nat.mul_add,
              show (2 * n) * (2 * n) = 4 * (n * n) from by
                rw [natMulAssoc 2 n (2 * n), natMulSwapMid n 2 n, ← natMulAssoc 2 2],
              Nat.mul_one, show 3 * (2 * n) = 6 * n from by rw [← natMulAssoc],
              Nat.mul_one,
              Nat.add_assoc (4 * (n * n)) (2 * n) (6 * n + 3),
              ← Nat.add_assoc (2 * n) (6 * n) 3,
              show 2 * n + 6 * n = 8 * n from by rw [← natAddMul],
              ← Nat.add_assoc (4 * (n * n)) (8 * n) 3]
        have h2 : 16 * ((n + 1) * (n + 1)) = 4 * (4 * (n * n) + 8 * n + 4) := by
          have e2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
            rw [natSq_add n 1, Nat.mul_one, Nat.mul_one, Nat.add_right_comm (n * n) 1 (2 * n)]
          rw [e2, show (16 : Nat) = 4 * 4 from rfl, natMulAssoc 4 4, Nat.mul_add 4, Nat.mul_add 4,
              Nat.mul_add 4 (n * n) (2 * n), ← natMulAssoc 4 2 n, ← Nat.mul_add 4]
        rw [h1, h2]
        exact Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide : 3 ≤ 4) _)
      calc (2 * (n + 1) + 1) * (4 * ((2 * n + 1) * (2 * n + 1)) * (C * C))
          = (4 * (2 * (n + 1) + 1) * (2 * n + 1)) * ((2 * n + 1) * (C * C)) := by
              rw [← natMulAssoc (2 * (n + 1) + 1) (4 * ((2 * n + 1) * (2 * n + 1))),
                  natMulSwapMid (2 * (n + 1) + 1) 4,
                  ← natMulAssoc 4 (2 * (n + 1) + 1) ((2 * n + 1) * (2 * n + 1)),
                  ← natMulAssoc (4 * (2 * (n + 1) + 1)) (2 * n + 1) (2 * n + 1),
                  natMulAssoc (4 * (2 * (n + 1) + 1) * (2 * n + 1)) (2 * n + 1) (C * C)]
        _ ≤ (16 * ((n + 1) * (n + 1))) * pow4 (2 * n) :=
              Nat.le_trans (Nat.mul_le_mul_right _ hpoly) (Nat.mul_le_mul_left _ ih.1)
        _ = ((n + 1) * (n + 1)) * (16 * pow4 (2 * n)) := by
              rw [Nat.mul_comm 16 ((n + 1) * (n + 1)), natMulAssoc]
    · apply hmul_cancel_le _ _ ((n + 1) * (n + 1)) hpos_sq
      rw [he2n2, natMulSwapMid ((n + 1) * (n + 1)) (4 * (n + 1) + 1) (C1 * C1)]
      rw [hsq, hp4_step]
      have hpoly : 16 * (4 * n + 1) * ((n + 1) * (n + 1))
          ≤ 4 * (4 * (n + 1) + 1) * ((2 * n + 1) * (2 * n + 1)) := by
        have h1 : 16 * (4 * n + 1) * ((n + 1) * (n + 1))
            = 4 * (16 * (n * n * n) + 36 * (n * n) + 24 * n + 4) := by
          have e2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
            rw [natSq_add n 1, Nat.mul_one, Nat.mul_one, Nat.add_right_comm (n * n) 1 (2 * n)]
          rw [e2, show (16 : Nat) = 4 * 4 from rfl, natMulAssoc 4 4, natMulAssoc 4]
          congr 1
          rw [Nat.mul_add 4, Nat.mul_one, ← natMulAssoc 4 4,
              natAddMul,
              Nat.mul_add (4 * 4 * n), Nat.mul_add (4 * 4 * n),
              Nat.mul_add 4, Nat.mul_add 4,
              Nat.mul_one, Nat.mul_one,
              show (16 * n) * (n * n) = 16 * (n * n * n) from by rw [natMulAssoc 16 n, natMulAssoc n n n],
              show (16 * n) * (2 * n) = 32 * (n * n) from by rw [natMulAssoc 16 n, natMulSwapMid n 2 n, ← natMulAssoc 16 2],
              show 4 * (2 * n) = 8 * n from by rw [← natMulAssoc]]
          have he : 16 * (n * n * n) + 32 * (n * n) + 16 * n + (4 * (n * n) + 8 * n + 4)
              = 16 * (n * n * n) + 36 * (n * n) + 24 * n + 4 := by
            let env : Nat → Nat := fun
              | 0 => 16 * (n * n * n) | 1 => 32 * (n * n) | 2 => 16 * n
              | 3 => 4 * (n * n) | 4 => 8 * n | _ => 4
            have hreg : (env 0 + env 1 + env 2) + (env 3 + env 4 + env 5)
                = env 0 + (env 1 + env 3) + (env 2 + env 4) + env 5 := by
              have hl : (env 0 + env 1 + env 2) + (env 3 + env 4 + env 5) = evalIds env [0, 1, 2, 3, 4, 5] := by
                change (env 0 + env 1 + env 2) + (env 3 + env 4 + env 5) = env 0 + (env 1 + (env 2 + (env 3 + (env 4 + (env 5 + 0)))))
                rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
              have hr : env 0 + (env 1 + env 3) + (env 2 + env 4) + env 5 = evalIds env [0, 1, 3, 2, 4, 5] := by
                change env 0 + (env 1 + env 3) + (env 2 + env 4) + env 5 = env 0 + (env 1 + (env 3 + (env 2 + (env 4 + (env 5 + 0)))))
                rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
              rw [hl, hr]; exact evalIds_eq_of_sort env _ _ rfl
            have hreg' : 16 * (n * n * n) + 32 * (n * n) + 16 * n + (4 * (n * n) + 8 * n + 4)
                = 16 * (n * n * n) + (32 * (n * n) + 4 * (n * n)) + (16 * n + 8 * n) + 4 := hreg
            rw [hreg', show 32 * (n * n) + 4 * (n * n) = 36 * (n * n) from by rw [← natAddMul],
                show 16 * n + 8 * n = 24 * n from by rw [← natAddMul]]
          exact he
        have h2 : 4 * (4 * (n + 1) + 1) * ((2 * n + 1) * (2 * n + 1))
            = 4 * (16 * (n * n * n) + 36 * (n * n) + 24 * n + 5) := by
          have e1 : 4 * (n + 1) + 1 = 4 * n + 5 := by rw [Nat.mul_add, Nat.mul_one]
          have e2 : (2 * n + 1) * (2 * n + 1) = 4 * (n * n) + 4 * n + 1 := by
            rw [natSq_add (2 * n) 1, Nat.mul_one, Nat.mul_one,
                show (2 * n) * (2 * n) = 4 * (n * n) from by rw [natMulAssoc 2 n, natMulSwapMid n 2 n, ← natMulAssoc 2 2],
                ← natMulAssoc 2 2 n, Nat.add_right_comm (4 * (n * n)) 1 (4 * n)]
          rw [e1, e2, natMulAssoc 4]; congr 1
          rw [natAddMul, Nat.mul_add (4 * n), Nat.mul_add (4 * n), Nat.mul_add 5, Nat.mul_add 5,
              Nat.mul_one, Nat.mul_one,
              show (4 * n) * (4 * (n * n)) = 16 * (n * n * n) from by rw [natMulAssoc 4 n, natMulSwapMid n 4, ← natMulAssoc 4 4, natMulAssoc n n n],
              show (4 * n) * (4 * n) = 16 * (n * n) from by rw [natMulAssoc 4 n, natMulSwapMid n 4, ← natMulAssoc 4 4],
              show 5 * (4 * (n * n)) = 20 * (n * n) from by rw [← natMulAssoc],
              show 5 * (4 * n) = 20 * n from by rw [← natMulAssoc]]
          have he : 16 * (n * n * n) + 16 * (n * n) + 4 * n + (20 * (n * n) + 20 * n + 5)
              = 16 * (n * n * n) + 36 * (n * n) + 24 * n + 5 := by
            let env : Nat → Nat := fun
              | 0 => 16 * (n * n * n) | 1 => 16 * (n * n) | 2 => 4 * n
              | 3 => 20 * (n * n) | 4 => 20 * n | _ => 5
            have hreg : (env 0 + env 1 + env 2) + (env 3 + env 4 + env 5)
                = env 0 + (env 1 + env 3) + (env 2 + env 4) + env 5 := by
              have hl : (env 0 + env 1 + env 2) + (env 3 + env 4 + env 5) = evalIds env [0, 1, 2, 3, 4, 5] := by
                change (env 0 + env 1 + env 2) + (env 3 + env 4 + env 5) = env 0 + (env 1 + (env 2 + (env 3 + (env 4 + (env 5 + 0)))))
                rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
              have hr : env 0 + (env 1 + env 3) + (env 2 + env 4) + env 5 = evalIds env [0, 1, 3, 2, 4, 5] := by
                change env 0 + (env 1 + env 3) + (env 2 + env 4) + env 5 = env 0 + (env 1 + (env 3 + (env 2 + (env 4 + (env 5 + 0)))))
                rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
              rw [hl, hr]; exact evalIds_eq_of_sort env _ _ rfl
            have hreg' : 16 * (n * n * n) + 16 * (n * n) + 4 * n + (20 * (n * n) + 20 * n + 5)
                = 16 * (n * n * n) + (16 * (n * n) + 20 * (n * n)) + (4 * n + 20 * n) + 5 := hreg
            rw [hreg', show 16 * (n * n) + 20 * (n * n) = 36 * (n * n) from by rw [← natAddMul],
                show 4 * n + 20 * n = 24 * n from by rw [← natAddMul]]
          exact he
        rw [h1, h2]
        exact Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide : 4 ≤ 5) _)
      calc ((n + 1) * (n + 1)) * (16 * pow4 (2 * n))
          = 16 * ((n + 1) * (n + 1)) * pow4 (2 * n) := by
              rw [← natMulAssoc, Nat.mul_comm ((n + 1) * (n + 1)) 16]
        _ ≤ (16 * ((n + 1) * (n + 1))) * ((4 * n + 1) * (C * C)) :=
              Nat.mul_le_mul_left _ ih.2
        _ = (16 * (4 * n + 1) * ((n + 1) * (n + 1))) * (C * C) := by
              rw [← natMulAssoc (16 * ((n + 1) * (n + 1))) (4 * n + 1) (C * C),
                  natMulRightComm 16 ((n + 1) * (n + 1)) (4 * n + 1)]
        _ ≤ (4 * (4 * (n + 1) + 1) * ((2 * n + 1) * (2 * n + 1))) * (C * C) :=
              Nat.mul_le_mul_right _ hpoly
        _ = (4 * (n + 1) + 1) * (4 * ((2 * n + 1) * (2 * n + 1)) * (C * C)) := by
              rw [Nat.mul_comm 4 (4 * (n + 1) + 1), natMulAssoc (4 * (n + 1) + 1), natMulAssoc (4 * (n + 1) + 1)]

/-! ### Section 10: Thorp `2^{r+1}`-Card Deck Orbit Count & Deck-Level Involution -/

def fixedCount : List Bool → Nat
  | [] => 0
  | true :: cs => fixedCount cs
  | false :: cs => fixedCount cs + 2

def swapCount : List Bool → Nat
  | [] => 0
  | true :: cs => swapCount cs + 1
  | false :: cs => swapCount cs

def orbitCount (cs : List Bool) : Nat := fixedCount cs + swapCount cs

def interleave : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys =>
    match ys with
    | [] => []
    | y :: ys' => x :: y :: interleave xs ys'

def deinterleaveEven : List Nat → List Nat
  | [] => []
  | x :: rest =>
    match rest with
    | [] => []
    | _ :: rest' => x :: deinterleaveEven rest'

def deinterleaveOdd : List Nat → List Nat
  | [] => []
  | _ :: rest =>
    match rest with
    | [] => []
    | y :: rest' => y :: deinterleaveOdd rest'

def thorpApplyPairs : List Bool → List Nat → List Nat → List Nat
  | [], _, _ => []
  | c :: cs, xs, ys =>
    match xs with
    | [] => []
    | x :: xs' =>
      match ys with
      | [] => []
      | y :: ys' =>
        match c with
        | true => y :: x :: thorpApplyPairs cs xs' ys'
        | false => x :: y :: thorpApplyPairs cs xs' ys'

theorem thorp_burnside_partition : ∀ cs : List Bool,
    fixedCount cs + 2 * swapCount cs = 2 * cs.length := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | true =>
      change fixedCount cs + 2 * (swapCount cs + 1) = 2 * (cs.length + 1)
      rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ih]
    | false =>
      change (fixedCount cs + 2) + 2 * swapCount cs = 2 * (cs.length + 1)
      rw [Nat.mul_add, Nat.add_right_comm (fixedCount cs) 2 (2 * swapCount cs), ih]

theorem thorp_deck_roundtrip : ∀ (cs : List Bool) (xs ys : List Nat),
    cs.length = xs.length → cs.length = ys.length →
    thorpApplyPairs cs (deinterleaveEven (thorpApplyPairs cs xs ys)) (deinterleaveOdd (thorpApplyPairs cs xs ys))
      = interleave xs ys := by
  intro cs
  induction cs with
  | nil =>
    intro xs ys h1 h2
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => exact nomatch h2
    | cons _ _ => exact nomatch h1
  | cons c cs ih =>
    intro xs ys h1 h2
    cases xs with
    | nil => exact nomatch h1
    | cons x xs' =>
      cases ys with
      | nil => exact nomatch h2
      | cons y ys' =>
        have h1' : cs.length = xs'.length := Nat.succ.inj h1
        have h2' : cs.length = ys'.length := Nat.succ.inj h2
        cases c with
        | true =>
          change x :: y :: thorpApplyPairs cs (deinterleaveEven (thorpApplyPairs cs xs' ys')) (deinterleaveOdd (thorpApplyPairs cs xs' ys'))
               = x :: y :: interleave xs' ys'
          rw [ih xs' ys' h1' h2']
        | false =>
          change x :: y :: thorpApplyPairs cs (deinterleaveEven (thorpApplyPairs cs xs' ys')) (deinterleaveOdd (thorpApplyPairs cs xs' ys'))
               = x :: y :: interleave xs' ys'
          rw [ih xs' ys' h1' h2']

/-- Theorem 10 (Thorp deck orbit-count Burnside identity & deck-level round-trip involution):
    1. `fixedCount cs + 2 * swapCount cs = 2 * cs.length`;
    2. `orbitCount cs + swapCount cs = 2 * cs.length` and `cs.length ≤ orbitCount cs ≤ 2 * cs.length`;
    3. Applying `thorpApplyPairs cs` twice via even/odd deinterleaving exactly restores `interleave xs ys`.
    (One-round permutation structure only; multi-round total-variation mixing is out of scope.) -/
theorem thorp_2powr_deck_orbit_count_identity :
    (∀ cs : List Bool, fixedCount cs + 2 * swapCount cs = 2 * cs.length)
    ∧ (∀ cs : List Bool, orbitCount cs + swapCount cs = 2 * cs.length)
    ∧ (∀ cs : List Bool, cs.length ≤ orbitCount cs ∧ orbitCount cs ≤ 2 * cs.length)
    ∧ (∀ (cs : List Bool) (xs ys : List Nat),
        cs.length = xs.length → cs.length = ys.length →
        thorpApplyPairs cs (deinterleaveEven (thorpApplyPairs cs xs ys)) (deinterleaveOdd (thorpApplyPairs cs xs ys))
          = interleave xs ys) := by
  have horb_eq : ∀ cs : List Bool, orbitCount cs + swapCount cs = 2 * cs.length := fun cs => by
    unfold orbitCount
    rw [Nat.add_assoc, ← show 2 * swapCount cs = swapCount cs + swapCount cs from by rw [Nat.succ_mul 1, Nat.one_mul]]
    exact thorp_burnside_partition cs
  have hswap_le : ∀ cs : List Bool, swapCount cs ≤ cs.length := by
    intro cs
    induction cs with
    | nil => exact Nat.le_refl 0
    | cons c cs ih =>
      cases c with
      | true => exact Nat.succ_le_succ ih
      | false => exact Nat.le_trans ih (Nat.le_succ cs.length)
  refine ⟨thorp_burnside_partition, horb_eq, fun cs => ⟨?_, ?_⟩, thorp_deck_roundtrip⟩
  · apply natLeOfAddLeLeft (c := swapCount cs)
    rw [Nat.add_comm (swapCount cs) (orbitCount cs), horb_eq cs,
        show 2 * cs.length = cs.length + cs.length from by rw [Nat.succ_mul 1, Nat.one_mul]]
    exact Nat.add_le_add_right (hswap_le cs) cs.length
  · rw [← horb_eq cs]; exact Nat.le_add_right _ _

/-! ### Section 11: Inhomogeneous `VecN` Comparison Envelope & `BudgetOp` Monotonicity -/

def vecSqNorm : List ZInt → ZInt
  | [] => zZero
  | x :: xs => zAdd (zMul x x) (vecSqNorm xs)

def vecScale (c : ZInt) : List ZInt → List ZInt
  | [] => []
  | x :: xs => zMul c x :: vecScale c xs

def iterScaleSeq : List ZInt → List ZInt → List ZInt
  | [], v => v
  | c :: cs, v => iterScaleSeq cs (vecScale c v)

def prodSq : List ZInt → ZInt
  | [] => zOne
  | c :: cs => zMul (zMul c c) (prodSq cs)

def listPairLeSq : List ZInt → List ZInt → Prop
  | [], ys =>
    match ys with
    | [] => True
    | _ :: _ => False
  | c :: cs, ys =>
    match ys with
    | [] => False
    | d :: ds => zNonneg (zSub (zMul d d) (zMul c c)) ∧ listPairLeSq cs ds

theorem vecSqNorm_nonneg : ∀ v : List ZInt, zNonneg (vecSqNorm v)
  | [] => Nat.le_refl 0
  | x :: xs => zNonneg_add (zSq_nonneg x) (vecSqNorm_nonneg xs)

theorem vecSqNorm_scale (c : ZInt) : ∀ v : List ZInt,
    zEq (vecSqNorm (vecScale c v)) (zMul (zMul c c) (vecSqNorm v))
  | [] => by change zEq zZero (zMul (zMul c c) zZero); rw [zMul_zero_r]; exact zEq_refl _
  | x :: xs => by
    change zEq (zAdd (zMul (zMul c x) (zMul c x)) (vecSqNorm (vecScale c xs)))
               (zMul (zMul c c) (zAdd (zMul x x) (vecSqNorm xs)))
    rw [zMul_add_r]
    have hhead : zMul (zMul c x) (zMul c x) = zMul (zMul c c) (zMul x x) := by
      rw [zMul_assoc c x, ← zMul_assoc x c x, zMul_comm x c, zMul_assoc c x x, ← zMul_assoc c c]
    rw [hhead]
    exact zEq_add_r (vecSqNorm_scale c xs)

theorem vecSqNorm_iterScaleSeq : ∀ (cs : List ZInt) (v : List ZInt),
    zEq (vecSqNorm (iterScaleSeq cs v)) (zMul (prodSq cs) (vecSqNorm v))
  | [], v => by change zEq (vecSqNorm v) (zMul zOne (vecSqNorm v)); rw [zMul_one_l]; exact zEq_refl _
  | c :: cs, v => by
    change zEq (vecSqNorm (iterScaleSeq cs (vecScale c v)))
               (zMul (zMul (zMul c c) (prodSq cs)) (vecSqNorm v))
    have ih := vecSqNorm_iterScaleSeq cs (vecScale c v)
    have hst := zEq_mul_left (prodSq cs) (vecSqNorm_scale c v)
    have hrhs : zMul (prodSq cs) (zMul (zMul c c) (vecSqNorm v))
              = zMul (zMul (zMul c c) (prodSq cs)) (vecSqNorm v) := by
      rw [← zMul_assoc, zMul_comm (prodSq cs) (zMul c c)]
    rw [hrhs] at hst
    exact zEq_trans ih hst

theorem prodSq_nonneg : ∀ cs : List ZInt, zNonneg (prodSq cs)
  | [] => Nat.zero_le 1
  | c :: cs => zNonneg_mul (zSq_nonneg c) (prodSq_nonneg cs)

theorem prodSq_le : ∀ (cs ds : List ZInt), listPairLeSq cs ds →
    zNonneg (zSub (prodSq ds) (prodSq cs)) := by
  intro cs
  induction cs with
  | nil =>
    intro ds h
    cases ds with
    | nil => exact Nat.le_refl 1
    | cons _ _ => exact False.elim h
  | cons c cs ih =>
    intro ds h
    cases ds with
    | nil => exact False.elim h
    | cons d ds' =>
      rcases h with ⟨hcd, hrest⟩
      have hih := ih ds' hrest
      have hsum := zNonneg_add (zNonneg_mul hcd (prodSq_nonneg cs))
                               (zNonneg_mul (zSq_nonneg d) hih)
      have heq : zEq (zAdd (zMul (zSub (zMul d d) (zMul c c)) (prodSq cs))
                           (zMul (zMul d d) (zSub (prodSq ds') (prodSq cs))))
                     (zSub (zMul (zMul d d) (prodSq ds')) (zMul (zMul c c) (prodSq cs))) := by
        unfold zSub
        rw [zMul_add_l, zMul_add_r, zMul_neg_l, zMul_neg_r,
            zAdd_comm (zMul (zMul d d) (prodSq cs)) (zNeg (zMul (zMul c c) (prodSq cs))),
            zAdd_comm (zMul (zMul d d) (prodSq ds')) (zNeg (zMul (zMul d d) (prodSq cs)))]
        have hc := zEq_cancel_add_mid (zNeg (zMul (zMul c c) (prodSq cs)))
                    (zMul (zMul d d) (prodSq cs)) (zMul (zMul d d) (prodSq ds'))
        rw [zAdd_comm (zNeg (zMul (zMul c c) (prodSq cs))) (zMul (zMul d d) (prodSq ds'))] at hc
        exact hc
      exact zNonneg_of_eq heq hsum

inductive BudgetOp
  | spend (k : Nat)
  | refund (k : Nat)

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

theorem runBudget_append (st : Nat × Nat × Nat) : ∀ (ops1 ops2 : List BudgetOp),
    runBudget st (ops1 ++ ops2) = runBudget (runBudget st ops1) ops2
  | [], _ => rfl
  | op :: ops1, ops2 => runBudget_append (stepBudget st op) ops1 ops2

theorem stepBudget_mono (st : Nat × Nat × Nat) (op : BudgetOp) :
    st.2.1 ≤ (stepBudget st op).2.1 ∧ st.2.2 ≤ (stepBudget st op).2.2 := by
  cases op with
  | spend k =>
    unfold stepBudget
    change st.2.1 ≤ (match natLeB k st.1 with | true => (st.1 - k, st.2.1 + k, st.2.2) | false => st).2.1
         ∧ st.2.2 ≤ (match natLeB k st.1 with | true => (st.1 - k, st.2.1 + k, st.2.2) | false => st).2.2
    cases natLeB k st.1 with
    | false => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | true => exact ⟨Nat.le_add_right _ k, Nat.le_refl _⟩
  | refund k => exact ⟨Nat.le_refl _, Nat.le_add_right _ k⟩

theorem runBudget_mono : ∀ (st : Nat × Nat × Nat) (ops : List BudgetOp),
    st.2.1 ≤ (runBudget st ops).2.1 ∧ st.2.2 ≤ (runBudget st ops).2.2
  | _, [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | st, op :: ops =>
    let hm := stepBudget_mono st op
    let hih := runBudget_mono (stepBudget st op) ops
    ⟨Nat.le_trans hm.1 hih.1, Nat.le_trans hm.2 hih.2⟩

/-- Theorem 11 (Inhomogeneous `VecN` comparison envelope & `BudgetOp` append/monotonicity):
    Note: this is a comparison envelope (`c_i² ≤ d_i²`), a contraction only when each `d_i² ≤ 1`.
    1. Exact norm identity `‖iterScaleSeq cs v‖² = (∏ c_i²) · ‖v‖²`;
    2. Comparison envelope `‖iterScaleSeq cs v‖² ≤ (∏ d_i²) · ‖v‖²`;
    3. `runBudget` obeys trace append composition and monotone non-decreasing `spent` and `refunded`. -/
theorem vec_n_lyapunov_inhom_seq_and_budget_mono :
    (∀ (cs v : List ZInt),
      zEq (vecSqNorm (iterScaleSeq cs v)) (zMul (prodSq cs) (vecSqNorm v)))
    ∧ (∀ (cs ds v : List ZInt), listPairLeSq cs ds →
        zNonneg (zSub (zMul (prodSq ds) (vecSqNorm v)) (vecSqNorm (iterScaleSeq cs v))))
    ∧ (∀ (st : Nat × Nat × Nat) (ops1 ops2 : List BudgetOp),
        runBudget st (ops1 ++ ops2) = runBudget (runBudget st ops1) ops2)
    ∧ (∀ (st : Nat × Nat × Nat) (ops : List BudgetOp),
        st.2.1 ≤ (runBudget st ops).2.1 ∧ st.2.2 ≤ (runBudget st ops).2.2) := by
  refine ⟨vecSqNorm_iterScaleSeq, ?_, runBudget_append, runBudget_mono⟩
  intro cs ds v hle
  have hgap := zNonneg_mul (prodSq_le cs ds hle) (vecSqNorm_nonneg v)
  have hdist : zEq (zMul (zSub (prodSq ds) (prodSq cs)) (vecSqNorm v))
                   (zSub (zMul (prodSq ds) (vecSqNorm v)) (zMul (prodSq cs) (vecSqNorm v))) := by
    unfold zSub; rw [zMul_add_l, zMul_neg_l]; exact zEq_refl _
  exact zNonneg_sub_of_le (vecSqNorm_iterScaleSeq cs v) (zNonneg_of_eq hdist hgap)

/-! ### Section 12: Constructive `Z[√3]` Mercedes-Benz Welch ETF (`N = 3, d = 2`) -/

structure ZSqrt3 where
  a : ZInt
  b : ZInt

def s3Zero : ZSqrt3 := ⟨zZero, zZero⟩
def s3One : ZSqrt3 := ⟨zOne, zZero⟩
def s3Two : ZSqrt3 := ⟨zTwo, zZero⟩
def s3NegOne : ZSqrt3 := ⟨zNegOne, zZero⟩
def s3NegTwo : ZSqrt3 := ⟨zNeg zTwo, zZero⟩
def s3Four : ZSqrt3 := ⟨zOfNat 4, zZero⟩
def s3Six : ZSqrt3 := ⟨zSix, zZero⟩
def s3Sqrt3 : ZSqrt3 := ⟨zZero, zOne⟩
def s3NegSqrt3 : ZSqrt3 := ⟨zZero, zNegOne⟩
def s3OfNat (k : Nat) : ZSqrt3 := ⟨zOfNat k, zZero⟩
def s3Add (x y : ZSqrt3) : ZSqrt3 := ⟨zAdd x.a y.a, zAdd x.b y.b⟩
def s3Neg (x : ZSqrt3) : ZSqrt3 := ⟨zNeg x.a, zNeg x.b⟩
def s3Mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨zAdd (zMul x.a y.a) (zMul zThree (zMul x.b y.b)), zAdd (zMul x.a y.b) (zMul x.b y.a)⟩
def s3Eq (x y : ZSqrt3) : Prop := zEq x.a y.a ∧ zEq x.b y.b

def dot2S3 (u v : ZSqrt3 × ZSqrt3) : ZSqrt3 :=
  s3Add (s3Mul u.1 v.1) (s3Mul u.2 v.2)

def mercV (i : Nat) : ZSqrt3 × ZSqrt3 :=
  match i with
  | 0 => (s3Two, s3Zero)
  | 1 => (s3NegOne, s3Sqrt3)
  | _ => (s3NegOne, s3NegSqrt3)

def mercRow (i : Nat) : ZSqrt3 :=
  s3Add (s3Add (s3Mul (dot2S3 (mercV i) (mercV 0)) (dot2S3 (mercV i) (mercV 0)))
               (s3Mul (dot2S3 (mercV i) (mercV 1)) (dot2S3 (mercV i) (mercV 1))))
        (s3Mul (dot2S3 (mercV i) (mercV 2)) (dot2S3 (mercV i) (mercV 2)))

def mercGramSq : ZSqrt3 := s3Add (s3Add (mercRow 0) (mercRow 1)) (mercRow 2)

theorem s3Add_comm (x y : ZSqrt3) : s3Add x y = s3Add y x := by
  cases x with | mk xa xb => cases y with | mk ya yb =>
    unfold s3Add; dsimp only; rw [zAdd_comm xa ya, zAdd_comm xb yb]

theorem s3Sq_neg (x : ZSqrt3) : s3Mul (s3Neg x) (s3Neg x) = s3Mul x x := by
  cases x with | mk a b =>
    have hsq : ∀ p q : ZInt, zMul (zNeg p) (zNeg q) = zMul p q := fun p q => by
      rw [zMul_neg_l, zMul_neg_r, zNeg_neg]
    unfold s3Mul s3Neg; dsimp only
    rw [hsq, hsq, hsq, hsq]

theorem z4Swap (p q r t : ZInt) : zAdd (zAdd p q) (zAdd r t) = zAdd (zAdd p r) (zAdd q t) := by
  rw [zAdd_assoc p q (zAdd r t), ← zAdd_assoc q r t, zAdd_comm q r, zAdd_assoc r q t, ← zAdd_assoc]

theorem s3Parallelogram (u v : ZSqrt3) :
    s3Eq (s3Add (s3Mul (s3Add u v) (s3Add u v)) (s3Mul (s3Add u (s3Neg v)) (s3Add u (s3Neg v))))
         (s3Add (s3Add (s3Mul u u) (s3Mul u u)) (s3Add (s3Mul v v) (s3Mul v v))) := by
  have h1 : ∀ a b c d : ZInt,
      zEq (zAdd (zAdd (zMul (zAdd a c) (zAdd a c)) (zMul zThree (zMul (zAdd b d) (zAdd b d))))
                (zAdd (zMul (zAdd a (zNeg c)) (zAdd a (zNeg c))) (zMul zThree (zMul (zAdd b (zNeg d)) (zAdd b (zNeg d))))))
          (zAdd (zAdd (zAdd (zMul a a) (zMul zThree (zMul b b)))
                      (zAdd (zMul a a) (zMul zThree (zMul b b))))
                (zAdd (zAdd (zMul c c) (zMul zThree (zMul d d)))
                      (zAdd (zMul c c) (zMul zThree (zMul d d))))) := by
    intro a b c d
    rw [z4Swap, ← zMul_add_r, z4Swap (zMul a a) _ (zMul a a) _, z4Swap (zMul c c) _ (zMul c c) _,
        ← zMul_add_r zThree (zMul b b) (zMul b b), ← zMul_add_r zThree (zMul d d) (zMul d d),
        z4Swap (zAdd (zMul a a) (zMul a a)) _ (zAdd (zMul c c) (zMul c c)) _,
        ← zMul_add_r zThree (zAdd (zMul b b) (zMul b b)) (zAdd (zMul d d) (zMul d d))]
    exact zEq_add (zParallelogram a c) (zEq_mul_left zThree (zParallelogram b d))
  have h2 : ∀ a b c d : ZInt,
      zEq (zAdd (zAdd (zMul (zAdd a c) (zAdd b d)) (zMul (zAdd b d) (zAdd a c)))
                (zAdd (zMul (zAdd a (zNeg c)) (zAdd b (zNeg d))) (zMul (zAdd b (zNeg d)) (zAdd a (zNeg c)))))
          (zAdd (zAdd (zAdd (zMul a b) (zMul b a)) (zAdd (zMul a b) (zMul b a)))
                (zAdd (zAdd (zMul c d) (zMul d c)) (zAdd (zMul c d) (zMul d c)))) := by
    intro a b c d
    have hcross : ∀ p q r t : ZInt,
        zEq (zAdd (zMul (zAdd p r) (zAdd q t)) (zMul (zAdd p (zNeg r)) (zAdd q (zNeg t))))
            (zAdd (zAdd (zMul p q) (zMul p q)) (zAdd (zMul r t) (zMul r t))) := fun p q r t => by
      rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_add_l, zMul_add_r, zMul_add_r,
          zMul_neg_r, zMul_neg_l, zMul_neg_l, zMul_neg_r, zNeg_neg]
      unfold zEq zAdd zNeg; dsimp only
      let env : Nat → Nat := fun
        | 0 => (zMul p q).p | 1 => (zMul p q).n | 2 => (zMul p t).p | 3 => (zMul p t).n
        | 4 => (zMul r q).p | 5 => (zMul r q).n | 6 => (zMul r t).p | _ => (zMul r t).n
      have hl : ((env 0 + env 2) + (env 4 + env 6)) + ((env 0 + env 3) + (env 5 + env 6))
              + ((env 1 + env 1) + (env 7 + env 7))
          = evalIds env [0, 2, 4, 6, 0, 3, 5, 6, 1, 1, 7, 7] := by
        change ((env 0 + env 2) + (env 4 + env 6)) + ((env 0 + env 3) + (env 5 + env 6))
             + ((env 1 + env 1) + (env 7 + env 7))
          = env 0 + (env 2 + (env 4 + (env 6 + (env 0 + (env 3 + (env 5 + (env 6 + (env 1 + (env 1 + (env 7 + (env 7 + 0)))))))))))
        rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
      have hr : ((env 0 + env 0) + (env 6 + env 6))
              + (((env 1 + env 3) + (env 5 + env 7)) + ((env 1 + env 2) + (env 4 + env 7)))
          = evalIds env [0, 0, 6, 6, 1, 3, 5, 7, 1, 2, 4, 7] := by
        change ((env 0 + env 0) + (env 6 + env 6))
             + (((env 1 + env 3) + (env 5 + env 7)) + ((env 1 + env 2) + (env 4 + env 7)))
          = env 0 + (env 0 + (env 6 + (env 6 + (env 1 + (env 3 + (env 5 + (env 7 + (env 1 + (env 2 + (env 4 + (env 7 + 0)))))))))))
        rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
      exact (by rw [hl, hr]; exact evalIds_eq_of_sort env _ _ rfl :
        ((env 0 + env 2) + (env 4 + env 6)) + ((env 0 + env 3) + (env 5 + env 6))
        + ((env 1 + env 1) + (env 7 + env 7))
        = ((env 0 + env 0) + (env 6 + env 6))
        + (((env 1 + env 3) + (env 5 + env 7)) + ((env 1 + env 2) + (env 4 + env 7))))
    rw [z4Swap,
        z4Swap (zMul a b) (zMul b a) (zMul a b) (zMul b a),
        z4Swap (zMul c d) (zMul d c) (zMul c d) (zMul d c),
        z4Swap (zAdd (zMul a b) (zMul a b)) (zAdd (zMul b a) (zMul b a))
               (zAdd (zMul c d) (zMul c d)) (zAdd (zMul d c) (zMul d c))]
    exact zEq_add (hcross a b c d) (hcross b a d c)
  exact ⟨h1 u.a u.b v.a v.b, h2 u.a u.b v.a v.b⟩

/-- Theorem 12 (Constructive `Z[√3]` Mercedes-Benz Welch ETF, `N = 3, d = 2`):
    For `v₀ = (2, 0)`, `v₁ = (-1, √3)`, `v₂ = (-1, -√3)` over zero-`Quot` `ZSqrt3`:
    1. All 3 norms satisfy `⟨v_i, v_i⟩ = 4`;
    2. All 3 unordered distinct pairs satisfy `⟨v_i, v_j⟩ = -2`;
    3. Exact frame-tied Welch equality `2 · mercGramSq = 9 · ⟨v₀, v₀⟩²` (`144 = 144`)
       and off-diagonal bound `4 · ⟨v₀, v₁⟩² = 1 · ⟨v₀, v₀⟩²` (`16 = 16`);
    4. Universal **Parseval tight-frame identity** `∑_{i=0}^2 ⟨v_i, x⟩² = 6 · (x₀² + x₁²)`
       over ALL `x = (x₀, x₁) : ZSqrt3 × ZSqrt3`. -/
theorem welch_mercedes_zsqrt3_exact_tight_frame :
    (s3Eq (dot2S3 (mercV 0) (mercV 0)) s3Four
      ∧ s3Eq (dot2S3 (mercV 1) (mercV 1)) s3Four
      ∧ s3Eq (dot2S3 (mercV 2) (mercV 2)) s3Four)
    ∧ (s3Eq (dot2S3 (mercV 0) (mercV 1)) s3NegTwo
      ∧ s3Eq (dot2S3 (mercV 0) (mercV 2)) s3NegTwo
      ∧ s3Eq (dot2S3 (mercV 1) (mercV 2)) s3NegTwo)
    ∧ (s3Eq (s3Mul s3Two mercGramSq)
            (s3Mul (s3OfNat 9) (s3Mul (dot2S3 (mercV 0) (mercV 0)) (dot2S3 (mercV 0) (mercV 0))))
      ∧ s3Eq (s3Mul s3Four (s3Mul (dot2S3 (mercV 0) (mercV 1)) (dot2S3 (mercV 0) (mercV 1))))
             (s3Mul (dot2S3 (mercV 0) (mercV 0)) (dot2S3 (mercV 0) (mercV 0))))
    ∧ (∀ x0 x1 : ZSqrt3,
        let x := (x0, x1)
        s3Eq (s3Add (s3Add (s3Mul (dot2S3 (mercV 0) x) (dot2S3 (mercV 0) x))
                           (s3Mul (dot2S3 (mercV 1) x) (dot2S3 (mercV 1) x)))
                    (s3Mul (dot2S3 (mercV 2) x) (dot2S3 (mercV 2) x)))
             (s3Mul s3Six (dot2S3 x x))) := by
  refine ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
          ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
  intro x0 x1
  dsimp only
  have hsq_eq : ∀ u v : ZSqrt3, s3Eq u v → s3Eq (s3Mul u u) (s3Mul v v) := fun u v h => by
    unfold s3Eq at h ⊢; unfold s3Mul; dsimp only
    exact ⟨zEq_add (zEq_mul h.1 h.1) (zEq_mul_left zThree (zEq_mul h.2 h.2)),
           zEq_add (zEq_mul h.1 h.2) (zEq_mul h.2 h.1)⟩
  have hadd_eq : ∀ a b c d : ZSqrt3, s3Eq a b → s3Eq c d → s3Eq (s3Add a c) (s3Add b d) :=
    fun _ _ _ _ h1 h2 => ⟨zEq_add h1.1 h2.1, zEq_add h1.2 h2.2⟩
  have htrans : ∀ a b c : ZSqrt3, s3Eq a b → s3Eq b c → s3Eq a c :=
    fun _ _ _ h1 h2 => ⟨zEq_trans h1.1 h2.1, zEq_trans h1.2 h2.2⟩
  have hs3_zero_r : ∀ t : ZSqrt3, s3Add t s3Zero = t := fun t => by
    cases t; unfold s3Add s3Zero; rw [zAdd_zero_r, zAdd_zero_r]
  have hs3_mul_two : ∀ t : ZSqrt3, s3Mul s3Two t = s3Add t t := fun t => by
    cases t with | mk a b =>
      have h2 : ∀ z : ZInt, zMul zTwo z = zAdd z z := fun z => by
        unfold zMul zTwo zAdd; dsimp only
        rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
            Nat.succ_mul 1, Nat.one_mul, Nat.succ_mul 1, Nat.one_mul]
      change ZSqrt3.mk (zAdd (zMul zTwo a) (zMul zThree (zMul zZero b)))
                       (zAdd (zMul zTwo b) (zMul zZero a))
           = ZSqrt3.mk (zAdd a a) (zAdd b b)
      rw [h2 a, h2 b, zMul_zero_l, zMul_zero_r, zMul_zero_l, zAdd_zero_r, zAdd_zero_r]
  have hneg1_mul : ∀ t : ZSqrt3, s3Mul s3NegOne t = s3Neg t := fun t => by
    cases t with | mk a b =>
      have hna : ∀ z : ZInt, zMul zNegOne z = zNeg z := fun z => by
        unfold zMul zNegOne zNeg; dsimp only
        rw [Nat.zero_mul, Nat.zero_mul, natAddZeroLeft, natAddZeroLeft, Nat.one_mul, Nat.one_mul]
      change ZSqrt3.mk (zAdd (zMul zNegOne a) (zMul zThree (zMul zZero b)))
                       (zAdd (zMul zNegOne b) (zMul zZero a))
           = ZSqrt3.mk (zNeg a) (zNeg b)
      rw [hna a, hna b, zMul_zero_l, zMul_zero_r, zMul_zero_l, zAdd_zero_r, zAdd_zero_r]
  have hs3_mul_zero : ∀ t : ZSqrt3, s3Mul s3Zero t = s3Zero := fun t => by
    cases t with | mk a b =>
      change ZSqrt3.mk (zAdd (zMul zZero a) (zMul zThree (zMul zZero b)))
                       (zAdd (zMul zZero b) (zMul zZero a))
           = ZSqrt3.mk zZero zZero
      rw [zMul_zero_l, zMul_zero_l, zMul_zero_r, zAdd_zero_r]
  have hd0 : s3Eq (dot2S3 (mercV 0) (x0, x1)) (s3Add x0 x0) := by
    change s3Eq (s3Add (s3Mul s3Two x0) (s3Mul s3Zero x1)) (s3Add x0 x0)
    rw [hs3_mul_two, hs3_mul_zero, hs3_zero_r]; exact ⟨rfl, rfl⟩
  have hd1 : s3Eq (dot2S3 (mercV 1) (x0, x1)) (s3Add (s3Neg x0) (s3Mul s3Sqrt3 x1)) := by
    change s3Eq (s3Add (s3Mul s3NegOne x0) (s3Mul s3Sqrt3 x1)) _
    rw [hneg1_mul]; exact ⟨rfl, rfl⟩
  have hd2 : s3Eq (dot2S3 (mercV 2) (x0, x1)) (s3Add (s3Neg x0) (s3Neg (s3Mul s3Sqrt3 x1))) := by
    change s3Eq (s3Add (s3Mul s3NegOne x0) (s3Mul (s3Neg s3Sqrt3) x1)) _
    rw [hneg1_mul]
    have hns : s3Mul (s3Neg s3Sqrt3) x1 = s3Neg (s3Mul s3Sqrt3 x1) := by
      unfold s3Mul s3Neg; dsimp only
      rw [zMul_neg_l, zMul_neg_l, zMul_neg_l, zMul_neg_l, zMul_neg_r, zNeg_add, zNeg_add]
    rw [hns]; exact ⟨rfl, rfl⟩
  have h12 : s3Eq (s3Add (s3Mul (dot2S3 (mercV 1) (x0, x1)) (dot2S3 (mercV 1) (x0, x1)))
                         (s3Mul (dot2S3 (mercV 2) (x0, x1)) (dot2S3 (mercV 2) (x0, x1))))
                  (s3Add (s3Add (s3Mul x0 x0) (s3Mul x0 x0))
                         (s3Add (s3Mul (s3Mul s3Sqrt3 x1) (s3Mul s3Sqrt3 x1))
                                (s3Mul (s3Mul s3Sqrt3 x1) (s3Mul s3Sqrt3 x1)))) := by
    have ha := hadd_eq _ _ _ _ (hsq_eq _ _ hd1) (hsq_eq _ _ hd2)
    have hp := s3Parallelogram (s3Neg x0) (s3Mul s3Sqrt3 x1)
    rw [s3Sq_neg] at hp
    exact htrans _ _ _ ha hp
  have hsqrt3_sq : s3Eq (s3Mul (s3Mul s3Sqrt3 x1) (s3Mul s3Sqrt3 x1))
                        (s3Mul (s3OfNat 3) (s3Mul x1 x1)) := by
    cases x1 with | mk a b =>
      change s3Eq (s3Mul ⟨zAdd (zMul zZero a) (zMul zThree (zMul zOne b)),
                          zAdd (zMul zZero b) (zMul zOne a)⟩
                         ⟨zAdd (zMul zZero a) (zMul zThree (zMul zOne b)),
                          zAdd (zMul zZero b) (zMul zOne a)⟩)
                  (s3Mul ⟨zThree, zZero⟩ (s3Mul ⟨a, b⟩ ⟨a, b⟩))
      rw [zMul_zero_l, zMul_zero_l, zMul_one_l, zMul_one_l, zAdd_zero_l, zAdd_zero_l]
      unfold s3Mul; dsimp only
      rw [zMul_zero_l, zMul_zero_l, zMul_zero_r, zAdd_zero_r, zAdd_zero_r, zMul_comm a (zMul zThree b)]
      constructor
      · have hl : zAdd (zMul (zMul zThree b) (zMul zThree b)) (zMul zThree (zMul a a))
                = zAdd (zMul zThree (zMul zThree (zMul b b))) (zMul zThree (zMul a a)) := by
          congr 1; rw [zMul_assoc, ← zMul_assoc b zThree b, zMul_comm b zThree, zMul_assoc]
        rw [hl, zAdd_comm, ← zMul_add_r]; exact zEq_refl _
      · rw [zMul_assoc zThree b a, zMul_comm b a, ← zMul_add_r]; exact zEq_refl _
  have h0_sq : s3Eq (s3Mul (dot2S3 (mercV 0) (x0, x1)) (dot2S3 (mercV 0) (x0, x1)))
                    (s3Add (s3Add (s3Mul x0 x0) (s3Mul x0 x0))
                           (s3Add (s3Mul x0 x0) (s3Mul x0 x0))) := by
    have hs := hsq_eq _ _ hd0
    have hexp : s3Eq (s3Mul (s3Add x0 x0) (s3Add x0 x0))
                     (s3Add (s3Add (s3Mul x0 x0) (s3Mul x0 x0))
                            (s3Add (s3Mul x0 x0) (s3Mul x0 x0))) := by
      cases x0 with | mk a b =>
        have h2sq : ∀ p q : ZInt, zMul (zAdd p p) (zAdd q q)
            = zAdd (zAdd (zMul p q) (zMul p q)) (zAdd (zMul p q) (zMul p q)) := fun p q => by
          rw [zMul_add_l, zMul_add_r]
        unfold s3Mul s3Add; dsimp only
        constructor
        · rw [h2sq a a, h2sq b b,
              zMul_add_r zThree (zAdd (zMul b b) (zMul b b)) (zAdd (zMul b b) (zMul b b)),
              zMul_add_r zThree (zMul b b) (zMul b b),
              z4Swap (zAdd (zMul a a) (zMul a a)) (zAdd (zMul a a) (zMul a a))
                     (zAdd (zMul zThree (zMul b b)) (zMul zThree (zMul b b)))
                     (zAdd (zMul zThree (zMul b b)) (zMul zThree (zMul b b))),
              z4Swap (zMul a a) (zMul a a) (zMul zThree (zMul b b)) (zMul zThree (zMul b b))]
          exact zEq_refl _
        · rw [h2sq a b, h2sq b a,
              z4Swap (zAdd (zMul a b) (zMul a b)) (zAdd (zMul a b) (zMul a b))
                     (zAdd (zMul b a) (zMul b a)) (zAdd (zMul b a) (zMul b a)),
              z4Swap (zMul a b) (zMul a b) (zMul b a) (zMul b a)]
          exact zEq_refl _
    exact htrans _ _ _ hs hexp
  have hs6 : ∀ t : ZSqrt3, s3Eq (s3Mul s3Six t)
      (s3Add (s3Add (s3Add t t) (s3Add t t)) (s3Add t t)) := fun t => by
    cases t with | mk a b =>
      have h6 : ∀ z : ZInt, zMul zSix z = zAdd (zAdd (zAdd z z) (zAdd z z)) (zAdd z z) := fun z => by
        unfold zMul zSix zAdd; dsimp only
        rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
        have hn : ∀ m : Nat, 6 * m = (m + m) + (m + m) + (m + m) := fun m => by
          rw [Nat.succ_mul 5, Nat.succ_mul 4, Nat.succ_mul 3, Nat.succ_mul 2, Nat.succ_mul 1, Nat.one_mul]
          let e : Nat → Nat := fun _ => m
          have hl : e 0 + e 0 + e 0 + e 0 + e 0 + e 0 = evalIds e [0,0,0,0,0,0] := by
            change m+m+m+m+m+m = m+(m+(m+(m+(m+(m+0))))); rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
          have hr : (e 0 + e 0) + (e 0 + e 0) + (e 0 + e 0) = evalIds e [0,0,0,0,0,0] := by
            change (m+m)+(m+m)+(m+m) = m+(m+(m+(m+(m+(m+0))))); rw [Nat.add_zero]; repeat rw [Nat.add_assoc]
          change e 0 + e 0 + e 0 + e 0 + e 0 + e 0 = (e 0 + e 0) + (e 0 + e 0) + (e 0 + e 0)
          rw [hl, hr]
        cases z with | mk zp zn =>
          change ZInt.mk (6 * zp) (6 * zn)
               = ZInt.mk ((zp + zp) + (zp + zp) + (zp + zp)) ((zn + zn) + (zn + zn) + (zn + zn))
          rw [hn zp, hn zn]
      change s3Eq ⟨zAdd (zMul zSix a) (zMul zThree (zMul zZero b)), zAdd (zMul zSix b) (zMul zZero a)⟩ _
      rw [h6 a, h6 b, zMul_zero_l, zMul_zero_r, zMul_zero_l, zAdd_zero_r, zAdd_zero_r]
      exact ⟨rfl, rfl⟩
  have h6_3 : ∀ u : ZSqrt3, s3Eq (s3Add (s3Mul (s3OfNat 3) u) (s3Mul (s3OfNat 3) u))
                                 (s3Mul s3Six u) := fun u => by
    cases u with | mk a b =>
      have h36 : ∀ z : ZInt, zAdd (zMul zThree z) (zMul zThree z) = zMul zSix z := fun z => by
        unfold zMul zThree zSix zAdd; dsimp only
        rw [Nat.zero_mul, Nat.zero_mul,
            Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero,
            ← natAddMul 3 3 z.p, ← natAddMul 3 3 z.n]
      change s3Eq (s3Add ⟨zAdd (zMul zThree a) (zMul zThree (zMul zZero b)), zAdd (zMul zThree b) (zMul zZero a)⟩
                         ⟨zAdd (zMul zThree a) (zMul zThree (zMul zZero b)), zAdd (zMul zThree b) (zMul zZero a)⟩)
                  ⟨zAdd (zMul zSix a) (zMul zThree (zMul zZero b)), zAdd (zMul zSix b) (zMul zZero a)⟩
      rw [zMul_zero_l, zMul_zero_r, zMul_zero_l, zAdd_zero_r, zAdd_zero_r]
      change s3Eq ⟨zAdd (zMul zThree a) (zMul zThree a), zAdd (zMul zThree b) (zMul zThree b)⟩
                  ⟨zMul zSix a, zMul zSix b⟩
      rw [h36 a, h36 b]; exact ⟨rfl, rfl⟩
  have hdist6 : s3Mul s3Six (dot2S3 (x0, x1) (x0, x1))
      = s3Add (s3Mul s3Six (s3Mul x0 x0)) (s3Mul s3Six (s3Mul x1 x1)) := by
    unfold dot2S3
    cases s3Mul x0 x0 with | mk a0 b0 =>
      cases s3Mul x1 x1 with | mk a1 b1 =>
        change ZSqrt3.mk (zAdd (zMul zSix (zAdd a0 a1)) (zMul zThree (zMul zZero (zAdd b0 b1))))
                         (zAdd (zMul zSix (zAdd b0 b1)) (zMul zZero (zAdd a0 a1)))
             = ZSqrt3.mk (zAdd (zAdd (zMul zSix a0) (zMul zThree (zMul zZero b0)))
                               (zAdd (zMul zSix a1) (zMul zThree (zMul zZero b1))))
                         (zAdd (zAdd (zMul zSix b0) (zMul zZero a0))
                               (zAdd (zMul zSix b1) (zMul zZero a1)))
        rw [zMul_zero_l, zMul_zero_l, zMul_zero_l, zMul_zero_l, zMul_zero_l, zMul_zero_l,
            zMul_zero_r,
            zAdd_zero_r, zAdd_zero_r, zAdd_zero_r, zAdd_zero_r, zAdd_zero_r, zAdd_zero_r,
            zMul_add_r, zMul_add_r]
  have hreg : s3Eq (s3Add (s3Add (s3Add (s3Mul x0 x0) (s3Mul x0 x0))
                                 (s3Add (s3Mul x0 x0) (s3Mul x0 x0)))
                          (s3Add (s3Add (s3Mul x0 x0) (s3Mul x0 x0))
                                 (s3Add (s3Mul (s3OfNat 3) (s3Mul x1 x1))
                                        (s3Mul (s3OfNat 3) (s3Mul x1 x1)))))
                   (s3Mul s3Six (dot2S3 (x0, x1) (x0, x1))) := by
    rw [hdist6]
    let A := s3Mul x0 x0
    let B := s3Mul x1 x1
    have hleft : s3Add (s3Add (s3Add A A) (s3Add A A)) (s3Add (s3Add A A) (s3Add (s3Mul (s3OfNat 3) B) (s3Mul (s3OfNat 3) B)))
               = s3Add (s3Add (s3Add (s3Add A A) (s3Add A A)) (s3Add A A)) (s3Add (s3Mul (s3OfNat 3) B) (s3Mul (s3OfNat 3) B)) := by
      cases A with | mk aa ab =>
        cases B with | mk ba bb =>
          unfold s3Add; dsimp only
          rw [← zAdd_assoc (zAdd (zAdd aa aa) (zAdd aa aa)) (zAdd aa aa) _,
              ← zAdd_assoc (zAdd (zAdd ab ab) (zAdd ab ab)) (zAdd ab ab) _]
    rw [hleft]
    exact hadd_eq _ _ _ _ ⟨(hs6 A).1.symm, (hs6 A).2.symm⟩ (h6_3 B)
  have h12_norm := hadd_eq (s3Add (s3Mul x0 x0) (s3Mul x0 x0)) (s3Add (s3Mul x0 x0) (s3Mul x0 x0)) _ _
    ⟨zEq_refl _, zEq_refl _⟩ (hadd_eq _ _ _ _ hsqrt3_sq hsqrt3_sq)
  have h12' := htrans _ _ _ h12 h12_norm
  have hcomb' := hadd_eq _ _ _ _ h0_sq h12'
  have hfin := htrans _ _ _ hcomb' hreg
  have hs3_assoc : ∀ u v w : ZSqrt3, s3Add (s3Add u v) w = s3Add u (s3Add v w) := fun u v w => by
    cases u; cases v; cases w; unfold s3Add; dsimp only; rw [zAdd_assoc, zAdd_assoc]
  rw [hs3_assoc]
  exact hfin

end DAS.MathToolkit.M37
