/-!
# M32_UniversalOctAltMat3MarkovSpecAnd29RepoCore.lean

Cycle 5 (`v0.10.0`) — **14 unconditional literal zero-axiom (`[]`) Lean 4.36.0 headline theorems**
with **ZERO external imports (`Mathlib`-free)**, **ZERO `sorry`/`admit`/`native_decide`/custom axioms**.

Upgrades Cycle 4's witness/2x2/1-step results to universal/3x3/T-step AND completes **29/29 GitHub
account cross-pollination** (`HyperSSM`, `gr-qc`, `finite-simple-group-obstruction-forcing`,
`Xinghan-Project`, plus `mathpy` Family `087.md` Mahler polar volume).
-/

namespace DAS.MathToolkit.M32

/-! ## 0. Self-Contained Literal Zero-Axiom `Nat` / `Int` / `MExpr` Micro-Kernel (`[]`) -/

private theorem nat_add_zero : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_add_zero n)

private theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

private theorem nat_succ_add : ∀ m n : Nat, (m + 1) + n = (m + n) + 1
  | _, 0 => rfl
  | m, n + 1 => congrArg Nat.succ (nat_succ_add m n)

private theorem nat_add_comm : ∀ m n : Nat, m + n = n + m
  | m, 0 => (nat_zero_add m).symm ▸ nat_add_zero m
  | m, n + 1 => (congrArg Nat.succ (nat_add_comm m n)).trans (nat_succ_add n m).symm

private theorem nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

private theorem nat_mul_zero : ∀ n : Nat, n * 0 = 0
  | 0 => rfl
  | n + 1 => nat_mul_zero n

private theorem nat_zero_mul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => (nat_zero_mul n).trans rfl

private theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

private theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b, nat_add_assoc, nat_add_assoc, ← nat_add_assoc b a 1, nat_add_comm b a, nat_add_assoc a b 1]

private theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_mul_zero a).trans (nat_zero_mul a).symm
  | a, b + 1 => by rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

private theorem nat_mul_add : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_mul_add, nat_mul_comm c a, nat_mul_comm c b]

private theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    rw [nat_mul_succ, nat_mul_assoc a b c, nat_mul_succ, nat_mul_add]

private theorem nat_eq_of_beq : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem nat_le_of_ble : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, 0, _ => Nat.le_refl 0
  | 0, _ + 1, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_le_of_ble (a := a) (b := b) h)

private theorem nat_ble_of_lt : ∀ {a b : Nat}, a < b → Nat.ble b a = false
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_of_lt (a := a) (b := b) (Nat.le_of_succ_le_succ h)

private theorem nat_zero_le : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ_of_le (nat_zero_le n)

private theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, _ + 1 => Or.inl (Nat.succ_le_succ (nat_zero_le _))
  | _ + 1, 0 => Or.inr (nat_zero_le _)
  | a + 1, b + 1 =>
    match nat_lt_or_ge a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_not_lt_zero : ∀ n : Nat, ¬ (n < 0)
  | _, h => nomatch h

private theorem nat_lt_irrefl : ∀ n : Nat, ¬ (n < n)
  | 0, h => nomatch h
  | n + 1, h => nat_lt_irrefl n (Nat.le_of_succ_le_succ h)

private theorem nat_le_antisymm : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => nomatch h
  | _ + 1, 0, h, _ => nomatch h
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ (nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

private theorem nat_le_zero_eq : ∀ {a : Nat}, a ≤ 0 → a = 0
  | 0, _ => rfl
  | _ + 1, h => nomatch h

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, a ≤ b → (b - a) + a = b
  | 0, b, _ => by rw [nat_add_zero]; rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    have ih := nat_sub_add_cancel (Nat.le_of_succ_le_succ h)
    rw [Nat.succ_sub_succ b a]
    exact congrArg Nat.succ ih

private theorem nat_trichotomy (a b : Nat) : a < b ∨ a = b ∨ b < a :=
  match nat_lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr hba =>
    match nat_lt_or_ge b a with
    | Or.inl h => Or.inr (Or.inr h)
    | Or.inr hab => Or.inr (Or.inl (nat_le_antisymm hab hba))

private theorem nat_le_of_le_succ {a b : Nat} (h : a ≤ b + 1) : a ≤ b ∨ a = b + 1 :=
  match nat_trichotomy a b with
  | Or.inl hlt => Or.inl (Nat.le_trans (Nat.le_succ a) hlt)
  | Or.inr (Or.inl heq) => Or.inl (by rw [heq]; exact Nat.le_refl b)
  | Or.inr (Or.inr hgt) =>
    Or.inr (match nat_trichotomy a (b + 1) with
      | Or.inl h1 => False.elim (nat_lt_irrefl b (Nat.le_trans hgt (Nat.le_of_succ_le_succ h1)))
      | Or.inr (Or.inl he) => he
      | Or.inr (Or.inr h2) => False.elim (nat_lt_irrefl (b + 1) (Nat.le_trans h2 h)))

/-! ### Self-Contained `Int.subNatNat` Ring Micro-Kernel (`[]`) -/

private theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by change (0 - n).pred = 0; rw [nat_zero_sub n]; rfl

private theorem subNN_zero_right (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat; rw [nat_zero_sub m]; rfl

private theorem subNN_succ_succ : ∀ m n : Nat, Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n
  | m, n => by
    unfold Int.subNatNat
    have h1 : (n + 1) - (m + 1) = n - m := Nat.succ_sub_succ n m
    change (match (n + 1) - (m + 1) with | 0 => Int.ofNat ((m + 1) - (n + 1)) | k + 1 => Int.negSucc k) =
           (match n - m with | 0 => Int.ofNat (m - n) | k + 1 => Int.negSucc k)
    rw [h1]
    cases h : n - m with
    | zero =>
      dsimp only
      exact congrArg Int.ofNat (Nat.succ_sub_succ m n)
    | succ _ => rfl

private theorem subNN_zero_left : ∀ n : Nat, Int.subNatNat 0 (n + 1) = Int.negSucc n
  | _ => rfl

private theorem subNN_self : ∀ n : Nat, Int.subNatNat n n = 0
  | 0 => rfl
  | n + 1 => (subNN_succ_succ n n).trans (subNN_self n)

private theorem subNN_add_left (k m n : Nat) : Int.subNatNat (k + m) (k + n) = Int.subNatNat m n := by
  induction k with
  | zero => rw [nat_zero_add, nat_zero_add]
  | succ k ih =>
    have h1 : (k + 1) + m = (k + m) + 1 := nat_succ_add k m
    have h2 : (k + 1) + n = (k + n) + 1 := nat_succ_add k n
    rw [h1, h2, subNN_succ_succ, ih]

private theorem subNN_add_right (k m n : Nat) : Int.subNatNat (m + k) (n + k) = Int.subNatNat m n := by
  rw [nat_add_comm m k, nat_add_comm n k, subNN_add_left]

private theorem subNN_cancel_right (m k : Nat) : Int.subNatNat (m + k) k = Int.ofNat m := by
  rw [nat_add_comm m k]
  have h := subNN_add_left k m 0
  rw [nat_add_zero] at h
  rw [h, subNN_zero_right]

private theorem subNN_cancel_left (m k : Nat) : Int.subNatNat k (m + k) = -(Int.ofNat m) := by
  cases m with
  | zero => rw [nat_zero_add, subNN_self]; rfl
  | succ j =>
    rw [nat_add_comm (j + 1) k]
    have h := subNN_add_left k 0 (j + 1)
    rw [nat_add_zero] at h
    rw [h, subNN_zero_left]; rfl

private theorem subNN_neg : ∀ m n : Nat, -(Int.subNatNat m n) = Int.subNatNat n m
  | 0, 0 => rfl
  | k + 1, 0 => by rw [subNN_zero_right (k + 1)]; rfl
  | 0, k + 1 => by rw [subNN_zero_right (k + 1)]; rfl
  | m + 1, n + 1 => by
    rw [subNN_succ_succ, subNN_succ_succ, subNN_neg m n]

private theorem int_add_def_ofNat_ofNat (m n : Nat) : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
private theorem int_add_def_ofNat_negSucc (m n : Nat) : Int.ofNat m + Int.negSucc n = Int.subNatNat m (n + 1) := rfl
private theorem int_add_def_negSucc_ofNat (m n : Nat) : Int.negSucc m + Int.ofNat n = Int.subNatNat n (m + 1) := rfl
private theorem int_add_def_negSucc_negSucc (m n : Nat) : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl

private theorem int_sub_eq_add_neg : ∀ a b : Int, a - b = a + (-b)
  | _, _ => rfl

private theorem int_neg_neg : ∀ a : Int, -(-a) = a
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

private theorem int_add_comm : ∀ a b : Int, a + b = b + a
  | Int.ofNat m, Int.ofNat n => congrArg Int.ofNat (nat_add_comm m n)
  | Int.ofNat _, Int.negSucc _ => rfl
  | Int.negSucc _, Int.ofNat _ => rfl
  | Int.negSucc m, Int.negSucc n => congrArg (fun k => Int.negSucc (k + 1)) (nat_add_comm m n)

private theorem int_add_zero : ∀ a : Int, a + 0 = a
  | Int.ofNat m => congrArg Int.ofNat (nat_add_zero m)
  | Int.negSucc _ => rfl

private theorem int_zero_add (a : Int) : 0 + a = a := (int_add_comm 0 a).trans (int_add_zero a)

private theorem int_add_right_neg : ∀ a : Int, a + (-a) = 0
  | Int.ofNat 0 => rfl
  | Int.ofNat (k + 1) => subNN_self (k + 1)
  | Int.negSucc k => subNN_self (k + 1)

private theorem int_add_left_neg (a : Int) : (-a) + a = 0 := (int_add_comm (-a) a).trans (int_add_right_neg a)

private theorem int_sub_self (a : Int) : a - a = 0 := int_add_right_neg a

private theorem int_neg_add : ∀ a b : Int, -(a + b) = (-a) + (-b)
  | Int.ofNat 0, b => by change -(0 + b) = 0 + (-b); rw [int_zero_add, int_zero_add]
  | a, Int.ofNat 0 => by change -(a + 0) = (-a) + 0; rw [int_add_zero, int_add_zero]
  | Int.ofNat (m + 1), Int.ofNat (n + 1) => by
    change Int.negSucc ((m + 1) + (n + 1) - 1) = Int.negSucc (m + n + 1)
    have : (m + 1) + (n + 1) - 1 = m + n + 1 := by
      rw [nat_succ_add m (n + 1), nat_add_assoc m n 1]; rfl
    rw [this]
  | Int.ofNat (m + 1), Int.negSucc n => subNN_neg (m + 1) (n + 1)
  | Int.negSucc m, Int.ofNat (n + 1) => subNN_neg (n + 1) (m + 1)
  | Int.negSucc m, Int.negSucc n => by
    change Int.ofNat (m + n + 2) = Int.ofNat ((m + 1) + (n + 1))
    exact congrArg Int.ofNat (by rw [nat_succ_add m (n + 1)]; exact congrArg Nat.succ (nat_add_assoc m n 1).symm)

private theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub b
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ a b]; exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

private theorem int_add_subNN_assoc (a b c : Nat) :
    Int.subNatNat a b + Int.ofNat c = Int.subNatNat (a + c) b := by
  cases h : b - a with
  | zero =>
    have hle : b ≤ a := by
      cases nat_lt_or_ge a b with
      | inl hlt =>
        have hpos : 0 < b - a := by
          have hne : b - a ≠ 0 := by
            intro hz; have := Nat.le_of_sub_eq_zero hz; exact nat_lt_irrefl a (Nat.le_trans hlt this)
          cases hd : b - a with
          | zero => exact False.elim (hne hd)
          | succ k => exact Nat.succ_le_succ (nat_zero_le k)
        rw [h] at hpos; exact nomatch hpos
      | inr hba => exact hba
    have heq_a : a = (a - b) + b := (nat_sub_add_cancel hle).symm
    have hl : Int.subNatNat a b = Int.ofNat (a - b) :=
      (congrArg (fun x => Int.subNatNat x b) heq_a).trans (subNN_cancel_right (a - b) b)
    have hr : Int.subNatNat (a + c) b = Int.ofNat ((a - b) + c) := by
      calc Int.subNatNat (a + c) b
        _ = Int.subNatNat (((a - b) + b) + c) b := congrArg (fun x => Int.subNatNat (x + c) b) heq_a
        _ = Int.subNatNat (((a - b) + c) + b) b := congrArg (fun x => Int.subNatNat x b) (by
              rw [nat_add_assoc (a - b) b c, nat_add_comm b c, ← nat_add_assoc (a - b) c b])
        _ = Int.ofNat ((a - b) + c) := subNN_cancel_right ((a - b) + c) b
    rw [hl, hr]; rfl
  | succ k =>
    have hsum : b = a + (k + 1) := by
      have hle : a ≤ b := by
        cases nat_lt_or_ge b a with
        | inl hlt =>
          have hz : b - a = 0 := nat_sub_eq_zero_of_le (Nat.le_of_lt hlt)
          rw [hz] at h; exact nomatch h
        | inr hab => exact hab
      have := nat_sub_add_cancel hle
      rw [h] at this; rw [nat_add_comm (k + 1) a] at this; exact this.symm
    rw [hsum, nat_add_comm a (k + 1), subNN_cancel_left]
    change Int.subNatNat c (k + 1) = Int.subNatNat (a + c) ((k + 1) + a)
    rw [nat_add_comm (k + 1) a, subNN_add_left]

private theorem int_add_assoc_aux_pos_neg_pos (a b c : Nat) :
    (Int.ofNat a + Int.negSucc b) + Int.ofNat c = Int.ofNat a + (Int.negSucc b + Int.ofNat c) := by
  change Int.subNatNat a (b + 1) + Int.ofNat c = Int.ofNat a + Int.subNatNat c (b + 1)
  rw [int_add_subNN_assoc, int_add_comm (Int.ofNat a), int_add_subNN_assoc, nat_add_comm c a]

private theorem int_add_assoc : ∀ a b c : Int, (a + b) + c = a + (b + c)
  | Int.ofNat a, Int.ofNat b, Int.ofNat c => congrArg Int.ofNat (nat_add_assoc a b c)
  | Int.ofNat a, Int.ofNat b, Int.negSucc c => by
    change Int.subNatNat (a + b) (c + 1) = Int.ofNat a + Int.subNatNat b (c + 1)
    rw [int_add_comm (Int.ofNat a), int_add_subNN_assoc, nat_add_comm b a]
  | Int.ofNat a, Int.negSucc b, Int.ofNat c => int_add_assoc_aux_pos_neg_pos a b c
  | Int.negSucc a, Int.ofNat b, Int.ofNat c => by
    calc
      (Int.negSucc a + Int.ofNat b) + Int.ofNat c
        = Int.ofNat c + (Int.negSucc a + Int.ofNat b) := int_add_comm _ _
      _ = Int.ofNat c + (Int.ofNat b + Int.negSucc a) := by rw [int_add_comm (Int.negSucc a)]
      _ = (Int.ofNat c + Int.ofNat b) + Int.negSucc a := by
            change Int.ofNat c + Int.subNatNat b (a + 1) = Int.subNatNat (c + b) (a + 1)
            rw [int_add_comm (Int.ofNat c), int_add_subNN_assoc, nat_add_comm b c]
      _ = (Int.ofNat b + Int.ofNat c) + Int.negSucc a := by rw [int_add_comm (Int.ofNat c) (Int.ofNat b)]
      _ = Int.negSucc a + (Int.ofNat b + Int.ofNat c) := int_add_comm _ _
  | Int.negSucc a, Int.negSucc b, Int.negSucc c => by
    change Int.negSucc ((a + b + 1) + c + 1) = Int.negSucc (a + (b + c + 1) + 1)
    exact congrArg (fun k => Int.negSucc (k + 1)) (by
      rw [nat_add_assoc (a + b) 1 c, nat_add_comm 1 c, ← nat_add_assoc (a + b) c 1, nat_add_assoc a b c, nat_add_assoc a (b + c) 1])
  | Int.ofNat a, Int.negSucc b, Int.negSucc c => by
    cases a with
    | zero => change (0 + Int.negSucc b) + Int.negSucc c = 0 + (Int.negSucc b + Int.negSucc c); rw [int_zero_add, int_zero_add]
    | succ k =>
      apply int_neg_inj
      rw [int_neg_add, int_neg_add, int_neg_add, int_neg_add]
      change (Int.negSucc k + Int.ofNat (b + 1)) + Int.ofNat (c + 1) = Int.negSucc k + (Int.ofNat (b + 1) + Int.ofNat (c + 1))
      rw [int_add_comm (Int.negSucc k), int_add_comm (Int.negSucc k)]
      exact (by
        change Int.subNatNat (b + 1) (k + 1) + Int.ofNat (c + 1) = Int.subNatNat ((b + 1) + (c + 1)) (k + 1)
        exact int_add_subNN_assoc (b + 1) (k + 1) (c + 1))
  | Int.negSucc a, Int.ofNat b, Int.negSucc c => by
    apply int_neg_inj
    rw [int_neg_add, int_neg_add, int_neg_add, int_neg_add]
    cases b with
    | zero =>
      change (Int.ofNat (a + 1) + 0) + Int.ofNat (c + 1) = Int.ofNat (a + 1) + (0 + Int.ofNat (c + 1))
      rw [int_add_zero, int_zero_add]
    | succ k =>
      exact int_add_assoc_aux_pos_neg_pos (a + 1) k (c + 1)
  | Int.negSucc a, Int.negSucc b, Int.ofNat c => by
    apply int_neg_inj
    rw [int_neg_add, int_neg_add, int_neg_add, int_neg_add]
    cases c with
    | zero =>
      change (Int.ofNat (a + 1) + Int.ofNat (b + 1)) + 0 = Int.ofNat (a + 1) + (Int.ofNat (b + 1) + 0)
      rw [int_add_zero, int_add_zero]
    | succ k =>
      change Int.subNatNat ((a + 1) + (b + 1)) (k + 1) = Int.ofNat (a + 1) + Int.subNatNat (b + 1) (k + 1)
      rw [int_add_comm (Int.ofNat (a + 1)), int_add_subNN_assoc, nat_add_comm (b + 1) (a + 1)]
where
  int_neg_inj : ∀ {x y : Int}, -x = -y → x = y := fun h => by
    have := congrArg Neg.neg h; rw [int_neg_neg, int_neg_neg] at this; exact this

private theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

private theorem int_mul_def_ofNat_ofNat (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
private theorem int_mul_def_ofNat_negSucc (m n : Nat) : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := rfl
private theorem int_mul_def_negSucc_ofNat (m n : Nat) : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := rfl
private theorem int_mul_def_negSucc_negSucc (m n : Nat) : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := rfl

private theorem int_mul_comm : ∀ a b : Int, a * b = b * a
  | Int.ofNat m, Int.ofNat n => congrArg Int.ofNat (nat_mul_comm m n)
  | Int.ofNat m, Int.negSucc n => congrArg Neg.neg (congrArg Int.ofNat (nat_mul_comm m (n + 1)))
  | Int.negSucc m, Int.ofNat n => congrArg Neg.neg (congrArg Int.ofNat (nat_mul_comm (m + 1) n))
  | Int.negSucc m, Int.negSucc n => congrArg Int.ofNat (nat_mul_comm (m + 1) (n + 1))

private theorem int_mul_zero : ∀ a : Int, a * 0 = 0
  | Int.ofNat m => congrArg Int.ofNat (nat_mul_zero m)
  | Int.negSucc m => by change -(Int.ofNat ((m + 1) * 0)) = 0; rw [nat_mul_zero]; rfl

private theorem int_zero_mul (a : Int) : 0 * a = 0 := (int_mul_comm 0 a).trans (int_mul_zero a)

private theorem nat_mul_one (m : Nat) : m * 1 = m := by
  rw [nat_mul_succ, nat_mul_zero, nat_zero_add]

private theorem int_mul_one : ∀ a : Int, a * 1 = a
  | Int.ofNat m => congrArg Int.ofNat (nat_mul_one m)
  | Int.negSucc m => by
    change -(Int.ofNat ((m + 1) * 1)) = Int.negSucc m
    rw [nat_mul_one (m + 1)]; rfl

private theorem int_one_mul (a : Int) : 1 * a = a := (int_mul_comm 1 a).trans (int_mul_one a)

private theorem int_neg_mul : ∀ a b : Int, (-a) * b = -(a * b)
  | Int.ofNat 0, b => by change 0 * b = -(0 * b); rw [int_zero_mul]; rfl
  | Int.ofNat (_ + 1), Int.ofNat _ => rfl
  | Int.ofNat (m + 1), Int.negSucc n => by
    change Int.ofNat ((m + 1) * (n + 1)) = -(-(Int.ofNat ((m + 1) * (n + 1))))
    rw [int_neg_neg]
  | Int.negSucc m, Int.ofNat n => by
    change Int.ofNat ((m + 1) * n) = -(-(Int.ofNat ((m + 1) * n)))
    rw [int_neg_neg]
  | Int.negSucc _, Int.negSucc _ => rfl

private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

private theorem int_neg_mul_neg (a b : Int) : (-a) * (-b) = a * b := by
  rw [int_neg_mul, int_mul_neg, int_neg_neg]

private theorem int_mul_subNN (a m n : Nat) :
    Int.ofNat a * Int.subNatNat m n = Int.subNatNat (a * m) (a * n) := by
  cases nat_lt_or_ge m n with
  | inl hlt =>
    have hsub : Int.subNatNat m n = -(Int.ofNat (n - m)) :=
      (congrArg (fun x => Int.subNatNat m x) (nat_sub_add_cancel (Nat.le_of_lt hlt)).symm).trans (subNN_cancel_left (n - m) m)
    have hsub2 : Int.subNatNat (a * m) (a * n) = -(Int.ofNat (a * (n - m))) := by
      have heq : a * n = a * (n - m) + a * m := by
        rw [← nat_mul_add, nat_sub_add_cancel (Nat.le_of_lt hlt)]
      rw [heq, subNN_cancel_left]
    rw [hsub, hsub2, int_mul_neg]; rfl
  | inr hge =>
    have heq : m = (m - n) + n := (nat_sub_add_cancel hge).symm
    rw [heq, subNN_cancel_right, nat_mul_add, subNN_cancel_right]; rfl

private theorem int_mul_add_ofNat (a : Nat) : ∀ b c : Int,
    Int.ofNat a * (b + c) = Int.ofNat a * b + Int.ofNat a * c
  | Int.ofNat m, Int.ofNat n => congrArg Int.ofNat (nat_mul_add a m n)
  | Int.ofNat m, Int.negSucc n => by
    rw [int_add_def_ofNat_negSucc, int_mul_subNN]
    change Int.subNatNat (a * m) (a * (n + 1)) = Int.ofNat (a * m) + -(Int.ofNat (a * (n + 1)))
    cases a * (n + 1) with
    | zero => rw [subNN_zero_right]; exact (int_add_zero _).symm
    | succ _ => rfl
  | Int.negSucc m, Int.ofNat n => by
    rw [int_add_comm, int_add_def_ofNat_negSucc, int_mul_subNN, int_add_comm]
    change Int.subNatNat (a * n) (a * (m + 1)) = Int.ofNat (a * n) + -(Int.ofNat (a * (m + 1)))
    cases a * (m + 1) with
    | zero => rw [subNN_zero_right]; exact (int_add_zero _).symm
    | succ _ => rfl
  | Int.negSucc m, Int.negSucc n => by
    rw [int_add_def_negSucc_negSucc]
    change -(Int.ofNat (a * (m + n + 2))) = -(Int.ofNat (a * (m + 1))) + -(Int.ofNat (a * (n + 1)))
    rw [← int_neg_add]; apply congrArg Neg.neg; apply congrArg Int.ofNat
    rw [← nat_mul_add]; congr 1
    rw [nat_succ_add m (n + 1)]; exact congrArg Nat.succ (nat_add_assoc m n 1).symm

private theorem int_mul_add : ∀ a b c : Int, a * (b + c) = a * b + a * c
  | Int.ofNat m, b, c => int_mul_add_ofNat m b c
  | Int.negSucc m, b, c => by
    have : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
    rw [this, int_neg_mul, int_neg_mul, int_neg_mul, int_mul_add_ofNat, int_neg_add]

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [int_mul_comm, int_mul_add, int_mul_comm c a, int_mul_comm c b]

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_mul_assoc : ∀ a b c : Int, (a * b) * c = a * (b * c)
  | Int.ofNat a, Int.ofNat b, Int.ofNat c => congrArg Int.ofNat (nat_mul_assoc a b c)
  | Int.ofNat a, Int.ofNat b, Int.negSucc c => by
    change -(Int.ofNat ((a * b) * (c + 1))) = Int.ofNat a * -(Int.ofNat (b * (c + 1)))
    rw [int_mul_neg]; exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc a b (c + 1)))
  | Int.ofNat a, Int.negSucc b, Int.ofNat c => by
    change -(Int.ofNat (a * (b + 1))) * Int.ofNat c = Int.ofNat a * -(Int.ofNat ((b + 1) * c))
    rw [int_neg_mul, int_mul_neg]; exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc a (b + 1) c))
  | Int.negSucc a, Int.ofNat b, Int.ofNat c => by
    change -(Int.ofNat ((a + 1) * b)) * Int.ofNat c = -(Int.ofNat (a + 1)) * Int.ofNat (b * c)
    rw [int_neg_mul, int_neg_mul]; exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc (a + 1) b c))
  | Int.ofNat a, Int.negSucc b, Int.negSucc c => by
    change -(Int.ofNat (a * (b + 1))) * Int.negSucc c = Int.ofNat a * Int.ofNat ((b + 1) * (c + 1))
    rw [int_neg_mul]; change -(-(Int.ofNat ((a * (b + 1)) * (c + 1)))) = _
    rw [int_neg_neg]; exact congrArg Int.ofNat (nat_mul_assoc a (b + 1) (c + 1))
  | Int.negSucc a, Int.ofNat b, Int.negSucc c => by
    change -(Int.ofNat ((a + 1) * b)) * Int.negSucc c = Int.negSucc a * -(Int.ofNat (b * (c + 1)))
    rw [int_neg_mul, int_mul_neg]; change -(-(Int.ofNat (((a + 1) * b) * (c + 1)))) = -(-(Int.ofNat ((a + 1) * (b * (c + 1)))))
    rw [int_neg_neg, int_neg_neg]; exact congrArg Int.ofNat (nat_mul_assoc (a + 1) b (c + 1))
  | Int.negSucc a, Int.negSucc b, Int.ofNat c => by
    change Int.ofNat (((a + 1) * (b + 1)) * c) = Int.negSucc a * -(Int.ofNat ((b + 1) * c))
    rw [int_mul_neg]; change _ = -(-(Int.ofNat ((a + 1) * ((b + 1) * c))))
    rw [int_neg_neg]; exact congrArg Int.ofNat (nat_mul_assoc (a + 1) (b + 1) c)
  | Int.negSucc a, Int.negSucc b, Int.negSucc c => by
    change -(Int.ofNat (((a + 1) * (b + 1)) * (c + 1))) = Int.negSucc a * Int.ofNat ((b + 1) * (c + 1))
    exact congrArg Neg.neg (congrArg Int.ofNat (nat_mul_assoc (a + 1) (b + 1) (c + 1)))

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow x n * x

private theorem int_pow_succ (x : Int) (n : Nat) : intPow x (n + 1) = intPow x n * x := rfl
private theorem int_one_pow : ∀ k : Nat, intPow 1 k = 1
  | 0 => rfl
  | k + 1 => by rw [int_pow_succ, int_one_pow k, int_mul_one]
private theorem int_zero_pow_succ (m : Nat) : intPow 0 (m + 1) = 0 := by
  rw [int_pow_succ, int_mul_zero]
private theorem int_zero_pow_pos {k : Nat} (hk : 1 ≤ k) : intPow 0 k = 0 := by
  cases k with
  | zero => exact nomatch hk
  | succ m => exact int_zero_pow_succ m

/-! ### Constructive `Int.NonNeg` Order Lemmas (`[]`) -/

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero, int_zero_add] at this
  exact this

private theorem int_raw_of_nonneg {x : Int} (h : 0 ≤ x) : Int.NonNeg x := by
  change Int.NonNeg (x - 0) at h
  rw [int_sub_eq_add_neg] at h
  change Int.NonNeg (x + 0) at h
  rw [int_add_zero] at h; exact h

private theorem int_nonneg_of_raw {x : Int} (h : Int.NonNeg x) : 0 ≤ x := by
  change Int.NonNeg (x - 0)
  rw [int_sub_eq_add_neg]
  change Int.NonNeg (x + 0)
  rw [int_add_zero]; exact h

private theorem int_nonneg_add_raw {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with | mk a => cases hy with | mk b => exact Int.NonNeg.mk (a + b)

private theorem int_nonneg_mul_raw {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x * y) := by
  cases hx with | mk a => cases hy with | mk b => exact Int.NonNeg.mk (a * b)

private theorem int_le_refl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a); rw [int_sub_self]; exact Int.NonNeg.mk 0

private theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change Int.NonNeg (c - a)
  have h : c - a = (c - b) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_assoc c (-b) (b + -a), ← int_add_assoc (-b) b (-a), int_add_left_neg, int_zero_add]
  rw [h]; exact int_nonneg_add_raw hbc hab

private theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change Int.NonNeg ((b + d) - (a + c))
  have h : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_neg_add, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_assoc b d (-a + -c), int_add_left_comm d (-a) (-c), ← int_add_assoc]
  rw [h]; exact int_nonneg_add_raw h1 h2

private theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 : a + 1 ≤ b := hab
  have h2 : b ≤ b + 1 := by
    change Int.NonNeg ((b + 1) - b)
    rw [int_add_comm b 1, int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]
    exact Int.NonNeg.mk 1
  exact int_le_trans (int_le_trans h1 h2) hbc

private theorem int_lt_le_trans {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c :=
  int_le_trans hab hbc

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    change Int.NonNeg ((a + 1) - a)
    rw [int_add_comm a 1, int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]
    exact Int.NonNeg.mk 1
  exact int_le_trans h1 h

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  int_nonneg_of_raw (int_nonneg_mul_raw (int_raw_of_nonneg ha) (int_raw_of_nonneg hb))

private theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  change Int.NonNeg (c * b - c * a); rw [← int_mul_sub]
  exact int_nonneg_mul_raw (int_raw_of_nonneg hc) hab

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  change Int.NonNeg (a * b - 1)
  have h : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by
    rw [int_sub_mul, int_mul_sub, int_mul_sub, int_one_mul, int_mul_one, int_mul_one]
    change a * b + -1 = (a * b + -a) + -(b + -1) + ((a + -1) + (b + -1))
    rw [int_neg_add, int_neg_neg]
    have hstep : ((a * b + -a) + (-b + 1)) + ((a + -1) + (b + -1)) = a * b + -1 := by
      have hmid : (-b + 1) + ((a + -1) + (b + -1)) = a + ((-b + b) + ((1 + -1) + -1)) := by
        calc
          (-b + 1) + ((a + -1) + (b + -1))
            = (a + -1) + ((-b + 1) + (b + -1)) := int_add_left_comm _ _ _
          _ = a + (-1 + ((-b + 1) + (b + -1))) := int_add_assoc _ _ _
          _ = a + (((-b + 1) + (b + -1)) + -1) := by rw [int_add_comm (-1)]
          _ = a + ((-b + (1 + (b + -1))) + -1) := by rw [int_add_assoc (-b) 1 (b + -1)]
          _ = a + ((-b + (b + (1 + -1))) + -1) := by rw [int_add_left_comm 1 b (-1)]
          _ = a + (((-b + b) + (1 + -1)) + -1) := by rw [← int_add_assoc (-b) b (1 + -1)]
          _ = a + ((-b + b) + ((1 + -1) + -1)) := by rw [int_add_assoc (-b + b) (1 + -1) (-1)]
      rw [int_add_assoc (a * b + -a) (-b + 1) ((a + -1) + (b + -1)), hmid,
          int_add_left_neg b, int_add_right_neg 1, int_zero_add, int_zero_add,
          ← int_add_assoc (a * b + -a) a (-1), int_add_assoc (a * b) (-a) a,
          int_add_left_neg a, int_add_zero]
    exact hstep.symm
  rw [h]
  exact int_nonneg_add_raw (int_nonneg_mul_raw ha hb) (int_nonneg_add_raw ha hb)

private theorem int_not_lt_self (a : Int) : ¬ (a < a) := by
  intro h
  have heq : a - (a + 1) = -1 := by
    rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add]
  have hr : Int.NonNeg (a - (a + 1)) := h
  rw [heq] at hr; cases hr

private theorem int_nonneg_or_neg : ∀ x : Int, 0 ≤ x ∨ x < 0
  | Int.ofNat n => Or.inl (int_nonneg_of_raw (Int.NonNeg.mk n))
  | Int.negSucc n => Or.inr (by
      change Int.NonNeg (0 - (Int.negSucc n + 1))
      have h : (0 : Int) - (Int.negSucc n + 1) = Int.ofNat n := by
        cases n with
        | zero => rfl
        | succ k =>
          change (0 : Int) + -(Int.negSucc k) = Int.ofNat (k + 1)
          rw [int_zero_add]; rfl
      rw [h]; exact Int.NonNeg.mk n)

private theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  cases int_nonneg_or_neg (a - b) with
  | inl h => exact Or.inr (int_raw_of_nonneg h)
  | inr h =>
    refine Or.inl ?_
    change Int.NonNeg (b - (a + 1))
    have heq : (0 : Int) - ((a - b) + 1) = b - (a + 1) := by
      rw [int_sub_eq_add_neg, int_zero_add, int_neg_add, int_sub_eq_add_neg,
          int_neg_add, int_neg_neg, int_sub_eq_add_neg, int_neg_add,
          int_add_comm (-a) b, int_add_assoc b (-a) (-1)]
    rw [← heq]; exact h

private theorem int_lt_of_mul_lt_mul_pos {k a b : Int} (hk : 0 < k) (h : k * a < k * b) : a < b := by
  cases int_lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    exact False.elim (int_not_lt_self (k * a)
      (int_lt_le_trans h (int_mul_le_mul_of_nonneg_left (int_le_of_lt hk) hba)))

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases int_nonneg_or_neg x with
  | inl hx => exact int_mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by
      have h1 : x ≤ 0 := int_le_of_lt hx
      change Int.NonNeg (-x - 0)
      rw [int_sub_eq_add_neg]; change Int.NonNeg (-x + 0); rw [int_add_zero]
      have heq : (0 : Int) - x = -x := by rw [int_sub_eq_add_neg, int_zero_add]
      rw [← heq]; exact h1
    rw [← int_neg_mul_neg x x]
    exact int_mul_nonneg hnx hnx

private theorem int_neg_nonneg_of_nonpos : ∀ {x : Int}, x ≤ 0 → 0 ≤ -x
  | Int.ofNat 0, _ => int_le_refl 0
  | Int.ofNat (_ + 1), h => nomatch h
  | Int.negSucc n, _ => int_nonneg_of_raw (Int.NonNeg.mk (n + 1))

private theorem int_nonneg_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  int_nonneg_of_raw (Int.NonNeg.mk n)

private theorem int_ofNat_succ_pos (n : Nat) : (0 : Int) < Int.ofNat (n + 1) := by
  change Int.NonNeg (Int.ofNat (n + 1) - 1)
  have h : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
    rw [int_sub_eq_add_neg]
    change Int.subNatNat (n + 1) (0 + 1) = Int.ofNat n
    rw [subNN_succ_succ n 0, subNN_zero_right]
  rw [h]; exact Int.NonNeg.mk n

private theorem int_pos_of_two_mul_pos : ∀ {x : Int}, 0 < 2 * x → 0 < x
  | Int.ofNat 0, h => nomatch h
  | Int.ofNat (m + 1), _ => int_ofNat_succ_pos m
  | Int.negSucc _, h => nomatch h

private theorem int_two_mul_cancel : ∀ {x : Int}, 2 * x = 0 → x = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (m + 1), h => by
    have : Int.ofNat (2 * (m + 1)) = Int.ofNat 0 := h
    have hb : Nat.beq (2 * (m + 1)) 0 = true := congrArg (fun z => match z with | Int.ofNat k => Nat.beq k 0 | Int.negSucc _ => false) this
    exact Bool.noConfusion hb
  | Int.negSucc m, h => by
    have hb : false = true := congrArg (fun z => match z with | Int.ofNat k => Nat.beq k 0 | Int.negSucc _ => false) h
    exact Bool.noConfusion hb

private theorem int_triangle_neg (x : Int) {a : Int} (h1 : -a ≤ x) (h2 : x ≤ a) :
    -a ≤ -x ∧ -x ≤ a := by
  refine ⟨?_, ?_⟩
  · change Int.NonNeg (-x - (-a))
    rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm (-x) a, ← int_sub_eq_add_neg]; exact h2
  · change Int.NonNeg (a - (-x))
    rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm a x]
    have heq : x - (-a) = x + a := by rw [int_sub_eq_add_neg, int_neg_neg]
    rw [← heq]; exact h1

private theorem int_triangle_signed (x y : Int) {a b : Int}
    (hx1 : -a ≤ x) (hx2 : x ≤ a) (hy1 : -b ≤ y) (hy2 : y ≤ b) :
    -(a + b) ≤ x + y ∧ x + y ≤ a + b := by
  refine ⟨?_, int_add_le_add hx2 hy2⟩
  rw [int_neg_add]; exact int_add_le_add hx1 hy1

private theorem int_neg_abs_le_of_two {p W : Int} (h1 : -(2 * W) ≤ 2 * p) (h2 : 2 * p ≤ 2 * W) :
    -W ≤ p ∧ p ≤ W := by
  have hsub_one : ∀ a b : Int, a < b → 0 < b - a := fun a b h => by
    change Int.NonNeg ((b - a) - 1)
    have hq : (b - a) - 1 = b - (a + 1) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
          int_add_assoc b (-a) (-1), int_add_comm (-a) (-1), ← int_add_assoc]
    rw [hq]; exact h
  have hlt_of_sub : ∀ a b : Int, 0 < b - a → a < b := fun a b h => by
    change Int.NonNeg (b - (a + 1))
    have hq : b - (a + 1) = (b - a) - 1 := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
          int_add_assoc b (-a) (-1), int_add_comm (-a) (-1), ← int_add_assoc]
    rw [hq]; exact h
  constructor
  · cases int_lt_or_ge p (-W) with
    | inr hok => exact hok
    | inl hbad =>
      have hmul : 0 < 2 * ((-W) - p) := int_mul_pos (Int.NonNeg.mk 1) (hsub_one p (-W) hbad)
      rw [int_mul_sub, int_mul_neg] at hmul
      exact False.elim (int_not_lt_self (2 * p) (int_lt_le_trans (hlt_of_sub (2 * p) (-(2 * W)) hmul) h1))
  · cases int_lt_or_ge W p with
    | inr hok => exact hok
    | inl hbad =>
      have hmul : 0 < 2 * (p - W) := int_mul_pos (Int.NonNeg.mk 1) (hsub_one W p hbad)
      rw [int_mul_sub] at hmul
      exact False.elim (int_not_lt_self (2 * W) (int_lt_le_trans (hlt_of_sub (2 * W) (2 * p) hmul) h2))

/-! ### Concise Reflective Multivariate `Int` Polynomial Normalizer (`[]`) -/

private inductive MExpr where
  | const : Int → MExpr
  | var : Nat → MExpr
  | add : MExpr → MExpr → MExpr
  | neg : MExpr → MExpr
  | sub : MExpr → MExpr → MExpr
  | mul : MExpr → MExpr → MExpr

private def MExpr.eval (env : Nat → Int) : MExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .neg a => -(a.eval env)
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env

private def monoInsert (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: monoInsert v ws

private def monoMul : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => monoInsert x (monoMul xs ys)

private def monoCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if Nat.beq x y then monoCmp xs ys
    else if Nat.ble x y then .lt else .gt

private def isIntZero : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

private theorem eq_zero_of_isIntZero : ∀ {c : Int}, isIntZero c = true → c = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

private def polyInsert (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => if isIntZero c then [] else [(c, m)]
  | (c', m') :: rest =>
    match monoCmp m m' with
    | .lt => if isIntZero c then (c', m') :: rest else (c, m) :: (c', m') :: rest
    | .eq =>
      let s := c + c'
      if isIntZero s then rest else (s, m') :: rest
    | .gt => (c', m') :: polyInsert c m rest

private def polyAdd : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], q => q
  | (c, m) :: p, q => polyInsert c m (polyAdd p q)

private def polyNeg : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (c, m) :: p => (-c, m) :: polyNeg p

private def polyScale (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (c', m') :: p => polyInsert (c * c') (monoMul m m') (polyScale c m p)

private def polyMul : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | (c, m) :: p, q => polyAdd (polyScale c m q) (polyMul p q)

private def MExpr.norm : MExpr → List (Int × List Nat)
  | .const c => if isIntZero c then [] else [(c, [])]
  | .var i => [(1, [i])]
  | .add a b => polyAdd a.norm b.norm
  | .neg a => polyNeg a.norm
  | .sub a b => polyAdd a.norm (polyNeg b.norm)
  | .mul a b => polyMul a.norm b.norm

private def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | v :: vs => env v * evalMono env vs

private def evalPoly (env : Nat → Int) : List (Int × List Nat) → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

private theorem evalMono_insert (env : Nat → Int) (v : Nat) :
    ∀ ms : List Nat, evalMono env (monoInsert v ms) = env v * evalMono env ms
  | [] => rfl
  | w :: ws => by
    unfold monoInsert
    cases Nat.ble v w with
    | true => rfl
    | false =>
      change env w * evalMono env (monoInsert v ws) = env v * (env w * evalMono env ws)
      rw [evalMono_insert env v ws, ← int_mul_assoc, int_mul_comm (env w) (env v), int_mul_assoc]

private theorem evalMono_mul (env : Nat → Int) :
    ∀ xs ys : List Nat, evalMono env (monoMul xs ys) = evalMono env xs * evalMono env ys
  | [], ys => by change evalMono env ys = 1 * evalMono env ys; exact (int_one_mul _).symm
  | x :: xs, ys => by
    change evalMono env (monoInsert x (monoMul xs ys)) = (env x * evalMono env xs) * evalMono env ys
    rw [evalMono_insert, evalMono_mul env xs ys, int_mul_assoc]

private theorem monoCmp_eq : ∀ m1 m2 : List Nat, monoCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    cases hx : Nat.beq x y with
    | true => rw [hx] at h; rw [nat_eq_of_beq hx, monoCmp_eq xs ys h]
    | false =>
      rw [hx] at h
      cases hb : Nat.ble x y with
      | true => rw [hb] at h; exact nomatch h
      | false => rw [hb] at h; exact nomatch h

private theorem evalPoly_insert (env : Nat → Int) (c : Int) (m : List Nat) :
    ∀ p : List (Int × List Nat),
      evalPoly env (polyInsert c m p) = c * evalMono env m + evalPoly env p
  | [] => by
    unfold polyInsert
    cases hc : isIntZero c with
    | true => rw [eq_zero_of_isIntZero hc, int_zero_mul, int_zero_add]; rfl
    | false => rfl
  | (c', m') :: rest => by
    unfold polyInsert
    cases hcmp : monoCmp m m' with
    | lt =>
      cases hc : isIntZero c with
      | true =>
        change evalPoly env ((c', m') :: rest) = c * evalMono env m + evalPoly env ((c', m') :: rest)
        rw [eq_zero_of_isIntZero hc, int_zero_mul, int_zero_add]
      | false => rfl
    | eq =>
      rw [monoCmp_eq m m' hcmp]; dsimp only
      cases hs : isIntZero (c + c') with
      | true =>
        change evalPoly env rest = c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
        rw [← int_add_assoc, ← int_add_mul, eq_zero_of_isIntZero hs, int_zero_mul, int_zero_add]
      | false =>
        change (c + c') * evalMono env m' + evalPoly env rest =
          c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
        rw [int_add_mul, int_add_assoc]
    | gt =>
      change c' * evalMono env m' + evalPoly env (polyInsert c m rest) =
        c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
      rw [evalPoly_insert env c m rest, int_add_left_comm]

private theorem evalPoly_add (env : Nat → Int) :
    ∀ p q : List (Int × List Nat), evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q
  | [], q => by change evalPoly env q = 0 + evalPoly env q; exact (int_zero_add _).symm
  | (c, m) :: p, q => by
    change evalPoly env (polyInsert c m (polyAdd p q)) = (c * evalMono env m + evalPoly env p) + evalPoly env q
    rw [evalPoly_insert, evalPoly_add env p q, int_add_assoc]

private theorem evalPoly_neg (env : Nat → Int) :
    ∀ p : List (Int × List Nat), evalPoly env (polyNeg p) = -(evalPoly env p)
  | [] => rfl
  | (c, m) :: p => by
    change (-c) * evalMono env m + evalPoly env (polyNeg p) = -(c * evalMono env m + evalPoly env p)
    rw [evalPoly_neg env p, int_neg_mul, int_neg_add]

private theorem evalPoly_scale (env : Nat → Int) (c : Int) (m : List Nat) :
    ∀ p : List (Int × List Nat), evalPoly env (polyScale c m p) = c * evalMono env m * evalPoly env p
  | [] => by change 0 = c * evalMono env m * 0; rw [int_mul_zero]
  | (c', m') :: p => by
    change evalPoly env (polyInsert (c * c') (monoMul m m') (polyScale c m p)) =
      c * evalMono env m * (c' * evalMono env m' + evalPoly env p)
    rw [evalPoly_insert, evalPoly_scale env c m p, evalMono_mul, int_mul_add]
    have hterm : (c * c') * (evalMono env m * evalMono env m') = (c * evalMono env m) * (c' * evalMono env m') := by
      rw [int_mul_assoc c c', ← int_mul_assoc c', int_mul_comm c' (evalMono env m), int_mul_assoc, ← int_mul_assoc]
    rw [hterm]

private theorem evalPoly_mul (env : Nat → Int) :
    ∀ p q : List (Int × List Nat), evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q
  | [], q => by change 0 = 0 * evalPoly env q; rw [int_zero_mul]
  | (c, m) :: p, q => by
    change evalPoly env (polyAdd (polyScale c m q) (polyMul p q)) =
      (c * evalMono env m + evalPoly env p) * evalPoly env q
    rw [evalPoly_add, evalPoly_scale, evalPoly_mul env p q, int_add_mul]

private theorem eval_norm (env : Nat → Int) : ∀ e : MExpr, evalPoly env e.norm = e.eval env
  | .const c => by
    unfold MExpr.norm
    cases hc : isIntZero c with
    | true => rw [eq_zero_of_isIntZero hc]; rfl
    | false => change c * 1 + 0 = c; rw [int_mul_one, int_add_zero]
  | .var i => by change 1 * (env i * 1) + 0 = env i; rw [int_mul_one, int_one_mul, int_add_zero]
  | .add a b => by rw [MExpr.norm, evalPoly_add, eval_norm env a, eval_norm env b]; rfl
  | .neg a => by rw [MExpr.norm, evalPoly_neg, eval_norm env a]; rfl
  | .sub a b => by rw [MExpr.norm, evalPoly_add, evalPoly_neg, eval_norm env a, eval_norm env b]; rfl
  | .mul a b => by rw [MExpr.norm, evalPoly_mul, eval_norm env a, eval_norm env b]; rfl

private theorem mpoly_eq (env : Nat → Int) (e1 e2 : MExpr) (h : e1.norm = e2.norm) :
    e1.eval env = e2.eval env := by
  rw [← eval_norm env e1, h, eval_norm env e2]

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  change Int.NonNeg ((b - a) - 1)
  have heq : (b - a) - 1 = b - (a + 1) :=
    mpoly_eq (fun | 0 => a | _ => b)
      (.sub (.sub (.var 1) (.var 0)) (.const 1)) (.sub (.var 1) (.add (.var 0) (.const 1))) rfl
  rw [heq]; exact h

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  change Int.NonNeg (b - (a + 1))
  have heq : b - (a + 1) = (b - a) - 1 :=
    mpoly_eq (fun | 0 => a | _ => b)
      (.sub (.var 1) (.add (.var 0) (.const 1))) (.sub (.sub (.var 1) (.var 0)) (.const 1)) rfl
  rw [heq]; exact h


/-! ## 0b. Order & Sign Helpers (`[]`) -/

private theorem m32_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk ((n + 1) * (n + 1))

private theorem m32_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact Int.NonNeg.mk (m * n)
    | negSucc _ => exact absurd hb (fun h => nomatch h)
  | negSucc _ => exact absurd ha (fun h => nomatch h)

private theorem m32_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m => cases m with
    | zero => exact absurd ha (fun h => nomatch h)
    | succ pm => cases b with
      | ofNat n => cases n with
        | zero => exact absurd hb (fun h => nomatch h)
        | succ pn =>
          have hpos : 1 ≤ (pm + 1) * (pn + 1) := by
            rw [nat_mul_succ]; exact Nat.succ_le_succ (nat_zero_le _)
          have hsub : Int.ofNat ((pm + 1) * (pn + 1)) - Int.ofNat 1 =
              Int.ofNat ((pm + 1) * (pn + 1) - 1) := by
            have hc : ((pm + 1) * (pn + 1) - 1) + 1 = (pm + 1) * (pn + 1) := nat_sub_add_cancel hpos
            have h1 : Int.ofNat (((pm + 1) * (pn + 1) - 1) + 1) - Int.ofNat 1 =
                Int.ofNat ((pm + 1) * (pn + 1) - 1) :=
              mpoly_eq (fun _ => Int.ofNat ((pm + 1) * (pn + 1) - 1))
                (.sub (.add (.var 0) (.const 1)) (.const 1)) (.var 0) rfl
            rw [← hc]; exact h1
          change Int.NonNeg (Int.ofNat ((pm + 1) * (pn + 1)) - Int.ofNat 1)
          rw [hsub]; exact Int.NonNeg.mk ((pm + 1) * (pn + 1) - 1)
      | negSucc _ => exact absurd hb (fun h => nomatch h)
  | negSucc _ => exact absurd ha (fun h => nomatch h)

private theorem m32_sq_pos_of_ne {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n => cases n with
    | zero => exact absurd rfl hx
    | succ k =>
      have hk : (0 : Int) < Int.ofNat (k + 1) := by
        change Int.NonNeg (Int.ofNat (k + 1) - 1)
        have h1 : Int.ofNat (k + 1) - 1 = Int.ofNat k :=
          mpoly_eq (fun _ => Int.ofNat k) (.sub (.add (.var 0) (.const 1)) (.const 1)) (.var 0) rfl
        rw [h1]; exact Int.NonNeg.mk k
      exact m32_mul_pos hk hk
  | negSucc k =>
    have hneg : Int.negSucc k * Int.negSucc k = Int.ofNat (k + 1) * Int.ofNat (k + 1) := rfl
    rw [hneg]
    have hk : (0 : Int) < Int.ofNat (k + 1) := by
      change Int.NonNeg (Int.ofNat (k + 1) - 1)
      have h1 : Int.ofNat (k + 1) - 1 = Int.ofNat k :=
        mpoly_eq (fun _ => Int.ofNat k) (.sub (.add (.var 0) (.const 1)) (.const 1)) (.var 0) rfl
      rw [h1]; exact Int.NonNeg.mk k
    exact m32_mul_pos hk hk

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  have heq : (b - a) - 0 = b - a := by rw [int_sub_eq_add_neg]; exact int_add_zero _
  change Int.NonNeg ((b - a) - 0); rw [heq]; exact h

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have heq : b - a = (b - a) - 0 := by rw [int_sub_eq_add_neg]; exact (int_add_zero _).symm
  change Int.NonNeg (b - a); rw [heq]; exact h

/-! ## 1. Universal `CD3` Octonion Left & Right Alternativity (Theorems 1–2) -/

structure QuatZ where
  w : Int
  x : Int
  y : Int
  z : Int

def qMul (p q : QuatZ) : QuatZ :=
  { w := p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
    x := p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
    y := p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
    z := p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w }

def qConj (p : QuatZ) : QuatZ := { w := p.w, x := -p.x, y := -p.y, z := -p.z }
def qNorm (p : QuatZ) : Int := p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z
def qOne : QuatZ := { w := 1, x := 0, y := 0, z := 0 }
def qNegOne : QuatZ := { w := -1, x := 0, y := 0, z := 0 }
def qI : QuatZ := { w := 0, x := 1, y := 0, z := 0 }
def qJ : QuatZ := { w := 0, x := 0, y := 1, z := 0 }
def qK : QuatZ := { w := 0, x := 0, y := 0, z := 1 }
def qNegK : QuatZ := { w := 0, x := 0, y := 0, z := -1 }

private theorem qExt {p q : QuatZ} (hw : p.w = q.w) (hx : p.x = q.x)
    (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; dsimp at hw hx hy hz; rw [hw, hx, hy, hz]

private theorem qMul_assoc_comp (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Int) :
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * c0 -
    (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * c1 -
    (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * c2 -
    (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * c3 =
    a0 * (b0 * c0 - b1 * c1 - b2 * c2 - b3 * c3) -
    a1 * (b0 * c1 + b1 * c0 + b2 * c3 - b3 * c2) -
    a2 * (b0 * c2 - b1 * c3 + b2 * c0 + b3 * c1) -
    a3 * (b0 * c3 + b1 * c2 - b2 * c1 + b3 * c0) := by
  let env : Nat → Int := fun
    | 0 => a0 * b0 * c0 | 1 => a1 * b1 * c0 | 2 => a2 * b2 * c0 | 3 => a3 * b3 * c0
    | 4 => a0 * b1 * c1 | 5 => a1 * b0 * c1 | 6 => a2 * b3 * c1 | 7 => a3 * b2 * c1
    | 8 => a0 * b2 * c2 | 9 => a1 * b3 * c2 | 10 => a2 * b0 * c2 | 11 => a3 * b1 * c2
    | 12 => a0 * b3 * c3 | 13 => a1 * b2 * c3 | 14 => a2 * b1 * c3 | _ => a3 * b0 * c3
  repeat first | rw [int_sub_mul] | rw [int_add_mul] | rw [int_mul_sub] | rw [int_mul_add] | rw [← int_mul_assoc]
  exact mpoly_eq env
    (.sub (.sub (.sub (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.var 3))
                            (.sub (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)))
                      (.add (.add (.sub (.var 8) (.var 9)) (.var 10)) (.var 11)))
                (.add (.sub (.add (.var 12) (.var 13)) (.var 14)) (.var 15)))
    (.sub (.sub (.sub (.sub (.sub (.sub (.var 0) (.var 4)) (.var 8)) (.var 12))
                            (.sub (.add (.add (.var 5) (.var 1)) (.var 13)) (.var 9)))
                      (.add (.add (.sub (.var 10) (.var 14)) (.var 2)) (.var 6)))
                (.add (.sub (.add (.var 15) (.var 11)) (.var 7)) (.var 3))) rfl

private theorem qMul_assoc (a b c : QuatZ) : qMul (qMul a b) c = qMul a (qMul b c) := by
  apply qExt
  · exact qMul_assoc_comp a.w a.x a.y a.z b.w b.x b.y b.z c.w c.x c.y c.z
  · let ex : Nat → Int := fun
      | 0 => a.w * b.w * c.x | 1 => a.x * b.x * c.x | 2 => a.y * b.y * c.x | 3 => a.z * b.z * c.x
      | 4 => a.w * b.x * c.w | 5 => a.x * b.w * c.w | 6 => a.y * b.z * c.w | 7 => a.z * b.y * c.w
      | 8 => a.w * b.y * c.z | 9 => a.x * b.z * c.z | 10 => a.y * b.w * c.z | 11 => a.z * b.x * c.z
      | 12 => a.w * b.z * c.y | 13 => a.x * b.y * c.y | 14 => a.y * b.x * c.y | _ => a.z * b.w * c.y
    change (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) * c.x +
           (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) * c.w +
           (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) * c.z -
           (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) * c.y =
           a.w * (b.w * c.x + b.x * c.w + b.y * c.z - b.z * c.y) +
           a.x * (b.w * c.w - b.x * c.x - b.y * c.y - b.z * c.z) +
           a.y * (b.w * c.z + b.x * c.y - b.y * c.x + b.z * c.w) -
           a.z * (b.w * c.y - b.x * c.z + b.y * c.w + b.z * c.x)
    repeat first | rw [int_sub_mul] | rw [int_add_mul] | rw [int_mul_sub] | rw [int_mul_add] | rw [← int_mul_assoc]
    exact mpoly_eq ex
      (.sub (.add (.add (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.var 3))
                              (.sub (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)))
                        (.add (.add (.sub (.var 8) (.var 9)) (.var 10)) (.var 11)))
                  (.add (.sub (.add (.var 12) (.var 13)) (.var 14)) (.var 15)))
      (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 4)) (.var 8)) (.var 12))
                              (.sub (.sub (.sub (.var 5) (.var 1)) (.var 13)) (.var 9)))
                        (.add (.sub (.add (.var 10) (.var 14)) (.var 2)) (.var 6)))
                  (.add (.add (.sub (.var 15) (.var 11)) (.var 7)) (.var 3))) rfl
  · let ey : Nat → Int := fun
      | 0 => a.w * b.w * c.y | 1 => a.x * b.x * c.y | 2 => a.y * b.y * c.y | 3 => a.z * b.z * c.y
      | 4 => a.w * b.x * c.z | 5 => a.x * b.w * c.z | 6 => a.y * b.z * c.z | 7 => a.z * b.y * c.z
      | 8 => a.w * b.y * c.w | 9 => a.x * b.z * c.w | 10 => a.y * b.w * c.w | 11 => a.z * b.x * c.w
      | 12 => a.w * b.z * c.x | 13 => a.x * b.y * c.x | 14 => a.y * b.x * c.x | _ => a.z * b.w * c.x
    change (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) * c.y -
           (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) * c.z +
           (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) * c.w +
           (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) * c.x =
           a.w * (b.w * c.y - b.x * c.z + b.y * c.w + b.z * c.x) -
           a.x * (b.w * c.z + b.x * c.y - b.y * c.x + b.z * c.w) +
           a.y * (b.w * c.w - b.x * c.x - b.y * c.y - b.z * c.z) +
           a.z * (b.w * c.x + b.x * c.w + b.y * c.z - b.z * c.y)
    repeat first | rw [int_sub_mul] | rw [int_add_mul] | rw [int_mul_sub] | rw [int_mul_add] | rw [← int_mul_assoc]
    exact mpoly_eq ey
      (.add (.add (.sub (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.var 3))
                              (.sub (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)))
                        (.add (.add (.sub (.var 8) (.var 9)) (.var 10)) (.var 11)))
                  (.add (.sub (.add (.var 12) (.var 13)) (.var 14)) (.var 15)))
      (.add (.add (.sub (.add (.add (.sub (.var 0) (.var 4)) (.var 8)) (.var 12))
                              (.add (.sub (.add (.var 5) (.var 1)) (.var 13)) (.var 9)))
                        (.sub (.sub (.sub (.var 10) (.var 14)) (.var 2)) (.var 6)))
                  (.sub (.add (.add (.var 15) (.var 11)) (.var 7)) (.var 3))) rfl
  · let ez : Nat → Int := fun
      | 0 => a.w * b.w * c.z | 1 => a.x * b.x * c.z | 2 => a.y * b.y * c.z | 3 => a.z * b.z * c.z
      | 4 => a.w * b.x * c.y | 5 => a.x * b.w * c.y | 6 => a.y * b.z * c.y | 7 => a.z * b.y * c.y
      | 8 => a.w * b.y * c.x | 9 => a.x * b.z * c.x | 10 => a.y * b.w * c.x | 11 => a.z * b.x * c.x
      | 12 => a.w * b.z * c.w | 13 => a.x * b.y * c.w | 14 => a.y * b.x * c.w | _ => a.z * b.w * c.w
    change (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) * c.z +
           (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) * c.y -
           (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) * c.x +
           (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) * c.w =
           a.w * (b.w * c.z + b.x * c.y - b.y * c.x + b.z * c.w) +
           a.x * (b.w * c.y - b.x * c.z + b.y * c.w + b.z * c.x) -
           a.y * (b.w * c.x + b.x * c.w + b.y * c.z - b.z * c.y) +
           a.z * (b.w * c.w - b.x * c.x - b.y * c.y - b.z * c.z)
    repeat first | rw [int_sub_mul] | rw [int_add_mul] | rw [int_mul_sub] | rw [int_mul_add] | rw [← int_mul_assoc]
    exact mpoly_eq ez
      (.add (.sub (.add (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.var 3))
                              (.sub (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)))
                        (.add (.add (.sub (.var 8) (.var 9)) (.var 10)) (.var 11)))
                  (.add (.sub (.add (.var 12) (.var 13)) (.var 14)) (.var 15)))
      (.add (.sub (.add (.add (.sub (.add (.var 0) (.var 4)) (.var 8)) (.var 12))
                              (.add (.add (.sub (.var 5) (.var 1)) (.var 13)) (.var 9)))
                        (.sub (.add (.add (.var 10) (.var 14)) (.var 2)) (.var 6)))
                  (.sub (.sub (.sub (.var 15) (.var 11)) (.var 7)) (.var 3))) rfl

private theorem qConj_mul_anti (p q : QuatZ) : qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
  apply qExt
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))
      (.sub (.sub (.sub (.mul (.var 4) (.var 0)) (.mul (.neg (.var 5)) (.neg (.var 1)))) (.mul (.neg (.var 6)) (.neg (.var 2)))) (.mul (.neg (.var 7)) (.neg (.var 3)))) rfl
  · exact mpoly_eq env
      (.neg (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))))
      (.sub (.add (.add (.mul (.var 4) (.neg (.var 1))) (.mul (.neg (.var 5)) (.var 0))) (.mul (.neg (.var 6)) (.neg (.var 3)))) (.mul (.neg (.var 7)) (.neg (.var 2)))) rfl
  · exact mpoly_eq env
      (.neg (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))))
      (.add (.add (.sub (.mul (.var 4) (.neg (.var 2))) (.mul (.neg (.var 5)) (.neg (.var 3)))) (.mul (.neg (.var 6)) (.var 0))) (.mul (.neg (.var 7)) (.neg (.var 1)))) rfl
  · exact mpoly_eq env
      (.neg (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))))
      (.add (.sub (.add (.mul (.var 4) (.neg (.var 3))) (.mul (.neg (.var 5)) (.neg (.var 2)))) (.mul (.neg (.var 6)) (.neg (.var 1)))) (.mul (.neg (.var 7)) (.var 0))) rfl

private theorem qMul_qConj_eq_scalar (p : QuatZ) :
    qMul p (qConj p) = { w := qNorm p, x := 0, y := 0, z := 0 } := by
  let env : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | _ => p.z
  apply qExt
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.neg (.var 1)))) (.mul (.var 2) (.neg (.var 2)))) (.mul (.var 3) (.neg (.var 3))))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · exact mpoly_eq env
      (.sub (.add (.add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0))) (.mul (.var 2) (.neg (.var 3)))) (.mul (.var 3) (.neg (.var 2)))) (.const 0) rfl
  · exact mpoly_eq env
      (.add (.add (.sub (.mul (.var 0) (.neg (.var 2))) (.mul (.var 1) (.neg (.var 3)))) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.neg (.var 1)))) (.const 0) rfl
  · exact mpoly_eq env
      (.add (.sub (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.neg (.var 2)))) (.mul (.var 2) (.neg (.var 1)))) (.mul (.var 3) (.var 0))) (.const 0) rfl

private theorem qMul_scalar_mid (p r : QuatZ) (s : Int) :
    qMul p (qMul { w := s, x := 0, y := 0, z := 0 } r) =
    { w := s * (qMul p r).w, x := s * (qMul p r).x,
      y := s * (qMul p r).y, z := s * (qMul p r).z } := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => r.w | 5 => r.x | 6 => r.y | 7 => r.z | _ => s
  apply qExt
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.sub (.sub (.sub (.mul (.var 8) (.var 4)) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 7))))
                        (.mul (.var 1) (.sub (.add (.add (.mul (.var 8) (.var 5)) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 6)))))
                  (.mul (.var 2) (.add (.add (.sub (.mul (.var 8) (.var 6)) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 5)))))
            (.mul (.var 3) (.add (.sub (.add (.mul (.var 8) (.var 7)) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 4)))))
      (.mul (.var 8) (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) rfl
  · exact mpoly_eq env
      (.sub (.add (.add (.mul (.var 0) (.sub (.add (.add (.mul (.var 8) (.var 5)) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 6))))
                        (.mul (.var 1) (.sub (.sub (.sub (.mul (.var 8) (.var 4)) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 7)))))
                  (.mul (.var 2) (.add (.sub (.add (.mul (.var 8) (.var 7)) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 4)))))
            (.mul (.var 3) (.add (.add (.sub (.mul (.var 8) (.var 6)) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 5)))))
      (.mul (.var 8) (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6)))) rfl
  · exact mpoly_eq env
      (.add (.add (.sub (.mul (.var 0) (.add (.add (.sub (.mul (.var 8) (.var 6)) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 5))))
                        (.mul (.var 1) (.add (.sub (.add (.mul (.var 8) (.var 7)) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 4)))))
                  (.mul (.var 2) (.sub (.sub (.sub (.mul (.var 8) (.var 4)) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 7)))))
            (.mul (.var 3) (.sub (.add (.add (.mul (.var 8) (.var 5)) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 6)))))
      (.mul (.var 8) (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5)))) rfl
  · exact mpoly_eq env
      (.add (.sub (.add (.mul (.var 0) (.add (.sub (.add (.mul (.var 8) (.var 7)) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 4))))
                        (.mul (.var 1) (.add (.add (.sub (.mul (.var 8) (.var 6)) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 5)))))
                  (.mul (.var 2) (.sub (.add (.add (.mul (.var 8) (.var 5)) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 7))) (.mul (.const 0) (.var 6)))))
            (.mul (.var 3) (.sub (.sub (.sub (.mul (.var 8) (.var 4)) (.mul (.const 0) (.var 5))) (.mul (.const 0) (.var 6))) (.mul (.const 0) (.var 7)))))
      (.mul (.var 8) (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4)))) rfl

/-- Euler 4-square identity (reused from M29). -/
private theorem qNorm_mul (p q : QuatZ) :
    qNorm (qMul p q) = qNorm p * qNorm q := by
  have h1 : qNorm (qMul p q) = (qMul (qMul p q) (qConj (qMul p q))).w :=
    (congrArg QuatZ.w (qMul_qConj_eq_scalar (qMul p q))).symm
  rw [h1, qConj_mul_anti, qMul_assoc p q (qMul (qConj q) (qConj p)),
      ← qMul_assoc q (qConj q) (qConj p), qMul_qConj_eq_scalar q,
      qMul_scalar_mid p (qConj p) (qNorm q)]
  dsimp only
  rw [congrArg QuatZ.w (qMul_qConj_eq_scalar p), int_mul_comm]

def qAdd (p q : QuatZ) : QuatZ :=
  { w := p.w + q.w, x := p.x + q.x, y := p.y + q.y, z := p.z + q.z }
def qSub (p q : QuatZ) : QuatZ :=
  { w := p.w - q.w, x := p.x - q.x, y := p.y - q.y, z := p.z - q.z }
def qNeg (p : QuatZ) : QuatZ := { w := -p.w, x := -p.x, y := -p.y, z := -p.z }
def qScalar (s : Int) : QuatZ := { w := s, x := 0, y := 0, z := 0 }

private theorem qConj_invol (p : QuatZ) : qConj (qConj p) = p := by
  apply qExt
  · rfl
  · exact mpoly_eq (fun _ => p.x) (.neg (.neg (.var 0))) (.var 0) rfl
  · exact mpoly_eq (fun _ => p.y) (.neg (.neg (.var 0))) (.var 0) rfl
  · exact mpoly_eq (fun _ => p.z) (.neg (.neg (.var 0))) (.var 0) rfl

private theorem qConj_add (p q : QuatZ) : qConj (qAdd p q) = qAdd (qConj p) (qConj q) := by
  apply qExt
  · rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl

private theorem qConj_sub (p q : QuatZ) : qConj (qSub p q) = qSub (qConj p) (qConj q) := by
  apply qExt
  · rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl

private theorem qConj_neg (p : QuatZ) : qConj (qNeg p) = qNeg (qConj p) := by
  apply qExt
  · rfl
  · rfl
  · rfl
  · rfl

private theorem qMul_add_left (p q r : QuatZ) : qMul p (qAdd q r) = qAdd (qMul p q) (qMul p r) := by
  let e : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z
    | 8 => r.w | 9 => r.x | 10 => r.y | _ => r.z
  apply qExt
  · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 0) (.add (.var 4) (.var 8))) (.mul (.var 1) (.add (.var 5) (.var 9)))) (.mul (.var 2) (.add (.var 6) (.var 10)))) (.mul (.var 3) (.add (.var 7) (.var 11))))
      (.add (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.sub (.sub (.sub (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))) (.mul (.var 3) (.var 11)))) rfl
  · exact mpoly_eq e (.sub (.add (.add (.mul (.var 0) (.add (.var 5) (.var 9))) (.mul (.var 1) (.add (.var 4) (.var 8)))) (.mul (.var 2) (.add (.var 7) (.var 11)))) (.mul (.var 3) (.add (.var 6) (.var 10))))
      (.add (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.sub (.add (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.mul (.var 2) (.var 11))) (.mul (.var 3) (.var 10)))) rfl
  · exact mpoly_eq e (.add (.add (.sub (.mul (.var 0) (.add (.var 6) (.var 10))) (.mul (.var 1) (.add (.var 7) (.var 11)))) (.mul (.var 2) (.add (.var 4) (.var 8)))) (.mul (.var 3) (.add (.var 5) (.var 9))))
      (.add (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.add (.add (.sub (.mul (.var 0) (.var 10)) (.mul (.var 1) (.var 11))) (.mul (.var 2) (.var 8))) (.mul (.var 3) (.var 9)))) rfl
  · exact mpoly_eq e (.add (.sub (.add (.mul (.var 0) (.add (.var 7) (.var 11))) (.mul (.var 1) (.add (.var 6) (.var 10)))) (.mul (.var 2) (.add (.var 5) (.var 9)))) (.mul (.var 3) (.add (.var 4) (.var 8))))
      (.add (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.add (.sub (.add (.mul (.var 0) (.var 11)) (.mul (.var 1) (.var 10))) (.mul (.var 2) (.var 9))) (.mul (.var 3) (.var 8)))) rfl

private theorem qMul_add_right (p q r : QuatZ) : qMul (qAdd p q) r = qAdd (qMul p r) (qMul q r) := by
  have h := congrArg qConj (qMul_add_left (qConj r) (qConj p) (qConj q))
  rw [qConj_mul_anti, qConj_add, qConj_add, qConj_mul_anti, qConj_mul_anti, qConj_invol, qConj_invol, qConj_invol] at h
  exact h

private theorem qMul_sub_left (p q r : QuatZ) : qMul p (qSub q r) = qSub (qMul p q) (qMul p r) := by
  let e : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z
    | 8 => r.w | 9 => r.x | 10 => r.y | _ => r.z
  apply qExt
  · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 0) (.sub (.var 4) (.var 8))) (.mul (.var 1) (.sub (.var 5) (.var 9)))) (.mul (.var 2) (.sub (.var 6) (.var 10)))) (.mul (.var 3) (.sub (.var 7) (.var 11))))
      (.sub (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.sub (.sub (.sub (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))) (.mul (.var 3) (.var 11)))) rfl
  · exact mpoly_eq e (.sub (.add (.add (.mul (.var 0) (.sub (.var 5) (.var 9))) (.mul (.var 1) (.sub (.var 4) (.var 8)))) (.mul (.var 2) (.sub (.var 7) (.var 11)))) (.mul (.var 3) (.sub (.var 6) (.var 10))))
      (.sub (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.sub (.add (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.mul (.var 2) (.var 11))) (.mul (.var 3) (.var 10)))) rfl
  · exact mpoly_eq e (.add (.add (.sub (.mul (.var 0) (.sub (.var 6) (.var 10))) (.mul (.var 1) (.sub (.var 7) (.var 11)))) (.mul (.var 2) (.sub (.var 4) (.var 8)))) (.mul (.var 3) (.sub (.var 5) (.var 9))))
      (.sub (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.add (.add (.sub (.mul (.var 0) (.var 10)) (.mul (.var 1) (.var 11))) (.mul (.var 2) (.var 8))) (.mul (.var 3) (.var 9)))) rfl
  · exact mpoly_eq e (.add (.sub (.add (.mul (.var 0) (.sub (.var 7) (.var 11))) (.mul (.var 1) (.sub (.var 6) (.var 10)))) (.mul (.var 2) (.sub (.var 5) (.var 9)))) (.mul (.var 3) (.sub (.var 4) (.var 8))))
      (.sub (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.add (.sub (.add (.mul (.var 0) (.var 11)) (.mul (.var 1) (.var 10))) (.mul (.var 2) (.var 9))) (.mul (.var 3) (.var 8)))) rfl

private theorem qMul_sub_right (p q r : QuatZ) : qMul (qSub p q) r = qSub (qMul p r) (qMul q r) := by
  have h := congrArg qConj (qMul_sub_left (qConj r) (qConj p) (qConj q))
  rw [qConj_mul_anti, qConj_sub, qConj_sub, qConj_mul_anti, qConj_mul_anti, qConj_invol, qConj_invol, qConj_invol] at h
  exact h

private theorem qMul_neg_left (p q : QuatZ) : qMul (qNeg p) q = qNeg (qMul p q) := by
  let e : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
  apply qExt
  · exact mpoly_eq e (.sub (.sub (.sub (.mul (.neg (.var 0)) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.mul (.neg (.var 2)) (.var 6))) (.mul (.neg (.var 3)) (.var 7)))
      (.neg (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) rfl
  · exact mpoly_eq e (.sub (.add (.add (.mul (.neg (.var 0)) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.mul (.neg (.var 2)) (.var 7))) (.mul (.neg (.var 3)) (.var 6)))
      (.neg (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6)))) rfl
  · exact mpoly_eq e (.add (.add (.sub (.mul (.neg (.var 0)) (.var 6)) (.mul (.neg (.var 1)) (.var 7))) (.mul (.neg (.var 2)) (.var 4))) (.mul (.neg (.var 3)) (.var 5)))
      (.neg (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5)))) rfl
  · exact mpoly_eq e (.add (.sub (.add (.mul (.neg (.var 0)) (.var 7)) (.mul (.neg (.var 1)) (.var 6))) (.mul (.neg (.var 2)) (.var 5))) (.mul (.neg (.var 3)) (.var 4)))
      (.neg (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4)))) rfl

private theorem qMul_neg_right (p q : QuatZ) : qMul p (qNeg q) = qNeg (qMul p q) := by
  have h := congrArg qConj (qMul_neg_left (qConj q) (qConj p))
  rw [qConj_mul_anti, qConj_neg, qConj_neg, qConj_mul_anti, qConj_invol, qConj_invol] at h
  exact h

private theorem qAdd_qConj (p : QuatZ) : qAdd p (qConj p) = qScalar (2 * p.w) := by
  apply qExt
  · exact mpoly_eq (fun _ => p.w) (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl
  · exact mpoly_eq (fun _ => p.x) (.add (.var 0) (.neg (.var 0))) (.const 0) rfl
  · exact mpoly_eq (fun _ => p.y) (.add (.var 0) (.neg (.var 0))) (.const 0) rfl
  · exact mpoly_eq (fun _ => p.z) (.add (.var 0) (.neg (.var 0))) (.const 0) rfl

private theorem qConj_mul_self (p : QuatZ) : qMul (qConj p) p = qScalar (qNorm p) := by
  let e : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | _ => p.z
  apply qExt
  · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.var 1))) (.mul (.neg (.var 2)) (.var 2))) (.mul (.neg (.var 3)) (.var 3)))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · exact mpoly_eq e (.sub (.add (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 1)) (.var 0))) (.mul (.neg (.var 2)) (.var 3))) (.mul (.neg (.var 3)) (.var 2))) (.const 0) rfl
  · exact mpoly_eq e (.add (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.mul (.neg (.var 2)) (.var 0))) (.mul (.neg (.var 3)) (.var 1))) (.const 0) rfl
  · exact mpoly_eq e (.add (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.mul (.neg (.var 2)) (.var 1))) (.mul (.neg (.var 3)) (.var 0))) (.const 0) rfl

private theorem qScalar_comm (s : Int) (p : QuatZ) : qMul (qScalar s) p = qMul p (qScalar s) := by
  let e : Nat → Int := fun | 0 => s | 1 => p.w | 2 => p.x | 3 => p.y | _ => p.z
  apply qExt
  · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 0) (.var 1)) (.mul (.const 0) (.var 2))) (.mul (.const 0) (.var 3))) (.mul (.const 0) (.var 4)))
      (.sub (.sub (.sub (.mul (.var 1) (.var 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.const 0))) rfl
  · exact mpoly_eq e (.sub (.add (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 3)))
      (.sub (.add (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.const 0))) rfl
  · exact mpoly_eq e (.add (.add (.sub (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 2)))
      (.add (.add (.sub (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.var 0))) (.mul (.var 4) (.const 0))) rfl
  · exact mpoly_eq e (.add (.sub (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3))) (.mul (.const 0) (.var 2))) (.mul (.const 0) (.var 1)))
      (.add (.sub (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.var 0))) rfl

/-- Cayley–Dickson `CD3` octonion `(a, b) · (c, d) = (a c − d̄ b, d a + b c̄)`. -/
structure OctZ where
  lo : QuatZ
  hi : QuatZ

private theorem oExt {x y : OctZ} (hlo : x.lo = y.lo) (hhi : x.hi = y.hi) : x = y := by
  cases x; cases y; dsimp at hlo hhi; rw [hlo, hhi]

def oMul (x y : OctZ) : OctZ :=
  { lo := qSub (qMul x.lo y.lo) (qMul (qConj y.hi) x.hi)
    hi := qAdd (qMul y.hi x.lo) (qMul x.hi (qConj y.lo)) }

def oConj (x : OctZ) : OctZ := { lo := qConj x.lo, hi := qNeg x.hi }

private theorem oConj_invol (x : OctZ) : oConj (oConj x) = x := by
  apply oExt
  · exact qConj_invol x.lo
  · apply qExt
    · exact mpoly_eq (fun _ => x.hi.w) (.neg (.neg (.var 0))) (.var 0) rfl
    · exact mpoly_eq (fun _ => x.hi.x) (.neg (.neg (.var 0))) (.var 0) rfl
    · exact mpoly_eq (fun _ => x.hi.y) (.neg (.neg (.var 0))) (.var 0) rfl
    · exact mpoly_eq (fun _ => x.hi.z) (.neg (.neg (.var 0))) (.var 0) rfl

private theorem qNeg_neg (p : QuatZ) : qNeg (qNeg p) = p := by
  apply qExt
  · exact mpoly_eq (fun _ => p.w) (.neg (.neg (.var 0))) (.var 0) rfl
  · exact mpoly_eq (fun _ => p.x) (.neg (.neg (.var 0))) (.var 0) rfl
  · exact mpoly_eq (fun _ => p.y) (.neg (.neg (.var 0))) (.var 0) rfl
  · exact mpoly_eq (fun _ => p.z) (.neg (.neg (.var 0))) (.var 0) rfl

private theorem qNeg_add (p q : QuatZ) : qNeg (qAdd p q) = qAdd (qNeg q) (qNeg p) := by
  apply qExt
  · exact mpoly_eq (fun | 0 => p.w | _ => q.w) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 1)) (.neg (.var 0))) rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 1)) (.neg (.var 0))) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 1)) (.neg (.var 0))) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 1)) (.neg (.var 0))) rfl

private theorem oConj_mul_anti (x y : OctZ) : oConj (oMul x y) = oMul (oConj y) (oConj x) := by
  apply oExt
  · dsimp [oConj, oMul]
    rw [qConj_sub, qConj_mul_anti, qConj_mul_anti, qConj_invol, qConj_neg, qMul_neg_left, qMul_neg_right, qNeg_neg]
  · dsimp [oConj, oMul]
    rw [qConj_invol, qMul_neg_left, qMul_neg_left, qNeg_add]

/-- Theorem 1 (`das-hypercomplex-matrix-agi`): **Universal `CD3` octonion left-alternativity**
`(x · x) · y = x · (x · y)` for **ALL** `x, y : OctZ` (upgrades `M31` Thm 6 concrete witness!). -/
theorem octonion_cd3_left_alternativity_universal (x y : OctZ) :
    oMul (oMul x x) y = oMul x (oMul x y) := by
  have q_rearr_lo : ∀ p q r s : QuatZ,
      qSub (qMul (qSub p q) r) s = qSub (qMul p r) (qAdd (qMul q r) s) := fun p q r s => by
    rw [qMul_sub_right]
    apply qExt
    · exact mpoly_eq (fun | 0 => (qMul p r).w | 1 => (qMul q r).w | _ => s.w) (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.var 0) (.add (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => (qMul p r).x | 1 => (qMul q r).x | _ => s.x) (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.var 0) (.add (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => (qMul p r).y | 1 => (qMul q r).y | _ => s.y) (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.var 0) (.add (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => (qMul p r).z | 1 => (qMul q r).z | _ => s.z) (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.sub (.var 0) (.add (.var 1) (.var 2))) rfl
  have q_lo_rearrange : ∀ p q r s t : QuatZ,
      qAdd s t = r → qSub p (qAdd q r) = qSub (qSub p s) (qAdd t q) := fun p q r s t h => by
    rw [← h]
    apply qExt
    · exact mpoly_eq (fun | 0 => p.w | 1 => q.w | 2 => s.w | _ => t.w) (.sub (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.sub (.sub (.var 0) (.var 2)) (.add (.var 3) (.var 1))) rfl
    · exact mpoly_eq (fun | 0 => p.x | 1 => q.x | 2 => s.x | _ => t.x) (.sub (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.sub (.sub (.var 0) (.var 2)) (.add (.var 3) (.var 1))) rfl
    · exact mpoly_eq (fun | 0 => p.y | 1 => q.y | 2 => s.y | _ => t.y) (.sub (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.sub (.sub (.var 0) (.var 2)) (.add (.var 3) (.var 1))) rfl
    · exact mpoly_eq (fun | 0 => p.z | 1 => q.z | 2 => s.z | _ => t.z) (.sub (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.sub (.sub (.var 0) (.var 2)) (.add (.var 3) (.var 1))) rfl
  have q_hi_rearrange : ∀ p q r s t : QuatZ,
      qAdd s t = r → qAdd (qSub p q) r = qAdd (qAdd p s) (qSub t q) := fun p q r s t h => by
    rw [← h]
    apply qExt
    · exact mpoly_eq (fun | 0 => p.w | 1 => q.w | 2 => s.w | _ => t.w) (.add (.sub (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.sub (.var 3) (.var 1))) rfl
    · exact mpoly_eq (fun | 0 => p.x | 1 => q.x | 2 => s.x | _ => t.x) (.add (.sub (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.sub (.var 3) (.var 1))) rfl
    · exact mpoly_eq (fun | 0 => p.y | 1 => q.y | 2 => s.y | _ => t.y) (.add (.sub (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.sub (.var 3) (.var 1))) rfl
    · exact mpoly_eq (fun | 0 => p.z | 1 => q.z | 2 => s.z | _ => t.z) (.add (.sub (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.sub (.var 3) (.var 1))) rfl
  let a := x.lo; let b := x.hi; let c := y.lo; let d := y.hi
  have hba_eq : qAdd (qMul b a) (qMul b (qConj a)) = qMul (qScalar (2 * a.w)) b := by
    rw [← qMul_add_left, qAdd_qConj, ← qScalar_comm]
  apply oExt
  · -- .lo component:
    change qSub (qMul (qSub (qMul a a) (qMul (qConj b) b)) c) (qMul (qConj d) (qAdd (qMul b a) (qMul b (qConj a)))) =
           qSub (qMul a (qSub (qMul a c) (qMul (qConj d) b))) (qMul (qConj (qAdd (qMul d a) (qMul b (qConj c)))) b)
    have h1 : qMul (qConj d) (qAdd (qMul b a) (qMul b (qConj a))) =
              qMul (qScalar (2 * a.w)) (qMul (qConj d) b) := by
      rw [hba_eq, ← qMul_assoc, ← qScalar_comm (2 * a.w) (qConj d), qMul_assoc]
    have h2 : qAdd (qMul a (qMul (qConj d) b)) (qMul (qConj a) (qMul (qConj d) b)) =
              qMul (qScalar (2 * a.w)) (qMul (qConj d) b) := by
      rw [← qMul_add_right, qAdd_qConj]
    rw [q_rearr_lo, qMul_assoc a a c, qConj_mul_self b, h1]
    rw [qMul_sub_left, qConj_add, qConj_mul_anti, qConj_mul_anti, qConj_invol,
        qMul_add_right, qMul_assoc (qConj a) (qConj d) b, qMul_assoc c (qConj b) b,
        qConj_mul_self b, ← qScalar_comm (qNorm b) c]
    exact q_lo_rearrange _ _ _ _ _ h2
  · -- .hi component:
    change qAdd (qMul d (qSub (qMul a a) (qMul (qConj b) b))) (qMul (qAdd (qMul b a) (qMul b (qConj a))) (qConj c)) =
           qAdd (qMul (qAdd (qMul d a) (qMul b (qConj c))) a) (qMul b (qConj (qSub (qMul a c) (qMul (qConj d) b))))
    have h1 : qMul (qAdd (qMul b a) (qMul b (qConj a))) (qConj c) =
              qMul (qScalar (2 * a.w)) (qMul b (qConj c)) := by
      rw [hba_eq, qMul_assoc]
    have h2 : qAdd (qMul (qMul b (qConj c)) a) (qMul (qMul b (qConj c)) (qConj a)) =
              qMul (qScalar (2 * a.w)) (qMul b (qConj c)) := by
      rw [← qMul_add_left, qAdd_qConj, ← qScalar_comm]
    rw [qMul_sub_left d (qMul a a) (qMul (qConj b) b), ← qMul_assoc d a a,
        qConj_mul_self b, ← qScalar_comm (qNorm b) d, h1]
    rw [qMul_add_right (qMul d a) (qMul b (qConj c)) a,
        qConj_sub, qConj_mul_anti, qConj_mul_anti, qConj_invol,
        qMul_sub_left b, ← qMul_assoc b (qConj c) (qConj a),
        ← qMul_assoc b (qConj b) d, qMul_qConj_eq_scalar b]
    exact q_hi_rearrange _ _ _ _ _ h2

/-- Theorem 2 (`das-hypercomplex-matrix-agi`): **Universal `CD3` octonion right-alternativity**
`(y · x) · x = y · (x · x)` for **ALL** `x, y : OctZ`, derived via `oConj` anti-homomorphism. -/
theorem octonion_cd3_right_alternativity_universal (x y : OctZ) :
    oMul (oMul y x) x = oMul y (oMul x x) := by
  have h := congrArg oConj (octonion_cd3_left_alternativity_universal (oConj x) (oConj y))
  rw [oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_invol, oConj_invol] at h
  exact h.symm

/-! ## 2. `Mat3Z` Non-Commutative Delta Rule & Intertwining Fold (Theorems 3–4) -/

structure Mat3Z where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int

structure Vec3Z where
  x0 : Int
  x1 : Int
  x2 : Int

private theorem m3Ext {A B : Mat3Z}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01) (h02 : A.a02 = B.a02)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h20 : A.a20 = B.a20) (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B
  dsimp at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]

private theorem v3Ext {u v : Vec3Z} (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) : u = v := by
  cases u; cases v; dsimp at h0 h1 h2; rw [h0, h1, h2]

def m3Zero : Mat3Z := ⟨0,0,0, 0,0,0, 0,0,0⟩
def m3Id   : Mat3Z := ⟨1,0,0, 0,1,0, 0,0,1⟩

def m3Add (A B : Mat3Z) : Mat3Z :=
  ⟨A.a00+B.a00, A.a01+B.a01, A.a02+B.a02,
   A.a10+B.a10, A.a11+B.a11, A.a12+B.a12,
   A.a20+B.a20, A.a21+B.a21, A.a22+B.a22⟩

def m3Sub (A B : Mat3Z) : Mat3Z :=
  ⟨A.a00-B.a00, A.a01-B.a01, A.a02-B.a02,
   A.a10-B.a10, A.a11-B.a11, A.a12-B.a12,
   A.a20-B.a20, A.a21-B.a21, A.a22-B.a22⟩

def m3Mul (A B : Mat3Z) : Mat3Z :=
  ⟨A.a00*B.a00 + A.a01*B.a10 + A.a02*B.a20,
   A.a00*B.a01 + A.a01*B.a11 + A.a02*B.a21,
   A.a00*B.a02 + A.a01*B.a12 + A.a02*B.a22,
   A.a10*B.a00 + A.a11*B.a10 + A.a12*B.a20,
   A.a10*B.a01 + A.a11*B.a11 + A.a12*B.a21,
   A.a10*B.a02 + A.a11*B.a12 + A.a12*B.a22,
   A.a20*B.a00 + A.a21*B.a10 + A.a22*B.a20,
   A.a20*B.a01 + A.a21*B.a11 + A.a22*B.a21,
   A.a20*B.a02 + A.a21*B.a12 + A.a22*B.a22⟩

def m3Pow (A : Mat3Z) : Nat → Mat3Z
  | 0 => m3Id
  | n + 1 => m3Mul A (m3Pow A n)

def m3VecMul (A : Mat3Z) (v : Vec3Z) : Vec3Z :=
  ⟨A.a00*v.x0 + A.a01*v.x1 + A.a02*v.x2,
   A.a10*v.x0 + A.a11*v.x1 + A.a12*v.x2,
   A.a20*v.x0 + A.a21*v.x1 + A.a22*v.x2⟩

def v3Dot (u v : Vec3Z) : Int := u.x0*v.x0 + u.x1*v.x1 + u.x2*v.x2
def v3NormSq (v : Vec3Z) : Int := v.x0*v.x0 + v.x1*v.x1 + v.x2*v.x2
def v3Scale (s : Int) (v : Vec3Z) : Vec3Z := ⟨s*v.x0, s*v.x1, s*v.x2⟩

def m3DeltaOp (d eta : Int) (k : Vec3Z) : Mat3Z :=
  ⟨d - eta*k.x0*k.x0, -(eta*k.x0*k.x1), -(eta*k.x0*k.x2),
   -(eta*k.x1*k.x0), d - eta*k.x1*k.x1, -(eta*k.x1*k.x2),
   -(eta*k.x2*k.x0), -(eta*k.x2*k.x1), d - eta*k.x2*k.x2⟩

private theorem dot3_mul_assoc (a0 a1 a2 b00 b01 b02 b10 b11 b12 b20 b21 b22 c0 c1 c2 : Int) :
    (a0*b00 + a1*b10 + a2*b20)*c0 + (a0*b01 + a1*b11 + a2*b21)*c1 + (a0*b02 + a1*b12 + a2*b22)*c2 =
    a0*(b00*c0 + b01*c1 + b02*c2) + a1*(b10*c0 + b11*c1 + b12*c2) + a2*(b20*c0 + b21*c1 + b22*c2) := by
  let e : Nat → Int := fun
    | 0 => a0*b00*c0 | 1 => a1*b10*c0 | 2 => a2*b20*c0
    | 3 => a0*b01*c1 | 4 => a1*b11*c1 | 5 => a2*b21*c1
    | 6 => a0*b02*c2 | 7 => a1*b12*c2 | _ => a2*b22*c2
  repeat first | rw [int_add_mul] | rw [int_mul_add] | rw [← int_mul_assoc]
  exact mpoly_eq e
    (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 3) (.var 4)) (.var 5))) (.add (.add (.var 6) (.var 7)) (.var 8)))
    (.add (.add (.add (.add (.var 0) (.var 3)) (.var 6)) (.add (.add (.var 1) (.var 4)) (.var 7))) (.add (.add (.var 2) (.var 5)) (.var 8))) rfl

private theorem dot3_sub_left (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    a0*(b0 - c0) + a1*(b1 - c1) + a2*(b2 - c2) = (a0*b0 + a1*b1 + a2*b2) - (a0*c0 + a1*c1 + a2*c2) :=
  mpoly_eq (fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2)
    (.add (.add (.mul (.var 0) (.sub (.var 3) (.var 6))) (.mul (.var 1) (.sub (.var 4) (.var 7)))) (.mul (.var 2) (.sub (.var 5) (.var 8))))
    (.sub (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
          (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))) rfl

private theorem dot3_sub_right (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    (a0 - b0)*c0 + (a1 - b1)*c1 + (a2 - b2)*c2 = (a0*c0 + a1*c1 + a2*c2) - (b0*c0 + b1*c1 + b2*c2) :=
  mpoly_eq (fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2)
    (.add (.add (.mul (.sub (.var 0) (.var 3)) (.var 6)) (.mul (.sub (.var 1) (.var 4)) (.var 7))) (.mul (.sub (.var 2) (.var 5)) (.var 8)))
    (.sub (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
          (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8)))) rfl

private theorem m3Mul_assoc (A B C : Mat3Z) : m3Mul (m3Mul A B) C = m3Mul A (m3Mul B C) := by
  apply m3Ext <;> exact dot3_mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem m3Mul_sub_left (A B C : Mat3Z) : m3Mul A (m3Sub B C) = m3Sub (m3Mul A B) (m3Mul A C) := by
  apply m3Ext <;> exact dot3_sub_left _ _ _ _ _ _ _ _ _

private theorem m3Mul_sub_right (A B C : Mat3Z) : m3Mul (m3Sub A B) C = m3Sub (m3Mul A C) (m3Mul B C) := by
  apply m3Ext <;> exact dot3_sub_right _ _ _ _ _ _ _ _ _

private theorem m3Id_mul_entry (a b c : Int) : 1*a + 0*b + 0*c = a :=
  mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.add (.add (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 2))) (.var 0) rfl
private theorem m3Id_mul_entry2 (a b c : Int) : 0*a + 1*b + 0*c = b :=
  mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1))) (.mul (.const 0) (.var 2))) (.var 1) rfl
private theorem m3Id_mul_entry3 (a b c : Int) : 0*a + 0*b + 1*c = c :=
  mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 1))) (.mul (.const 1) (.var 2))) (.var 2) rfl
private theorem m3Mul_id_entry1 (a b c : Int) : a*1 + b*0 + c*0 = a :=
  mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.var 0) rfl
private theorem m3Mul_id_entry2 (a b c : Int) : a*0 + b*1 + c*0 = b :=
  mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.mul (.var 2) (.const 0))) (.var 1) rfl
private theorem m3Mul_id_entry3 (a b c : Int) : a*0 + b*0 + c*1 = c :=
  mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 1))) (.var 2) rfl

private theorem m3Mul_id_left (A : Mat3Z) : m3Mul m3Id A = A := by
  apply m3Ext
  · exact m3Id_mul_entry _ _ _
  · exact m3Id_mul_entry _ _ _
  · exact m3Id_mul_entry _ _ _
  · exact m3Id_mul_entry2 _ _ _
  · exact m3Id_mul_entry2 _ _ _
  · exact m3Id_mul_entry2 _ _ _
  · exact m3Id_mul_entry3 _ _ _
  · exact m3Id_mul_entry3 _ _ _
  · exact m3Id_mul_entry3 _ _ _

private theorem m3Mul_id_right (A : Mat3Z) : m3Mul A m3Id = A := by
  apply m3Ext
  · exact m3Mul_id_entry1 _ _ _
  · exact m3Mul_id_entry2 _ _ _
  · exact m3Mul_id_entry3 _ _ _
  · exact m3Mul_id_entry1 _ _ _
  · exact m3Mul_id_entry2 _ _ _
  · exact m3Mul_id_entry3 _ _ _
  · exact m3Mul_id_entry1 _ _ _
  · exact m3Mul_id_entry2 _ _ _
  · exact m3Mul_id_entry3 _ _ _

private theorem m3Mul_pow_comm (B : Mat3Z) : ∀ n : Nat, m3Mul B (m3Pow B n) = m3Mul (m3Pow B n) B
  | 0 => (m3Mul_id_right B).trans (m3Mul_id_left B).symm
  | n + 1 => by
    change m3Mul B (m3Mul B (m3Pow B n)) = m3Mul (m3Mul B (m3Pow B n)) B
    rw [m3Mul_assoc B (m3Pow B n) B, ← m3Mul_pow_comm B n]

/-- Theorem 3 (`das-distinction-foundations`): Full `Mat3Z` (`3×3`) denominator-free delta-rule
operator `M = d I₃ − η k kᵀ` satisfies exact norm identity, orthogonal preservation, contraction,
strict contraction, and strict amplification for ALL `d, η : Int` and ALL `k, v : Vec3Z`! -/
theorem mat3_delta_contraction_and_amplification (d eta : Int) (k v : Vec3Z) :
    let M := m3DeltaOp d eta k
    let kv := v3Dot k v
    let kn2 := v3NormSq k
    (v3NormSq (m3VecMul M v) = d * d * v3NormSq v - eta * (2 * d - eta * kn2) * (kv * kv)) ∧
    (kv = 0 → m3VecMul M v = v3Scale d v) ∧
    (0 ≤ eta → eta * kn2 ≤ 2 * d → v3NormSq (m3VecMul M v) ≤ d * d * v3NormSq v) ∧
    (0 < eta → eta * kn2 < 2 * d → kv ≠ 0 → v3NormSq (m3VecMul M v) < d * d * v3NormSq v) ∧
    (0 < eta → 2 * d < eta * kn2 → kv ≠ 0 → d * d * v3NormSq v < v3NormSq (m3VecMul M v)) := by
  have h0 : (m3VecMul (m3DeltaOp d eta k) v).x0 = d * v.x0 - eta * k.x0 * v3Dot k v :=
    mpoly_eq (fun | 0 => d | 1 => eta | 2 => k.x0 | 3 => k.x1 | 4 => k.x2 | 5 => v.x0 | 6 => v.x1 | _ => v.x2)
      (.add (.add (.mul (.sub (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 2))) (.var 5))
                  (.mul (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.var 6)))
            (.mul (.neg (.mul (.mul (.var 1) (.var 2)) (.var 4))) (.var 7)))
      (.sub (.mul (.var 0) (.var 5)) (.mul (.mul (.var 1) (.var 2)) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 7))))) rfl
  have h1 : (m3VecMul (m3DeltaOp d eta k) v).x1 = d * v.x1 - eta * k.x1 * v3Dot k v :=
    mpoly_eq (fun | 0 => d | 1 => eta | 2 => k.x0 | 3 => k.x1 | 4 => k.x2 | 5 => v.x0 | 6 => v.x1 | _ => v.x2)
      (.add (.add (.mul (.neg (.mul (.mul (.var 1) (.var 3)) (.var 2))) (.var 5))
                  (.mul (.sub (.var 0) (.mul (.mul (.var 1) (.var 3)) (.var 3))) (.var 6)))
            (.mul (.neg (.mul (.mul (.var 1) (.var 3)) (.var 4))) (.var 7)))
      (.sub (.mul (.var 0) (.var 6)) (.mul (.mul (.var 1) (.var 3)) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 7))))) rfl
  have h2 : (m3VecMul (m3DeltaOp d eta k) v).x2 = d * v.x2 - eta * k.x2 * v3Dot k v :=
    mpoly_eq (fun | 0 => d | 1 => eta | 2 => k.x0 | 3 => k.x1 | 4 => k.x2 | 5 => v.x0 | 6 => v.x1 | _ => v.x2)
      (.add (.add (.mul (.neg (.mul (.mul (.var 1) (.var 4)) (.var 2))) (.var 5))
                  (.mul (.neg (.mul (.mul (.var 1) (.var 4)) (.var 3))) (.var 6)))
            (.mul (.sub (.var 0) (.mul (.mul (.var 1) (.var 4)) (.var 4))) (.var 7)))
      (.sub (.mul (.var 0) (.var 7)) (.mul (.mul (.var 1) (.var 4)) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 7))))) rfl
  have hnorm : v3NormSq (m3VecMul (m3DeltaOp d eta k) v) =
      d * d * v3NormSq v - eta * (2 * d - eta * v3NormSq k) * (v3Dot k v * v3Dot k v) := by
    change (m3VecMul (m3DeltaOp d eta k) v).x0 * (m3VecMul (m3DeltaOp d eta k) v).x0 +
           (m3VecMul (m3DeltaOp d eta k) v).x1 * (m3VecMul (m3DeltaOp d eta k) v).x1 +
           (m3VecMul (m3DeltaOp d eta k) v).x2 * (m3VecMul (m3DeltaOp d eta k) v).x2 = _
    rw [h0, h1, h2]
    have hstep : ∀ x0 x1 x2 y0 y1 y2 s : Int,
        (d*x0 - s*y0)*(d*x0 - s*y0) + (d*x1 - s*y1)*(d*x1 - s*y1) + (d*x2 - s*y2)*(d*x2 - s*y2) =
        d*d*(x0*x0 + x1*x1 + x2*x2) - 2*d*s*(x0*y0 + x1*y1 + x2*y2) + s*s*(y0*y0 + y1*y1 + y2*y2) :=
      fun x0 x1 x2 y0 y1 y2 s =>
        mpoly_eq (fun | 0 => d | 1 => s | 2 => x0 | 3 => x1 | 4 => x2 | 5 => y0 | 6 => y1 | _ => y2)
          (.add (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 5))) (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 5))))
                      (.mul (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 6))) (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 6)))))
                (.mul (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 7))) (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 7)))))
          (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.add (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.mul (.var 4) (.var 4))))
                      (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 7)))))
                (.mul (.mul (.var 1) (.var 1)) (.add (.add (.mul (.var 5) (.var 5)) (.mul (.var 6) (.var 6))) (.mul (.var 7) (.var 7))))) rfl
    have hre : eta * k.x0 * v3Dot k v = (eta * v3Dot k v) * k.x0 := mpoly_eq (fun | 0 => eta | 1 => k.x0 | _ => v3Dot k v) (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
    have hre1 : eta * k.x1 * v3Dot k v = (eta * v3Dot k v) * k.x1 := mpoly_eq (fun | 0 => eta | 1 => k.x1 | _ => v3Dot k v) (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
    have hre2 : eta * k.x2 * v3Dot k v = (eta * v3Dot k v) * k.x2 := mpoly_eq (fun | 0 => eta | 1 => k.x2 | _ => v3Dot k v) (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
    rw [hre, hre1, hre2, hstep v.x0 v.x1 v.x2 k.x0 k.x1 k.x2 (eta * v3Dot k v)]
    have hvk : v.x0 * k.x0 + v.x1 * k.x1 + v.x2 * k.x2 = v3Dot k v :=
      mpoly_eq (fun | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => k.x0 | 4 => k.x1 | _ => k.x2)
        (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
        (.add (.add (.mul (.var 3) (.var 0)) (.mul (.var 4) (.var 1))) (.mul (.var 5) (.var 2))) rfl
    rw [hvk]
    exact mpoly_eq (fun | 0 => d | 1 => eta | 2 => v3NormSq v | 3 => v3NormSq k | _ => v3Dot k v)
      (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 2))
                  (.mul (.mul (.mul (.const 2) (.var 0)) (.mul (.var 1) (.var 4))) (.var 4)))
            (.mul (.mul (.mul (.var 1) (.var 4)) (.mul (.var 1) (.var 4))) (.var 3)))
      (.sub (.mul (.mul (.var 0) (.var 0)) (.var 2))
            (.mul (.mul (.var 1) (.sub (.mul (.const 2) (.var 0)) (.mul (.var 1) (.var 3)))) (.mul (.var 4) (.var 4)))) rfl
  have hdiff_sub : d * d * v3NormSq v - v3NormSq (m3VecMul (m3DeltaOp d eta k) v) =
      eta * (2 * d - eta * v3NormSq k) * (v3Dot k v * v3Dot k v) := by
    rw [hnorm]
    exact mpoly_eq (fun | 0 => d*d*v3NormSq v | _ => eta*(2*d - eta*v3NormSq k)*(v3Dot k v*v3Dot k v))
      (.sub (.var 0) (.sub (.var 0) (.var 1))) (.var 1) rfl
  have hdiff_amp : v3NormSq (m3VecMul (m3DeltaOp d eta k) v) - d * d * v3NormSq v =
      eta * (eta * v3NormSq k - 2 * d) * (v3Dot k v * v3Dot k v) := by
    rw [hnorm]
    exact mpoly_eq (fun | 0 => d*d*v3NormSq v | 1 => eta | 2 => v3NormSq k | 3 => v3Dot k v*v3Dot k v | _ => d)
      (.sub (.sub (.var 0) (.mul (.mul (.var 1) (.sub (.mul (.const 2) (.var 4)) (.mul (.var 1) (.var 2)))) (.var 3))) (.var 0))
      (.mul (.mul (.var 1) (.sub (.mul (.var 1) (.var 2)) (.mul (.const 2) (.var 4)))) (.var 3)) rfl
  refine ⟨hnorm, ?_, ?_, ?_, ?_⟩
  · intro hkv
    apply v3Ext
    · rw [h0, hkv, int_mul_zero, int_sub_eq_add_neg]; change d*v.x0 + 0 = d*v.x0; exact int_add_zero _
    · rw [h1, hkv, int_mul_zero, int_sub_eq_add_neg]; change d*v.x1 + 0 = d*v.x1; exact int_add_zero _
    · rw [h2, hkv, int_mul_zero, int_sub_eq_add_neg]; change d*v.x2 + 0 = d*v.x2; exact int_add_zero _
  · intro heta hle
    apply int_le_of_sub_nonneg; rw [hdiff_sub]
    exact m32_mul_nonneg (m32_mul_nonneg heta (int_sub_nonneg_of_le hle)) (m32_sq_nonneg _)
  · intro heta hlt hne
    apply int_lt_of_sub_pos; rw [hdiff_sub]
    exact m32_mul_pos (m32_mul_pos heta (int_sub_pos_of_lt hlt)) (m32_sq_pos_of_ne hne)
  · intro heta hlt hne
    apply int_lt_of_sub_pos; rw [hdiff_amp]
    exact m32_mul_pos (m32_mul_pos heta (int_sub_pos_of_lt hlt)) (m32_sq_pos_of_ne hne)

def m3FoldErr (A B V : Mat3Z) : Nat → Mat3Z
  | 0 => m3Zero
  | n + 1 => m3Add (m3Mul A (m3FoldErr A B V n)) (m3Mul (m3Sub (m3Mul A V) (m3Mul V B)) (m3Pow B n))

/-- Theorem 4 (`quat-qft-sim`): Non-commutative `Mat3Z` (`3×3`) intertwining fold telescoping
`A^n V − V B^n = ∑_{j=0}^{n-1} A^{n-1-j}(AV − VB) B^j` for ALL `A, B, V : Mat3Z` and ALL `n : Nat`. -/
theorem mat3_intertwining_fold_telescoping (A B V : Mat3Z) (n : Nat) :
    m3Sub (m3Mul (m3Pow A n) V) (m3Mul V (m3Pow B n)) = m3FoldErr A B V n := by
  induction n with
  | zero =>
    change m3Sub (m3Mul m3Id V) (m3Mul V m3Id) = m3Zero
    rw [m3Mul_id_left, m3Mul_id_right]
    apply m3Ext <;> exact int_sub_self _
  | succ n ih =>
    rw [m3FoldErr, ← ih]
    change m3Sub (m3Mul (m3Mul A (m3Pow A n)) V) (m3Mul V (m3Mul B (m3Pow B n))) =
      m3Add (m3Mul A (m3Sub (m3Mul (m3Pow A n) V) (m3Mul V (m3Pow B n))))
            (m3Mul (m3Sub (m3Mul A V) (m3Mul V B)) (m3Pow B n))
    rw [m3Mul_assoc A (m3Pow A n) V, m3Mul_sub_left, m3Mul_sub_right,
        ← m3Mul_assoc A V (m3Pow B n), m3Mul_assoc V B (m3Pow B n),
        m3Mul_pow_comm B n, ← m3Mul_assoc V (m3Pow B n) B]
    have hcancel : ∀ x y z : Int, x - z = (x - y) + (y - z) := fun x y z =>
      mpoly_eq (fun | 0 => x | 1 => y | _ => z)
        (.sub (.var 0) (.var 2)) (.add (.sub (.var 0) (.var 1)) (.sub (.var 1) (.var 2))) rfl
    apply m3Ext <;> dsimp [m3Sub, m3Add] <;> exact hcancel _ _ _

/-! ## 3. `T`-Step Speculative Rejection Markov Drift Closed Form (Theorem 5, `qwen4-hyperstream`) -/

def specIterNum (D a p0 : Int) : Nat → Int
  | 0 => p0
  | t + 1 => a * intPow D (t + 1) + (D - a) * specIterNum D a p0 t

private theorem m32_intPow_pos {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < intPow x n
  | 0 => Int.NonNeg.mk 0
  | n + 1 => m32_mul_pos (m32_intPow_pos hx n) hx

/-- Theorem 5 (`qwen4-hyperstream`): Iterated speculative rejection-mixture chain
`p_{t+1} = (a/D) + (1 - a/D) p_t` (scaled by `D^{t+1}`) obeys exact closed form
`D^{t+1} - specIterNum D a p0 t = (D - a)^t * (D - p0)` for ALL `t : Nat`, and stays strictly
below `1` (`specIterNum < D^{t+1}`) while strictly increasing toward `1`
(`D * specIterNum t < specIterNum (t+1)`) whenever `0 < a < D` and `p0 < D`. -/
theorem speculative_markov_tstep_drift_closed_form (D a p0 : Int) (t : Nat) :
    (intPow D (t + 1) - specIterNum D a p0 t = intPow (D - a) t * (D - p0)) ∧
    (0 < a → a < D → p0 < D →
      specIterNum D a p0 t < intPow D (t + 1) ∧
      D * specIterNum D a p0 t < specIterNum D a p0 (t + 1)) := by
  have hclosed : ∀ n : Nat, intPow D (n + 1) - specIterNum D a p0 n = intPow (D - a) n * (D - p0) := by
    intro n
    induction n with
    | zero =>
      exact mpoly_eq (fun | 0 => D | 1 => a | _ => p0)
        (.sub (.mul (.const 1) (.var 0)) (.var 2))
        (.mul (.const 1) (.sub (.var 0) (.var 2))) rfl
    | succ k ih =>
      change intPow D (k + 1) * D - (a * intPow D (k + 1) + (D - a) * specIterNum D a p0 k) =
             (intPow (D - a) k * (D - a)) * (D - p0)
      have hstep : intPow D (k + 1) * D - (a * intPow D (k + 1) + (D - a) * specIterNum D a p0 k) =
          (D - a) * (intPow D (k + 1) - specIterNum D a p0 k) :=
        mpoly_eq (fun | 0 => D | 1 => a | 2 => intPow D (k + 1) | _ => specIterNum D a p0 k)
          (.sub (.mul (.var 2) (.var 0)) (.add (.mul (.var 1) (.var 2)) (.mul (.sub (.var 0) (.var 1)) (.var 3))))
          (.mul (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))) rfl
      rw [hstep, ih]
      exact mpoly_eq (fun | 0 => D - a | 1 => intPow (D - a) k | _ => D - p0)
        (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.mul (.var 1) (.var 0)) (.var 2)) rfl
  refine ⟨hclosed t, fun ha haD hp0D => ?_⟩
  have hgap_pos : 0 < intPow (D - a) t * (D - p0) :=
    m32_mul_pos (m32_intPow_pos (int_sub_pos_of_lt haD) t) (int_sub_pos_of_lt hp0D)
  refine ⟨?_, ?_⟩
  · apply int_lt_of_sub_pos
    rw [hclosed t]; exact hgap_pos
  · apply int_lt_of_sub_pos
    have hstep_diff : specIterNum D a p0 (t + 1) - D * specIterNum D a p0 t =
        a * (intPow D (t + 1) - specIterNum D a p0 t) :=
      mpoly_eq (fun | 0 => D | 1 => a | 2 => intPow D (t + 1) | _ => specIterNum D a p0 t)
        (.sub (.add (.mul (.var 1) (.var 2)) (.mul (.sub (.var 0) (.var 1)) (.var 3))) (.mul (.var 0) (.var 3)))
        (.mul (.var 1) (.sub (.var 2) (.var 3))) rfl
    rw [hstep_diff, hclosed t]
    exact m32_mul_pos ha hgap_pos

/-! ## 4. Complete `29/29` Account Synergy: `HyperSSM`, `gr-qc`, `FSG`, `mathpy 087`, `Xinghan` (Theorems 6–14) -/

/-- Theorem 6 (`HyperSSM@63a59398`): Rank-1 quaternion projection `q qᵀ` collides on `ij = k`
vs `ji = −k` (losing the central `Z₂` sign!), yet distinguishes `(1+i)(1+j) = 1+i+j+k` from
`(1+j)(1+i) = 1+i+j−k` because cross-term `w·z` flips sign (`+1` vs `−1`). -/
theorem hyperssm_rank1_proj_sign_collision :
    let u : QuatZ := { w := 1, x := 1, y := 0, z := 0 }
    let v : QuatZ := { w := 1, x := 0, y := 1, z := 0 }
    let ij := qMul qI qJ
    let ji := qMul qJ qI
    let uv := qMul u v
    let vu := qMul v u
    (ij.w * ij.z = ji.w * ji.z ∧ ij.z * ij.z = ji.z * ji.z ∧ ij ≠ ji) ∧
    (uv.w * uv.z = 1 ∧ vu.w * vu.z = -1 ∧ uv.w * uv.z ≠ vu.w * vu.z) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩⟩
  · intro h; exact Int.noConfusion (congrArg QuatZ.z h)
  · intro h; exact Int.noConfusion h

/-- Theorem 7 (`HyperSSM@63a59398`): Even restricted to real sign multiplier `±1`
(`f(x) = −x + 1`, `g(x) = x + 1`), affine pair composition from `x = 1` strictly separates order:
`f(g(1)) = −1 ≠ 1 = g(f(1))`. -/
theorem hyperssm_affine_real_sign_order_sep :
    let f (x : Int) : Int := -x + 1
    let g (x : Int) : Int := x + 1
    f (g 1) = -1 ∧ g (f 1) = 1 ∧ f (g 1) ≠ g (f 1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h; exact Int.noConfusion h

/-- Theorem 8 (`gr-qc@47e1687a`): For the algebraic ratio `r(p) = |p| / (√(1+p²) + 1)` (arising from
the positive-energy eigenvector of the 2×2 block Dirac symbol `[[1, p], [p, −1]]`, not separately
diagonalized in Lean), non-vacuous integer floor-bracket inequalities inhabited for all `p : Int`
(take `E = ⌊√(1+p²)⌋`) and all `0 ≤ q < D` (`D ≥ 1`) prove:
1. `0 ≤ E`, `E² ≤ 1 + p² < (E + 1)²` implies `p² < (E + 1)²` (since `E ≤ √(1+p²)` over `ℝ`, this
   soundly implies `|p| < E + 1 ≤ √(1+p²) + 1`, i.e., pointwise `r(p) < 1`);
2. `(2D)² < 1 + (2D)² < (2D + 1)²` (so `2D < √(1 + 4D²) < 2D + 1`);
3. `q·(2D + 2) < D·(2D)` and `0 < 2D² − q`;
4. `q²·(1 + (2D)²) < (2D² − q)²` (exact squared equivalence of `q/D < 2D/(√(1+4D²)+1) = r(2D)` over `ℝ`,
   showing no rational `q/D < 1` uniformly bounds `r(p)`). -/
theorem grqc_dirac_ratio_pointwise_lt_one_sup_one (p E D q : Int)
    (hE0 : 0 ≤ E) (hElo : E * E ≤ 1 + p * p) (hEhi : 1 + p * p < (E + 1) * (E + 1))
    (hD : 0 < D) (hq0 : 0 ≤ q) (hq : q < D) :
    (p * p < (E + 1) * (E + 1)) ∧
    ((2 * D) * (2 * D) < 1 + (2 * D) * (2 * D)) ∧
    (1 + (2 * D) * (2 * D) < (2 * D + 1) * (2 * D + 1)) ∧
    (q * (2 * D + 2) < D * (2 * D)) ∧
    (0 < 2 * D * D - q) ∧
    ((q * q) * (1 + (2 * D) * (2 * D)) < (2 * D * D - q) * (2 * D * D - q)) := by
  let _ := hE0
  let _ := hElo
  have h1 : p * p < (E + 1) * (E + 1) := by
    apply int_lt_of_sub_pos
    have hhi : Int.NonNeg ((E + 1) * (E + 1) - (1 + p * p) - 1) := int_sub_pos_of_lt hEhi
    have hdiff : (E + 1) * (E + 1) - p * p - 1 = ((E + 1) * (E + 1) - (1 + p * p) - 1) + 1 :=
      mpoly_eq (fun | 0 => E | _ => p)
        (.sub (.sub (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.mul (.var 1) (.var 1))) (.const 1))
        (.add (.sub (.sub (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.add (.const 1) (.mul (.var 1) (.var 1)))) (.const 1)) (.const 1)) rfl
    change Int.NonNeg ((E + 1) * (E + 1) - p * p - 1)
    rw [hdiff]
    cases hg : (E + 1) * (E + 1) - (1 + p * p) - 1 with
    | negSucc _ => rw [hg] at hhi; exact absurd hhi (fun h => nomatch h)
    | ofNat k => exact Int.NonNeg.mk (k + 1)
  have h2 : (2 * D) * (2 * D) < 1 + (2 * D) * (2 * D) := by
    apply int_lt_of_sub_pos
    have hdiff : (1 + (2 * D) * (2 * D)) - (2 * D) * (2 * D) = 1 :=
      mpoly_eq (fun _ => D)
        (.sub (.add (.const 1) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0)))) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))))
        (.const 1) rfl
    rw [hdiff]; exact Int.NonNeg.mk 0
  have h3 : 1 + (2 * D) * (2 * D) < (2 * D + 1) * (2 * D + 1) := by
    apply int_lt_of_sub_pos
    have hdiff : (2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D)) = 4 * D :=
      mpoly_eq (fun _ => D)
        (.sub (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1)))
              (.add (.const 1) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0)))))
        (.mul (.const 4) (.var 0)) rfl
    rw [hdiff]; exact m32_mul_pos (Int.NonNeg.mk 3) hD
  have h4 : q * (2 * D + 2) < D * (2 * D) := by
    apply int_lt_of_sub_pos
    have hdiff : D * (2 * D) - q * (2 * D + 2) = (2 * D + 2) * ((D - q) - 1) + 2 :=
      mpoly_eq (fun | 0 => D | _ => q)
        (.sub (.mul (.var 0) (.mul (.const 2) (.var 0))) (.mul (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 2))))
        (.add (.mul (.add (.mul (.const 2) (.var 0)) (.const 2)) (.sub (.sub (.var 0) (.var 1)) (.const 1))) (.const 2)) rfl
    rw [hdiff]
    have h2D2_nn : 0 ≤ 2 * D + 2 := by
      change Int.NonNeg (D - 1) at hD
      cases hd : D - 1 with
      | negSucc _ => rw [hd] at hD; exact absurd hD (fun h => nomatch h)
      | ofNat d1 =>
        have hr : (2 * D + 2) - 0 = 2 * (D - 1) + 4 :=
          mpoly_eq (fun _ => D) (.sub (.add (.mul (.const 2) (.var 0)) (.const 2)) (.const 0)) (.add (.mul (.const 2) (.sub (.var 0) (.const 1))) (.const 4)) rfl
        change Int.NonNeg ((2 * D + 2) - 0); rw [hr, hd]; exact Int.NonNeg.mk (2 * d1 + 4)
    have hDq1_nn : 0 ≤ (D - q) - 1 := int_sub_nonneg_of_le (int_sub_pos_of_lt hq)
    have hprod_nn : 0 ≤ (2 * D + 2) * ((D - q) - 1) := m32_mul_nonneg h2D2_nn hDq1_nn
    change Int.NonNeg ((2 * D + 2) * ((D - q) - 1) + 2 - 1)
    have hr2 : (2 * D + 2) * ((D - q) - 1) + 2 - 1 = ((2 * D + 2) * ((D - q) - 1) - 0) + 1 :=
      mpoly_eq (fun _ => (2 * D + 2) * ((D - q) - 1)) (.sub (.add (.var 0) (.const 2)) (.const 1)) (.add (.sub (.var 0) (.const 0)) (.const 1)) rfl
    rw [hr2]
    change Int.NonNeg ((2 * D + 2) * ((D - q) - 1) - 0) at hprod_nn
    cases hp : (2 * D + 2) * ((D - q) - 1) - 0 with
    | negSucc _ => rw [hp] at hprod_nn; exact absurd hprod_nn (fun h => nomatch h)
    | ofNat k => exact Int.NonNeg.mk (k + 1)
  have hlin : q * (2 * D + 1) < 2 * D * D - q := by
    apply int_lt_of_sub_pos
    have hl : (2 * D * D - q) - q * (2 * D + 1) = D * (2 * D) - q * (2 * D + 2) :=
      mpoly_eq (fun | 0 => D | _ => q)
        (.sub (.sub (.mul (.mul (.const 2) (.var 0)) (.var 0)) (.var 1)) (.mul (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))))
        (.sub (.mul (.var 0) (.mul (.const 2) (.var 0))) (.mul (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 2)))) rfl
    rw [hl]; exact int_sub_pos_of_lt h4
  have hlin_nn : 0 ≤ q * (2 * D + 1) := by
    have h2D1_nn : 0 ≤ 2 * D + 1 := by
      change Int.NonNeg (D - 1) at hD
      cases hd : D - 1 with
      | negSucc _ => rw [hd] at hD; exact absurd hD (fun h => nomatch h)
      | ofNat d1 =>
        have hr : (2 * D + 1) - 0 = 2 * (D - 1) + 3 :=
          mpoly_eq (fun _ => D) (.sub (.add (.mul (.const 2) (.var 0)) (.const 1)) (.const 0)) (.add (.mul (.const 2) (.sub (.var 0) (.const 1))) (.const 3)) rfl
        change Int.NonNeg ((2 * D + 1) - 0); rw [hr, hd]; exact Int.NonNeg.mk (2 * d1 + 3)
    exact m32_mul_nonneg hq0 h2D1_nn
  have hrhs_pos : 0 < 2 * D * D - q := by
    have hr : (2 * D * D - q) - 1 = ((2 * D * D - q) - q * (2 * D + 1) - 1) + (q * (2 * D + 1) - 0) :=
      mpoly_eq (fun | 0 => 2 * D * D - q | _ => q * (2 * D + 1))
        (.sub (.var 0) (.const 1))
        (.add (.sub (.sub (.var 0) (.var 1)) (.const 1)) (.sub (.var 1) (.const 0))) rfl
    change Int.NonNeg ((2 * D * D - q) - 1); rw [hr]
    have ha : Int.NonNeg ((2 * D * D - q) - q * (2 * D + 1) - 1) := int_sub_pos_of_lt hlin
    change Int.NonNeg (q * (2 * D + 1) - 0) at hlin_nn
    cases hsa : (2 * D * D - q) - q * (2 * D + 1) - 1 with
    | negSucc _ => rw [hsa] at ha; exact absurd ha (fun h => nomatch h)
    | ofNat ka =>
      cases hsb : q * (2 * D + 1) - 0 with
      | negSucc _ => rw [hsb] at hlin_nn; exact absurd hlin_nn (fun h => nomatch h)
      | ofNat kb => exact Int.NonNeg.mk (ka + kb)
  have h5 : (q * q) * (1 + (2 * D) * (2 * D)) < (2 * D * D - q) * (2 * D * D - q) := by
    have hsq_le : (q * q) * (1 + (2 * D) * (2 * D)) ≤ (q * (2 * D + 1)) * (q * (2 * D + 1)) := by
      apply int_le_of_sub_nonneg
      have hf : (q * (2 * D + 1)) * (q * (2 * D + 1)) - (q * q) * (1 + (2 * D) * (2 * D)) =
          (q * q) * ((2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D))) :=
        mpoly_eq (fun | 0 => q | 1 => 2 * D + 1 | _ => 1 + (2 * D) * (2 * D))
          (.sub (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 0)) (.var 2)))
          (.mul (.mul (.var 0) (.var 0)) (.sub (.mul (.var 1) (.var 1)) (.var 2))) rfl
      rw [hf]; exact m32_mul_nonneg (m32_sq_nonneg q) (int_sub_nonneg_of_le (int_sub_pos_of_lt h3 |> fun hh => by
        apply int_le_of_sub_nonneg
        have hz : ((2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D))) - 0 = ((2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D)) - 1) + 1 :=
          mpoly_eq (fun _ => (2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D))) (.sub (.var 0) (.const 0)) (.add (.sub (.var 0) (.const 1)) (.const 1)) rfl
        change Int.NonNeg (((2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D))) - 0)
        rw [hz]
        change Int.NonNeg ((2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D)) - 1) at hh
        cases hkk : (2 * D + 1) * (2 * D + 1) - (1 + (2 * D) * (2 * D)) - 1 with
        | negSucc _ => rw [hkk] at hh; exact absurd hh (fun h => nomatch h)
        | ofNat k => exact Int.NonNeg.mk (k + 1)))
    have hsq_lt : (q * (2 * D + 1)) * (q * (2 * D + 1)) < (2 * D * D - q) * (2 * D * D - q) := by
      apply int_lt_of_sub_pos
      have hf : (2 * D * D - q) * (2 * D * D - q) - (q * (2 * D + 1)) * (q * (2 * D + 1)) =
          ((2 * D * D - q) - q * (2 * D + 1)) * ((2 * D * D - q) + q * (2 * D + 1)) :=
        mpoly_eq (fun | 0 => 2 * D * D - q | _ => q * (2 * D + 1))
          (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
          (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1))) rfl
      rw [hf]
      have hdiff_pos : 0 < (2 * D * D - q) - q * (2 * D + 1) := int_sub_pos_of_lt hlin
      have hsum_pos : 0 < (2 * D * D - q) + q * (2 * D + 1) := by
        have hr : (2 * D * D - q) + q * (2 * D + 1) - 1 =
            ((2 * D * D - q) - q * (2 * D + 1) - 1) + 2 * (q * (2 * D + 1) - 0) :=
          mpoly_eq (fun | 0 => 2 * D * D - q | _ => q * (2 * D + 1))
            (.sub (.add (.var 0) (.var 1)) (.const 1))
            (.add (.sub (.sub (.var 0) (.var 1)) (.const 1)) (.mul (.const 2) (.sub (.var 1) (.const 0)))) rfl
        change Int.NonNeg ((2 * D * D - q) + q * (2 * D + 1) - 1); rw [hr]
        change Int.NonNeg ((2 * D * D - q) - q * (2 * D + 1) - 1) at hdiff_pos
        change Int.NonNeg (q * (2 * D + 1) - 0) at hlin_nn
        cases ha : (2 * D * D - q) - q * (2 * D + 1) - 1 with
        | negSucc _ => rw [ha] at hdiff_pos; exact absurd hdiff_pos (fun h => nomatch h)
        | ofNat ka =>
          cases hb : q * (2 * D + 1) - 0 with
          | negSucc _ => rw [hb] at hlin_nn; exact absurd hlin_nn (fun h => nomatch h)
          | ofNat kb => exact Int.NonNeg.mk (ka + 2 * kb)
      exact m32_mul_pos hdiff_pos hsum_pos
    apply int_lt_of_sub_pos
    have hsplit : (2 * D * D - q) * (2 * D * D - q) - (q * q) * (1 + (2 * D) * (2 * D)) - 1 =
        ((2 * D * D - q) * (2 * D * D - q) - (q * (2 * D + 1)) * (q * (2 * D + 1)) - 1) +
        ((q * (2 * D + 1)) * (q * (2 * D + 1)) - (q * q) * (1 + (2 * D) * (2 * D)) - 0) :=
      mpoly_eq (fun | 0 => (2 * D * D - q) * (2 * D * D - q) | 1 => (q * (2 * D + 1)) * (q * (2 * D + 1)) | _ => (q * q) * (1 + (2 * D) * (2 * D)))
        (.sub (.sub (.var 0) (.var 2)) (.const 1))
        (.add (.sub (.sub (.var 0) (.var 1)) (.const 1)) (.sub (.sub (.var 1) (.var 2)) (.const 0))) rfl
    change Int.NonNeg ((2 * D * D - q) * (2 * D * D - q) - (q * q) * (1 + (2 * D) * (2 * D)) - 1)
    rw [hsplit]
    have ha : Int.NonNeg ((2 * D * D - q) * (2 * D * D - q) - (q * (2 * D + 1)) * (q * (2 * D + 1)) - 1) := int_sub_pos_of_lt hsq_lt
    have hb : Int.NonNeg ((q * (2 * D + 1)) * (q * (2 * D + 1)) - (q * q) * (1 + (2 * D) * (2 * D)) - 0) := int_sub_nonneg_of_le hsq_le
    cases hsa : (2 * D * D - q) * (2 * D * D - q) - (q * (2 * D + 1)) * (q * (2 * D + 1)) - 1 with
    | negSucc _ => rw [hsa] at ha; exact absurd ha (fun h => nomatch h)
    | ofNat ka =>
      cases hsb : (q * (2 * D + 1)) * (q * (2 * D + 1)) - (q * q) * (1 + (2 * D) * (2 * D)) - 0 with
      | negSucc _ => rw [hsb] at hb; exact absurd hb (fun h => nomatch h)
      | ofNat kb => exact Int.NonNeg.mk (ka + kb)
  exact ⟨h1, h2, h3, h4, hrhs_pos, h5⟩

/-- Theorem 9 (`gr-qc@47e1687a`): At high momentum `p = 2 m c` (with `m, c ≠ 0`), the dimensionless
dispersion variable `x = p² / (m² c²) = 4` strictly exceeds the Taylor convergence radius `1`
(`4 m² c² > m² c²`). -/
theorem grqc_taylor_ratio_high_momentum_diverge (m c : Int) (hm : m ≠ 0) (hc : c ≠ 0) :
    let p := 2 * m * c
    let mc2 := (m * c) * (m * c)
    (p * p = 4 * mc2) ∧ (mc2 < p * p) := by
  have h4 : (2 * m * c) * (2 * m * c) = 4 * ((m * c) * (m * c)) :=
    mpoly_eq (fun | 0 => m | _ => c)
      (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.mul (.const 4) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) rfl
  refine ⟨h4, ?_⟩
  apply int_lt_of_sub_pos
  have hsub : (2 * m * c) * (2 * m * c) - (m * c) * (m * c) = 3 * ((m * m) * (c * c)) := by
    rw [h4]
    exact mpoly_eq (fun | 0 => m | _ => c)
      (.sub (.mul (.const 4) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (.mul (.const 3) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl
  rw [hsub]
  exact m32_mul_pos (Int.NonNeg.mk 2) (m32_mul_pos (m32_sq_pos_of_ne hm) (m32_sq_pos_of_ne hc))

/-- Exact `Z[√5]` quadratic integers `a + b√5` for the 12-vertex icosahedral Bloch frame potential. -/
structure ZSqrt5 where
  a : Int
  b : Int

def zsMul (x y : ZSqrt5) : ZSqrt5 := { a := x.a * y.a + 5 * x.b * y.b, b := x.a * y.b + x.b * y.a }
def zsPow (x : ZSqrt5) : Nat → ZSqrt5
  | 0 => { a := 1, b := 0 }
  | n + 1 => zsMul x (zsPow x n)

/-- Theorem 10 (`finite-simple-group-obstruction-forcing@997ff6ce`): Exact `Z[√5]` icosahedral
12-vertex Bloch frame potential `F_t = (1 + 5((5+√5)/10)^t + 5((5−√5)/10)^t) / 12` satisfies exact
`√5`-coefficient cancellation (`(zsPow rp t).b + (zsPow rm t).b = 0`) and `F_t = 1/(t+1)` for ALL
`t ∈ {1,2,3,4,5}` (exact spherical 5-design!), and strictly exceeds `1/7` at `t = 6`
(`F_6 = 43/300 = 1/7 + 1/2100`, verified denominator-free via `intPow`). -/
theorem fsg_icosahedral_frame_potential_t1_to_t6 :
    let rp : ZSqrt5 := { a := 5, b := 1 }
    let rm : ZSqrt5 := { a := 5, b := -1 }
    let num (t : Nat) : Int := intPow 10 t + 5 * ((zsPow rp t).a + (zsPow rm t).a)
    let den (t : Nat) : Int := 12 * intPow 10 t
    ((zsPow rp 1).b + (zsPow rm 1).b = 0 ∧ num 1 * 2 = den 1) ∧
    ((zsPow rp 2).b + (zsPow rm 2).b = 0 ∧ num 2 * 3 = den 2) ∧
    ((zsPow rp 3).b + (zsPow rm 3).b = 0 ∧ num 3 * 4 = den 3) ∧
    ((zsPow rp 4).b + (zsPow rm 4).b = 0 ∧ num 4 * 5 = den 4) ∧
    ((zsPow rp 5).b + (zsPow rm 5).b = 0 ∧ num 5 * 6 = den 5) ∧
    ((zsPow rp 6).b + (zsPow rm 6).b = 0 ∧ num 6 * 300 = 43 * den 6) ∧
    (43 * 7 = 300 * 1 + 1) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Theorem 11 (`finite-simple-group-obstruction-forcing@997ff6ce`): Arithmetic `f`-vector check
showing `(77,231,147)` and `(35,42,0)` share Euler characteristic `χ = −7` and even total
simplex-count difference `378 = 2 · 189` (necessary arithmetic parity check; does NOT formalize
simplicial complexes or prove existence/non-existence of an elementary collapse). -/
theorem fsg_euler_char_match_not_collapse :
    ((77 : Int) - 231 + 147 = -7) ∧
    ((35 : Int) - 42 + 0 = -7) ∧
    ((77 : Nat) + 231 + 147 - (35 + 42 + 0) = 2 * 189) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 12 (`finite-simple-group-obstruction-forcing@997ff6ce`): Single-crossing Abel witness
from live FSG audit report (`T = [3], U = [2, 2, 1]`): `μ = (−2, 0, 2)`, `D₂ = 0`, `D₁ = −2 < 0`,
and `D_k > 0` for `k = 3, 4, 5, 6`. -/
def sumPowList (xs : List Int) (k : Nat) : Int :=
  match xs with
  | [] => 0
  | x :: rest => intPow x k + sumPowList rest k

theorem fsg_list_abel_witness_p2_to_p6 :
    let T : List Int := [3]
    let U : List Int := [2, 2, 1]
    let D (k : Nat) : Int := sumPowList T k - sumPowList U k
    (D 2 = 0) ∧ (D 1 = -2) ∧ (0 < D 3) ∧ (0 < D 4) ∧ (0 < D 5) ∧ (0 < D 6) := by
  exact ⟨rfl, rfl, Int.NonNeg.mk 9, Int.NonNeg.mk 47, Int.NonNeg.mk 177, Int.NonNeg.mk 599⟩

/-- Theorem 13 (`mathpy` Family `087.md`): External 2D Mahler volume baseline arithmetic ratios —
symmetric square `[-1,1]²` (`4·2 = 8`) and `L₁` diamond (`2·4 = 8`) match the symmetric Mahler
lower bound `4²/2! = 8`, strictly exceeding the non-symmetric centered triangle baseline `27/4`
(`3³/(2!)²`, denominator-free: `27 < 32 = 8·4`). Does NOT formalize convex bodies, polarity, or the
general `n`-dimensional Mahler conjecture. -/
theorem mahler_polar_volume_simplex_vs_cube :
    let cubeProd : Int := 4 * 2
    let diamondProd : Int := 2 * 4
    let triNum : Int := 27
    let triDen : Int := 4
    (cubeProd = diamondProd) ∧ (triNum < cubeProd * triDen) := by
  exact ⟨rfl, Int.NonNeg.mk 4⟩

/-- Boolean-to-integer indicator for the 16-face `Xinghan-Project@d54c71ea` `r27shape.md` check. -/
def b2i : Bool → Int
  | false => 0
  | true => 1

/-- Exact Batch-2 (`h = c·d`) residual `F(a,b,c,d) = (1−a)(1−b)(1−c)(1−d) − abcd + (cd)ab` from
`Xinghan-Project@d54c71ea` (`arithmetic/r27shape.md`). Vanishes on all 15 non-empty Boolean faces
and equals `1` on the empty face `(false,false,false,false)`. -/
def axisSwapF (a b c d : Bool) : Int :=
  let ia := b2i a; let ib := b2i b; let ic := b2i c; let id := b2i d
  (1 - ia) * (1 - ib) * (1 - ic) * (1 - id) - ia * ib * ic * id + (ic * id) * ia * ib

/-- Exact joint-optimum target `f(a,b,c,d) = −(2−3a)(2−3b)(2−3c)(2−3d)` from `r27shape.md`. -/
def axisSwapTarget (a b c d : Bool) : Int :=
  let ia := b2i a
  let ib := b2i b
  let ic := b2i c
  let id_ := b2i d
  0 - ((2 - 3 * ia) * (2 - 3 * ib) * (2 - 3 * ic) * (2 - 3 * id_))

/-- Exact joint-optimum multiplier `z(a,b,c,d) = 4 − 6(a+b) + 4ab + 6ab(c+d)` from `r27shape.md`. -/
def axisSwapZ (a b c d : Bool) : Int :=
  let ia := b2i a
  let ib := b2i b
  let ic := b2i c
  let id_ := b2i d
  4 - 6 * (ia + ib) + 4 * ia * ib + 6 * ia * ib * (ic + id_)

/-- Theorem 14 (`Xinghan-Project@d54c71ea` + `M30.r27cube_80cell_schur_exact_lean`):
1. 80-cell profile `[(72,8),(216,−4),(288,2),(144,−1)]` yields `sumD = 720`, `sumDM = 144`,
   `sumDM2 = 9360`, exact Schur sieve energy `sumDM² / sumDM2 = 144/65 > 2`, and Cauchy–Schwarz
   bound `sumDM² ≤ sumD · sumDM2`.
2. Exact Batch-2 (`h = cd`) `AxisSwap` residual `axisSwapF` vanishes on ALL 15 non-empty Boolean
   faces and equals `1` on the empty face.
3. Exact joint-optimum identity `f + (cd − ab)·z = 0` holds on every Boolean face with `cd ≠ ab`.
4. Legal-column prime-product budget separation `97·11·17 = 18,139 < 98,190,481 = 97·733·1381`.
(External full matrix `C` / `r27swap.json` is not embedded.) -/
def sumD_r27 : List (Int × Int) → Int
  | [] => 0
  | (d, _) :: rest => d + sumD_r27 rest

def sumDM_r27 : List (Int × Int) → Int
  | [] => 0
  | (d, m) :: rest => d * m + sumDM_r27 rest

def sumDM2_r27 : List (Int × Int) → Int
  | [] => 0
  | (d, m) :: rest => d * m * m + sumDM2_r27 rest

theorem xinghan_r27_axis_swap_energy_collapse :
    let cells : List (Int × Int) := [(72, 8), (216, -4), (288, 2), (144, -1)]
    let sumD := sumD_r27 cells
    let sumDM := sumDM_r27 cells
    let sumDM2 := sumDM2_r27 cells
    (sumD = 720) ∧
    (sumDM = 144) ∧
    (sumDM2 = 9360) ∧
    (65 * (sumDM * sumDM) = 144 * sumDM2) ∧
    (2 * sumDM2 < sumDM * sumDM) ∧
    (sumDM * sumDM ≤ sumD * sumDM2) ∧
    (∀ a b c d : Bool, (a || b || c || d) = true → axisSwapF a b c d = 0) ∧
    (axisSwapF false false false false = 1) ∧
    (∀ a b c d : Bool, (c && d) ≠ (a && b) →
      axisSwapTarget a b c d + (b2i c * b2i d - b2i a * b2i b) * axisSwapZ a b c d = 0) ∧
    ((97 : Int) * 11 * 17 < 97 * 733 * 1381) := by
  refine ⟨rfl, rfl, rfl, rfl, Int.NonNeg.mk 2015, Int.NonNeg.mk 6718464, ?_, rfl, ?_, ?_⟩
  · intro a b c d h
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact absurd h (fun hh => Bool.noConfusion hh)
  · intro a b c d h
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact absurd rfl h
  · apply int_lt_of_sub_pos; exact Int.NonNeg.mk 98172341

end DAS.MathToolkit.M32
