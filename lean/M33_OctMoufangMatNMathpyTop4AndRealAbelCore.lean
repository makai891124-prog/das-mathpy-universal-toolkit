/-!
# M33_OctMoufangMatNMathpyTop4AndRealAbelCore.lean

Cycle 6 (`v0.11.0`) — **13 unconditional literal zero-axiom (`[]`) Lean 4.36.0 headline theorems**
with **ZERO external imports (`Mathlib`-free)**, **ZERO `sorry`/`admit`/`native_decide`/custom axioms**.

Delivers:
- Universal `CD3` octonion **flexibility + left/right/middle Moufang identities** for ALL `x, y, z : OctZ`
  (via Kleinfeld's Teichmüller derivation with zero division by 2, closing the full loop with `M31`'s
  `CD4` sedenion Moufang failure);
- **Arbitrary-dimension `∀ n : Nat`** `Vec_n` delta-rule contraction/amplification & `Mat_n` non-commutative
  intertwining-fold telescoping (upgrading `M30` scalar → `M31` `2×2` → `M32` `3×3` → `∀ n`);
- Constructive finite combinatorial/algebraic cores of all 4 queued `mathpy@eeea77e0` scope-diff families
  (`140.md` finite replica + pigeonhole deficit, `238.md` general `2k`-card Thorp shuffle bijection +
  4-card 2-step marginal uniformity / full-law non-uniformity, `227.md` SK coupling gauge + triangle
  frustration exact 8-state multiplicity gap, `376.md` `[--]` incompressible box-transport permutation +
  reversible Fredkin gate);
- `FSG` half-integer Abel separation for **all `m ≥ 1`** (`p = m/2`), inhomogeneous `T`-step speculative
  Markov upper envelope, and **all-`n ≥ 2` Mahler simplex-vs-hypercube volume inequality** `(n+1)^{n+1} < 4^n n!`
  (equality `4 = 4` at `n = 1`).
-/

namespace DAS.MathToolkit.M33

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
private theorem oct_left_alt (x y : OctZ) :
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
private theorem oct_right_alt (x y : OctZ) :
    oMul (oMul y x) x = oMul y (oMul x x) := by
  have h := congrArg oConj (oct_left_alt (oConj x) (oConj y))
  rw [oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_invol, oConj_invol] at h
  exact h.symm


/-! ## 1. Universal `CD3` Octonion Flexibility & Moufang Identities (Theorems 1–4) -/

def oAdd (x y : OctZ) : OctZ := { lo := qAdd x.lo y.lo, hi := qAdd x.hi y.hi }
def oSub (x y : OctZ) : OctZ := { lo := qSub x.lo y.lo, hi := qSub x.hi y.hi }
def oNeg (x : OctZ) : OctZ := { lo := qNeg x.lo, hi := qNeg x.hi }
def oScalar (s : Int) : OctZ := { lo := qScalar s, hi := { w := 0, x := 0, y := 0, z := 0 } }
def oZero : OctZ := oScalar 0
def oNorm (x : OctZ) : Int := qNorm x.lo + qNorm x.hi
def oDot (x y : OctZ) : Int :=
  x.lo.w * y.lo.w + x.lo.x * y.lo.x + x.lo.y * y.lo.y + x.lo.z * y.lo.z +
  x.hi.w * y.hi.w + x.hi.x * y.hi.x + x.hi.y * y.hi.y + x.hi.z * y.hi.z
def oAssoc (x y z : OctZ) : OctZ := oSub (oMul (oMul x y) z) (oMul x (oMul y z))

private theorem qAdd_comm (p q : QuatZ) : qAdd p q = qAdd q p := by
  apply qExt
  · exact int_add_comm p.w q.w
  · exact int_add_comm p.x q.x
  · exact int_add_comm p.y q.y
  · exact int_add_comm p.z q.z

private theorem qAdd_sub_cancel (p q : QuatZ) : qSub (qAdd p q) q = p := by
  apply qExt
  · exact mpoly_eq (fun | 0 => p.w | _ => q.w) (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0) rfl

private theorem qSub_add_cancel (p q : QuatZ) : qAdd (qSub p q) q = p := by
  apply qExt
  · exact mpoly_eq (fun | 0 => p.w | _ => q.w) (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl

private theorem qSub_eq_zero_iff (p q : QuatZ) (h : qSub p q = { w := 0, x := 0, y := 0, z := 0 }) : p = q := by
  have hw : p.w - q.w = 0 := congrArg QuatZ.w h
  have hx : p.x - q.x = 0 := congrArg QuatZ.x h
  have hy : p.y - q.y = 0 := congrArg QuatZ.y h
  have hz : p.z - q.z = 0 := congrArg QuatZ.z h
  have fix : ∀ a b : Int, a - b = 0 → a = b := fun a b hab => by
    have h1 : a = (a - b) + b := mpoly_eq (fun | 0 => a | _ => b) (.var 0) (.add (.sub (.var 0) (.var 1)) (.var 1)) rfl
    rw [h1, hab]; exact int_zero_add b
  exact qExt (fix _ _ hw) (fix _ _ hx) (fix _ _ hy) (fix _ _ hz)

private theorem oSub_eq_zero_iff (x y : OctZ) (h : oSub x y = oZero) : x = y :=
  oExt (qSub_eq_zero_iff x.lo y.lo (congrArg OctZ.lo h))
       (qSub_eq_zero_iff x.hi y.hi (congrArg OctZ.hi h))

private theorem oAdd_comm (x y : OctZ) : oAdd x y = oAdd y x :=
  oExt (qAdd_comm x.lo y.lo) (qAdd_comm x.hi y.hi)

private theorem oAdd_zero_right (x : OctZ) : oAdd x oZero = x := by
  apply oExt
  · apply qExt
    · exact int_add_zero x.lo.w
    · exact int_add_zero x.lo.x
    · exact int_add_zero x.lo.y
    · exact int_add_zero x.lo.z
  · apply qExt
    · exact int_add_zero x.hi.w
    · exact int_add_zero x.hi.x
    · exact int_add_zero x.hi.y
    · exact int_add_zero x.hi.z

private theorem oZero_add (x : OctZ) : oAdd oZero x = x := by
  rw [oAdd_comm]; exact oAdd_zero_right x

private theorem oAdd_neg_eq_zero (x : OctZ) : oAdd x (oNeg x) = oZero := by
  apply oExt
  · apply qExt
    · exact int_add_right_neg x.lo.w
    · exact int_add_right_neg x.lo.x
    · exact int_add_right_neg x.lo.y
    · exact int_add_right_neg x.lo.z
  · apply qExt
    · exact int_add_right_neg x.hi.w
    · exact int_add_right_neg x.hi.x
    · exact int_add_right_neg x.hi.y
    · exact int_add_right_neg x.hi.z

private theorem oNeg_neg (x : OctZ) : oNeg (oNeg x) = x :=
  oExt (qNeg_neg x.lo) (qNeg_neg x.hi)

private theorem oEq_neg_of_add_zero {x y : OctZ} (h : oAdd x y = oZero) : x = oNeg y := by
  apply oSub_eq_zero_iff
  have hx : ∀ a b : Int, a + b = 0 → a - (-b) = 0 := fun a b hab => by
    have h1 : a - (-b) = a + b := mpoly_eq (fun | 0 => a | _ => b) (.sub (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1)) rfl
    rw [h1, hab]
  apply oExt
  · apply qExt
    · exact hx _ _ (congrArg (fun t => t.lo.w) h)
    · exact hx _ _ (congrArg (fun t => t.lo.x) h)
    · exact hx _ _ (congrArg (fun t => t.lo.y) h)
    · exact hx _ _ (congrArg (fun t => t.lo.z) h)
  · apply qExt
    · exact hx _ _ (congrArg (fun t => t.hi.w) h)
    · exact hx _ _ (congrArg (fun t => t.hi.x) h)
    · exact hx _ _ (congrArg (fun t => t.hi.y) h)
    · exact hx _ _ (congrArg (fun t => t.hi.z) h)

private theorem oMul_add_left (x y z : OctZ) : oMul x (oAdd y z) = oAdd (oMul x y) (oMul x z) := by
  apply oExt
  · dsimp [oMul, oAdd]
    rw [qMul_add_left, qConj_add, qMul_add_right]
    apply qExt
    · exact mpoly_eq (fun | 0 => (qMul x.lo y.lo).w | 1 => (qMul x.lo z.lo).w | 2 => (qMul (qConj y.hi) x.hi).w | _ => (qMul (qConj z.hi) x.hi).w) (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
    · exact mpoly_eq (fun | 0 => (qMul x.lo y.lo).x | 1 => (qMul x.lo z.lo).x | 2 => (qMul (qConj y.hi) x.hi).x | _ => (qMul (qConj z.hi) x.hi).x) (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
    · exact mpoly_eq (fun | 0 => (qMul x.lo y.lo).y | 1 => (qMul x.lo z.lo).y | 2 => (qMul (qConj y.hi) x.hi).y | _ => (qMul (qConj z.hi) x.hi).y) (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
    · exact mpoly_eq (fun | 0 => (qMul x.lo y.lo).z | 1 => (qMul x.lo z.lo).z | 2 => (qMul (qConj y.hi) x.hi).z | _ => (qMul (qConj z.hi) x.hi).z) (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
  · dsimp [oMul, oAdd]
    rw [qMul_add_right, qConj_add, qMul_add_left]
    apply qExt
    · exact mpoly_eq (fun | 0 => (qMul y.hi x.lo).w | 1 => (qMul z.hi x.lo).w | 2 => (qMul x.hi (qConj y.lo)).w | _ => (qMul x.hi (qConj z.lo)).w) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    · exact mpoly_eq (fun | 0 => (qMul y.hi x.lo).x | 1 => (qMul z.hi x.lo).x | 2 => (qMul x.hi (qConj y.lo)).x | _ => (qMul x.hi (qConj z.lo)).x) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    · exact mpoly_eq (fun | 0 => (qMul y.hi x.lo).y | 1 => (qMul z.hi x.lo).y | 2 => (qMul x.hi (qConj y.lo)).y | _ => (qMul x.hi (qConj z.lo)).y) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    · exact mpoly_eq (fun | 0 => (qMul y.hi x.lo).z | 1 => (qMul z.hi x.lo).z | 2 => (qMul x.hi (qConj y.lo)).z | _ => (qMul x.hi (qConj z.lo)).z) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem oMul_add_right (x y z : OctZ) : oMul (oAdd x y) z = oAdd (oMul x z) (oMul y z) := by
  have h := congrArg oConj (oMul_add_left (oConj z) (oConj x) (oConj y))
  have oConj_add : ∀ u v : OctZ, oConj (oAdd u v) = oAdd (oConj u) (oConj v) := fun u v => by
    apply oExt
    · exact qConj_add u.lo v.lo
    · apply qExt
      · exact mpoly_eq (fun | 0 => u.hi.w | _ => v.hi.w) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
      · exact mpoly_eq (fun | 0 => u.hi.x | _ => v.hi.x) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
      · exact mpoly_eq (fun | 0 => u.hi.y | _ => v.hi.y) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
      · exact mpoly_eq (fun | 0 => u.hi.z | _ => v.hi.z) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
  rw [oConj_mul_anti, oConj_add, oConj_add, oConj_mul_anti, oConj_mul_anti, oConj_invol, oConj_invol, oConj_invol] at h
  exact h

private theorem oMul_sub_left (x y z : OctZ) : oMul x (oSub y z) = oSub (oMul x y) (oMul x z) := by
  have h := oMul_add_left x (oSub y z) z
  have hs : oAdd (oSub y z) z = y := oExt (qSub_add_cancel y.lo z.lo) (qSub_add_cancel y.hi z.hi)
  rw [hs] at h
  apply oExt
  · have hl := congrArg (fun t => qSub t (oMul x z).lo) (congrArg OctZ.lo h)
    dsimp [oAdd] at hl; rw [qAdd_sub_cancel] at hl; exact hl.symm
  · have hh := congrArg (fun t => qSub t (oMul x z).hi) (congrArg OctZ.hi h)
    dsimp [oAdd] at hh; rw [qAdd_sub_cancel] at hh; exact hh.symm

private theorem oMul_sub_right (x y z : OctZ) : oMul (oSub x y) z = oSub (oMul x z) (oMul y z) := by
  have h := oMul_add_right (oSub x y) y z
  have hs : oAdd (oSub x y) y = x := oExt (qSub_add_cancel x.lo y.lo) (qSub_add_cancel x.hi y.hi)
  rw [hs] at h
  apply oExt
  · have hl := congrArg (fun t => qSub t (oMul y z).lo) (congrArg OctZ.lo h)
    dsimp [oAdd] at hl; rw [qAdd_sub_cancel] at hl; exact hl.symm
  · have hh := congrArg (fun t => qSub t (oMul y z).hi) (congrArg OctZ.hi h)
    dsimp [oAdd] at hh; rw [qAdd_sub_cancel] at hh; exact hh.symm

private theorem oMul_scalar_left (s : Int) (x : OctZ) :
    oMul (oScalar s) x = OctZ.mk (QuatZ.mk (s * x.lo.w) (s * x.lo.x) (s * x.lo.y) (s * x.lo.z))
                                 (QuatZ.mk (s * x.hi.w) (s * x.hi.x) (s * x.hi.y) (s * x.hi.z)) := by
  let e : Nat → Int := fun
    | 0 => s | 1 => x.lo.w | 2 => x.lo.x | 3 => x.lo.y | 4 => x.lo.z
    | 5 => x.hi.w | 6 => x.hi.x | 7 => x.hi.y | _ => x.hi.z
  apply oExt
  · apply qExt
    · exact mpoly_eq e (.sub (.sub (.sub (.sub (.mul (.var 0) (.var 1)) (.mul (.const 0) (.var 2))) (.mul (.const 0) (.var 3))) (.mul (.const 0) (.var 4))) (.sub (.sub (.sub (.mul (.var 5) (.const 0)) (.mul (.neg (.var 6)) (.const 0))) (.mul (.neg (.var 7)) (.const 0))) (.mul (.neg (.var 8)) (.const 0)))) (.mul (.var 0) (.var 1)) rfl
    · exact mpoly_eq e (.sub (.sub (.add (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 3))) (.sub (.add (.add (.mul (.var 5) (.const 0)) (.mul (.neg (.var 6)) (.const 0))) (.mul (.neg (.var 7)) (.const 0))) (.mul (.neg (.var 8)) (.const 0)))) (.mul (.var 0) (.var 2)) rfl
    · exact mpoly_eq e (.sub (.add (.add (.sub (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 4))) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 2))) (.add (.add (.sub (.mul (.var 5) (.const 0)) (.mul (.neg (.var 6)) (.const 0))) (.mul (.neg (.var 7)) (.const 0))) (.mul (.neg (.var 8)) (.const 0)))) (.mul (.var 0) (.var 3)) rfl
    · exact mpoly_eq e (.sub (.add (.sub (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3))) (.mul (.const 0) (.var 2))) (.mul (.const 0) (.var 1))) (.add (.sub (.add (.mul (.var 5) (.const 0)) (.mul (.neg (.var 6)) (.const 0))) (.mul (.neg (.var 7)) (.const 0))) (.mul (.neg (.var 8)) (.const 0)))) (.mul (.var 0) (.var 4)) rfl
  · apply qExt
    · exact mpoly_eq e (.add (.sub (.sub (.sub (.mul (.var 5) (.var 0)) (.mul (.var 6) (.const 0))) (.mul (.var 7) (.const 0))) (.mul (.var 8) (.const 0))) (.sub (.sub (.sub (.mul (.const 0) (.var 1)) (.mul (.const 0) (.neg (.var 2)))) (.mul (.const 0) (.neg (.var 3)))) (.mul (.const 0) (.neg (.var 4))))) (.mul (.var 0) (.var 5)) rfl
    · exact mpoly_eq e (.add (.sub (.add (.add (.mul (.var 5) (.const 0)) (.mul (.var 6) (.var 0))) (.mul (.var 7) (.const 0))) (.mul (.var 8) (.const 0))) (.sub (.add (.add (.mul (.const 0) (.neg (.var 2))) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.neg (.var 4)))) (.mul (.const 0) (.neg (.var 3))))) (.mul (.var 0) (.var 6)) rfl
    · exact mpoly_eq e (.add (.add (.add (.sub (.mul (.var 5) (.const 0)) (.mul (.var 6) (.const 0))) (.mul (.var 7) (.var 0))) (.mul (.var 8) (.const 0))) (.add (.add (.sub (.mul (.const 0) (.neg (.var 3))) (.mul (.const 0) (.neg (.var 4)))) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.neg (.var 2))))) (.mul (.var 0) (.var 7)) rfl
    · exact mpoly_eq e (.add (.add (.sub (.add (.mul (.var 5) (.const 0)) (.mul (.var 6) (.const 0))) (.mul (.var 7) (.const 0))) (.mul (.var 8) (.var 0))) (.add (.sub (.add (.mul (.const 0) (.neg (.var 4))) (.mul (.const 0) (.neg (.var 3)))) (.mul (.const 0) (.neg (.var 2)))) (.mul (.const 0) (.var 1)))) (.mul (.var 0) (.var 8)) rfl

private theorem oConj_scalar (s : Int) : oConj (oScalar s) = oScalar s := by
  apply oExt
  · apply qExt <;> rfl
  · apply qExt
    · exact mpoly_eq (fun _ => 0) (.neg (.const 0)) (.const 0) rfl
    · exact mpoly_eq (fun _ => 0) (.neg (.const 0)) (.const 0) rfl
    · exact mpoly_eq (fun _ => 0) (.neg (.const 0)) (.const 0) rfl
    · exact mpoly_eq (fun _ => 0) (.neg (.const 0)) (.const 0) rfl

private theorem oMul_scalar_right (s : Int) (x : OctZ) : oMul x (oScalar s) = oMul (oScalar s) x := by
  have h := congrArg oConj (oMul_scalar_left s (oConj x))
  rw [oConj_mul_anti, oConj_invol, oConj_scalar] at h
  rw [h, oMul_scalar_left s x]
  apply oExt
  · apply qExt
    · rfl
    · exact mpoly_eq (fun | 0 => s | _ => x.lo.x) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl
    · exact mpoly_eq (fun | 0 => s | _ => x.lo.y) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl
    · exact mpoly_eq (fun | 0 => s | _ => x.lo.z) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl
  · apply qExt
    · exact mpoly_eq (fun | 0 => s | _ => x.hi.w) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl
    · exact mpoly_eq (fun | 0 => s | _ => x.hi.x) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl
    · exact mpoly_eq (fun | 0 => s | _ => x.hi.y) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl
    · exact mpoly_eq (fun | 0 => s | _ => x.hi.z) (.neg (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.var 1)) rfl

private theorem oMul_zero_left (x : OctZ) : oMul oZero x = oZero := by
  change oMul (oScalar 0) x = oScalar 0
  rw [oMul_scalar_left]
  apply oExt <;> apply qExt <;> exact int_zero_mul _

private theorem oMul_zero_right (x : OctZ) : oMul x oZero = oZero := by
  change oMul x (oScalar 0) = oScalar 0
  rw [oMul_scalar_right]; exact oMul_zero_left x

private theorem oMul_neg_right (x y : OctZ) : oMul x (oNeg y) = oNeg (oMul x y) := by
  have h := oMul_add_left x (oNeg y) y
  have hz : oAdd (oNeg y) y = oZero := by rw [oAdd_comm]; exact oAdd_neg_eq_zero y
  rw [hz, oMul_zero_right] at h
  exact oEq_neg_of_add_zero h.symm

private theorem oMul_neg_left (x y : OctZ) : oMul (oNeg x) y = oNeg (oMul x y) := by
  have h := oMul_add_right (oNeg x) x y
  have hz : oAdd (oNeg x) x = oZero := by rw [oAdd_comm]; exact oAdd_neg_eq_zero x
  rw [hz, oMul_zero_left] at h
  exact oEq_neg_of_add_zero h.symm

private theorem oMul_scalar_assoc_l (s : Int) (x y : OctZ) :
    oMul (oMul (oScalar s) x) y = oMul (oScalar s) (oMul x y) := by
  have h1 : ∀ p q : QuatZ, qMul { w := s * p.w, x := s * p.x, y := s * p.y, z := s * p.z } q =
      { w := s * (qMul p q).w, x := s * (qMul p q).x, y := s * (qMul p q).y, z := s * (qMul p q).z } := fun p q => by
    let e : Nat → Int := fun | 0 => s | 1 => p.w | 2 => p.x | 3 => p.y | 4 => p.z | 5 => q.w | 6 => q.x | 7 => q.y | _ => q.z
    apply qExt
    · exact mpoly_eq e (.sub (.sub (.sub (.mul (.mul (.var 0) (.var 1)) (.var 5)) (.mul (.mul (.var 0) (.var 2)) (.var 6))) (.mul (.mul (.var 0) (.var 3)) (.var 7))) (.mul (.mul (.var 0) (.var 4)) (.var 8)))
        (.mul (.var 0) (.sub (.sub (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.mul (.var 4) (.var 8)))) rfl
    · exact mpoly_eq e (.sub (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 6)) (.mul (.mul (.var 0) (.var 2)) (.var 5))) (.mul (.mul (.var 0) (.var 3)) (.var 8))) (.mul (.mul (.var 0) (.var 4)) (.var 7)))
        (.mul (.var 0) (.sub (.add (.add (.mul (.var 1) (.var 6)) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 8))) (.mul (.var 4) (.var 7)))) rfl
    · exact mpoly_eq e (.add (.add (.sub (.mul (.mul (.var 0) (.var 1)) (.var 7)) (.mul (.mul (.var 0) (.var 2)) (.var 8))) (.mul (.mul (.var 0) (.var 3)) (.var 5))) (.mul (.mul (.var 0) (.var 4)) (.var 6)))
        (.mul (.var 0) (.add (.add (.sub (.mul (.var 1) (.var 7)) (.mul (.var 2) (.var 8))) (.mul (.var 3) (.var 5))) (.mul (.var 4) (.var 6)))) rfl
    · exact mpoly_eq e (.add (.sub (.add (.mul (.mul (.var 0) (.var 1)) (.var 8)) (.mul (.mul (.var 0) (.var 2)) (.var 7))) (.mul (.mul (.var 0) (.var 3)) (.var 6))) (.mul (.mul (.var 0) (.var 4)) (.var 5)))
        (.mul (.var 0) (.add (.sub (.add (.mul (.var 1) (.var 8)) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 5)))) rfl
  have h2 : ∀ p q : QuatZ, qMul p { w := s * q.w, x := s * q.x, y := s * q.y, z := s * q.z } =
      { w := s * (qMul p q).w, x := s * (qMul p q).x, y := s * (qMul p q).y, z := s * (qMul p q).z } := fun p q => by
    let e : Nat → Int := fun | 0 => s | 1 => p.w | 2 => p.x | 3 => p.y | 4 => p.z | 5 => q.w | 6 => q.x | 7 => q.y | _ => q.z
    apply qExt
    · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 1) (.mul (.var 0) (.var 5))) (.mul (.var 2) (.mul (.var 0) (.var 6)))) (.mul (.var 3) (.mul (.var 0) (.var 7)))) (.mul (.var 4) (.mul (.var 0) (.var 8))))
        (.mul (.var 0) (.sub (.sub (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.mul (.var 4) (.var 8)))) rfl
    · exact mpoly_eq e (.sub (.add (.add (.mul (.var 1) (.mul (.var 0) (.var 6))) (.mul (.var 2) (.mul (.var 0) (.var 5)))) (.mul (.var 3) (.mul (.var 0) (.var 8)))) (.mul (.var 4) (.mul (.var 0) (.var 7))))
        (.mul (.var 0) (.sub (.add (.add (.mul (.var 1) (.var 6)) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 8))) (.mul (.var 4) (.var 7)))) rfl
    · exact mpoly_eq e (.add (.add (.sub (.mul (.var 1) (.mul (.var 0) (.var 7))) (.mul (.var 2) (.mul (.var 0) (.var 8)))) (.mul (.var 3) (.mul (.var 0) (.var 5)))) (.mul (.var 4) (.mul (.var 0) (.var 6))))
        (.mul (.var 0) (.add (.add (.sub (.mul (.var 1) (.var 7)) (.mul (.var 2) (.var 8))) (.mul (.var 3) (.var 5))) (.mul (.var 4) (.var 6)))) rfl
    · exact mpoly_eq e (.add (.sub (.add (.mul (.var 1) (.mul (.var 0) (.var 8))) (.mul (.var 2) (.mul (.var 0) (.var 7)))) (.mul (.var 3) (.mul (.var 0) (.var 6)))) (.mul (.var 4) (.mul (.var 0) (.var 5))))
        (.mul (.var 0) (.add (.sub (.add (.mul (.var 1) (.var 8)) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 5)))) rfl
  rw [oMul_scalar_left, oMul_scalar_left]
  apply oExt
  · dsimp [oMul]; rw [h1, h2]
    apply qExt
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul x.lo y.lo).w | _ => (qMul (qConj y.hi) x.hi).w) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.sub (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul x.lo y.lo).x | _ => (qMul (qConj y.hi) x.hi).x) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.sub (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul x.lo y.lo).y | _ => (qMul (qConj y.hi) x.hi).y) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.sub (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul x.lo y.lo).z | _ => (qMul (qConj y.hi) x.hi).z) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.sub (.var 1) (.var 2))) rfl
  · dsimp [oMul]; rw [h1, h2]
    apply qExt
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul y.hi x.lo).w | _ => (qMul x.hi (qConj y.lo)).w) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.add (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul y.hi x.lo).x | _ => (qMul x.hi (qConj y.lo)).x) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.add (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul y.hi x.lo).y | _ => (qMul x.hi (qConj y.lo)).y) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.add (.var 1) (.var 2))) rfl
    · exact mpoly_eq (fun | 0 => s | 1 => (qMul y.hi x.lo).z | _ => (qMul x.hi (qConj y.lo)).z) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.add (.var 1) (.var 2))) rfl

private theorem oMul_scalar_assoc_r (s : Int) (x y : OctZ) :
    oMul x (oMul (oScalar s) y) = oMul (oScalar s) (oMul x y) := by
  have h := congrArg oConj (oMul_scalar_assoc_l s (oConj y) (oConj x))
  rw [oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_invol, oConj_invol, oConj_scalar, oMul_scalar_right s y, oConj_mul_anti, oConj_invol, oConj_invol, oMul_scalar_right s (oMul x y)] at h
  exact h

private theorem oAssoc_scalar_left (s : Int) (y z : OctZ) : oAssoc (oScalar s) y z = oZero := by
  dsimp [oAssoc]; rw [oMul_scalar_assoc_l]
  apply oExt <;> apply qExt <;> exact int_sub_self _

private theorem oAssoc_scalar_right (x y : OctZ) (s : Int) : oAssoc x y (oScalar s) = oZero := by
  dsimp [oAssoc]; rw [oMul_scalar_right, oMul_scalar_right, oMul_scalar_assoc_r]
  apply oExt <;> apply qExt <;> exact int_sub_self _

private theorem q_sub_add_rearr (a b c d : QuatZ) :
    qSub (qAdd a b) (qAdd c d) = qAdd (qSub a c) (qSub b d) := by
  have f : ∀ x y z w : Int, (x + y) - (z + w) = (x - z) + (y - w) := fun x y z w =>
    mpoly_eq (fun | 0 => x | 1 => y | 2 => z | _ => w)
      (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
  exact qExt (f _ _ _ _) (f _ _ _ _) (f _ _ _ _) (f _ _ _ _)

private theorem q_sub_sub_rearr (a b c d : QuatZ) :
    qSub (qSub a b) (qSub c d) = qSub (qSub a c) (qSub b d) := by
  have f : ∀ x y z w : Int, (x - y) - (z - w) = (x - z) - (y - w) := fun x y z w =>
    mpoly_eq (fun | 0 => x | 1 => y | 2 => z | _ => w)
      (.sub (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
      (.sub (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
  exact qExt (f _ _ _ _) (f _ _ _ _) (f _ _ _ _) (f _ _ _ _)

private theorem oAssoc_add_left (x1 x2 y z : OctZ) : oAssoc (oAdd x1 x2) y z = oAdd (oAssoc x1 y z) (oAssoc x2 y z) := by
  dsimp [oAssoc]; rw [oMul_add_right, oMul_add_right, oMul_add_right]
  exact oExt (q_sub_add_rearr _ _ _ _) (q_sub_add_rearr _ _ _ _)

private theorem oAssoc_add_mid (x y1 y2 z : OctZ) : oAssoc x (oAdd y1 y2) z = oAdd (oAssoc x y1 z) (oAssoc x y2 z) := by
  dsimp [oAssoc]; rw [oMul_add_left x y1 y2, oMul_add_right (oMul x y1) (oMul x y2) z, oMul_add_right y1 y2 z, oMul_add_left x (oMul y1 z) (oMul y2 z)]
  exact oExt (q_sub_add_rearr _ _ _ _) (q_sub_add_rearr _ _ _ _)

private theorem oAssoc_add_right (x y z1 z2 : OctZ) : oAssoc x y (oAdd z1 z2) = oAdd (oAssoc x y z1) (oAssoc x y z2) := by
  dsimp [oAssoc]; rw [oMul_add_left, oMul_add_left, oMul_add_left]
  exact oExt (q_sub_add_rearr _ _ _ _) (q_sub_add_rearr _ _ _ _)

private theorem oAssoc_sub_left (x1 x2 y z : OctZ) : oAssoc (oSub x1 x2) y z = oSub (oAssoc x1 y z) (oAssoc x2 y z) := by
  dsimp [oAssoc]; rw [oMul_sub_right, oMul_sub_right, oMul_sub_right]
  exact oExt (q_sub_sub_rearr _ _ _ _) (q_sub_sub_rearr _ _ _ _)

private theorem oAssoc_sub_right (x y z1 z2 : OctZ) : oAssoc x y (oSub z1 z2) = oSub (oAssoc x y z1) (oAssoc x y z2) := by
  dsimp [oAssoc]; rw [oMul_sub_left, oMul_sub_left, oMul_sub_left]
  exact oExt (q_sub_sub_rearr _ _ _ _) (q_sub_sub_rearr _ _ _ _)

private theorem oAssoc_left_alt (x y : OctZ) : oAssoc x x y = oZero := by
  dsimp [oAssoc]; rw [oct_left_alt x y]
  apply oExt <;> apply qExt <;> exact int_sub_self _

private theorem oAssoc_right_alt (x y : OctZ) : oAssoc x y y = oZero := by
  dsimp [oAssoc]; rw [oct_right_alt y x]
  apply oExt <;> apply qExt <;> exact int_sub_self _

private theorem oAssoc_skew_12 (x y z : OctZ) : oAssoc x y z = oNeg (oAssoc y x z) := by
  have h := oAssoc_left_alt (oAdd x y) z
  rw [oAssoc_add_left, oAssoc_add_mid, oAssoc_add_mid, oAssoc_left_alt, oAssoc_left_alt, oZero_add, oAdd_zero_right] at h
  exact oEq_neg_of_add_zero h

private theorem oAssoc_skew_23 (x y z : OctZ) : oAssoc x y z = oNeg (oAssoc x z y) := by
  have h := oAssoc_right_alt x (oAdd y z)
  rw [oAssoc_add_mid, oAssoc_add_right, oAssoc_add_right, oAssoc_right_alt, oAssoc_right_alt, oZero_add, oAdd_zero_right] at h
  exact oEq_neg_of_add_zero h

private theorem oAssoc_cyclic (x y z : OctZ) : oAssoc y z x = oAssoc x y z := by
  have h1 := oAssoc_skew_12 x y z
  have h2 := oAssoc_skew_23 y x z
  rw [h2, oNeg_neg] at h1
  exact h1.symm

/-- Theorem 1 (`das-hypercomplex-matrix-agi`): **Universal `CD3` octonion flexibility**
`(x · y) · x = x · (y · x)` for **ALL** `x, y : OctZ` (derived with zero division by 2 from
skew-symmetry + right-alternativity). -/
theorem octonion_cd3_flexible_universal (x y : OctZ) :
    oMul (oMul x y) x = oMul x (oMul y x) := by
  apply oSub_eq_zero_iff
  change oAssoc x y x = oZero
  rw [oAssoc_skew_12, oAssoc_right_alt]
  apply oExt <;> apply qExt <;> exact mpoly_eq (fun _ => 0) (.neg (.const 0)) (.const 0) rfl

private theorem oAdd_oConj (x : OctZ) : oAdd x (oConj x) = oScalar (2 * x.lo.w) := by
  apply oExt
  · apply qExt
    · exact mpoly_eq (fun _ => x.lo.w) (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl
    · exact int_add_right_neg _
    · exact int_add_right_neg _
    · exact int_add_right_neg _
  · apply qExt
    · exact int_add_right_neg _
    · exact int_add_right_neg _
    · exact int_add_right_neg _
    · exact int_add_right_neg _

private theorem oAdd_comm_mul_eq (x z : OctZ) :
    oAdd (oMul x z) (oMul z x) =
    oSub (oAdd (oMul (oScalar (2 * x.lo.w)) z) (oMul (oScalar (2 * z.lo.w)) x)) (oScalar (2 * oDot x z)) := by
  have q_anticomm : ∀ p q : QuatZ, qAdd (qMul p q) (qMul q p) =
      qSub (qAdd { w := 2 * p.w * q.w, x := 2 * p.w * q.x, y := 2 * p.w * q.y, z := 2 * p.w * q.z }
                 { w := 2 * q.w * p.w, x := 2 * q.w * p.x, y := 2 * q.w * p.y, z := 2 * q.w * p.z })
           (qScalar (2 * (p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z))) := fun p q => by
    let e : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
    apply qExt
    · exact mpoly_eq e (.add (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))
                              (.sub (.sub (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 1))) (.mul (.var 6) (.var 2))) (.mul (.var 7) (.var 3))))
        (.sub (.add (.mul (.mul (.const 2) (.var 0)) (.var 4)) (.mul (.mul (.const 2) (.var 4)) (.var 0)))
              (.mul (.const 2) (.add (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))))) rfl
    · exact mpoly_eq e (.add (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6)))
                              (.sub (.add (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.mul (.var 6) (.var 3))) (.mul (.var 7) (.var 2))))
        (.sub (.add (.mul (.mul (.const 2) (.var 0)) (.var 5)) (.mul (.mul (.const 2) (.var 4)) (.var 1))) (.const 0)) rfl
    · exact mpoly_eq e (.add (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5)))
                              (.add (.add (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3))) (.mul (.var 6) (.var 0))) (.mul (.var 7) (.var 1))))
        (.sub (.add (.mul (.mul (.const 2) (.var 0)) (.var 6)) (.mul (.mul (.const 2) (.var 4)) (.var 2))) (.const 0)) rfl
    · exact mpoly_eq e (.add (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4)))
                              (.add (.sub (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.mul (.var 6) (.var 1))) (.mul (.var 7) (.var 0))))
        (.sub (.add (.mul (.mul (.const 2) (.var 0)) (.var 7)) (.mul (.mul (.const 2) (.var 4)) (.var 3))) (.const 0)) rfl
  rw [oMul_scalar_left, oMul_scalar_left]
  apply oExt
  · dsimp [oMul, oAdd, oSub, oScalar, qScalar]
    have hdb : ∀ p q : QuatZ, qAdd (qMul (qConj q) p) (qMul (qConj p) q) =
        qScalar (2 * (p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z)) := fun p q => by
      let e : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
      apply qExt
      · exact mpoly_eq e (.add (.sub (.sub (.sub (.mul (.var 4) (.var 0)) (.mul (.neg (.var 5)) (.var 1))) (.mul (.neg (.var 6)) (.var 2))) (.mul (.neg (.var 7)) (.var 3)))
                                (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.mul (.neg (.var 2)) (.var 6))) (.mul (.neg (.var 3)) (.var 7))))
          (.mul (.const 2) (.add (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) rfl
      · exact mpoly_eq e (.add (.sub (.add (.add (.mul (.var 4) (.var 1)) (.mul (.neg (.var 5)) (.var 0))) (.mul (.neg (.var 6)) (.var 3))) (.mul (.neg (.var 7)) (.var 2)))
                                (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.mul (.neg (.var 2)) (.var 7))) (.mul (.neg (.var 3)) (.var 6)))) (.const 0) rfl
      · exact mpoly_eq e (.add (.add (.add (.sub (.mul (.var 4) (.var 2)) (.mul (.neg (.var 5)) (.var 3))) (.mul (.neg (.var 6)) (.var 0))) (.mul (.neg (.var 7)) (.var 1)))
                                (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.neg (.var 1)) (.var 7))) (.mul (.neg (.var 2)) (.var 4))) (.mul (.neg (.var 3)) (.var 5)))) (.const 0) rfl
      · exact mpoly_eq e (.add (.add (.sub (.add (.mul (.var 4) (.var 3)) (.mul (.neg (.var 5)) (.var 2))) (.mul (.neg (.var 6)) (.var 1))) (.mul (.neg (.var 7)) (.var 0)))
                                (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.neg (.var 1)) (.var 6))) (.mul (.neg (.var 2)) (.var 5))) (.mul (.neg (.var 3)) (.var 4)))) (.const 0) rfl
    have hre : ∀ p q r s : QuatZ, qAdd (qSub p r) (qSub q s) = qSub (qAdd p q) (qAdd r s) := fun p q r s =>
      (q_sub_add_rearr p q r s).symm
    rw [hre, q_anticomm x.lo z.lo, hdb x.hi z.hi]
    change qSub (qSub _ _) _ = qSub _ (qScalar (2 * oDot x z))
    dsimp [oDot, qScalar]
    apply qExt
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.lo.w | 1 => 2 * z.lo.w * x.lo.w | 2 => x.lo.w * z.lo.w | 3 => x.lo.x * z.lo.x | 4 => x.lo.y * z.lo.y | 5 => x.lo.z * z.lo.z | 6 => x.hi.w * z.hi.w | 7 => x.hi.x * z.hi.x | 8 => x.hi.y * z.hi.y | _ => x.hi.z * z.hi.z)
        (.sub (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.add (.add (.add (.var 2) (.var 3)) (.var 4)) (.var 5)))) (.mul (.const 2) (.add (.add (.add (.var 6) (.var 7)) (.var 8)) (.var 9))))
        (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.add (.add (.add (.add (.add (.add (.add (.var 2) (.var 3)) (.var 4)) (.var 5)) (.var 6)) (.var 7)) (.var 8)) (.var 9)))) rfl
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.lo.x | _ => 2 * z.lo.w * x.lo.x) (.sub (.sub (.add (.var 0) (.var 1)) (.const 0)) (.const 0)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.lo.y | _ => 2 * z.lo.w * x.lo.y) (.sub (.sub (.add (.var 0) (.var 1)) (.const 0)) (.const 0)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.lo.z | _ => 2 * z.lo.w * x.lo.z) (.sub (.sub (.add (.var 0) (.var 1)) (.const 0)) (.const 0)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl
  · dsimp [oMul, oAdd, oSub, oScalar, qScalar]
    have h1 : qAdd (qMul z.hi x.lo) (qMul z.hi (qConj x.lo)) = { w := 2 * x.lo.w * z.hi.w, x := 2 * x.lo.w * z.hi.x, y := 2 * x.lo.w * z.hi.y, z := 2 * x.lo.w * z.hi.z } := by
      rw [← qMul_add_left, qAdd_qConj]
      let e : Nat → Int := fun | 0 => 2 * x.lo.w | 1 => z.hi.w | 2 => z.hi.x | 3 => z.hi.y | _ => z.hi.z
      apply qExt
      · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 1) (.var 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.const 0))) (.mul (.var 0) (.var 1)) rfl
      · exact mpoly_eq e (.sub (.add (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.const 0))) (.mul (.var 0) (.var 2)) rfl
      · exact mpoly_eq e (.add (.add (.sub (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.var 0))) (.mul (.var 4) (.const 0))) (.mul (.var 0) (.var 3)) rfl
      · exact mpoly_eq e (.add (.sub (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.var 0))) (.mul (.var 0) (.var 4)) rfl
    have h2 : qAdd (qMul x.hi (qConj z.lo)) (qMul x.hi z.lo) = { w := 2 * z.lo.w * x.hi.w, x := 2 * z.lo.w * x.hi.x, y := 2 * z.lo.w * x.hi.y, z := 2 * z.lo.w * x.hi.z } := by
      rw [qAdd_comm, ← qMul_add_left, qAdd_qConj]
      let e : Nat → Int := fun | 0 => 2 * z.lo.w | 1 => x.hi.w | 2 => x.hi.x | 3 => x.hi.y | _ => x.hi.z
      apply qExt
      · exact mpoly_eq e (.sub (.sub (.sub (.mul (.var 1) (.var 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.const 0))) (.mul (.var 0) (.var 1)) rfl
      · exact mpoly_eq e (.sub (.add (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.const 0))) (.mul (.var 0) (.var 2)) rfl
      · exact mpoly_eq e (.add (.add (.sub (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.var 0))) (.mul (.var 4) (.const 0))) (.mul (.var 0) (.var 3)) rfl
      · exact mpoly_eq e (.add (.sub (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.mul (.var 4) (.var 0))) (.mul (.var 0) (.var 4)) rfl
    have hre : ∀ p q r s : QuatZ, qAdd (qAdd p r) (qAdd q s) = qAdd (qAdd p s) (qAdd r q) := fun p q r s => by
      have f : ∀ a b c d : Int, (a + c) + (b + d) = (a + d) + (c + b) := fun a b c d =>
        mpoly_eq (fun | 0 => a | 1 => b | 2 => c | _ => d)
          (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
          (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1))) rfl
      exact qExt (f _ _ _ _) (f _ _ _ _) (f _ _ _ _) (f _ _ _ _)
    rw [hre, h1, h2]
    apply qExt
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.hi.w | _ => 2 * z.lo.w * x.hi.w) (.add (.var 0) (.var 1)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.hi.x | _ => 2 * z.lo.w * x.hi.x) (.add (.var 0) (.var 1)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.hi.y | _ => 2 * z.lo.w * x.hi.y) (.add (.var 0) (.var 1)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl
    · exact mpoly_eq (fun | 0 => 2 * x.lo.w * z.hi.z | _ => 2 * z.lo.w * x.hi.z) (.add (.var 0) (.var 1)) (.sub (.add (.var 0) (.var 1)) (.const 0)) rfl

private theorem oMul_self_eq (x : OctZ) : oMul x x = oSub (oMul (oScalar (2 * x.lo.w)) x) (oScalar (oNorm x)) := by
  have h := oAdd_comm_mul_eq x x
  have hd : oDot x x = oNorm x := by
    let e : Nat → Int := fun | 0 => x.lo.w | 1 => x.lo.x | 2 => x.lo.y | 3 => x.lo.z | 4 => x.hi.w | 5 => x.hi.x | 6 => x.hi.y | _ => x.hi.z
    exact mpoly_eq e
      (.add (.add (.add (.add (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.mul (.var 4) (.var 4))) (.mul (.var 5) (.var 5))) (.mul (.var 6) (.var 6))) (.mul (.var 7) (.var 7)))
      (.add (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.add (.add (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5))) (.mul (.var 6) (.var 6))) (.mul (.var 7) (.var 7)))) rfl
  rw [hd] at h
  have half : ∀ a b c : Int, a + a = (b + b) - (2 * c) → a = b - c := fun a b c hab => by
    have h2 : 2 * a = 2 * (b - c) := by
      have ha : 2 * a = a + a := mpoly_eq (fun _ => a) (.mul (.const 2) (.var 0)) (.add (.var 0) (.var 0)) rfl
      rw [ha, hab]
      exact mpoly_eq (fun | 0 => b | _ => c) (.sub (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 1))) (.mul (.const 2) (.sub (.var 0) (.var 1))) rfl
    have hcancel : 2 * (a - (b - c)) = 0 := by
      have hs : 2 * (a - (b - c)) = 2 * a - 2 * (b - c) := mpoly_eq (fun | 0 => a | _ => b - c) (.mul (.const 2) (.sub (.var 0) (.var 1))) (.sub (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 1))) rfl
      rw [hs, h2]; exact int_sub_self _
    have hsub0 : a - (b - c) = 0 := int_two_mul_cancel hcancel
    have hr : a = (a - (b - c)) + (b - c) := mpoly_eq (fun | 0 => a | _ => b - c) (.var 0) (.add (.sub (.var 0) (.var 1)) (.var 1)) rfl
    rw [hr, hsub0]; exact int_zero_add _
  apply oExt
  · apply qExt
    · exact half _ _ _ (congrArg (fun t => t.lo.w) h)
    · exact half _ _ _ (congrArg (fun t => t.lo.x) h)
    · exact half _ _ _ (congrArg (fun t => t.lo.y) h)
    · exact half _ _ _ (congrArg (fun t => t.lo.z) h)
  · apply qExt
    · exact half _ _ _ (congrArg (fun t => t.hi.w) h)
    · exact half _ _ _ (congrArg (fun t => t.hi.x) h)
    · exact half _ _ _ (congrArg (fun t => t.hi.y) h)
    · exact half _ _ _ (congrArg (fun t => t.hi.z) h)

private theorem teichmuller_id (w x y z : OctZ) :
    oAdd (oSub (oAssoc (oMul w x) y z) (oAssoc w (oMul x y) z)) (oAssoc w x (oMul y z)) =
    oAdd (oMul w (oAssoc x y z)) (oMul (oAssoc w x y) z) := by
  dsimp [oAssoc]
  rw [oMul_sub_left, oMul_sub_right]
  have f : ∀ a b c d e : Int, ((a - b) - (c - d)) + (b - e) = (d - e) + (a - c) := fun a b c d e =>
    mpoly_eq (fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e)
      (.add (.sub (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))) (.sub (.var 1) (.var 4)))
      (.add (.sub (.var 3) (.var 4)) (.sub (.var 0) (.var 2))) rfl
  apply oExt
  · exact qExt (f _ _ _ _ _) (f _ _ _ _ _) (f _ _ _ _ _) (f _ _ _ _ _)
  · exact qExt (f _ _ _ _ _) (f _ _ _ _ _) (f _ _ _ _ _) (f _ _ _ _ _)

private theorem oSub_zero_right (x : OctZ) : oSub x oZero = x := by
  have f : ∀ a : Int, a - 0 = a := fun a => mpoly_eq (fun _ => a) (.sub (.var 0) (.const 0)) (.var 0) rfl
  exact oExt (qExt (f _) (f _) (f _) (f _)) (qExt (f _) (f _) (f _) (f _))

private theorem oConj_eq_scalar_sub (x : OctZ) : oConj x = oSub (oScalar (2 * x.lo.w)) x := by
  have h := oAdd_oConj x
  apply oExt
  · have hl := congrArg (fun t => qSub t x.lo) (congrArg OctZ.lo h)
    dsimp [oAdd] at hl
    have hc : qSub (qAdd x.lo (qConj x.lo)) x.lo = qConj x.lo := by rw [qAdd_comm]; exact qAdd_sub_cancel _ _
    change qSub (qAdd x.lo (qConj x.lo)) x.lo = _ at hl
    rw [hc] at hl; exact hl
  · have hh := congrArg (fun t => qSub t x.hi) (congrArg OctZ.hi h)
    dsimp [oAdd] at hh
    have hc : qSub (qAdd x.hi (qNeg x.hi)) x.hi = qNeg x.hi := by rw [qAdd_comm]; exact qAdd_sub_cancel _ _
    change qSub (qAdd x.hi (qNeg x.hi)) x.hi = _ at hh
    rw [hc] at hh; exact hh

private theorem oAssoc_x_xy_eq_conj (x y z : OctZ) :
    oAssoc x (oMul x y) z = oMul (oConj x) (oAssoc x y z) := by
  have ht := teichmuller_id x x y z
  rw [oAssoc_left_alt, oAssoc_left_alt, oAdd_zero_right, oMul_zero_left, oAdd_zero_right] at ht
  have hsq : oAssoc (oMul x x) y z = oMul (oScalar (2 * x.lo.w)) (oAssoc x y z) := by
    rw [oMul_self_eq, oAssoc_sub_left, oAssoc_scalar_left, oSub_zero_right]
    dsimp [oAssoc]
    rw [oMul_scalar_assoc_l, oMul_scalar_assoc_l, oMul_scalar_assoc_l]
    exact (oMul_sub_left (oScalar (2 * x.lo.w)) _ _).symm
  rw [hsq] at ht
  rw [oConj_eq_scalar_sub, oMul_sub_right]
  have f : ∀ a b c : Int, a - b = c → b = a - c := fun a b c hab => by
    rw [← hab]
    exact mpoly_eq (fun | 0 => a | _ => b) (.var 1) (.sub (.var 0) (.sub (.var 0) (.var 1))) rfl
  apply oExt
  · exact qExt (f _ _ _ (congrArg (fun t => t.lo.w) ht))
               (f _ _ _ (congrArg (fun t => t.lo.x) ht))
               (f _ _ _ (congrArg (fun t => t.lo.y) ht))
               (f _ _ _ (congrArg (fun t => t.lo.z) ht))
  · exact qExt (f _ _ _ (congrArg (fun t => t.hi.w) ht))
               (f _ _ _ (congrArg (fun t => t.hi.x) ht))
               (f _ _ _ (congrArg (fun t => t.hi.y) ht))
               (f _ _ _ (congrArg (fun t => t.hi.z) ht))

private theorem oAssoc_x_y_xz_eq_conj (x y z : OctZ) :
    oAssoc x y (oMul x z) = oMul (oConj x) (oAssoc x y z) := by
  rw [oAssoc_skew_23 x y (oMul x z), oAssoc_x_xy_eq_conj x z y, oAssoc_skew_23 x z y, oMul_neg_right, oNeg_neg]

private theorem oAssoc_x_y_zx_eq (x y z : OctZ) :
    oAssoc x y (oMul z x) = oMul x (oAssoc x y z) := by
  have hsum := oAdd_comm_mul_eq x z
  have ha := congrArg (fun t => oAssoc x y t) hsum
  rw [oAssoc_add_right, oAssoc_sub_right, oAssoc_add_right, oAssoc_scalar_right, oSub_zero_right] at ha
  have hsc : oAssoc x y (oMul (oScalar (2 * x.lo.w)) z) = oMul (oScalar (2 * x.lo.w)) (oAssoc x y z) := by
    dsimp [oAssoc]
    rw [oMul_scalar_assoc_r (2 * x.lo.w) (oMul x y) z, oMul_scalar_assoc_r (2 * x.lo.w) y z, oMul_scalar_assoc_r (2 * x.lo.w) x (oMul y z)]
    exact (oMul_sub_left (oScalar (2 * x.lo.w)) _ _).symm
  have hzx_sc : oAssoc x y (oMul (oScalar (2 * z.lo.w)) x) = oZero := by
    dsimp [oAssoc]
    rw [oMul_scalar_assoc_r (2 * z.lo.w) (oMul x y) x, oMul_scalar_assoc_r (2 * z.lo.w) y x, oMul_scalar_assoc_r (2 * z.lo.w) x (oMul y x)]
    have hf : oSub (oMul (oMul x y) x) (oMul x (oMul y x)) = oZero := by
      rw [octonion_cd3_flexible_universal]; apply oExt <;> apply qExt <;> exact int_sub_self _
    rw [← oMul_sub_left (oScalar (2 * z.lo.w)), hf, oMul_zero_right]
  rw [hsc, hzx_sc, oAdd_zero_right, oAssoc_x_y_xz_eq_conj, oConj_eq_scalar_sub, oMul_sub_right] at ha
  have f : ∀ a b c : Int, (a - c) + b = a → b = c := fun a b c h => by
    have h1 : b = ((a - c) + b) - (a - c) :=
      mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.var 1) (.sub (.add (.sub (.var 0) (.var 2)) (.var 1)) (.sub (.var 0) (.var 2))) rfl
    rw [h1, h]
    exact mpoly_eq (fun | 0 => a | _ => c) (.sub (.var 0) (.sub (.var 0) (.var 1))) (.var 1) rfl
  apply oExt
  · exact qExt (f _ _ _ (congrArg (fun t => t.lo.w) ha))
               (f _ _ _ (congrArg (fun t => t.lo.x) ha))
               (f _ _ _ (congrArg (fun t => t.lo.y) ha))
               (f _ _ _ (congrArg (fun t => t.lo.z) ha))
  · exact qExt (f _ _ _ (congrArg (fun t => t.hi.w) ha))
               (f _ _ _ (congrArg (fun t => t.hi.x) ha))
               (f _ _ _ (congrArg (fun t => t.hi.y) ha))
               (f _ _ _ (congrArg (fun t => t.hi.z) ha))

/-- Theorem 2 (`das-hypercomplex-matrix-agi`): **Universal `CD3` octonion left Moufang identity**
`((x · y) · x) · z = x · (y · (x · z))` for **ALL** `x, y, z : OctZ`.
Closes the exact algebraic boundary contrasting with `M31.sedenion_cd4_moufang_failure`. -/
theorem octonion_cd3_left_moufang_universal (x y z : OctZ) :
    oMul (oMul (oMul x y) x) z = oMul x (oMul y (oMul x z)) := by
  apply oSub_eq_zero_iff
  rw [octonion_cd3_flexible_universal x y]
  have hsplit : oSub (oMul (oMul x (oMul y x)) z) (oMul x (oMul y (oMul x z))) =
      oAdd (oAssoc x (oMul y x) z) (oMul x (oAssoc y x z)) := by
    dsimp [oAssoc]; rw [oMul_sub_left]
    have f : ∀ a b c : Int, a - c = (a - b) + (b - c) := fun a b c =>
      mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.sub (.var 0) (.var 2)) (.add (.sub (.var 0) (.var 1)) (.sub (.var 1) (.var 2))) rfl
    exact oExt (qExt (f _ _ _) (f _ _ _) (f _ _ _) (f _ _ _))
               (qExt (f _ _ _) (f _ _ _) (f _ _ _) (f _ _ _))
  rw [hsplit, oAssoc_skew_23 x (oMul y x) z, oAssoc_x_y_zx_eq x z y,
      oAssoc_skew_23 x z y, oMul_neg_right, oNeg_neg,
      oAssoc_skew_12 y x z, oMul_neg_right, oAdd_neg_eq_zero]

/-- Theorem 3 (`das-hypercomplex-matrix-agi`): **Universal `CD3` octonion right Moufang identity**
`((z · x) · y) · x = z · (x · (y · x))` for **ALL** `x, y, z : OctZ` via `oConj` anti-homomorphism. -/
theorem octonion_cd3_right_moufang_universal (x y z : OctZ) :
    oMul (oMul (oMul z x) y) x = oMul z (oMul x (oMul y x)) := by
  have h := congrArg oConj (octonion_cd3_left_moufang_universal (oConj x) (oConj y) (oConj z))
  rw [oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_mul_anti, oConj_mul_anti,
      oConj_invol, oConj_invol, oConj_invol] at h
  exact h.symm

/-- Theorem 4 (`das-hypercomplex-matrix-agi`): **Universal `CD3` octonion middle Moufang identity**
`(x · y) · (z · x) = x · ((y · z) · x)` for **ALL** `x, y, z : OctZ`. -/
theorem octonion_cd3_middle_moufang_universal (x y z : OctZ) :
    oMul (oMul x y) (oMul z x) = oMul x (oMul (oMul y z) x) := by
  apply oSub_eq_zero_iff
  have hsplit : oSub (oMul (oMul x y) (oMul z x)) (oMul x (oMul (oMul y z) x)) =
      oSub (oAssoc x y (oMul z x)) (oMul x (oAssoc y z x)) := by
    dsimp [oAssoc]; rw [oMul_sub_left]
    have f : ∀ a b c : Int, a - b = (a - c) - (b - c) := fun a b c =>
      mpoly_eq (fun | 0 => a | 1 => b | _ => c) (.sub (.var 0) (.var 1)) (.sub (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 2))) rfl
    exact oExt (qExt (f _ _ _) (f _ _ _) (f _ _ _) (f _ _ _))
               (qExt (f _ _ _) (f _ _ _) (f _ _ _) (f _ _ _))
  rw [hsplit, oAssoc_x_y_zx_eq x y z, oAssoc_cyclic x y z]
  apply oExt <;> apply qExt <;> exact int_sub_self _

/-! ## 2. Arbitrary-Dimension `∀ n : Nat` `Vec_n` Delta Rule & `Mat_n` Fold Telescoping (Theorems 5–6) -/

def dotSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => dotSum k f + f k

private theorem dotSum_congr : ∀ {n : Nat} {f g : Nat → Int},
    (∀ i : Nat, i < n → f i = g i) → dotSum n f = dotSum n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    change dotSum k f + f k = dotSum k g + g k
    rw [dotSum_congr (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))),
        h k (Nat.lt_succ_self k)]

private theorem dotSum_zero : ∀ n : Nat, dotSum n (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by change dotSum k (fun _ => 0) + 0 = 0; rw [dotSum_zero k]; rfl

private theorem dotSum_add : ∀ (n : Nat) (f g : Nat → Int),
    dotSum n (fun i => f i + g i) = dotSum n f + dotSum n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    change dotSum k (fun i => f i + g i) + (f k + g k) = (dotSum k f + f k) + (dotSum k g + g k)
    rw [dotSum_add k f g]
    exact mpoly_eq (fun | 0 => dotSum k f | 1 => f k | 2 => dotSum k g | _ => g k)
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) rfl

private theorem dotSum_sub : ∀ (n : Nat) (f g : Nat → Int),
    dotSum n (fun i => f i - g i) = dotSum n f - dotSum n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    change dotSum k (fun i => f i - g i) + (f k - g k) = (dotSum k f + f k) - (dotSum k g + g k)
    rw [dotSum_sub k f g]
    exact mpoly_eq (fun | 0 => dotSum k f | 1 => f k | 2 => dotSum k g | _ => g k)
      (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3)))
      (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) rfl

private theorem dotSum_mul_left : ∀ (n : Nat) (c : Int) (f : Nat → Int),
    dotSum n (fun i => c * f i) = c * dotSum n f
  | 0, c, _ => (int_mul_zero c).symm
  | k + 1, c, f => by
    change dotSum k (fun i => c * f i) + c * f k = c * (dotSum k f + f k)
    rw [dotSum_mul_left k c f, int_mul_add]

private theorem dotSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    dotSum n (fun i => f i * c) = dotSum n f * c := by
  have hc : dotSum n (fun i => f i * c) = dotSum n (fun i => c * f i) :=
    dotSum_congr (fun i _ => int_mul_comm (f i) c)
  rw [hc, dotSum_mul_left, int_mul_comm]

private theorem dotSum_swap : ∀ (m n : Nat) (f : Nat → Nat → Int),
    dotSum m (fun i => dotSum n (fun j => f i j)) =
    dotSum n (fun j => dotSum m (fun i => f i j))
  | 0, n, _ => (dotSum_zero n).symm
  | m + 1, n, f => by
    change dotSum m (fun i => dotSum n (fun j => f i j)) + dotSum n (fun j => f m j) =
           dotSum n (fun j => dotSum m (fun i => f i j) + f m j)
    rw [dotSum_swap m n f, dotSum_add]

def vecDotN (n : Nat) (u v : Nat → Int) : Int := dotSum n (fun i => u i * v i)
def vecNormSqN (n : Nat) (v : Nat → Int) : Int := vecDotN n v v
def deltaActionN (n : Nat) (d eta : Int) (k v : Nat → Int) (i : Nat) : Int :=
  d * v i - eta * k i * vecDotN n k v

/-- Theorem 5 (`M31/M32 → ∀ n : Nat`): Arbitrary-dimension rank-1 delta-rule operator
`Mv = (d·I_n − η·k kᵀ)v` satisfies exact norm identity
`‖Mv‖² = d²‖v‖² − η(2d − η‖k‖²)⟨k,v⟩²`, exact orthogonal preservation, contraction,
strict contraction, and amplification for **ALL** `n : Nat`, `d, η : Int`, `k, v : Nat → Int`. -/
theorem general_vec_n_delta_contraction_and_amplification
    (n : Nat) (d eta : Int) (k v : Nat → Int) :
    let mv := deltaActionN n d eta k v
    let s := eta * vecDotN n k v
    (vecNormSqN n mv = d * d * vecNormSqN n v - eta * (2 * d - eta * vecNormSqN n k) * (vecDotN n k v * vecDotN n k v)) ∧
    (vecDotN n k v = 0 → ∀ i : Nat, mv i = d * v i) ∧
    (0 ≤ eta → eta * vecNormSqN n k ≤ 2 * d → vecNormSqN n mv ≤ d * d * vecNormSqN n v) ∧
    (0 < eta → eta * vecNormSqN n k < 2 * d → vecDotN n k v ≠ 0 → vecNormSqN n mv < d * d * vecNormSqN n v) ∧
    (0 < eta → 2 * d < eta * vecNormSqN n k → vecDotN n k v ≠ 0 → d * d * vecNormSqN n v < vecNormSqN n mv) ∧
    (∀ i : Nat, mv i = d * v i - s * k i) := by
  have hs_eq : ∀ i : Nat, deltaActionN n d eta k v i = d * v i - (eta * vecDotN n k v) * k i := fun i => by
    dsimp [deltaActionN]
    exact mpoly_eq (fun | 0 => d | 1 => v i | 2 => eta | 3 => k i | _ => vecDotN n k v)
      (.sub (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.var 4)))
      (.sub (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 4)) (.var 3))) rfl
  have hnorm : vecNormSqN n (deltaActionN n d eta k v) =
      d * d * vecNormSqN n v - eta * (2 * d - eta * vecNormSqN n k) * (vecDotN n k v * vecDotN n k v) := by
    let s := eta * vecDotN n k v
    have hexp : dotSum n (fun i => deltaActionN n d eta k v i * deltaActionN n d eta k v i) =
        dotSum n (fun i => (d * d * (v i * v i) - (2 * d * s) * (k i * v i)) + (s * s) * (k i * k i)) :=
      dotSum_congr (fun i _ => by
        rw [hs_eq i]
        exact mpoly_eq (fun | 0 => d | 1 => s | 2 => v i | _ => k i)
          (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
          (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))
                      (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.var 3) (.var 2))))
                (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3)))) rfl)
    change dotSum n (fun i => deltaActionN n d eta k v i * deltaActionN n d eta k v i) = _
    rw [hexp, dotSum_add, dotSum_sub, dotSum_mul_left, dotSum_mul_left, dotSum_mul_left]
    exact mpoly_eq (fun | 0 => d | 1 => eta | 2 => vecNormSqN n v | 3 => vecNormSqN n k | _ => vecDotN n k v)
      (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 2))
                  (.mul (.mul (.mul (.const 2) (.var 0)) (.mul (.var 1) (.var 4))) (.var 4)))
            (.mul (.mul (.mul (.var 1) (.var 4)) (.mul (.var 1) (.var 4))) (.var 3)))
      (.sub (.mul (.mul (.var 0) (.var 0)) (.var 2))
            (.mul (.mul (.var 1) (.sub (.mul (.const 2) (.var 0)) (.mul (.var 1) (.var 3)))) (.mul (.var 4) (.var 4)))) rfl
  have hdiff_sub : d * d * vecNormSqN n v - vecNormSqN n (deltaActionN n d eta k v) =
      eta * (2 * d - eta * vecNormSqN n k) * (vecDotN n k v * vecDotN n k v) := by
    rw [hnorm]
    exact mpoly_eq (fun | 0 => d * d * vecNormSqN n v | _ => eta * (2 * d - eta * vecNormSqN n k) * (vecDotN n k v * vecDotN n k v))
      (.sub (.var 0) (.sub (.var 0) (.var 1))) (.var 1) rfl
  have hdiff_amp : vecNormSqN n (deltaActionN n d eta k v) - d * d * vecNormSqN n v =
      eta * (eta * vecNormSqN n k - 2 * d) * (vecDotN n k v * vecDotN n k v) := by
    rw [hnorm]
    exact mpoly_eq (fun | 0 => d * d * vecNormSqN n v | 1 => eta | 2 => vecNormSqN n k | 3 => vecDotN n k v * vecDotN n k v | _ => d)
      (.sub (.sub (.var 0) (.mul (.mul (.var 1) (.sub (.mul (.const 2) (.var 4)) (.mul (.var 1) (.var 2)))) (.var 3))) (.var 0))
      (.mul (.mul (.var 1) (.sub (.mul (.var 1) (.var 2)) (.mul (.const 2) (.var 4)))) (.var 3)) rfl
  refine ⟨hnorm, ?_, ?_, ?_, ?_, hs_eq⟩
  · intro hkv i
    rw [hs_eq i]; change d * v i - (eta * vecDotN n k v) * k i = d * v i
    rw [hkv, int_mul_zero, int_zero_mul, int_sub_eq_add_neg]; exact int_add_zero _
  · intro heta hle
    apply int_le_of_sub_nonneg; rw [hdiff_sub]
    exact m32_mul_nonneg (m32_mul_nonneg heta (int_sub_nonneg_of_le hle)) (m32_sq_nonneg _)
  · intro heta hlt hne
    apply int_lt_of_sub_pos; rw [hdiff_sub]
    exact m32_mul_pos (m32_mul_pos heta (int_sub_pos_of_lt hlt)) (m32_sq_pos_of_ne hne)
  · intro heta hlt hne
    apply int_lt_of_sub_pos; rw [hdiff_amp]
    exact m32_mul_pos (m32_mul_pos heta (int_sub_pos_of_lt hlt)) (m32_sq_pos_of_ne hne)

def natEqInt : Nat → Nat → Int → Int → Int
  | 0, 0, a, _ => a
  | _ + 1, 0, _, b => b
  | 0, _ + 1, _, b => b
  | i + 1, j + 1, a, b => natEqInt i j a b

private theorem dotSum_delta_left : ∀ (n i : Nat) (f : Nat → Int),
    i < n → dotSum n (fun k => natEqInt i k 1 0 * f k) = f i
  | 0, _, _, h => nomatch h
  | n + 1, i, f, hi => by
    change dotSum n (fun k => natEqInt i k 1 0 * f k) + natEqInt i n 1 0 * f n = f i
    have hneq : ∀ a b : Nat, a ≠ b → natEqInt a b 1 0 = 0 := by
      intro a
      induction a with
      | zero => intro b hne; cases b with | zero => exact absurd rfl hne | succ _ => rfl
      | succ a ih => intro b hne; cases b with | zero => rfl | succ b => exact ih b (fun h => hne (congrArg Nat.succ h))
    have heq : ∀ a : Nat, natEqInt a a 1 0 = 1 := by
      intro a; induction a with | zero => rfl | succ _ ih => exact ih
    match nat_trichotomy i n with
    | Or.inl hlt =>
      rw [dotSum_delta_left n i f hlt, hneq i n (fun h => nat_lt_irrefl i (h ▸ hlt)), int_zero_mul, int_add_zero]
    | Or.inr (Or.inl he) =>
      subst he
      have hz : dotSum i (fun k => natEqInt i k 1 0 * f k) = dotSum i (fun _ => 0) :=
        dotSum_congr (fun k hk => by rw [hneq i k (fun h => nat_lt_irrefl i (h ▸ hk)), int_zero_mul])
      rw [hz, dotSum_zero, int_zero_add, heq i, int_one_mul]
    | Or.inr (Or.inr hgt) =>
      exact False.elim (nat_lt_irrefl n (Nat.lt_of_lt_of_le hgt (Nat.le_of_succ_le_succ hi)))

private theorem dotSum_delta_right (n j : Nat) (f : Nat → Int) (hj : j < n) :
    dotSum n (fun k => f k * natEqInt k j 1 0) = f j := by
  have hsym : ∀ a b : Nat, natEqInt a b 1 0 = natEqInt b a 1 0 := by
    intro a; induction a with
    | zero => intro b; cases b <;> rfl
    | succ a ih => intro b; cases b with | zero => rfl | succ b => exact ih b
  rw [dotSum_congr (fun k _ => by rw [int_mul_comm, hsym k j])]
  exact dotSum_delta_left n j f hj

def matIdN (i j : Nat) : Int := natEqInt i j 1 0
def matAddN (A B : Nat → Nat → Int) (i j : Nat) : Int := A i j + B i j
def matSubN (A B : Nat → Nat → Int) (i j : Nat) : Int := A i j - B i j
def matMulN (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int := dotSum n (fun k => A i k * B k j)
def matPowN (n : Nat) (A : Nat → Nat → Int) : Nat → (Nat → Nat → Int)
  | 0 => matIdN
  | t + 1 => matMulN n A (matPowN n A t)

private theorem matMulN_assoc (n : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMulN n (matMulN n A B) C i j = matMulN n A (matMulN n B C) i j := by
  dsimp [matMulN]
  have h1 : dotSum n (fun k => dotSum n (fun m => A i m * B m k) * C k j) =
      dotSum n (fun k => dotSum n (fun m => (A i m * B m k) * C k j)) :=
    dotSum_congr (fun k _ => (dotSum_mul_right n _ _).symm)
  have h2 : dotSum n (fun m => A i m * dotSum n (fun k => B m k * C k j)) =
      dotSum n (fun m => dotSum n (fun k => A i m * (B m k * C k j))) :=
    dotSum_congr (fun m _ => (dotSum_mul_left n _ _).symm)
  rw [h1, dotSum_swap, h2]
  exact dotSum_congr (fun m _ => dotSum_congr (fun k _ => int_mul_assoc (A i m) (B m k) (C k j)))

private theorem matMulN_pow_comm (n : Nat) (A : Nat → Nat → Int) :
    ∀ (t : Nat) (i j : Nat), i < n → j < n →
      matMulN n A (matPowN n A t) i j = matMulN n (matPowN n A t) A i j
  | 0, i, j, hi, hj => by
    change dotSum n (fun k => A i k * natEqInt k j 1 0) = dotSum n (fun k => natEqInt i k 1 0 * A k j)
    rw [dotSum_delta_right n j (fun k => A i k) hj, dotSum_delta_left n i (fun k => A k j) hi]
  | t + 1, i, j, hi, hj => by
    change matMulN n A (matMulN n A (matPowN n A t)) i j = matMulN n (matMulN n A (matPowN n A t)) A i j
    rw [matMulN_assoc n A (matPowN n A t) A i j]
    exact dotSum_congr (fun k hk => by rw [matMulN_pow_comm n A t k j hk hj])

def matFoldErrN (n : Nat) (A B V : Nat → Nat → Int) : Nat → (Nat → Nat → Int)
  | 0 => fun _ _ => 0
  | t + 1 => matAddN (matMulN n A (matFoldErrN n A B V t))
                     (matMulN n (matSubN (matMulN n A V) (matMulN n V B)) (matPowN n B t))

private theorem matMulN_congr_left (n : Nat) {A1 A2 : Nat → Nat → Int} (B : Nat → Nat → Int)
    (i j : Nat) (h : ∀ k : Nat, k < n → A1 i k = A2 i k) :
    matMulN n A1 B i j = matMulN n A2 B i j :=
  dotSum_congr (fun k hk => by rw [h k hk])

/-- Theorem 6 (`M31/M32 → ∀ n : Nat`): Arbitrary-dimension non-commutative `Mat_n`
intertwining-fold telescoping `A^steps V − V B^steps = ∑_{j=0}^{steps-1} A^{steps-1-j}(AV − VB)B^j`
pointwise for **ALL** `n, steps : Nat`, `A, B, V : Nat → Nat → Int`, and `i, j < n`. -/
theorem general_mat_n_intertwining_fold_telescoping
    (n : Nat) (A B V : Nat → Nat → Int) :
    ∀ (steps i j : Nat), i < n → j < n →
      matSubN (matMulN n (matPowN n A steps) V) (matMulN n V (matPowN n B steps)) i j =
      matFoldErrN n A B V steps i j
  | 0, i, j, hi, hj => by
    change dotSum n (fun k => natEqInt i k 1 0 * V k j) - dotSum n (fun k => V i k * natEqInt k j 1 0) = 0
    rw [dotSum_delta_left n i (fun k => V k j) hi, dotSum_delta_right n j (fun k => V i k) hj]
    exact int_sub_self _
  | t + 1, i, j, hi, hj => by
    dsimp [matFoldErrN, matAddN, matSubN]
    have hih : matMulN n A (matFoldErrN n A B V t) i j =
        matMulN n A (matSubN (matMulN n (matPowN n A t) V) (matMulN n V (matPowN n B t))) i j :=
      dotSum_congr (fun k hk => by
        rw [general_mat_n_intertwining_fold_telescoping n A B V t k j hk hj])
    rw [hih]
    have hm1 : matMulN n (matMulN n A (matPowN n A t)) V i j =
        matMulN n A (matMulN n (matPowN n A t) V) i j := matMulN_assoc n A (matPowN n A t) V i j
    have hm2 : matMulN n A (matSubN (matMulN n (matPowN n A t) V) (matMulN n V (matPowN n B t))) i j =
        matMulN n A (matMulN n (matPowN n A t) V) i j - matMulN n A (matMulN n V (matPowN n B t)) i j := by
      dsimp [matMulN, matSubN]
      rw [← dotSum_sub]
      exact dotSum_congr (fun k _ => int_mul_sub (A i k) _ _)
    have hm3 : matMulN n (matSubN (matMulN n A V) (matMulN n V B)) (matPowN n B t) i j =
        matMulN n (matMulN n A V) (matPowN n B t) i j - matMulN n (matMulN n V B) (matPowN n B t) i j := by
      dsimp [matMulN, matSubN]
      rw [← dotSum_sub]
      exact dotSum_congr (fun k _ => int_sub_mul _ _ (matPowN n B t k j))
    have hm4 : matMulN n (matMulN n A V) (matPowN n B t) i j =
        matMulN n A (matMulN n V (matPowN n B t)) i j := matMulN_assoc n A V (matPowN n B t) i j
    have hm5 : matMulN n (matMulN n V B) (matPowN n B t) i j =
        matMulN n V (matMulN n B (matPowN n B t)) i j := matMulN_assoc n V B (matPowN n B t) i j
    change matMulN n (matMulN n A (matPowN n A t)) V i j - matMulN n V (matMulN n B (matPowN n B t)) i j = _
    rw [hm1, hm2, hm3, hm4, hm5]
    exact mpoly_eq
      (fun | 0 => matMulN n A (matMulN n (matPowN n A t) V) i j
           | 1 => matMulN n A (matMulN n V (matPowN n B t)) i j
           | _ => matMulN n V (matMulN n B (matPowN n B t)) i j)
      (.sub (.var 0) (.var 2)) (.add (.sub (.var 0) (.var 1)) (.sub (.var 1) (.var 2))) rfl

/-! ## 3. Constructive Finite Cores of `mathpy@eeea77e0` Queued Top-4 Families (Theorems 7–10) -/

private theorem nat_pigeonhole_fin : ∀ (d m : Nat) (f : Nat → Nat),
    m < d → (∀ i : Nat, i < d → f i < m) →
    ∃ i j : Nat, i < d ∧ j < d ∧ i ≠ j ∧ f i = f j
  | 0, _, _, hm, _ => nomatch hm
  | d + 1, m, f, hm, hbd => by
    have findEq : ∀ (k target : Nat), (∀ i, i < k → f i ≠ target) ∨ (∃ i, i < k ∧ f i = target) := by
      intro k target
      induction k with
      | zero => exact Or.inl (fun _ h => nomatch h)
      | succ k ih =>
        match ih with
        | Or.inr ⟨i, hi, heq⟩ => exact Or.inr ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k), heq⟩
        | Or.inl hnone =>
          cases hb : Nat.beq (f k) target with
          | true => exact Or.inr ⟨k, Nat.lt_succ_self k, nat_eq_of_beq hb⟩
          | false =>
            refine Or.inl (fun i hi => ?_)
            match nat_le_of_le_succ (Nat.le_of_succ_le_succ (Nat.succ_le_succ hi)) with
            | Or.inl hle => exact hnone i hle
            | Or.inr heq =>
              have hik : i = _ := Nat.succ.inj heq
              rw [hik]
              intro hfk
              have ht : Nat.beq (f k) target = true := by
                rw [hfk]
                have beq_refl : ∀ x : Nat, Nat.beq x x = true := fun x => by
                  induction x with | zero => rfl | succ _ ihx => exact ihx
                exact beq_refl target
              rw [hb] at ht; exact Bool.noConfusion ht
    match findEq d (f d) with
    | Or.inr ⟨i, hi, heq⟩ =>
      exact ⟨i, d, Nat.lt_trans hi (Nat.lt_succ_self d), Nat.lt_succ_self d,
             fun h => nat_lt_irrefl d (h ▸ hi), heq⟩
    | Or.inl hnone =>
      cases m with
      | zero => exact nomatch (hbd d (Nat.lt_succ_self d))
      | succ m' =>
        let g : Nat → Nat := fun i =>
          if Nat.ble (f i) (f d) then f i else f i - 1
        have hlt_m : m' < d := Nat.le_of_succ_le_succ hm
        have hgb : ∀ i : Nat, i < d → g i < m' := by
          intro i hi
          have hfi : f i < m' + 1 := hbd i (Nat.lt_trans hi (Nat.lt_succ_self d))
          have hfd : f d < m' + 1 := hbd d (Nat.lt_succ_self d)
          have hne : f i ≠ f d := hnone i hi
          dsimp [g]
          cases hb : Nat.ble (f i) (f d) with
          | true =>
            have hle : f i ≤ f d := nat_le_of_ble hb
            have hlt : f i < f d :=
              match nat_trichotomy (f i) (f d) with
              | Or.inl h => h
              | Or.inr (Or.inl he) => absurd he hne
              | Or.inr (Or.inr hgt) => False.elim (nat_lt_irrefl (f i) (Nat.lt_of_le_of_lt hle hgt))
            exact Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le_succ hfd)
          | false =>
            have hgt : f d < f i :=
              match nat_lt_or_ge (f d) (f i) with
              | Or.inl h => h
              | Or.inr hle => by
                have btrue : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true := by
                  intro a; induction a with
                  | zero => intro _ _; rfl
                  | succ a iha => intro b h; cases b with | zero => nomatch h | succ b => exact iha (Nat.le_of_succ_le_succ h)
                have ht := btrue hle; rw [hb] at ht; exact Bool.noConfusion ht
            cases hfi_v : f i with
            | zero => rw [hfi_v] at hgt; exact nomatch hgt
            | succ k =>
              rw [hfi_v] at hfi
              exact Nat.le_of_succ_le_succ hfi
        have ⟨i, j, hi, hj, hij, hgij⟩ := nat_pigeonhole_fin d m' g hlt_m hgb
        refine ⟨i, j, Nat.lt_trans hi (Nat.lt_succ_self d), Nat.lt_trans hj (Nat.lt_succ_self d), hij, ?_⟩
        dsimp [g] at hgij
        have hgt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false → b < a := by
          intro a b hbf
          match nat_lt_or_ge b a with
          | Or.inl h => exact h
          | Or.inr hle =>
            have btrue : ∀ {x y : Nat}, x ≤ y → Nat.ble x y = true := by
              intro x; induction x with
              | zero => intro _ _; rfl
              | succ x ihx => intro y h; cases y with | zero => nomatch h | succ y => exact ihx (Nat.le_of_succ_le_succ h)
            have ht := btrue hle; rw [hbf] at ht; exact Bool.noConfusion ht
        cases hbi : Nat.ble (f i) (f d) with
        | true =>
          cases hbj : Nat.ble (f j) (f d) with
          | true => rw [hbi, hbj] at hgij; exact hgij
          | false =>
            rw [hbi, hbj] at hgij
            have hli := nat_le_of_ble hbi
            have hgj := hgt_of_ble_false hbj
            have hfi_lt : f i < f d :=
              match nat_trichotomy (f i) (f d) with
              | Or.inl h => h
              | Or.inr (Or.inl he) => absurd he (hnone i hi)
              | Or.inr (Or.inr hgt) => False.elim (nat_lt_irrefl (f i) (Nat.lt_of_le_of_lt hli hgt))
            have hfj_ge : f d ≤ f j - 1 := by
              cases hfjv : f j with
              | zero => rw [hfjv] at hgj; exact nomatch hgj
              | succ k => rw [hfjv] at hgj; exact Nat.le_of_succ_le_succ hgj
            change f i = f j - 1 at hgij
            rw [hgij] at hfi_lt
            exact False.elim (nat_lt_irrefl (f d) (Nat.lt_of_le_of_lt hfj_ge hfi_lt))
        | false =>
          cases hbj : Nat.ble (f j) (f d) with
          | true =>
            rw [hbi, hbj] at hgij
            have hlj := nat_le_of_ble hbj
            have hgi := hgt_of_ble_false hbi
            have hfj_lt : f j < f d :=
              match nat_trichotomy (f j) (f d) with
              | Or.inl h => h
              | Or.inr (Or.inl he) => absurd he (hnone j hj)
              | Or.inr (Or.inr hgt) => False.elim (nat_lt_irrefl (f j) (Nat.lt_of_le_of_lt hlj hgt))
            have hfi_ge : f d ≤ f i - 1 := by
              cases hfiv : f i with
              | zero => rw [hfiv] at hgi; exact nomatch hgi
              | succ k => rw [hfiv] at hgi; exact Nat.le_of_succ_le_succ hgi
            change f i - 1 = f j at hgij
            rw [← hgij] at hfj_lt
            exact False.elim (nat_lt_irrefl (f d) (Nat.lt_of_le_of_lt hfi_ge hfj_lt))
          | false =>
            rw [hbi, hbj] at hgij
            have hgi := hgt_of_ble_false hbi
            have hgj := hgt_of_ble_false hbj
            change f i - 1 = f j - 1 at hgij
            cases hfiv : f i with
            | zero => rw [hfiv] at hgi; exact nomatch hgi
            | succ ki =>
              cases hfjv : f j with
              | zero => rw [hfjv] at hgj; exact nomatch hgj
              | succ kj =>
                rw [hfiv, hfjv] at hgij
                exact congrArg Nat.succ hgij

/-- Theorem 7 (`mathpy@eeea77e0`, `lean/docs/140.md` — finite replica & compression core):
1. **Equal-label finite-measure replica identity**: for ANY `n : Nat`, weights `w : Nat → Int`, and binary
   labels `y : Nat → Bool`, the replica collision mass `∑_{y(i)=y(j)} w_i w_j = S_T² + S_F²` satisfies
   `2 · (S_T² + S_F²) = W² + (S_T − S_F)² ≥ W²` (where `W = S_T + S_F`);
2. **Constructive pigeonhole compression deficit**: ANY map `f : Nat → Nat` compressing `d` indices into
   `m < d` memory slots MUST collide (`∃ i j < d, i ≠ j ∧ f i = f j`);
*(Note: sub-quadratic `M < d²` scaling context from `140.md` is motivational only; formalized claims are 1–2.)*
*(Honest scope: finite algebraic/combinatorial core of `140.md`, NOT continuous Gaussian measure theory.)* -/
theorem mathpy_140_gaussian_memory_sample_barrier (n : Nat) (w : Nat → Int) (y : Nat → Bool)
    (d m : Nat) (f : Nat → Nat) (hm : m < d) (hbd : ∀ i : Nat, i < d → f i < m) :
    let sT := dotSum n (fun i => if y i then w i else 0)
    let sF := dotSum n (fun i => if y i then 0 else w i)
    let W := dotSum n w
    let eqMass := dotSum n (fun i => dotSum n (fun j => if (y i == y j) then w i * w j else 0))
    (sT + sF = W) ∧
    (eqMass = sT * sT + sF * sF) ∧
    (2 * eqMass = W * W + (sT - sF) * (sT - sF)) ∧
    (W * W ≤ 2 * eqMass) ∧
    (∃ i j : Nat, i < d ∧ j < d ∧ i ≠ j ∧ f i = f j) := by
  let sT := dotSum n (fun i => if y i then w i else 0)
  let sF := dotSum n (fun i => if y i then 0 else w i)
  have hsum : sT + sF = dotSum n w := by
    rw [← dotSum_add]
    exact dotSum_congr (fun i _ => by cases y i with | false => exact int_zero_add _ | true => exact int_add_zero _)
  have heq_mass : dotSum n (fun i => dotSum n (fun j => if (y i == y j) then w i * w j else 0)) =
      sT * sT + sF * sF := by
    have hrow : ∀ i : Nat,
        dotSum n (fun j => if (y i == y j) then w i * w j else 0) =
        (if y i then w i else 0) * sT + (if y i then 0 else w i) * sF := fun i => by
      cases hyi : y i with
      | true =>
        change dotSum n (fun j => if (true == y j) then w i * w j else 0) = w i * sT + 0 * sF
        rw [int_zero_mul, int_add_zero, show w i * sT = dotSum n (fun j => w i * (if y j then w j else 0)) from (dotSum_mul_left n _ _).symm]
        exact dotSum_congr (fun j _ => by cases y j with | false => exact (int_mul_zero _).symm | true => rfl)
      | false =>
        change dotSum n (fun j => if (false == y j) then w i * w j else 0) = 0 * sT + w i * sF
        rw [int_zero_mul, int_zero_add, show w i * sF = dotSum n (fun j => w i * (if y j then 0 else w j)) from (dotSum_mul_left n _ _).symm]
        exact dotSum_congr (fun j _ => by cases y j with | false => rfl | true => exact (int_mul_zero _).symm)
    rw [dotSum_congr (fun i _ => hrow i), dotSum_add, dotSum_mul_right, dotSum_mul_right]
  have hcs : 2 * (sT * sT + sF * sF) = (sT + sF) * (sT + sF) + (sT - sF) * (sT - sF) :=
    mpoly_eq (fun | 0 => sT | _ => sF)
      (.mul (.const 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
            (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))) rfl
  refine ⟨hsum, heq_mass, ?_, ?_, nat_pigeonhole_fin d m f hm hbd⟩
  · rw [heq_mass, ← hsum]; exact hcs
  · apply int_le_of_sub_nonneg
    have hsub : 2 * (dotSum n (fun i => dotSum n (fun j => if (y i == y j) then w i * w j else 0))) -
        dotSum n w * dotSum n w = (sT - sF) * (sT - sF) := by
      rw [heq_mass, ← hsum, hcs]
      exact mpoly_eq (fun | 0 => (sT + sF) * (sT + sF) | _ => (sT - sF) * (sT - sF))
        (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 1) rfl
    rw [hsub]; exact m32_sq_nonneg _

def natDiv2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => natDiv2 n + 1

def natIsOdd : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => natIsOdd n

private theorem nat_add_sub_left : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by rw [nat_zero_add]; rfl
  | a + 1, b => by
    rw [nat_succ_add a b, Nat.succ_sub_succ (a + b) a]
    exact nat_add_sub_left a b

private theorem nat_two_mul_eq_add (n : Nat) : 2 * n = n + n := by
  rw [nat_succ_mul 1 n, nat_succ_mul 0 n, nat_zero_mul, nat_zero_add]

private theorem natDiv2_two_mul : ∀ j : Nat, natDiv2 (2 * j) = j
  | 0 => rfl
  | j + 1 => by
    change natDiv2 (2 * j + 2) = j + 1
    exact congrArg Nat.succ (natDiv2_two_mul j)

private theorem natDiv2_two_mul_add1 : ∀ j : Nat, natDiv2 (2 * j + 1) = j
  | 0 => rfl
  | j + 1 => by
    change natDiv2 ((2 * j + 1) + 2) = j + 1
    exact congrArg Nat.succ (natDiv2_two_mul_add1 j)

private theorem natIsOdd_two_mul : ∀ j : Nat, natIsOdd (2 * j) = false
  | 0 => rfl
  | j + 1 => natIsOdd_two_mul j

private theorem natIsOdd_two_mul_add1 : ∀ j : Nat, natIsOdd (2 * j + 1) = true
  | 0 => rfl
  | j + 1 => natIsOdd_two_mul_add1 j

private theorem nat_div2_recon : ∀ n : Nat,
    (if natIsOdd n then 2 * natDiv2 n + 1 else 2 * natDiv2 n) = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := nat_div2_recon n
    change (if natIsOdd n then 2 * (natDiv2 n + 1) + 1 else 2 * (natDiv2 n + 1)) = n + 2
    cases ho : natIsOdd n with
    | true =>
      rw [ho] at ih
      change 2 * natDiv2 n + 1 = n at ih
      exact congrArg (· + 2) ih
    | false =>
      rw [ho] at ih
      change 2 * natDiv2 n = n at ih
      exact congrArg (· + 2) ih

def thorpStep (k : Nat) (s : Nat → Bool) (i : Nat) : Nat :=
  match Nat.ble (i + 1) k with
  | true => match s i with | true => 2 * i + 1 | false => 2 * i
  | false => match s (i - k) with | true => 2 * (i - k) | false => 2 * (i - k) + 1

def thorpInv (k : Nat) (s : Nat → Bool) (p : Nat) : Nat :=
  match natIsOdd p with
  | true => match s (natDiv2 p) with | true => natDiv2 p | false => k + natDiv2 p
  | false => match s (natDiv2 p) with | true => k + natDiv2 p | false => natDiv2 p

private def deck4Init : Nat → Nat | i => i
private def applyThorp4 (s : Bool × Bool) (d : Nat → Nat) (pos : Nat) : Nat :=
  d (thorpInv 2 (fun | 0 => s.1 | _ => s.2) pos)

private def allPairs4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private def countInner4 (card targetPos : Nat) (s1 : Bool × Bool) : List (Bool × Bool) → Nat
  | [] => 0
  | s2 :: rest =>
    (if Nat.beq (applyThorp4 s2 (applyThorp4 s1 deck4Init) targetPos) card then 1 else 0) +
    countInner4 card targetPos s1 rest

private def countOuter4 (card targetPos : Nat) : List (Bool × Bool) → Nat
  | [] => 0
  | s1 :: rest => countInner4 card targetPos s1 allPairs4 + countOuter4 card targetPos rest

private def countCardAt4 (card targetPos : Nat) : Nat :=
  countOuter4 card targetPos allPairs4

private theorem nat_ble_true_of_le : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_true_of_le (a := a) (b := b) (Nat.le_of_succ_le_succ h)

private theorem nat_ble_false_of_lt : ∀ {a b : Nat}, b < a → Nat.ble a b = false
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => nat_ble_false_of_lt (a := a) (b := b) (Nat.le_of_succ_le_succ h)

/-- Theorem 8 (`mathpy@eeea77e0`, `lean/docs/238.md` — Thorp shuffle finite bijection & 4-card mixing):
1. For **ALL** `k : Nat`, ALL switch vectors `s : Nat → Bool`, and ALL `i, p < 2 * k`, `thorpInv k s`
   is the exact two-sided inverse of `thorpStep k s` (exact bijection on `{0, …, 2k − 1}`);
2. On `4` cards (`k = 2`), across all `16` two-step switch histories, **every** card lands at **every**
   position in **exactly `4 / 16 = 1 / 4`** histories (exact single-card marginal uniformity in `2 = log₂ 4`
   steps);
3. Honest full-law boundary: `16 < 24 = 4!`, so two steps CANNOT be uniform over all `24` permutations of `S₄`.
*(Honest scope: finite bijection & 4-card marginal mixing, NOT asymptotic `1600d` TV convergence.)* -/
theorem mathpy_238_thorp_shuffle_bijection_and_mixing (k : Nat) (s : Nat → Bool) :
    (∀ i : Nat, i < 2 * k → thorpStep k s i < 2 * k ∧ thorpInv k s (thorpStep k s i) = i) ∧
    (∀ p : Nat, p < 2 * k → thorpInv k s p < 2 * k ∧ thorpStep k s (thorpInv k s p) = p) ∧
    (countCardAt4 0 0 = 4 ∧ countCardAt4 0 1 = 4 ∧ countCardAt4 0 2 = 4 ∧ countCardAt4 0 3 = 4 ∧
     countCardAt4 1 0 = 4 ∧ countCardAt4 1 1 = 4 ∧ countCardAt4 1 2 = 4 ∧ countCardAt4 1 3 = 4 ∧
     countCardAt4 2 0 = 4 ∧ countCardAt4 2 1 = 4 ∧ countCardAt4 2 2 = 4 ∧ countCardAt4 2 3 = 4 ∧
     countCardAt4 3 0 = 4 ∧ countCardAt4 3 1 = 4 ∧ countCardAt4 3 2 = 4 ∧ countCardAt4 3 3 = 4) ∧
    (16 < 24) := by
  have hdiv_lt : ∀ {p : Nat}, p < 2 * k → natDiv2 p < k := fun {p} hp => by
    match nat_lt_or_ge (natDiv2 p) k with
    | Or.inl h => exact h
    | Or.inr hge =>
      have h2ge : 2 * k ≤ 2 * natDiv2 p := Nat.mul_le_mul_left 2 hge
      have hple : 2 * natDiv2 p ≤ p := by
        have hr := nat_div2_recon p
        cases ho : natIsOdd p with
        | true =>
          rw [ho] at hr; change 2 * natDiv2 p + 1 = p at hr
          exact Nat.le_trans (Nat.le_succ (2 * natDiv2 p)) (Nat.le_of_eq hr)
        | false =>
          rw [ho] at hr; change 2 * natDiv2 p = p at hr
          exact Nat.le_of_eq hr
      exact False.elim (nat_lt_irrefl p (Nat.lt_of_lt_of_le hp (Nat.le_trans h2ge hple)))
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          Nat.le_add_right 17 7⟩
  · intro i hi
    match nat_lt_or_ge i k with
    | Or.inl hlt =>
      have hb : Nat.ble (i + 1) k = true := nat_ble_true_of_le hlt
      have h2lt : 2 * i + 1 < 2 * k := by
        have hstep : 2 * (i + 1) ≤ 2 * k := Nat.mul_le_mul_left 2 hlt
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * i + 1)) hstep
      have h2lt0 : 2 * i < 2 * k := Nat.lt_trans (Nat.lt_succ_self (2 * i)) h2lt
      cases hs : s i with
      | true =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpStep]; rw [hb, hs]; exact h2lt
        · dsimp [thorpStep]; rw [hb, hs]; dsimp [thorpInv]; rw [natIsOdd_two_mul_add1, natDiv2_two_mul_add1, hs]
      | false =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpStep]; rw [hb, hs]; exact h2lt0
        · dsimp [thorpStep]; rw [hb, hs]; dsimp [thorpInv]; rw [natIsOdd_two_mul, natDiv2_two_mul, hs]
    | Or.inr hge =>
      have hb : Nat.ble (i + 1) k = false := nat_ble_false_of_lt (Nat.succ_le_succ hge)
      have hjlt : i - k < k := by
        have heq : (i - k) + k = i := nat_sub_add_cancel hge
        match nat_lt_or_ge (i - k) k with
        | Or.inl h => exact h
        | Or.inr h2 =>
          have hbig : 2 * k ≤ i := by
            rw [nat_two_mul_eq_add k, ← heq]; exact Nat.add_le_add_right h2 k
          exact False.elim (nat_lt_irrefl i (Nat.lt_of_lt_of_le hi hbig))
      have h2lt : 2 * (i - k) + 1 < 2 * k :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * (i - k) + 1)) (Nat.mul_le_mul_left 2 hjlt)
      have h2lt0 : 2 * (i - k) < 2 * k := Nat.lt_trans (Nat.lt_succ_self _) h2lt
      have hcancel : k + (i - k) = i := (nat_add_comm k (i - k)).trans (nat_sub_add_cancel hge)
      cases hs : s (i - k) with
      | true =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpStep]; rw [hb, hs]; exact h2lt0
        · dsimp [thorpStep]; rw [hb, hs]; dsimp [thorpInv]; rw [natIsOdd_two_mul, natDiv2_two_mul, hs]; exact hcancel
      | false =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpStep]; rw [hb, hs]; exact h2lt
        · dsimp [thorpStep]; rw [hb, hs]; dsimp [thorpInv]; rw [natIsOdd_two_mul_add1, natDiv2_two_mul_add1, hs]; exact hcancel
  · intro p hp
    have hjlt : natDiv2 p < k := hdiv_lt hp
    have hkjlt : k + natDiv2 p < 2 * k := by
      rw [nat_two_mul_eq_add k]; exact Nat.add_lt_add_left hjlt k
    have hjlt_2k : natDiv2 p < 2 * k :=
      Nat.lt_of_lt_of_le hjlt (by rw [nat_two_mul_eq_add k]; exact Nat.le_add_right k k)
    have hkj_b : Nat.ble (k + natDiv2 p + 1) k = false :=
      nat_ble_false_of_lt (Nat.succ_le_succ (Nat.le_add_right k (natDiv2 p)))
    have hj_b : Nat.ble (natDiv2 p + 1) k = true := nat_ble_true_of_le hjlt
    have hkj_sub : (k + natDiv2 p) - k = natDiv2 p := nat_add_sub_left k (natDiv2 p)
    have hrec := nat_div2_recon p
    cases ho : natIsOdd p with
    | true =>
      rw [ho] at hrec; change 2 * natDiv2 p + 1 = p at hrec
      cases hs : s (natDiv2 p) with
      | true =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpInv]; rw [ho, hs]; exact hjlt_2k
        · have ht : thorpInv k s p = natDiv2 p := by dsimp [thorpInv]; rw [ho, hs]
          rw [ht]; dsimp [thorpStep]; rw [hj_b, hs]; exact hrec
      | false =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpInv]; rw [ho, hs]; exact hkjlt
        · have ht : thorpInv k s p = k + natDiv2 p := by dsimp [thorpInv]; rw [ho, hs]
          rw [ht]; dsimp [thorpStep]; rw [hkj_b, hkj_sub, hs]; exact hrec
    | false =>
      rw [ho] at hrec; change 2 * natDiv2 p = p at hrec
      cases hs : s (natDiv2 p) with
      | true =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpInv]; rw [ho, hs]; exact hkjlt
        · have ht : thorpInv k s p = k + natDiv2 p := by dsimp [thorpInv]; rw [ho, hs]
          rw [ht]; dsimp [thorpStep]; rw [hkj_b, hkj_sub, hs]; exact hrec
      | false =>
        refine ⟨?_, ?_⟩
        · dsimp [thorpInv]; rw [ho, hs]; exact hjlt_2k
        · have ht : thorpInv k s p = natDiv2 p := by dsimp [thorpInv]; rw [ho, hs]
          rw [ht]; dsimp [thorpStep]; rw [hj_b, hs]; exact hrec

def skTriEnergy (j12 j23 j31 s1 s2 s3 : Int) : Int :=
  -(j12 * s1 * s2 + j23 * s2 * s3 + j31 * s3 * s1)

private def spinConfigs8 : List (Int × Int × Int) :=
  [(-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
   (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1)]

private def intEqBool : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc a, Int.negSucc b => Nat.beq a b

private def countEnergy8Aux (j12 j23 j31 target : Int) : List (Int × Int × Int) → Nat
  | [] => 0
  | (s1, s2, s3) :: rest =>
    (match intEqBool (skTriEnergy j12 j23 j31 s1 s2 s3) target with | true => 1 | false => 0) +
    countEnergy8Aux j12 j23 j31 target rest

private def countEnergy8 (j12 j23 j31 target : Int) : Nat :=
  countEnergy8Aux j12 j23 j31 target spinConfigs8

/-- Theorem 9 (`mathpy@eeea77e0`, `lean/docs/227.md` — finite SK gauge & triangle frustration gap):
1. Exact **local `Z₂` spin-gauge invariance**: for ALL `g1, g2, g3 ∈ {-1, +1}` (`g_i² = 1`) and ALL
   couplings `J` & spins `s`, flipping `J_{ab} ↦ g_a g_b J_{ab}` and `s_a ↦ g_a s_a` leaves `skTriEnergy`
   strictly invariant;
2. Exact **8-state energy multiplicity dichotomy**: frustrated couplings `(J12, J23, J31)` with
   `J12·J23·J31 = −1` (represented by `(-1,-1,-1)`) yield **exactly `6` states at `E = −1`, `2` states at
   `E = +3`, and `0` states at `E = −3`**, whereas unfrustrated `(1,1,1)` yields **exactly `2` states at
   `E = −3` and `6` states at `E = +1`** (both zero mean energy).
*(Honest scope: finite 3-spin binary SK gauge/frustration core, NOT thermodynamic Gaussian `β < 1` cutoff.)* -/
theorem mathpy_227_sk_critical_triangle_frustration_gap
    (j12 j23 j31 s1 s2 s3 g1 g2 g3 : Int)
    (hg1 : g1 * g1 = 1) (hg2 : g2 * g2 = 1) (hg3 : g3 * g3 = 1) :
    (skTriEnergy (g1 * g2 * j12) (g2 * g3 * j23) (g3 * g1 * j31) (g1 * s1) (g2 * s2) (g3 * s3) =
      skTriEnergy j12 j23 j31 s1 s2 s3) ∧
    (countEnergy8 (-1) (-1) (-1) (-1) = 6 ∧ countEnergy8 (-1) (-1) (-1) 3 = 2 ∧ countEnergy8 (-1) (-1) (-1) (-3) = 0) ∧
    (countEnergy8 1 1 1 (-3) = 2 ∧ countEnergy8 1 1 1 1 = 6 ∧ countEnergy8 1 1 1 3 = 0) ∧
    ((6 : Int) * (-1) + 2 * 3 = 0 ∧ (2 : Int) * (-3) + 6 * 1 = 0) := by
  have hterm : ∀ (j a b ga gb : Int), ga * ga = 1 → gb * gb = 1 →
      (ga * gb * j) * (ga * a) * (gb * b) = j * a * b := fun j a b ga gb hga hgb => by
    have hr : (ga * gb * j) * (ga * a) * (gb * b) = (ga * ga) * (gb * gb) * (j * a * b) :=
      mpoly_eq (fun | 0 => ga | 1 => gb | 2 => j | 3 => a | _ => b)
        (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 4)))
        (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.mul (.var 2) (.var 3)) (.var 4))) rfl
    rw [hr, hga, hgb, int_one_mul, int_one_mul]
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  dsimp [skTriEnergy]
  rw [hterm j12 s1 s2 g1 g2 hg1 hg2, hterm j23 s2 s3 g2 g3 hg2 hg3, hterm j31 s3 s1 g3 g1 hg3 hg1]

def swapMass (a b : Nat) (m : Nat → Int) (i : Nat) : Int :=
  if Nat.beq i a then m b else if Nat.beq i b then m a else m i

def transportMass (swaps : List (Nat × Nat)) (m : Nat → Int) : Nat → Int :=
  match swaps with
  | [] => m
  | (a, b) :: rest => transportMass rest (swapMass a b m)

def fredkin (t : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if t.1 then (t.1, t.2.2, t.2.1) else t

def hamming3 (t : Bool × Bool × Bool) : Nat :=
  (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)

private theorem nat_beq_refl : ∀ x : Nat, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => nat_beq_refl x

private theorem swapMass_eq_self (a b : Nat) (m : Nat → Int) (i : Nat)
    (h1 : i ≠ a) (h2 : i ≠ b) : swapMass a b m i = m i := by
  dsimp [swapMass]
  cases ha : Nat.beq i a with
  | true => exact absurd (nat_eq_of_beq ha) h1
  | false =>
    cases hb : Nat.beq i b with
    | true => exact absurd (nat_eq_of_beq hb) h2
    | false => rfl

private theorem swapMass_eq_a (a b : Nat) (m : Nat → Int) : swapMass a b m a = m b := by
  dsimp [swapMass]; rw [nat_beq_refl]; rfl

private theorem swapMass_eq_b (a b : Nat) (m : Nat → Int) : swapMass a b m b = m a := by
  dsimp [swapMass]
  cases hba : Nat.beq b a with
  | true => rw [nat_eq_of_beq hba]; rfl
  | false => rw [nat_beq_refl]; rfl

private theorem swapMass_invol (a b : Nat) (m : Nat → Int) (i : Nat) :
    swapMass a b (swapMass a b m) i = m i := by
  cases ha : Nat.beq i a with
  | true => rw [nat_eq_of_beq ha, swapMass_eq_a, swapMass_eq_b]
  | false =>
    cases hb : Nat.beq i b with
    | true => rw [nat_eq_of_beq hb, swapMass_eq_b, swapMass_eq_a]
    | false =>
      have h1 : i ≠ a := fun h => by rw [h, nat_beq_refl] at ha; exact Bool.noConfusion ha
      have h2 : i ≠ b := fun h => by rw [h, nat_beq_refl] at hb; exact Bool.noConfusion hb
      rw [swapMass_eq_self a b _ i h1 h2, swapMass_eq_self a b m i h1 h2]

private theorem swapMass_sum : ∀ (n a b : Nat) (m : Nat → Int),
    a < n → b < n → dotSum n (swapMass a b m) = dotSum n m
  | n, a, b, m, ha, hb => by
    have beq_refl : ∀ x : Nat, Nat.beq x x = true := fun x => by
      induction x with | zero => rfl | succ _ ih => exact ih
    cases heq : Nat.beq a b with
    | true =>
      have hab : a = b := nat_eq_of_beq heq
      subst hab
      exact dotSum_congr (fun i _ => by
        dsimp [swapMass]
        cases hi : Nat.beq i a with
        | true => rw [nat_eq_of_beq hi]; rfl
        | false => rfl)
    | false =>
      have hne : a ≠ b := fun h => by subst h; rw [beq_refl a] at heq; exact Bool.noConfusion heq
      have hdiff : dotSum n (fun i => swapMass a b m i - m i) = 0 := by
        have hrew : ∀ i : Nat, i < n →
            swapMass a b m i - m i =
            natEqInt i a 1 0 * (m b - m a) + natEqInt i b 1 0 * (m a - m b) := fun i _ => by
          have hn1 : ∀ x y : Nat, Nat.beq x y = true → natEqInt x y 1 0 = 1 := by
            intro x y hx; rw [nat_eq_of_beq hx]; clear hx x
            induction y with | zero => rfl | succ _ ih => exact ih
          have hn0 : ∀ x y : Nat, Nat.beq x y = false → natEqInt x y 1 0 = 0 := by
            intro x; induction x with
            | zero => intro y hy; cases y with | zero => exact Bool.noConfusion hy | succ _ => rfl
            | succ x ih => intro y hy; cases y with | zero => rfl | succ y => exact ih y hy
          dsimp [swapMass]
          cases hia : Nat.beq i a with
          | true =>
            have hib : Nat.beq i b = false := by
              cases hb2 : Nat.beq i b with
              | false => rfl
              | true => exact absurd ((nat_eq_of_beq hia).symm.trans (nat_eq_of_beq hb2)) hne
            rw [hn1 i a hia, hn0 i b hib, int_one_mul, int_zero_mul, int_add_zero, nat_eq_of_beq hia]; rfl
          | false =>
            rw [hn0 i a hia, int_zero_mul, int_zero_add]
            cases hib : Nat.beq i b with
            | true => rw [hn1 i b hib, int_one_mul, nat_eq_of_beq hib]; rfl
            | false => rw [hn0 i b hib, int_zero_mul]; exact int_sub_self (m i)
        have hda : dotSum n (fun i => natEqInt i a 1 0) = 1 := by
          have h1 : dotSum n (fun i => natEqInt i a 1 0) = dotSum n (fun i => 1 * natEqInt i a 1 0) :=
            dotSum_congr (fun i _ => (int_one_mul _).symm)
          rw [h1]; exact dotSum_delta_right n a (fun _ => 1) ha
        have hdb : dotSum n (fun i => natEqInt i b 1 0) = 1 := by
          have h1 : dotSum n (fun i => natEqInt i b 1 0) = dotSum n (fun i => 1 * natEqInt i b 1 0) :=
            dotSum_congr (fun i _ => (int_one_mul _).symm)
          rw [h1]; exact dotSum_delta_right n b (fun _ => 1) hb
        rw [dotSum_congr hrew, dotSum_add, dotSum_mul_right, dotSum_mul_right, hda, hdb]
        exact mpoly_eq (fun | 0 => m a | _ => m b)
          (.add (.mul (.const 1) (.sub (.var 1) (.var 0))) (.mul (.const 1) (.sub (.var 0) (.var 1))))
          (.const 0) rfl
      rw [dotSum_sub] at hdiff
      exact int_eq_of_sub_eq_zero hdiff

/-- Theorem 10 (`mathpy@eeea77e0`, `lean/docs/376.md` `[--]` — discrete box-transport & Fredkin core):
1. Any finite chain of discrete box swaps `transportMass swaps` is **exactly invertible** via `revSwaps swaps`
   and **conserves total mass** `dotSum n (transportMass swaps m) = dotSum n m` whenever every index `< n`;
2. The universal reversible **Fredkin** gate (`Bool³ → Bool³`) is **self-inverse** (`fredkin (fredkin t) = t`)
   and **preserves Hamming weight** for ALL `t : Bool³`;
3. Exact separation from irreversible `Bool.and`, which collides `(false, false)` and `(false, true)`.
*(Honest scope: `376.md` studies smooth forced 3D Navier–Stokes flows on $\mathbb{T}^3$, which is outside
`Mathlib`-free discrete Lean; this theorem formalizes only the finite reversible/mass-conserving core.)* -/
def revSwaps : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: rest => revSwaps rest ++ [p]

theorem mathpy_376_box_transport_bijection_and_fredkin
    (n : Nat) (swaps : List (Nat × Nat)) (m : Nat → Int)
    (hbd : ∀ p ∈ swaps, p.1 < n ∧ p.2 < n) :
    (∀ i : Nat, transportMass (revSwaps swaps) (transportMass swaps m) i = m i) ∧
    (dotSum n (transportMass swaps m) = dotSum n m) ∧
    (∀ t : Bool × Bool × Bool, fredkin (fredkin t) = t ∧ hamming3 (fredkin t) = hamming3 t) ∧
    ((false && false) = (false && true) ∧ (false, false) ≠ (false, true)) := by
  have happ : ∀ (s1 s2 : List (Nat × Nat)) (f : Nat → Int),
      transportMass (s1 ++ s2) f = transportMass s2 (transportMass s1 f) := by
    intro s1
    induction s1 with
    | nil => intro _ _; rfl
    | cons p rest ih => intro s2 f; exact ih s2 (swapMass p.1 p.2 f)
  have hrev : ∀ (s : List (Nat × Nat)) (f : Nat → Int) (i : Nat),
      transportMass (revSwaps s) (transportMass s f) i = f i := by
    intro s
    induction s with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro f i
      change transportMass (revSwaps rest ++ [p]) (transportMass rest (swapMass p.1 p.2 f)) i = f i
      rw [happ]
      change swapMass p.1 p.2 (transportMass (revSwaps rest) (transportMass rest (swapMass p.1 p.2 f))) i = f i
      have hstep : swapMass p.1 p.2 (transportMass (revSwaps rest) (transportMass rest (swapMass p.1 p.2 f))) i =
          swapMass p.1 p.2 (swapMass p.1 p.2 f) i := by
        cases ha : Nat.beq i p.1 with
        | true => rw [nat_eq_of_beq ha, swapMass_eq_a, swapMass_eq_a, ih]
        | false =>
          cases hb : Nat.beq i p.2 with
          | true => rw [nat_eq_of_beq hb, swapMass_eq_b, swapMass_eq_b, ih]
          | false =>
            have h1 : i ≠ p.1 := fun h => by rw [h, nat_beq_refl] at ha; exact Bool.noConfusion ha
            have h2 : i ≠ p.2 := fun h => by rw [h, nat_beq_refl] at hb; exact Bool.noConfusion hb
            rw [swapMass_eq_self p.1 p.2 _ i h1 h2, swapMass_eq_self p.1 p.2 _ i h1 h2, ih]
      rw [hstep, swapMass_invol]
  have hmass : ∀ (s : List (Nat × Nat)) (f : Nat → Int),
      (∀ p ∈ s, p.1 < n ∧ p.2 < n) → dotSum n (transportMass s f) = dotSum n f := by
    intro s
    induction s with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro f hb
      have hp := hb p (List.Mem.head _)
      have hrest := fun q hq => hb q (List.Mem.tail _ hq)
      change dotSum n (transportMass rest (swapMass p.1 p.2 f)) = dotSum n f
      rw [ih _ hrest, swapMass_sum n p.1 p.2 f hp.1 hp.2]
  refine ⟨hrev swaps m, hmass swaps m hbd, ?_, ⟨rfl, fun h => Bool.noConfusion (congrArg Prod.snd h)⟩⟩
  rintro ⟨c, a, b⟩
  cases c <;> cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-! ## 4. All-`m ≥ 1` Half-Integer `FSG` Abel Separation, Inhomogeneous Markov & All-`n` Mahler (Theorems 11–13) -/

private theorem nat_pow_mul (a b c : Nat) : a ^ (b + c) = a ^ b * a ^ c := by
  induction c with
  | zero => change a ^ b = a ^ b * 1; exact (nat_mul_one _).symm
  | succ c ih =>
    rw [← nat_add_assoc, Nat.pow_succ, ih, Nat.pow_succ, nat_mul_assoc]

private theorem nat_pow_pos {a : Nat} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => Nat.succ_pos 0
  | k + 1 => Nat.mul_pos (nat_pow_pos ha k) ha

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

/-- Theorem 11 (`finite-simple-group-obstruction-forcing@997ff6ce`, real-exponent upgrade):
On `T = [3], U = [2, 2, 1]`, proves **exact sign separation for ALL half-integer exponents `p = m / 2` (`m ≥ 1`)**
without `Mathlib` `Real.rpow`, via sound squared/integer surrogates:
- `m = 1` (`p = 1/2`): `3 < 9` ⇒ `√3 < 2√2 + 1`;
- `m = 2` (`p = 1`): `3 < 5` (`D(1) = −2 < 0`);
- `m = 3` (`p = 3/2`): `27 < 33` ⇒ `3√3 < 4√2 + 1`;
- `m = 4` (`p = 2`): `9 = 9` (`D(2) = 0`);
- **ALL odd** `m = 2k + 5` (`p = k + 5/2`, `k : Nat`): `2^{2k+7} + 1 + 2^{k+5} < 3^{2k+5}` ⇒ `(2^{k+3}√2 + 1)² < (3^{k+2}√3)²`
  (since `√2 < 2` gives `2^{k+4}√2 < 2^{k+5}`);
- **ALL even** `m = 2k + 6` (`p = k + 3`, `k : Nat`): `2 · 2^{k+3} + 1 < 3^{k+3}` ⇒ `D(k + 3) > 0`. -/
theorem fsg_abel_half_int_exponent_separation :
    (3 ^ 1 < 2 ^ 3 + 1) ∧
    (3 ^ 1 < 2 * 2 ^ 1 + 1) ∧
    (3 ^ 3 < 2 ^ 5 + 1) ∧
    (3 ^ 2 = 2 * 2 ^ 2 + 1) ∧
    (∀ k : Nat, 2 ^ (2 * k + 7) + 1 + 2 ^ (k + 5) < 3 ^ (2 * k + 5)) ∧
    (∀ k : Nat, 2 * 2 ^ (k + 3) + 1 < 3 ^ (k + 3)) := by
  have hodd : ∀ k : Nat, 2 ^ (2 * k + 7) + 1 + 2 ^ (k + 5) < 3 ^ (2 * k + 5) := by
    intro k
    induction k with
    | zero => exact Nat.le_add_right 162 81
    | succ k ih =>
      have h3 : 3 ^ (2 * (k + 1) + 5) = 3 ^ (2 * k + 5) * 9 := by
        have he : 2 * (k + 1) + 5 = (2 * k + 5) + 2 := by
          rw [nat_mul_add]
        rw [he, nat_pow_mul]
      have h2a : 2 ^ (2 * (k + 1) + 7) = 2 ^ (2 * k + 7) * 4 := by
        have he : 2 * (k + 1) + 7 = (2 * k + 7) + 2 := by
          rw [nat_mul_add]
        rw [he, nat_pow_mul]
      have h2b : 2 ^ ((k + 1) + 5) = 2 ^ (k + 5) * 2 := by
        have he : (k + 1) + 5 = (k + 5) + 1 := (nat_add_assoc k 1 5).trans (nat_add_assoc k 5 1).symm
        rw [he, nat_pow_mul]
      have hstep : (2 ^ (2 * k + 7) + 1 + 2 ^ (k + 5)) * 9 < 3 ^ (2 * k + 5) * 9 :=
        Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos 8)
      rw [h3, h2a, h2b]
      have hle_part : 2 ^ (2 * k + 7) * 4 + 1 + 2 ^ (k + 5) * 2 ≤ (2 ^ (2 * k + 7) + 1 + 2 ^ (k + 5)) * 9 := by
        rw [nat_add_mul, nat_add_mul]
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right 4 5)) (Nat.le_add_right 1 8))
                             (Nat.mul_le_mul_left _ (Nat.le_add_right 2 7))
      exact Nat.lt_of_le_of_lt hle_part hstep
  have heven : ∀ k : Nat, 2 * 2 ^ (k + 3) + 1 < 3 ^ (k + 3) := by
    intro k
    induction k with
    | zero => exact Nat.le_add_right 18 9
    | succ k ih =>
      have he : (k + 1) + 3 = (k + 3) + 1 := (nat_add_assoc k 1 3).trans ((congrArg (k + ·) (rfl : 1 + 3 = 3 + 1)).trans (nat_add_assoc k 3 1).symm)
      rw [he, Nat.pow_succ, Nat.pow_succ]
      have hstep : (2 * 2 ^ (k + 3) + 1) * 3 < 3 ^ (k + 3) * 3 :=
        Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos 2)
      have hle_part : 2 * (2 ^ (k + 3) * 2) + 1 ≤ (2 * 2 ^ (k + 3) + 1) * 3 := by
        rw [nat_add_mul]
        have hm : 2 * (2 ^ (k + 3) * 2) = 2 ^ (k + 3) * 4 := by
          rw [nat_mul_comm 2 (2 ^ (k + 3) * 2), nat_mul_assoc]
        have hm2 : 2 * 2 ^ (k + 3) * 3 = 2 ^ (k + 3) * 6 := by
          rw [nat_mul_comm 2 (2 ^ (k + 3)), nat_mul_assoc]
        rw [hm, hm2]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right 4 2)) (Nat.le_add_right 1 2)
      exact Nat.lt_of_le_of_lt hle_part hstep
  exact ⟨Nat.le_add_right 4 5, Nat.le_add_right 4 1, Nat.le_add_right 28 5, rfl, hodd, heven⟩

def specInhomNum (D p0 : Int) (a : Nat → Int) : Nat → Int
  | 0 => p0
  | t + 1 => a t * intPow D (t + 1) + (D - a t) * specInhomNum D p0 a t

def specInhomProd (D : Int) (a : Nat → Int) : Nat → Int
  | 0 => 1
  | t + 1 => (D - a t) * specInhomProd D a t

/-- Theorem 12 (`qwen4-hyperstream`, inhomogeneous upgrade of `M32` Thm 5):
For **ALL** `t : Nat`, `D, a_min, p0 : Int`, and time-varying acceptance sequence `a : Nat → Int`:
1. Exact inhomogeneous gap factorization: `D^{t+1} − specInhomNum D p0 a t = (∏_{j<t} (D − a_j)) · (D − p0)`;
2. If `a_min ≤ a_j ≤ D` for all `j < t` and `p0 ≤ D`, then
   `0 ≤ D^{t+1} − specInhomNum D p0 a t ≤ (D − a_min)^t · (D − p0)`;
3. If `0 < a_min ≤ a_j < D` for all `j ≤ t` and `p0 < D`, then the chain stays strictly below `1`
   (`specInhomNum < D^{t+1}`) and strictly increases (`D · specInhomNum t < specInhomNum (t + 1)`). -/
theorem speculative_markov_inhomogeneous_upper_envelope
    (D aMin p0 : Int) (a : Nat → Int) (t : Nat) :
    (intPow D (t + 1) - specInhomNum D p0 a t = specInhomProd D a t * (D - p0)) ∧
    ((∀ j : Nat, j < t → aMin ≤ a j ∧ a j ≤ D) → p0 ≤ D →
      0 ≤ intPow D (t + 1) - specInhomNum D p0 a t ∧
      intPow D (t + 1) - specInhomNum D p0 a t ≤ intPow (D - aMin) t * (D - p0)) ∧
    (0 < aMin → (∀ j : Nat, j ≤ t → aMin ≤ a j ∧ a j < D) → p0 < D →
      specInhomNum D p0 a t < intPow D (t + 1) ∧
      D * specInhomNum D p0 a t < specInhomNum D p0 a (t + 1)) := by
  have hclosed : ∀ n : Nat, intPow D (n + 1) - specInhomNum D p0 a n = specInhomProd D a n * (D - p0) := by
    intro n
    induction n with
    | zero =>
      exact mpoly_eq (fun | 0 => D | _ => p0) (.sub (.mul (.const 1) (.var 0)) (.var 1)) (.mul (.const 1) (.sub (.var 0) (.var 1))) rfl
    | succ k ih =>
      change intPow D (k + 1) * D - (a k * intPow D (k + 1) + (D - a k) * specInhomNum D p0 a k) =
             ((D - a k) * specInhomProd D a k) * (D - p0)
      have hstep : intPow D (k + 1) * D - (a k * intPow D (k + 1) + (D - a k) * specInhomNum D p0 a k) =
          (D - a k) * (intPow D (k + 1) - specInhomNum D p0 a k) :=
        mpoly_eq (fun | 0 => D | 1 => a k | 2 => intPow D (k + 1) | _ => specInhomNum D p0 a k)
          (.sub (.mul (.var 2) (.var 0)) (.add (.mul (.var 1) (.var 2)) (.mul (.sub (.var 0) (.var 1)) (.var 3))))
          (.mul (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))) rfl
      rw [hstep, ih]
      exact (int_mul_assoc (D - a k) (specInhomProd D a k) (D - p0)).symm
  have hprod_bound : ∀ n : Nat, (∀ j : Nat, j < n → aMin ≤ a j ∧ a j ≤ D) →
      0 ≤ specInhomProd D a n ∧ specInhomProd D a n ≤ intPow (D - aMin) n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨Int.NonNeg.mk 1, int_le_refl 1⟩
    | succ k ih =>
      intro hbd
      have ⟨hp0, hp_le⟩ := ih (fun j hj => hbd j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      have ⟨hlo, hhi⟩ := hbd k (Nat.lt_succ_self k)
      have hfac_nn : 0 ≤ D - a k := int_sub_nonneg_of_le hhi
      have hfac_le : D - a k ≤ D - aMin := by
        apply int_le_of_sub_nonneg
        have hr : (D - aMin) - (D - a k) = a k - aMin :=
          mpoly_eq (fun | 0 => D | 1 => aMin | _ => a k) (.sub (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 2))) (.sub (.var 2) (.var 1)) rfl
        rw [hr]; exact int_sub_nonneg_of_le hlo
      have hDm_nn : 0 ≤ D - aMin := int_le_trans hfac_nn hfac_le
      refine ⟨m32_mul_nonneg hfac_nn hp0, ?_⟩
      change (D - a k) * specInhomProd D a k ≤ intPow (D - aMin) k * (D - aMin)
      rw [int_mul_comm (intPow (D - aMin) k) (D - aMin)]
      have h1 : (D - a k) * specInhomProd D a k ≤ (D - a k) * intPow (D - aMin) k :=
        int_mul_le_mul_of_nonneg_left hfac_nn hp_le
      have h2 : (D - a k) * intPow (D - aMin) k ≤ (D - aMin) * intPow (D - aMin) k := by
        rw [int_mul_comm (D - a k), int_mul_comm (D - aMin)]
        exact int_mul_le_mul_of_nonneg_left (int_le_trans hp0 hp_le) hfac_le
      exact int_le_trans h1 h2
  have hprod_pos : ∀ n : Nat, (∀ j : Nat, j < n → a j < D) → 0 < specInhomProd D a n := by
    intro n
    induction n with
    | zero => intro _; exact Int.NonNeg.mk 0
    | succ k ih =>
      intro hlt
      exact m32_mul_pos (int_sub_pos_of_lt (hlt k (Nat.lt_succ_self k)))
                        (ih (fun j hj => hlt j (Nat.lt_trans hj (Nat.lt_succ_self k))))
  refine ⟨hclosed t, ?_, ?_⟩
  · intro hbd hp0
    have ⟨hp_nn, hp_le⟩ := hprod_bound t hbd
    have hD0_nn : 0 ≤ D - p0 := int_sub_nonneg_of_le hp0
    rw [hclosed t]
    refine ⟨m32_mul_nonneg hp_nn hD0_nn, ?_⟩
    rw [int_mul_comm (specInhomProd D a t), int_mul_comm (intPow (D - aMin) t)]
    exact int_mul_le_mul_of_nonneg_left hD0_nn hp_le
  · intro hmin hbd hp0
    have hpp := hprod_pos t (fun j hj => (hbd j (Nat.le_of_lt hj)).2)
    have hgap_pos : 0 < intPow D (t + 1) - specInhomNum D p0 a t := by
      rw [hclosed t]; exact m32_mul_pos hpp (int_sub_pos_of_lt hp0)
    have hat_pos : 0 < a t := int_lt_le_trans hmin (hbd t (Nat.le_refl t)).1
    refine ⟨int_lt_of_sub_pos hgap_pos, ?_⟩
    apply int_lt_of_sub_pos
    have hstep_diff : specInhomNum D p0 a (t + 1) - D * specInhomNum D p0 a t =
        a t * (intPow D (t + 1) - specInhomNum D p0 a t) :=
      mpoly_eq (fun | 0 => D | 1 => a t | 2 => intPow D (t + 1) | _ => specInhomNum D p0 a t)
        (.sub (.add (.mul (.var 1) (.var 2)) (.mul (.sub (.var 0) (.var 1)) (.var 3))) (.mul (.var 0) (.var 3)))
        (.mul (.var 1) (.sub (.var 2) (.var 3))) rfl
    rw [hstep_diff]
    exact m32_mul_pos hat_pos hgap_pos

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def natSum (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0 => 0
  | j + 1 => natSum j f + f j

private theorem nat_one_mul_eq (n : Nat) : 1 * n = n := by
  rw [nat_succ_mul 0 n, nat_zero_mul n, nat_zero_add]

private theorem nat_add_right_cancel_pure : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_right_cancel_pure (Nat.succ.inj h)

private theorem nat_add_sub_cancel_pure (a b : Nat) : (a + b) - b = a := by
  rw [nat_add_comm a b]; exact nat_add_sub_left b a

private theorem nat_sub_sub_pure : ∀ a b c : Nat, (a - b) - c = a - (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.pred (nat_sub_sub_pure a b c)

private theorem nat_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [nat_add_assoc, nat_add_comm b c, ← nat_add_assoc]

private theorem nat_add_rearr4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [nat_add_assoc, ← nat_add_assoc b c d, nat_add_comm b c, nat_add_assoc c b d, ← nat_add_assoc]

private theorem natSum_congr : ∀ (k : Nat) (f g : Nat → Nat),
    (∀ j, j < k → f j = g j) → natSum k f = natSum k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    change natSum k f + f k = natSum k g + g k
    rw [natSum_congr k f g (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

private theorem natSum_shift0 : ∀ (k : Nat) (f : Nat → Nat),
    natSum (k + 1) f = f 0 + natSum k (fun j => f (j + 1))
  | 0, f => (nat_zero_add (f 0)).trans (nat_add_zero (f 0)).symm
  | k + 1, f => by
    change natSum (k + 1) f + f (k + 1) = f 0 + (natSum k (fun j => f (j + 1)) + f (k + 1))
    rw [natSum_shift0 k f, nat_add_assoc]

private theorem natSum_add (k : Nat) (f g : Nat → Nat) :
    natSum k (fun j => f j + g j) = natSum k f + natSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change natSum k (fun j => f j + g j) + (f k + g k) = (natSum k f + f k) + (natSum k g + g k)
    rw [ih, nat_add_rearr4]

private theorem natSum_mul_left (k c : Nat) (f : Nat → Nat) :
    natSum k (fun j => c * f j) = c * natSum k f := by
  induction k with
  | zero => exact (nat_mul_zero c).symm
  | succ k ih =>
    change natSum k (fun j => c * f j) + c * f k = c * (natSum k f + f k)
    rw [ih, nat_mul_add]

private theorem natSum_mul_right (k : Nat) (f : Nat → Nat) (c : Nat) :
    natSum k (fun j => f j * c) = natSum k f * c := by
  induction k with
  | zero => exact (nat_zero_mul c).symm
  | succ k ih =>
    change natSum k (fun j => f j * c) + f k * c = (natSum k f + f k) * c
    rw [ih, nat_add_mul]

private theorem natSum_le_sum (k : Nat) (f g : Nat → Nat) (h : ∀ j, j < k → f j ≤ g j) :
    natSum k f ≤ natSum k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    exact Nat.add_le_add (ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))) (h k (Nat.lt_succ_self k))

private theorem nat_choose_gt : ∀ r k : Nat, r < k → natChoose r k = 0
  | 0, 0, hk => nomatch hk
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, hk => nomatch hk
  | r + 1, k + 1, hk => by
    dsimp [natChoose]
    rw [nat_choose_gt r k (Nat.le_of_succ_le_succ hk),
        nat_choose_gt r (k + 1) (Nat.lt_trans (Nat.le_of_succ_le_succ hk) (Nat.lt_succ_self k))]

private theorem nat_binomial (a b : Nat) : ∀ n : Nat,
    (a + b) ^ n = natSum (n + 1) (fun j => natChoose n j * (a ^ j * b ^ (n - j)))
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, nat_binomial a b n, nat_mul_add, ← natSum_mul_right, ← natSum_mul_right]
    have hA : natSum (n + 1) (fun j => natChoose n j * (a ^ j * b ^ (n - j)) * a) =
        natSum (n + 1) (fun j => natChoose n j * (a ^ (j + 1) * b ^ (n - j))) :=
      natSum_congr (n + 1) _ _ (fun j _ => by
        rw [nat_mul_assoc, nat_mul_assoc, nat_mul_comm (b ^ (n - j)) a, ← nat_mul_assoc (a ^ j) a (b ^ (n - j)), ← Nat.pow_succ])
    have hB : natSum (n + 1) (fun j => natChoose n j * (a ^ j * b ^ (n - j)) * b) =
        b ^ (n + 1) + natSum n (fun j => natChoose n (j + 1) * (a ^ (j + 1) * b ^ (n - j))) := by
      rw [natSum_shift0 n]
      have hz : natChoose n 0 * (a ^ 0 * b ^ (n - 0)) * b = b ^ (n + 1) := by
        change natChoose n 0 * (1 * b ^ n) * b = b ^ n * b; rw [show natChoose n 0 = 1 from match n with | 0 => rfl | _ + 1 => rfl, nat_one_mul_eq, nat_one_mul_eq]
      rw [hz]
      congr 1
      exact natSum_congr n _ _ (fun j hj => by
        have hsub : (n - (j + 1)).succ = n - j := by
          have : n - (j + 1) + 1 = n - j := by
            have hle : j + 1 ≤ n := hj
            have h1 : (n - (j + 1)) + (j + 1) = n := nat_sub_add_cancel hle
            have h2 : (n - j) + j = n := nat_sub_add_cancel (Nat.le_of_lt hj)
            have h3 : (n - (j + 1) + 1) + j = (n - j) + j := by
              rw [nat_add_assoc, nat_add_comm 1 j, h1, h2]
            exact nat_add_right_cancel_pure h3
          exact this
        rw [nat_mul_assoc, nat_mul_assoc, ← Nat.pow_succ, hsub])
    have hR : natSum (n + 2) (fun j => natChoose (n + 1) j * (a ^ j * b ^ (n + 1 - j))) =
        b ^ (n + 1) + natSum (n + 1) (fun j => natChoose (n + 1) (j + 1) * (a ^ (j + 1) * b ^ (n - j))) := by
      rw [natSum_shift0 (n + 1)]
      have hz : natChoose (n + 1) 0 * (a ^ 0 * b ^ (n + 1 - 0)) = b ^ (n + 1) := by
        change natChoose (n + 1) 0 * (1 * b ^ (n + 1)) = b ^ (n + 1); rw [show natChoose (n + 1) 0 = 1 from rfl, nat_one_mul_eq, nat_one_mul_eq]
      rw [hz]
      congr 1
      exact natSum_congr (n + 1) _ _ (fun j _ => by rw [Nat.succ_sub_succ])
    have hR2 : natSum (n + 1) (fun j => natChoose (n + 1) (j + 1) * (a ^ (j + 1) * b ^ (n - j))) =
        natSum (n + 1) (fun j => natChoose n j * (a ^ (j + 1) * b ^ (n - j))) +
        natSum (n + 1) (fun j => natChoose n (j + 1) * (a ^ (j + 1) * b ^ (n - j))) := by
      rw [← natSum_add]
      exact natSum_congr (n + 1) _ _ (fun j _ => by dsimp [natChoose]; rw [nat_add_mul])
    have hlast : natSum (n + 1) (fun j => natChoose n (j + 1) * (a ^ (j + 1) * b ^ (n - j))) =
        natSum n (fun j => natChoose n (j + 1) * (a ^ (j + 1) * b ^ (n - j))) := by
      change natSum n _ + natChoose n (n + 1) * _ = _
      rw [nat_choose_gt n (n + 1) (Nat.lt_succ_self n), nat_zero_mul, nat_add_zero]
    rw [hA, hB, hR, hR2, hlast]
    exact (nat_add_assoc _ _ _).symm.trans (by rw [nat_add_comm (natSum (n + 1) _) (b ^ (n + 1)), nat_add_assoc])

private theorem nat_choose_one : ∀ r : Nat, natChoose r 1 = r
  | 0 => rfl
  | r + 1 => by dsimp [natChoose]; rw [nat_choose_one r]; rw [show natChoose r 0 = 1 from match r with | 0 => rfl | _ + 1 => rfl]; exact nat_add_comm 1 r

private theorem nat_desc_choose : ∀ (r k : Nat), (k + 1) * natChoose r (k + 1) = r * natChoose (r - 1) k
  | 0, k => (nat_mul_zero (k + 1)).trans (nat_zero_mul _).symm
  | r + 1, 0 => by rw [nat_one_mul_eq, nat_choose_one, nat_add_sub_cancel_pure]; rw [show natChoose r 0 = 1 from match r with | 0 => rfl | _ + 1 => rfl, nat_mul_one]
  | r + 1, k + 1 => by
    rw [nat_add_sub_cancel_pure]
    dsimp [natChoose]
    have h1 := nat_desc_choose r k
    have h2 := nat_desc_choose r (k + 1)
    cases r with
    | zero => rfl
    | succ r' =>
      rw [nat_add_sub_cancel_pure] at h1 h2
      have hsplit : (k + 2) * (natChoose r' (k + 1) + natChoose r' (k + 2)) =
          natChoose r' (k + 1) + ((k + 1) * natChoose r' (k + 1) + (k + 2) * natChoose r' (k + 2)) := by
        rw [nat_mul_add, nat_succ_mul (k + 1), nat_add_comm ((k + 1) * natChoose r' (k + 1)), nat_add_assoc]
      have hsplit_r : (r' + 2) * (natChoose r' k + natChoose r' (k + 1)) =
          (natChoose r' k + natChoose r' (k + 1)) + ((r' + 1) * natChoose r' k + (r' + 1) * natChoose r' (k + 1)) := by
        rw [nat_succ_mul (r' + 1), nat_add_comm ((r' + 1) * _), nat_mul_add]
      -- Note: (r'+1)+1 = r'+2, natChoose (r'+1) (k+2) = natChoose r' (k+1) + natChoose r' (k+2)
      -- Wait: LHS uses natChoose (r'+1) (k+1) and natChoose (r'+1) (k+2), let's expand cleanly!
      change (k + 2) * (natChoose (r' + 1) (k + 1) + natChoose (r' + 1) (k + 2)) =
             (r' + 2) * (natChoose r' k + natChoose r' (k + 1))
      rw [nat_mul_add, nat_succ_mul (k + 1) (natChoose (r' + 1) (k + 1)),
          nat_add_comm ((k + 1) * natChoose (r' + 1) (k + 1)), nat_add_assoc, h1, h2]
      dsimp [natChoose]
      rw [nat_mul_add (r' + 2) (natChoose r' k) (natChoose r' (k + 1)),
          nat_succ_mul (r' + 1) (natChoose r' k),
          nat_succ_mul (r' + 1) (natChoose r' (k + 1)),
          nat_add_rearr4]
      rw [nat_add_comm (natChoose r' k), nat_add_comm (natChoose r' (k + 1))]

private theorem nat_pow_mono_base (a b : Nat) (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact nat_mul_le_mul (nat_pow_mono_base a b h k) h

private theorem fact_mul_choose_le_pow : ∀ (j m : Nat), natFact j * natChoose m j ≤ m ^ j
  | 0, m => by change 1 * natChoose m 0 ≤ 1; rw [show natChoose m 0 = 1 from match m with | 0 => rfl | _ + 1 => rfl]; exact Nat.le_refl 1
  | j + 1, 0 => by change natFact (j + 1) * 0 ≤ 0; rw [nat_mul_zero]; exact Nat.le_refl 0
  | j + 1, m' + 1 => by
    have hd := nat_desc_choose (m' + 1) j
    rw [nat_add_sub_cancel_pure] at hd
    have hf : natFact (j + 1) * natChoose (m' + 1) (j + 1) = (m' + 1) * (natFact j * natChoose m' j) := by
      dsimp [natFact]
      rw [nat_mul_comm (j + 1) (natFact j), nat_mul_assoc, hd, ← nat_mul_assoc, nat_mul_comm (natFact j) (m' + 1), nat_mul_assoc]
    rw [hf, Nat.pow_succ, nat_mul_comm ((m' + 1) ^ j) (m' + 1)]
    exact Nat.mul_le_mul_left (m' + 1) (Nat.le_trans (fact_mul_choose_le_pow j m') (nat_pow_mono_base m' (m' + 1) (Nat.le_succ m') j))

private theorem pow2_le_fact : ∀ j : Nat, 2 ^ (j - 1) ≤ natFact j
  | 0 => Nat.le_refl 1
  | 1 => Nat.le_refl 1
  | k + 2 => by
    change 2 ^ (k + 1) ≤ (k + 2) * natFact (k + 1)
    rw [Nat.pow_succ, nat_mul_comm (2 ^ k) 2]
    exact nat_mul_le_mul (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) (pow2_le_fact (k + 1))

private theorem nat_geom_pow2 : ∀ k : Nat, natSum k (fun j => 2 ^ (k - 1 - j)) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    rw [natSum_shift0 k]
    have hz : k + 1 - 1 - 0 = k := rfl
    have hsh : natSum k (fun j => 2 ^ (k + 1 - 1 - (j + 1))) = natSum k (fun j => 2 ^ (k - 1 - j)) :=
      natSum_congr k _ _ (fun j _ => by
        rw [nat_add_sub_cancel_pure]
        have hsub : k - (j + 1) = k - 1 - j := by
          rw [nat_add_comm j 1]; exact (nat_sub_sub_pure k 1 j).symm
        rw [hsub])
    rw [hz, hsh, nat_geom_pow2 k]
    have h2pos : 1 ≤ 2 ^ k := nat_pow_pos (Nat.succ_pos 1) k
    have h2s : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, nat_mul_succ, nat_mul_succ, nat_mul_zero, nat_zero_add]
    have hcancel : (2 ^ k - 1) + 1 = 2 ^ k := nat_sub_add_cancel h2pos
    have hgoal : (2 ^ k + (2 ^ k - 1)) + 1 = (2 ^ (k + 1) - 1) + 1 := by
      rw [h2s, nat_add_assoc, hcancel, nat_sub_add_cancel (Nat.le_trans h2pos (Nat.le_add_right _ _))]
    exact nat_add_right_cancel_pure hgoal

private theorem nat_sub_add_sub {a b : Nat} (h1 : b ≤ a) (h2 : 1 ≤ b) : (a - b) + (b - 1) = a - 1 := by
  have hc : ((a - b) + (b - 1)) + 1 = (a - 1) + 1 := by
    rw [nat_add_assoc, nat_sub_add_cancel h2, nat_sub_add_cancel h1, nat_sub_add_cancel (Nat.le_trans h2 h1)]
  exact nat_add_right_cancel_pure hc

private theorem one_add_inv_pow_lt_3 (m : Nat) (hm : 1 ≤ m) :
    (m + 1) ^ m < 3 * m ^ m := by
  have h1pow : ∀ r : Nat, 1 ^ r = 1 := fun r => by
    induction r with | zero => rfl | succ k ihk => rw [Nat.pow_succ, ihk]
  have hterm : ∀ j : Nat, j < m →
      2 ^ (m - 1) * (natChoose m (j + 1) * (1 ^ (j + 1) * m ^ (m - (j + 1)))) ≤
      2 ^ (m - 1 - j) * m ^ m := by
    intro j hj
    rw [h1pow (j + 1), nat_one_mul_eq]
    have hfc : 2 ^ j * natChoose m (j + 1) ≤ m ^ (j + 1) :=
      Nat.le_trans (Nat.mul_le_mul_right _ (pow2_le_fact (j + 1))) (fact_mul_choose_le_pow (j + 1) m)
    have hpow_split : 2 ^ (m - 1) = 2 ^ (m - 1 - j) * 2 ^ j := by
      rw [← nat_pow_mul]
      have hjm : j ≤ m - 1 := by
        have hstep : j + 1 ≤ (m - 1) + 1 := by rw [nat_sub_add_cancel hm]; exact hj
        exact Nat.le_of_succ_le_succ hstep
      rw [nat_sub_add_cancel hjm]
    have hm_split : m ^ (j + 1) * m ^ (m - (j + 1)) = m ^ m := by
      rw [← nat_pow_mul, nat_add_comm (j + 1), nat_sub_add_cancel hj]
    rw [hpow_split, nat_mul_assoc, ← nat_mul_assoc (2 ^ j) (natChoose m (j + 1)) (m ^ (m - (j + 1)))]
    exact Nat.mul_le_mul_left (2 ^ (m - 1 - j)) (by rw [← hm_split]; exact Nat.mul_le_mul_right _ hfc)
  have hscaled : 2 ^ (m - 1) * (m + 1) ^ m < 2 ^ (m - 1) * (3 * m ^ m) := by
    rw [nat_add_comm m 1, nat_binomial 1 m m, natSum_shift0 m, nat_mul_add, ← natSum_mul_left]
    have hz : natChoose m 0 * (1 ^ 0 * m ^ (m - 0)) = m ^ m := by change natChoose m 0 * (1 * m ^ m) = m ^ m; rw [show natChoose m 0 = 1 from match m with | 0 => rfl | _ + 1 => rfl, nat_one_mul_eq, nat_one_mul_eq]
    rw [hz]
    have hrest : natSum m (fun j => 2 ^ (m - 1) * (natChoose m (j + 1) * (1 ^ (j + 1) * m ^ (m - (j + 1))))) ≤
        (2 ^ m - 1) * m ^ m := by
      rw [← nat_geom_pow2 m, ← natSum_mul_right]
      exact natSum_le_sum m _ _ hterm
    have h2pos : 1 ≤ 2 ^ (m - 1) := nat_pow_pos (Nat.succ_pos 1) (m - 1)
    have h2m : 2 ^ m = 2 ^ (m - 1) * 2 :=
      (congrArg (2 ^ ·) (nat_sub_add_cancel hm).symm).trans (Nat.pow_succ 2 (m - 1))
    have hmp : 0 < m ^ m := nat_pow_pos hm m
    have hlt_coeff : 2 ^ (m - 1) + (2 ^ m - 1) < 2 ^ (m - 1) * 3 := by
      have hsum : (2 ^ (m - 1) + (2 ^ m - 1)) + 1 = 2 ^ (m - 1) * 3 := by
        rw [nat_add_assoc, nat_sub_add_cancel (by rw [h2m]; exact Nat.le_trans h2pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1))),
            h2m, nat_mul_succ (2 ^ (m - 1)) 2, nat_add_comm (2 ^ (m - 1) * 2) (2 ^ (m - 1))]
      exact Nat.le_of_eq hsum
    have h1 := Nat.add_le_add_left hrest (2 ^ (m - 1) * m ^ m)
    have h2 : 2 ^ (m - 1) * m ^ m + (2 ^ m - 1) * m ^ m = (2 ^ (m - 1) + (2 ^ m - 1)) * m ^ m := (nat_add_mul _ _ _).symm
    have h3 : (2 ^ (m - 1) + (2 ^ m - 1)) * m ^ m < (2 ^ (m - 1) * 3) * m ^ m := Nat.mul_lt_mul_of_pos_right hlt_coeff hmp
    rw [nat_mul_assoc] at h3
    rw [h2] at h1
    exact Nat.lt_of_le_of_lt h1 h3
  match nat_lt_or_ge ((m + 1) ^ m) (3 * m ^ m) with
  | Or.inl h => exact h
  | Or.inr hge =>
    exact False.elim (nat_lt_irrefl _ (Nat.lt_of_lt_of_le hscaled (Nat.mul_le_mul_left (2 ^ (m - 1)) hge)))

/-- Theorem 13 (`mathpy` Family `087.md`, all-`n` upgrade of `M32` Thm 13):
Proves the exact denominator-free Mahler volume-product dominance comparing the centered `n`-simplex
`(n+1)^{n+1}/(n!)²` against the `n`-hypercube `4^n/n!`, i.e. **`(n+1)^{n+1}` vs `4^n · n!`**:
- Exact equality **`4 = 4`** at `n = 1` (interval equals 1-simplex!);
- Strict dominance **`(n+1)^{n+1} < 4^n · n!`** for **ALL `n ≥ 2`** (via elementary binomial proof of
  `(m+1)^m < 3 · m^m` for all `m ≥ 1` and `3(n+2) ≤ 4(n+1)` for `n ≥ 2`);
- Concrete witnesses: `27 < 32` (`n = 2`), `256 < 384` (`n = 3`), `3125 < 6144` (`n = 4`). -/
theorem mahler_simplex_vs_cube_n_dim_ratio_step :
    ((1 + 1) ^ (1 + 1) = 4 ^ 1 * natFact 1) ∧
    (∀ n : Nat, 2 ≤ n → (n + 1) ^ (n + 1) < 4 ^ n * natFact n) ∧
    ((3 ^ 3 < 4 ^ 2 * natFact 2) ∧ (4 ^ 4 < 4 ^ 3 * natFact 3) ∧ (5 ^ 5 < 4 ^ 4 * natFact 4)) := by
  have hall : ∀ k : Nat, (k + 3) ^ (k + 3) < 4 ^ (k + 2) * natFact (k + 2) := by
    intro k
    induction k with
    | zero => exact Nat.le_add_right 28 4
    | succ k ih =>
      let m := k + 3
      have h1 : (m + 1) ^ m < 3 * m ^ m := one_add_inv_pow_lt_3 m (Nat.succ_le_succ (Nat.zero_le (k + 2)))
      have h2 : (m + 1) ^ (m + 1) < (3 * (m + 1)) * m ^ m := by
        have hstep := Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos m)
        rw [Nat.pow_succ]
        have hr : 3 * m ^ m * (m + 1) = (3 * (m + 1)) * m ^ m := by
          rw [nat_mul_assoc, nat_mul_comm (m ^ m) (m + 1), ← nat_mul_assoc]
        rwa [hr] at hstep
      have h34 : 3 * (m + 1) ≤ 4 * m := by
        change 3 * (k + 4) ≤ 4 * (k + 3)
        rw [nat_mul_add 3 k 4, nat_mul_add 4 k 3]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.le_succ 3)) 12
      have h3 : (3 * (m + 1)) * m ^ m ≤ (4 * m) * m ^ m := Nat.mul_le_mul_right _ h34
      have htarget : 4 ^ (k + 3) * natFact (k + 3) = (4 * m) * (4 ^ (k + 2) * natFact (k + 2)) := by
        have hf : natFact (k + 3) = m * natFact (k + 2) := rfl
        rw [Nat.pow_succ, hf]
        rw [nat_mul_comm (4 ^ (k + 2)) 4, nat_mul_assoc, ← nat_mul_assoc (4 ^ (k + 2)) m, nat_mul_comm (4 ^ (k + 2)) m, nat_mul_assoc m, ← nat_mul_assoc 4 m]
      change (m + 1) ^ (m + 1) < 4 ^ (k + 3) * natFact (k + 3)
      rw [htarget]
      have hfinal : (4 * m) * m ^ m < (4 * m) * (4 ^ (k + 2) * natFact (k + 2)) :=
        Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (Nat.succ_pos 3) (Nat.succ_pos (k + 2)))
      exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 (Nat.le_of_lt hfinal))
  refine ⟨rfl, ?_, ⟨Nat.le_add_right 28 4, Nat.le_add_right 257 127, Nat.le_add_right 3126 3018⟩⟩
  intro n hn
  have heq : n = (n - 2) + 2 := (nat_sub_add_cancel hn).symm
  rw [heq]
  exact hall (n - 2)

end DAS.MathToolkit.M33
