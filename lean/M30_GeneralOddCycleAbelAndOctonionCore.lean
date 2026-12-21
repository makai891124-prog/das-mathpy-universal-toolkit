/-!
# M30_GeneralOddCycleAbelAndOctonionCore.lean

Cycle 3 (`v0.8.0`) — **20 unconditional literal zero-axiom (`[]`) Lean 4.36.0 headline theorems**
with **ZERO external imports (`Mathlib`-free)**, **ZERO `sorry`/`admit`/`native_decide`/custom axioms**.

Closes EVERY formalization gap deferred from Cycle 2 (`M29 v0.7.0`) and cross-pollinates all 11 newly
deep-harvested `makai891124-prog` repositories:
1. **`n`-vertex odd-signed cycle weak & strong duality** (`Xinghan-Project/arithmetic/lean/Hpq18mSignPrice.lean`).
2. **General `n`-cell weighted Cauchy–Schwarz + kernel-verified 80-cell `r27cube` `144/65 > 2`** (`r27shape.md`).
3. **General `d`-dim, `m`-vertex barycentric hyperplane exclusion** (`List Int` dot product).
4. **Full `WPow k` (`k ≥ 3`) monotonicity, `two_mul_diff_eq_abel`, `plancherel_implies_mu_sum_zero`, and all-order `k ≥ 3` spectral dichotomy on `2.A_5`, `2.PSL(2,7)`, `3.PSL(3,4)`** (ported from untouched `finite-simple-group-obstruction-forcing/lean/SpectralSieveAndSingleCrossing.lean`).
5. **Exact Cayley–Dickson `CD3` octonion `L₈(a)ᵀL₈(a) = N(a)I₈`, associator 3-cocycle `-1`, and `CD4` sedenion zero divisor `(e₁ + e₁₀)(e₄ − e₁₅) = 0`** (`das-hypercomplex-matrix-agi/lean/CayleyDicksonLadder.lean`, exact convention `(a,b)·(c,d) = (ac − d̄b, da + bc̄)`).
6. **Inverse stereographic unit-sphere identity (`H2Q-MicroStream`), rank-1 delta contraction & divergence (`das-distinction-foundations`), operator-folding telescoping error (`quat-qft-sim/formal/Fold.lean`), `SU(2)` microcanonical overrelaxation (`quat-qft-sim/exp_q2_lgt.py`), non-symplectic `det=1` 4×4 shear (`das-tensegrity-os`), mean-masking vs positive-part regression (`das-autoevolve-agi`), atomic budget reservation invariant (`rlm`), HDC cyclic wraparound collision (`das-vital-agi`), and 9Q CCZ-IQP greedy vs optimal hitting-set gap (`das-quantum-advantage`).**
-/

namespace DAS.MathToolkit.M30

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

/-! ## 1. General `n`-Vertex Odd-Signed Cycle Weak & Strong Duality (Theorems 1–2) -/

def signInt : Bool → Int
  | false => 1
  | true => -1

def xorList : List Bool → Bool
  | [] => false
  | b :: bs => Bool.xor b (xorList bs)

def sumListZ : List Int → Int
  | [] => 0
  | x :: xs => x + sumListZ xs

/-- Chain constraint: each edge `(w, flip)` links consecutive potentials `p_cur` and `p_nxt`
with `-(2 * w) ≤ p_cur - signInt flip * p_nxt ≤ 2 * w`. -/
def ValidSignedChain : Int → List (Int × Bool) → Int → Prop
  | p0, [], pEnd => p0 = pEnd
  | p0, (w, fl) :: rest, pEnd =>
    ∃ p1 : Int,
      -(2 * w) ≤ p0 - signInt fl * p1 ∧
      p0 - signInt fl * p1 ≤ 2 * w ∧
      ValidSignedChain p1 rest pEnd

def chainParity : List (Int × Bool) → Bool
  | [] => false
  | (_, fl) :: rest => Bool.xor fl (chainParity rest)

def chainWeightSum : List (Int × Bool) → Int
  | [] => 0
  | (w, _) :: rest => w + chainWeightSum rest

private theorem signInt_mul_signInt (a b : Bool) : signInt a * signInt b = signInt (Bool.xor a b) := by
  cases a <;> cases b <;> rfl

private theorem signInt_mul_bound (fl : Bool) {x B : Int} (h1 : -B ≤ x) (h2 : x ≤ B) :
    -B ≤ signInt fl * x ∧ signInt fl * x ≤ B := by
  cases fl with
  | false => rw [signInt, int_one_mul]; exact ⟨h1, h2⟩
  | true =>
    have hneg : signInt true * x = -x := by change (-1) * x = -x; rw [int_neg_mul, int_one_mul]
    rw [hneg]; exact int_triangle_neg x h1 h2

private theorem signed_chain_bound : ∀ (edges : List (Int × Bool)) (p0 pEnd : Int),
    ValidSignedChain p0 edges pEnd →
    -(2 * chainWeightSum edges) ≤ p0 - signInt (chainParity edges) * pEnd ∧
    p0 - signInt (chainParity edges) * pEnd ≤ 2 * chainWeightSum edges
  | [], p0, pEnd, h => by
    rw [h]; change -(2 * (0 : Int)) ≤ pEnd - 1 * pEnd ∧ pEnd - 1 * pEnd ≤ 2 * 0
    rw [int_one_mul, int_sub_self]; exact ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 0⟩
  | (w, fl) :: rest, p0, pEnd, ⟨p1, hl, hr, hrest⟩ => by
    have ih := signed_chain_bound rest p1 pEnd hrest
    have hscaled := signInt_mul_bound fl ih.1 ih.2
    have hsum := int_triangle_signed (p0 - signInt fl * p1) (signInt fl * (p1 - signInt (chainParity rest) * pEnd)) hl hr hscaled.1 hscaled.2
    let e : Nat → Int := fun | 0 => p0 | 1 => p1 | 2 => signInt fl | 3 => signInt (chainParity rest) | _ => pEnd
    have htel : (p0 - signInt fl * p1) + signInt fl * (p1 - signInt (chainParity rest) * pEnd) =
        p0 - (signInt fl * signInt (chainParity rest)) * pEnd :=
      mpoly_eq e
        (.add (.sub (.var 0) (.mul (.var 2) (.var 1)))
              (.mul (.var 2) (.sub (.var 1) (.mul (.var 3) (.var 4)))))
        (.sub (.var 0) (.mul (.mul (.var 2) (.var 3)) (.var 4))) rfl
    have hw : 2 * w + 2 * chainWeightSum rest = 2 * (w + chainWeightSum rest) :=
      (int_mul_add 2 w (chainWeightSum rest)).symm
    rw [htel, signInt_mul_signInt, hw] at hsum
    exact hsum

/-- **Headline Theorem 1 (`odd_cycle_list_weak_duality`, `Xinghan-Project/arithmetic/lean/Hpq18mSignPrice.lean`)**:
For ANY `n`-edge closed cycle `edges : List (Int × Bool)` with odd sign-flip parity
(`chainParity edges = true`) and ANY vertex potential sequence obeying `|p_i - s_i p_{i+1}| ≤ 2 w_i`,
**`|p0| ≤ chainWeightSum edges`**! -/
theorem odd_cycle_list_weak_duality (edges : List (Int × Bool)) (p0 : Int)
    (hodd : chainParity edges = true)
    (hchain : ValidSignedChain p0 edges p0) :
    -(chainWeightSum edges) ≤ p0 ∧ p0 ≤ chainWeightSum edges := by
  have hb := signed_chain_bound edges p0 p0 hchain
  rw [hodd] at hb
  have h2p : p0 - signInt true * p0 = 2 * p0 :=
    mpoly_eq (fun _ => p0) (.sub (.var 0) (.mul (.const (-1)) (.var 0))) (.mul (.const 2) (.var 0)) rfl
  rw [h2p] at hb
  exact int_neg_abs_le_of_two hb.1 hb.2

private theorem odd_tight_chain : ∀ (edges : List (Int × Bool)) (pCur : Int) (accSign : Bool),
    (∀ e, e ∈ edges → 0 ≤ e.1) →
    ValidSignedChain pCur edges
      (signInt (Bool.xor accSign (chainParity edges)) *
       (signInt accSign * pCur - 2 * chainWeightSum edges))
  | [], pCur, accSign, _ => by
    cases accSign <;>
    exact (by
      change pCur = _
      first
      | exact mpoly_eq (fun _ => pCur) (.var 0) (.mul (.const 1) (.sub (.mul (.const 1) (.var 0)) (.mul (.const 2) (.const 0)))) rfl
      | exact mpoly_eq (fun _ => pCur) (.var 0) (.mul (.const (-1)) (.sub (.mul (.const (-1)) (.var 0)) (.mul (.const 2) (.const 0)))) rfl)
  | (w, fl) :: rest, pCur, accSign, hnn => by
    have hw : 0 ≤ w := hnn (w, fl) (.head _)
    let p1 := signInt fl * (pCur - 2 * signInt accSign * w)
    have hdiff : pCur - signInt fl * p1 = 2 * signInt accSign * w := by
      cases fl <;>
      exact (by
        first
        | exact mpoly_eq (fun | 0 => pCur | 1 => signInt accSign | _ => w)
            (.sub (.var 0) (.mul (.const 1) (.mul (.const 1) (.sub (.var 0) (.mul (.mul (.const 2) (.var 1)) (.var 2))))))
            (.mul (.mul (.const 2) (.var 1)) (.var 2)) rfl
        | exact mpoly_eq (fun | 0 => pCur | 1 => signInt accSign | _ => w)
            (.sub (.var 0) (.mul (.const (-1)) (.mul (.const (-1)) (.sub (.var 0) (.mul (.mul (.const 2) (.var 1)) (.var 2))))))
            (.mul (.mul (.const 2) (.var 1)) (.var 2)) rfl)
    have h1 : -(2 * w) ≤ pCur - signInt fl * p1 := by
      rw [hdiff]
      cases accSign with
      | false =>
        change Int.NonNeg (2 * 1 * w - -(2 * w))
        have heq : 2 * (1 : Int) * w - -(2 * w) = 4 * w :=
          mpoly_eq (fun _ => w) (.sub (.mul (.mul (.const 2) (.const 1)) (.var 0)) (.neg (.mul (.const 2) (.var 0)))) (.mul (.const 4) (.var 0)) rfl
        rw [heq]; exact int_raw_of_nonneg (int_mul_nonneg (int_nonneg_ofNat 4) hw)
      | true =>
        change Int.NonNeg (2 * (-1) * w - -(2 * w))
        have heq : 2 * (-1 : Int) * w - -(2 * w) = 0 :=
          mpoly_eq (fun _ => w) (.sub (.mul (.mul (.const 2) (.const (-1))) (.var 0)) (.neg (.mul (.const 2) (.var 0)))) (.const 0) rfl
        rw [heq]; exact Int.NonNeg.mk 0
    have h2 : pCur - signInt fl * p1 ≤ 2 * w := by
      rw [hdiff]
      cases accSign with
      | false =>
        change Int.NonNeg (2 * w - 2 * 1 * w)
        have heq : 2 * w - 2 * (1 : Int) * w = 0 :=
          mpoly_eq (fun _ => w) (.sub (.mul (.const 2) (.var 0)) (.mul (.mul (.const 2) (.const 1)) (.var 0))) (.const 0) rfl
        rw [heq]; exact Int.NonNeg.mk 0
      | true =>
        change Int.NonNeg (2 * w - 2 * (-1) * w)
        have heq : 2 * w - 2 * (-1 : Int) * w = 4 * w :=
          mpoly_eq (fun _ => w) (.sub (.mul (.const 2) (.var 0)) (.mul (.mul (.const 2) (.const (-1))) (.var 0))) (.mul (.const 4) (.var 0)) rfl
        rw [heq]; exact int_raw_of_nonneg (int_mul_nonneg (int_nonneg_ofNat 4) hw)
    have hrest := odd_tight_chain rest p1 (Bool.xor accSign fl) (fun e he => hnn e (.tail _ he))
    have hpar : Bool.xor (Bool.xor accSign fl) (chainParity rest) = Bool.xor accSign (Bool.xor fl (chainParity rest)) := by
      cases accSign <;> cases fl <;> cases chainParity rest <;> rfl
    have hval : signInt (Bool.xor accSign fl) * p1 - 2 * chainWeightSum rest =
        signInt accSign * pCur - 2 * (w + chainWeightSum rest) := by
      cases accSign <;> cases fl <;>
      exact (by
        first
        | exact mpoly_eq (fun | 0 => pCur | 1 => w | _ => chainWeightSum rest)
            (.sub (.mul (.const 1) (.mul (.const 1) (.sub (.var 0) (.mul (.mul (.const 2) (.const 1)) (.var 1))))) (.mul (.const 2) (.var 2)))
            (.sub (.mul (.const 1) (.var 0)) (.mul (.const 2) (.add (.var 1) (.var 2)))) rfl
        | exact mpoly_eq (fun | 0 => pCur | 1 => w | _ => chainWeightSum rest)
            (.sub (.mul (.const (-1)) (.mul (.const (-1)) (.sub (.var 0) (.mul (.mul (.const 2) (.const 1)) (.var 1))))) (.mul (.const 2) (.var 2)))
            (.sub (.mul (.const 1) (.var 0)) (.mul (.const 2) (.add (.var 1) (.var 2)))) rfl
        | exact mpoly_eq (fun | 0 => pCur | 1 => w | _ => chainWeightSum rest)
            (.sub (.mul (.const (-1)) (.mul (.const 1) (.sub (.var 0) (.mul (.mul (.const 2) (.const (-1))) (.var 1))))) (.mul (.const 2) (.var 2)))
            (.sub (.mul (.const (-1)) (.var 0)) (.mul (.const 2) (.add (.var 1) (.var 2)))) rfl
        | exact mpoly_eq (fun | 0 => pCur | 1 => w | _ => chainWeightSum rest)
            (.sub (.mul (.const 1) (.mul (.const (-1)) (.sub (.var 0) (.mul (.mul (.const 2) (.const (-1))) (.var 1))))) (.mul (.const 2) (.var 2)))
            (.sub (.mul (.const (-1)) (.var 0)) (.mul (.const 2) (.add (.var 1) (.var 2)))) rfl)
    refine ⟨p1, h1, h2, ?_⟩
    rw [hpar, hval] at hrest
    exact hrest

/-- **Headline Theorem 2 (`odd_cycle_strong_duality_witness`)**:
Universal **strong duality** for ANY `n`-edge odd-signed cycle (`chainParity edges = true`)
with ANY non-negative edge weights: `p0 = chainWeightSum edges` is **always attainable**! -/
theorem odd_cycle_strong_duality_witness (edges : List (Int × Bool))
    (hodd : chainParity edges = true)
    (hnn : ∀ e, e ∈ edges → 0 ≤ e.1) :
    ValidSignedChain (chainWeightSum edges) edges (chainWeightSum edges) := by
  have h := odd_tight_chain edges (chainWeightSum edges) false hnn
  rw [hodd] at h
  have hend : signInt (Bool.xor false true) * (signInt false * chainWeightSum edges - 2 * chainWeightSum edges) =
      chainWeightSum edges :=
    mpoly_eq (fun _ => chainWeightSum edges)
      (.mul (.const (-1)) (.sub (.mul (.const 1) (.var 0)) (.mul (.const 2) (.var 0)))) (.var 0) rfl
  rw [hend] at h; exact h

/-! ## 2. General `n`-Cell Weighted Cauchy–Schwarz & 80-Cell `r27cube` `144/65` (Theorems 3–4) -/

def sumD : List (Int × Int) → Int
  | [] => 0
  | (d, _) :: rest => d + sumD rest

def sumDM : List (Int × Int) → Int
  | [] => 0
  | (d, m) :: rest => d * m + sumDM rest

def sumDM2 : List (Int × Int) → Int
  | [] => 0
  | (d, m) :: rest => d * (m * m) + sumDM2 rest

private theorem sumD_nonneg : ∀ cs : List (Int × Int), (∀ c, c ∈ cs → 0 ≤ c.1) → 0 ≤ sumD cs
  | [], _ => int_le_refl 0
  | (d, _) :: rest, h => by
    change 0 ≤ d + sumD rest
    have := int_add_le_add (h (d, _) (.head _)) (sumD_nonneg rest (fun c hc => h c (.tail _ hc)))
    rw [int_add_zero] at this; exact this

/-- **Headline Theorem 3 (`n_cell_weighted_cauchy_schwarz`)**:
General **`n`-cell** denominator-free weighted Cauchy–Schwarz / diagonal Schur-complement lower bound:
for ANY `cells : List (Int × Int)` of `(d_i, m_i)` with `d_i ≥ 0`,
**`(∑ d_i m_i)² ≤ (∑ d_i)(∑ d_i m_i²)`**! -/
theorem n_cell_weighted_cauchy_schwarz : ∀ (cells : List (Int × Int)),
    (∀ c, c ∈ cells → 0 ≤ c.1) →
    (sumDM cells) * (sumDM cells) ≤ (sumD cells) * (sumDM2 cells)
  | [], _ => int_le_refl 0
  | (d, m) :: rest, hnn => by
    have hd : 0 ≤ d := hnn (d, m) (.head _)
    have hrest_nn : ∀ c, c ∈ rest → 0 ≤ c.1 := fun c hc => hnn c (.tail _ hc)
    have ih := n_cell_weighted_cauchy_schwarz rest hrest_nn
    have hS : 0 ≤ sumD rest := sumD_nonneg rest hrest_nn
    let S := sumD rest
    let B := sumDM rest
    let Q := sumDM2 rest
    -- Exact identity: S * ((d + S)*(d*m² + Q) - (d*m + B)²) = (d + S)*(S*Q - B²) + d*(S*m - B)²
    have hkey : S * ((d + S) * (d * (m * m) + Q) - (d * m + B) * (d * m + B)) =
        (d + S) * (S * Q - B * B) + d * ((S * m - B) * (S * m - B)) :=
      mpoly_eq (fun | 0 => d | 1 => m | 2 => S | 3 => B | _ => Q)
        (.mul (.var 2) (.sub (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 4)))
                             (.mul (.add (.mul (.var 0) (.var 1)) (.var 3)) (.add (.mul (.var 0) (.var 1)) (.var 3)))))
        (.add (.mul (.add (.var 0) (.var 2)) (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 3))))
              (.mul (.var 0) (.mul (.sub (.mul (.var 2) (.var 1)) (.var 3)) (.sub (.mul (.var 2) (.var 1)) (.var 3))))) rfl
    cases int_nonneg_or_neg S with
    | inr hneg => exact False.elim (int_not_lt_self S (int_lt_le_trans hneg hS))
    | inl hS0 =>
      cases int_lt_or_ge 0 S with
      | inr hSle =>
        have hSzero : S = 0 := by
          have : 0 = S := by
            have hn := int_raw_of_nonneg hS0; have hp := hSle
            cases hSval : S with
            | ofNat k =>
              cases k with
              | zero => rfl
              | succ j => rw [hSval] at hp; exact nomatch hp
            | negSucc _ => rw [hSval] at hn; exact nomatch hn
          exact this.symm
        have hBQ : ∀ cs : List (Int × Int), (∀ c, c ∈ cs → 0 ≤ c.1) → sumD cs = 0 → sumDM cs = 0 := by
          intro cs; induction cs with
          | nil => intro _ _; rfl
          | cons p ps ihp =>
            intro hp hs
            have hp0 : 0 ≤ p.1 := hp p (.head _)
            have hps0 : 0 ≤ sumD ps := sumD_nonneg ps (fun c hc => hp c (.tail _ hc))
            have hpz : p.1 = 0 := by
              change p.1 + sumD ps = 0 at hs
              cases hpa : p.1 with
              | ofNat k =>
                cases k with
                | zero => rfl
                | succ j =>
                  have : 0 < p.1 + sumD ps := by
                    rw [hpa]
                    have hsum := int_add_le_add (int_ofNat_succ_pos j) hps0
                    rw [int_add_zero] at hsum; exact hsum
                  rw [hs] at this; exact nomatch this
              | negSucc _ => rw [hpa] at hp0; exact nomatch hp0
            have hpsz : sumD ps = 0 := by
              change p.1 + sumD ps = 0 at hs; rw [hpz, int_zero_add] at hs; exact hs
            change p.1 * p.2 + sumDM ps = 0
            rw [hpz, int_zero_mul, int_zero_add, ihp (fun c hc => hp c (.tail _ hc)) hpsz]
        have hBz : B = 0 := hBQ rest hrest_nn hSzero
        change (d * m + B) * (d * m + B) ≤ (d + S) * (d * (m * m) + Q)
        rw [hSzero, hBz, int_add_zero, int_add_zero]
        have heq0 : d * (d * (m * m) + Q) - (d * m) * (d * m) = d * Q :=
          mpoly_eq (fun | 0 => d | 1 => m | _ => Q)
            (.sub (.mul (.var 0) (.add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)))
                  (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
            (.mul (.var 0) (.var 2)) rfl
        have hQnn : ∀ cs : List (Int × Int), (∀ c, c ∈ cs → 0 ≤ c.1) → 0 ≤ sumDM2 cs := by
          intro cs; induction cs with
          | nil => intro _; exact int_le_refl 0
          | cons p ps ihq =>
            intro hp
            have h1 := int_mul_nonneg (hp p (.head _)) (int_sq_nonneg p.2)
            have h2 := ihq (fun c hc => hp c (.tail _ hc))
            have := int_add_le_add h1 h2; rw [int_add_zero] at this; exact this
        change Int.NonNeg (d * (d * (m * m) + Q) - (d * m) * (d * m))
        rw [heq0]; exact int_raw_of_nonneg (int_mul_nonneg hd (hQnn rest hrest_nn))
      | inl hSpos =>
        have hrhs_nn : 0 ≤ (d + S) * (S * Q - B * B) + d * ((S * m - B) * (S * m - B)) := by
          have h1 : 0 ≤ S * Q - B * B := int_nonneg_of_raw ih
          have hdS : 0 ≤ d + S := by have := int_add_le_add hd hS0; rw [int_add_zero] at this; exact this
          have ht1 := int_mul_nonneg hdS h1
          have ht2 := int_mul_nonneg hd (int_sq_nonneg (S * m - B))
          have := int_add_le_add ht1 ht2; rw [int_add_zero] at this; exact this
        change Int.NonNeg ((d + S) * (d * (m * m) + Q) - (d * m + B) * (d * m + B))
        cases int_lt_or_ge ((d + S) * (d * (m * m) + Q)) ((d * m + B) * (d * m + B)) with
        | inr hok => exact hok
        | inl hbad =>
          have hneg_diff : 0 < (d * m + B) * (d * m + B) - (d + S) * (d * (m * m) + Q) :=
            int_sub_pos_of_lt hbad
          have hSneg : 0 < S * ((d * m + B) * (d * m + B) - (d + S) * (d * (m * m) + Q)) :=
            int_mul_pos hSpos hneg_diff
          have hflip : S * ((d * m + B) * (d * m + B) - (d + S) * (d * (m * m) + Q)) =
              -(S * ((d + S) * (d * (m * m) + Q) - (d * m + B) * (d * m + B))) :=
            mpoly_eq (fun | 0 => S | 1 => (d * m + B) * (d * m + B) | _ => (d + S) * (d * (m * m) + Q))
              (.mul (.var 0) (.sub (.var 1) (.var 2)))
              (.neg (.mul (.var 0) (.sub (.var 2) (.var 1)))) rfl
          rw [hflip, hkey] at hSneg
          have hneg_le : -((d + S) * (S * Q - B * B) + d * ((S * m - B) * (S * m - B))) ≤ 0 := by
            change Int.NonNeg ((0 : Int) - -((d + S) * (S * Q - B * B) + d * ((S * m - B) * (S * m - B))))
            rw [int_sub_eq_add_neg, int_neg_neg, int_zero_add]
            exact int_raw_of_nonneg hrhs_nn
          exact False.elim (int_not_lt_self 0 (int_lt_le_trans hSneg hneg_le))

def r27CubeCells : List (Int × Int) := [(72, 8), (216, -4), (288, 2), (144, -1)]

/-- **Headline Theorem 4 (`r27cube_80cell_schur_exact_lean`, `Xinghan-Project/arithmetic/r27shape.md`)**:
Directly instantiates the 4-layer, 80-cell (720-row) `r27cube` inside the Lean 4.36.0 kernel
(`y_s` scaled by `16` to `[8, -4, 2, -1]`), proving `sumD = 720`, `sumDM = 144 (= 9*16)`,
`sumDM2 = 9360 (= 585*16)`, applying `n_cell_weighted_cauchy_schwarz` directly, and certifying
exact optimum `144/65 > 2` (`65 * 144² = 144 * 9360 ∧ 2 * 9360 < 144 * 144`). -/
theorem r27cube_80cell_schur_exact_lean :
    sumD r27CubeCells = 720 ∧
    sumDM r27CubeCells = 144 ∧
    sumDM2 r27CubeCells = 9360 ∧
    (sumDM r27CubeCells) * (sumDM r27CubeCells) ≤ (sumD r27CubeCells) * (sumDM2 r27CubeCells) ∧
    (65 : Int) * (sumDM r27CubeCells * sumDM r27CubeCells) = 144 * sumDM2 r27CubeCells ∧
    (2 : Int) * sumDM2 r27CubeCells < sumDM r27CubeCells * sumDM r27CubeCells := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, Int.NonNeg.mk 2015⟩
  apply n_cell_weighted_cauchy_schwarz r27CubeCells
  intro c hc
  cases hc with
  | head _ => exact Int.NonNeg.mk 72
  | tail _ h1 =>
    cases h1 with
    | head _ => exact Int.NonNeg.mk 216
    | tail _ h2 =>
      cases h2 with
      | head _ => exact Int.NonNeg.mk 288
      | tail _ h3 =>
        cases h3 with
        | head _ => exact Int.NonNeg.mk 144
        | tail _ h4 => nomatch h4

/-! ## 3. General `d`-Dim, `m`-Vertex Barycentric Hyperplane Exclusion (Theorem 5) -/

def dotZ : List Int → List Int → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, x :: xs => a * x + dotZ as xs

def scaleVecZ (s : Int) : List Int → List Int
  | [] => []
  | x :: xs => s * x :: scaleVecZ s xs

def addVecZ : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addVecZ xs ys
  | [], ys => ys
  | xs, [] => xs

def sumVertW : List (Int × List Int × Int) → Int
  | [] => 0
  | (w, _, _) :: rest => w + sumVertW rest

def sumVertWH : List (Int × List Int × Int) → Int
  | [] => 0
  | (w, _, h) :: rest => w * h + sumVertWH rest

def sumVertWX : List (Int × List Int × Int) → List Int
  | [] => []
  | (w, x, _) :: rest => addVecZ (scaleVecZ w x) (sumVertWX rest)

private theorem dotZ_scale_right (a : List Int) (s : Int) :
    ∀ x : List Int, dotZ a (scaleVecZ s x) = s * dotZ a x := by
  induction a with
  | nil => intro x; cases x <;> (change 0 = s * 0; rw [int_mul_zero])
  | cons ai as ih =>
    intro x; cases x with
    | nil => change 0 = s * 0; rw [int_mul_zero]
    | cons xi xs =>
      change ai * (s * xi) + dotZ as (scaleVecZ s xs) = s * (ai * xi + dotZ as xs)
      rw [ih xs, int_mul_add, ← int_mul_assoc ai s xi, int_mul_comm ai s, int_mul_assoc]

private theorem dotZ_add_right : ∀ (a x y : List Int),
    x.length = a.length → y.length = a.length →
    dotZ a (addVecZ x y) = dotZ a x + dotZ a y
  | [], [], [], _, _ => rfl
  | ai :: as, xi :: xs, yi :: ys, hx, hy => by
    change ai * (xi + yi) + dotZ as (addVecZ xs ys) = (ai * xi + dotZ as xs) + (ai * yi + dotZ as ys)
    rw [int_mul_add, dotZ_add_right as xs ys (Nat.succ.inj hx) (Nat.succ.inj hy)]
    exact mpoly_eq (fun | 0 => ai * xi | 1 => ai * yi | 2 => dotZ as xs | _ => dotZ as ys)
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  | [], _ :: _, _, hx, _ => nomatch hx
  | [], _, _ :: _, _, hy => nomatch hy
  | _ :: _, [], _, hx, _ => nomatch hx
  | _ :: _, _, [], _, hy => nomatch hy

private theorem length_scaleVecZ (s : Int) : ∀ x : List Int, (scaleVecZ s x).length = x.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_scaleVecZ s xs)

private theorem length_addVecZ : ∀ (x y : List Int) (d : Nat),
    x.length = d → y.length = d → (addVecZ x y).length = d
  | [], [], 0, _, _ => rfl
  | _ :: xs, _ :: ys, d + 1, hx, hy => congrArg Nat.succ (length_addVecZ xs ys d (Nat.succ.inj hx) (Nat.succ.inj hy))
  | [], _ :: _, _, hx, hy => by rw [← hx] at hy; exact nomatch hy
  | _ :: _, [], _, hx, hy => by rw [← hy] at hx; exact nomatch hx
  | [], [], _ + 1, hx, _ => nomatch hx
  | _ :: _, _ :: _, 0, hx, _ => nomatch hx

private theorem length_sumVertWX (d : Nat) : ∀ vs : List (Int × List Int × Int),
    (∀ v, v ∈ vs → v.2.1.length = d) → (sumVertWX vs).length = d ∨ vs = []
  | [], _ => Or.inr rfl
  | (w, x, h) :: rest, hlen => by
    have hx : x.length = d := hlen (w, x, h) (.head _)
    cases length_sumVertWX d rest (fun v hv => hlen v (.tail _ hv)) with
    | inl hrl =>
      exact Or.inl (length_addVecZ _ _ d ((length_scaleVecZ w x).trans hx) hrl)
    | inr hnil =>
      rw [hnil]
      refine Or.inl ?_
      change (addVecZ (scaleVecZ w x) []).length = d
      have hadd : addVecZ (scaleVecZ w x) [] = scaleVecZ w x := by cases scaleVecZ w x <;> rfl
      rw [hadd]; exact (length_scaleVecZ w x).trans hx

private theorem barycentric_majorant_sum (a : List Int) (c : Int) :
    ∀ (vs : List (Int × List Int × Int)),
      (∀ v, v ∈ vs → 0 ≤ v.1) →
      (∀ v, v ∈ vs → v.2.1.length = a.length) →
      (∀ v, v ∈ vs → v.2.2 ≤ dotZ a v.2.1 + c) →
      sumVertWH vs ≤ dotZ a (sumVertWX vs) + sumVertW vs * c
  | [], _, _, _ => by
    dsimp only [sumVertWH, sumVertWX, sumVertW]
    have hdot0 : dotZ a [] = 0 := by cases a <;> rfl
    rw [hdot0, int_zero_mul, int_zero_add]; exact int_le_refl 0
  | (w, x, h) :: rest, hnn, hlen, hmaj => by
    have hw : 0 ≤ w := hnn (w, x, h) (.head _)
    have hx : x.length = a.length := hlen (w, x, h) (.head _)
    have hhead : w * h ≤ w * (dotZ a x + c) := int_mul_le_mul_of_nonneg_left hw (hmaj (w, x, h) (.head _))
    have hih := barycentric_majorant_sum a c rest
      (fun v hv => hnn v (.tail _ hv))
      (fun v hv => hlen v (.tail _ hv))
      (fun v hv => hmaj v (.tail _ hv))
    have hsum := int_add_le_add hhead hih
    have hdot_add : dotZ a (addVecZ (scaleVecZ w x) (sumVertWX rest)) =
        w * dotZ a x + dotZ a (sumVertWX rest) := by
      cases length_sumVertWX a.length rest (fun v hv => hlen v (.tail _ hv)) with
      | inl hrl =>
        rw [dotZ_add_right a _ _ ((length_scaleVecZ w x).trans hx) hrl, dotZ_scale_right]
      | inr hnil =>
        rw [hnil]
        dsimp only [sumVertWX]
        have hadd_nil : addVecZ (scaleVecZ w x) [] = scaleVecZ w x := by cases scaleVecZ w x <;> rfl
        have hdot0 : dotZ a [] = 0 := by cases a <;> rfl
        rw [hadd_nil, dotZ_scale_right, hdot0, int_add_zero]
    change w * h + sumVertWH rest ≤ dotZ a (addVecZ (scaleVecZ w x) (sumVertWX rest)) + (w + sumVertW rest) * c
    rw [hdot_add]
    have hrhs : w * (dotZ a x + c) + (dotZ a (sumVertWX rest) + sumVertW rest * c) =
        (w * dotZ a x + dotZ a (sumVertWX rest)) + (w + sumVertW rest) * c :=
      mpoly_eq (fun | 0 => w | 1 => dotZ a x | 2 => c | 3 => dotZ a (sumVertWX rest) | _ => sumVertW rest)
        (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.add (.var 3) (.mul (.var 4) (.var 2))))
        (.add (.add (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.add (.var 0) (.var 4)) (.var 2))) rfl
    rw [hrhs] at hsum; exact hsum

/-- **Headline Theorem 5 (`d_dim_barycentric_hyperplane_exclusion`)**:
General **`d`-dimensional, `m`-vertex** barycentric polytope supporting-hyperplane exclusion:
for ANY dimension `a.length`, ANY non-empty vertex list `verts`, ANY `p : List Int` with
`W • p = ∑ w_i • v_i` (`w_i ≥ 0`, `W > 0`), and `W * hp < ∑ w_i * h_i`, EVERY `Int`
supporting hyperplane `⟨a, x⟩ + c` majorizing all vertices strictly excludes `p`! -/
theorem d_dim_barycentric_hyperplane_exclusion
    (verts : List (Int × List Int × Int)) (a p : List Int) (c hp : Int)
    (hnn : ∀ v, v ∈ verts → 0 ≤ v.1)
    (hlen : ∀ v, v ∈ verts → v.2.1.length = a.length)
    (hW : 0 < sumVertW verts)
    (hbary : scaleVecZ (sumVertW verts) p = sumVertWX verts)
    (hoccluded : sumVertW verts * hp < sumVertWH verts)
    (hmaj : ∀ v, v ∈ verts → v.2.2 ≤ dotZ a v.2.1 + c) :
    hp < dotZ a p + c := by
  have hsum := barycentric_majorant_sum a c verts hnn hlen hmaj
  rw [← hbary, dotZ_scale_right, ← int_mul_add] at hsum
  exact int_lt_of_mul_lt_mul_pos hW (int_lt_le_trans hoccluded hsum)

/-! ## 4. Full Discrete Abel Summation & All-Order `k ≥ 3` Spectral Dichotomy (Theorems 6–8) -/
/-! Ported cleanly from untouched `finite-simple-group-obstruction-forcing/lean/SpectralSieveAndSingleCrossing.lean`. -/

def wPow (k : Nat) (t : Int) : Int :=
  intPow (t + 1) k - 2 * intPow t k + intPow (t - 1) k

def WPow (k : Nat) : Nat → Int
  | 0 => 2
  | n + 1 => wPow k ((n : Int) + 1)

theorem wPow_step_ring_id (k : Nat) (t : Int) :
    wPow (k + 1) (t + 1) - wPow (k + 1) t =
    (t - 1) * (wPow k (t + 1) - wPow k t) + 3 * wPow k (t + 1) := by
  unfold wPow
  have hp2 : (t + 1) + 1 = t + 2 := mpoly_eq (fun _ => t) (.add (.add (.var 0) (.const 1)) (.const 1)) (.add (.var 0) (.const 2)) rfl
  have hm1 : (t + 1) - 1 = t := mpoly_eq (fun _ => t) (.sub (.add (.var 0) (.const 1)) (.const 1)) (.var 0) rfl
  rw [hp2, hm1, int_pow_succ (t + 2) k, int_pow_succ (t + 1) k, int_pow_succ t k, int_pow_succ (t - 1) k]
  exact mpoly_eq (fun | 0 => t | 1 => intPow (t + 2) k | 2 => intPow (t + 1) k | 3 => intPow t k | _ => intPow (t - 1) k)
    (.sub (.add (.sub (.mul (.var 1) (.add (.var 0) (.const 2))) (.mul (.const 2) (.mul (.var 2) (.add (.var 0) (.const 1))))) (.mul (.var 3) (.var 0)))
          (.add (.sub (.mul (.var 2) (.add (.var 0) (.const 1))) (.mul (.const 2) (.mul (.var 3) (.var 0)))) (.mul (.var 4) (.sub (.var 0) (.const 1)))))
    (.add (.mul (.sub (.var 0) (.const 1))
                (.sub (.add (.sub (.var 1) (.mul (.const 2) (.var 2))) (.var 3))
                      (.add (.sub (.var 2) (.mul (.const 2) (.var 3))) (.var 4))))
          (.mul (.const 3) (.add (.sub (.var 1) (.mul (.const 2) (.var 2))) (.var 3)))) rfl

private theorem WPow_two_const (t : Nat) : WPow 2 t = 2 := by
  cases t with
  | zero => rfl
  | succ n =>
    dsimp only [WPow, wPow, intPow]
    exact mpoly_eq (fun _ => (n : Int) + 1)
      (.add (.sub (.mul (.mul (.const 1) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))
                  (.mul (.const 2) (.mul (.mul (.const 1) (.var 0)) (.var 0))))
            (.mul (.mul (.const 1) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))))
      (.const 2) rfl

private theorem wPow_three_eq (t : Int) : wPow 3 t = 6 * t := by
  dsimp only [wPow, intPow]
  exact mpoly_eq (fun _ => t)
    (.add (.sub (.mul (.mul (.mul (.const 1) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))
                (.mul (.const 2) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0))))
          (.mul (.mul (.mul (.const 1) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))))
    (.mul (.const 6) (.var 0)) rfl

private theorem wPow_one_step (m : Nat) : wPow (m + 2) 1 = 2 * wPow (m + 1) 1 + 2 := by
  unfold wPow
  have h1p1 : (1 : Int) + 1 = 2 := rfl
  have h1m1 : (1 : Int) - 1 = 0 := rfl
  rw [h1p1, h1m1, int_zero_pow_succ (m + 1), int_zero_pow_succ m, int_one_pow (m + 2), int_one_pow (m + 1), int_pow_succ 2 (m + 1)]
  exact mpoly_eq (fun _ => intPow 2 (m + 1))
    (.add (.sub (.mul (.var 0) (.const 2)) (.mul (.const 2) (.const 1))) (.const 0))
    (.add (.mul (.const 2) (.add (.sub (.var 0) (.mul (.const 2) (.const 1))) (.const 0))) (.const 2)) rfl

private theorem nat_cast_succ_add_one (n : Nat) : (((n + 1 : Nat) : Int) + 1) = (n : Int) + 2 :=
  mpoly_eq (fun _ => (n : Int)) (.add (.add (.var 0) (.const 1)) (.const 1)) (.add (.var 0) (.const 2)) rfl

private theorem wPow_pos_and_step_pos_shift : ∀ (m n : Nat),
    2 < wPow (m + 3) ((n : Int) + 1) ∧
    wPow (m + 3) ((n : Int) + 1) < wPow (m + 3) ((n : Int) + 2)
  | 0, n => by
    rw [wPow_three_eq ((n : Int) + 1), wPow_three_eq ((n : Int) + 2)]
    constructor
    · apply int_lt_of_sub_pos
      have heq : 6 * ((n : Int) + 1) - 2 = 6 * (n : Int) + 4 :=
        mpoly_eq (fun _ => (n : Int)) (.sub (.mul (.const 6) (.add (.var 0) (.const 1))) (.const 2)) (.add (.mul (.const 6) (.var 0)) (.const 4)) rfl
      rw [heq]; change Int.NonNeg ((6 * (n : Int) + 4) - 1)
      have heq2 : (6 * (n : Int) + 4) - 1 = ((6 * n + 3 : Nat) : Int) :=
        mpoly_eq (fun _ => (n : Int)) (.sub (.add (.mul (.const 6) (.var 0)) (.const 4)) (.const 1)) (.add (.mul (.const 6) (.var 0)) (.const 3)) rfl
      rw [heq2]; exact Int.NonNeg.mk (6 * n + 3)
    · apply int_lt_of_sub_pos
      have heq : 6 * ((n : Int) + 2) - 6 * ((n : Int) + 1) = 6 :=
        mpoly_eq (fun _ => (n : Int)) (.sub (.mul (.const 6) (.add (.var 0) (.const 2))) (.mul (.const 6) (.add (.var 0) (.const 1)))) (.const 6) rfl
      rw [heq]; exact Int.NonNeg.mk 5
  | j + 1, n => by
    have h_one : 2 < wPow (j + 4) 1 := by
      rw [wPow_one_step (j + 2)]
      have h0 : 2 < wPow (j + 3) 1 := (wPow_pos_and_step_pos_shift j 0).1
      apply int_lt_of_sub_pos
      have heq : (2 * wPow (j + 3) 1 + 2) - 2 = 2 * (wPow (j + 3) 1 - 2) + 4 :=
        mpoly_eq (fun _ => wPow (j + 3) 1) (.sub (.add (.mul (.const 2) (.var 0)) (.const 2)) (.const 2))
          (.add (.mul (.const 2) (.sub (.var 0) (.const 2))) (.const 4)) rfl
      rw [heq]
      have hd0 : (0 : Int) ≤ wPow (j + 3) 1 - 2 := int_le_trans (int_nonneg_ofNat 1) (int_sub_pos_of_lt h0)
      have hsum := int_add_le_add (int_mul_nonneg (int_nonneg_ofNat 2) hd0) (int_le_refl 4)
      exact int_le_trans (Int.NonNeg.mk 3) hsum
    have h_step : ∀ r : Nat, wPow (j + 4) ((r : Int) + 1) < wPow (j + 4) ((r : Int) + 2) := by
      intro r
      have hid := wPow_step_ring_id (j + 3) ((r : Int) + 1)
      have hr2 : ((r : Int) + 1) + 1 = (r : Int) + 2 := mpoly_eq (fun _ => (r : Int)) (.add (.add (.var 0) (.const 1)) (.const 1)) (.add (.var 0) (.const 2)) rfl
      have hr0 : ((r : Int) + 1) - 1 = (r : Int) := mpoly_eq (fun _ => (r : Int)) (.sub (.add (.var 0) (.const 1)) (.const 1)) (.var 0) rfl
      rw [hr2, hr0] at hid
      have hp1 := (wPow_pos_and_step_pos_shift j r).2
      have hp2 := (wPow_pos_and_step_pos_shift j (r + 1)).1
      rw [nat_cast_succ_add_one r] at hp2
      apply int_lt_of_sub_pos; rw [hid]
      have hprod := int_mul_nonneg (int_nonneg_ofNat r) (int_le_of_lt (int_sub_pos_of_lt hp1))
      have h3w : (1 : Int) ≤ 3 * wPow (j + 3) ((r : Int) + 2) :=
        int_le_trans (Int.NonNeg.mk 8) (int_mul_le_mul_of_nonneg_left (int_nonneg_ofNat 3) hp2)
      have htot := int_add_le_add hprod h3w
      rw [int_zero_add] at htot; exact htot
    have h_gt2 : ∀ r : Nat, 2 < wPow (j + 4) ((r : Int) + 1) := by
      intro r; induction r with
      | zero => exact h_one
      | succ s ihs => rw [nat_cast_succ_add_one s]; exact int_lt_trans ihs (h_step s)
    exact ⟨h_gt2 n, h_step n⟩

private theorem WPow_step_lt (k t : Nat) (hk : 3 ≤ k) : WPow k t < WPow k (t + 1) := by
  have hk_decomp : k = (k - 3) + 3 := (nat_sub_add_cancel hk).symm
  rw [hk_decomp]
  cases t with
  | zero => exact (wPow_pos_and_step_pos_shift (k - 3) 0).1
  | succ n =>
    dsimp only [WPow]; rw [nat_cast_succ_add_one n]
    exact (wPow_pos_and_step_pos_shift (k - 3) n).2

private theorem WPow_add_succ_lt (k a : Nat) (hk : 3 ≤ k) :
    ∀ d : Nat, WPow k a < WPow k (a + (d + 1))
  | 0 => WPow_step_lt k a hk
  | d + 1 => by
    have hassoc : a + ((d + 1) + 1) = (a + (d + 1)) + 1 := (nat_add_assoc a (d + 1) 1).symm
    rw [hassoc]; exact int_lt_trans (WPow_add_succ_lt k a hk d) (WPow_step_lt k (a + (d + 1)) hk)

/-- **Headline Theorem 6 (`WPow_strict_mono_all_k_ge_3`)**:
For **every** integer exponent `k ≥ 3`, the boundary-adjusted Abel weight
`WPow k 0 = 2 < WPow k 1 < WPow k 2 < ...` is strictly increasing on ALL of `Nat`! -/
theorem WPow_strict_mono_all_k_ge_3 (k : Nat) (hk : 3 ≤ k) {a b : Nat} (hab : a < b) :
    WPow k a < WPow k b := by
  have h1 := WPow_add_succ_lt k a hk (b - (a + 1))
  have hb : a + ((b - (a + 1)) + 1) = b := by
    rw [nat_add_comm (b - (a + 1)) 1, ← nat_add_assoc a 1 (b - (a + 1)),
        nat_add_comm (a + 1) (b - (a + 1)), nat_sub_add_cancel hab]
  rw [hb] at h1; exact h1

def posSub (d t : Nat) : Int :=
  match Nat.ble d t with
  | true => 0
  | false => (d : Int) - (t : Int)

def termMu (d : Nat) : Nat → Int
  | 0 => posSub d 0
  | n + 1 => 2 * posSub d (n + 1)

def listTail : List Nat → Nat → Int
  | [], _ => 0
  | d :: rest, t => posSub d t + listTail rest t

def listMu (xs : List Nat) : Nat → Int
  | 0 => listTail xs 0
  | n + 1 => 2 * listTail xs (n + 1)

def sumPowList : List Nat → Nat → Int
  | [], _ => 0
  | d :: rest, k => intPow (d : Int) k + sumPowList rest k

def kernelK (T U : List Nat) (t : Nat) : Int := listTail T t - listTail U t

def muWeight (T U : List Nat) : Nat → Int
  | 0 => kernelK T U 0
  | n + 1 => 2 * kernelK T U (n + 1)

def rangeSum (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | m + 1 => rangeSum f m + f (m + 1)

private theorem rangeSum_zero : ∀ M : Nat, rangeSum (fun _ => 0) M = 0
  | 0 => rfl
  | m + 1 => by dsimp only [rangeSum]; rw [rangeSum_zero m]; rfl

private theorem rangeSum_congr {f g : Nat → Int} :
    ∀ (M : Nat), (∀ t, t ≤ M → f t = g t) → rangeSum f M = rangeSum g M
  | 0, h => h 0 (Nat.le_refl 0)
  | m + 1, h => by
    dsimp only [rangeSum]
    rw [rangeSum_congr m (fun t ht => h t (Nat.le_trans ht (Nat.le_succ m))), h (m + 1) (Nat.le_refl _)]

private theorem rangeSum_add (f g : Nat → Int) :
    ∀ M : Nat, rangeSum (fun t => f t + g t) M = rangeSum f M + rangeSum g M
  | 0 => rfl
  | m + 1 => by
    dsimp only [rangeSum]; rw [rangeSum_add f g m]
    exact mpoly_eq (fun | 0 => rangeSum f m | 1 => rangeSum g m | 2 => f (m + 1) | _ => g (m + 1))
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem rangeSum_sub (f g : Nat → Int) :
    ∀ M : Nat, rangeSum (fun t => f t - g t) M = rangeSum f M - rangeSum g M
  | 0 => rfl
  | m + 1 => by
    dsimp only [rangeSum]; rw [rangeSum_sub f g m]
    exact mpoly_eq (fun | 0 => rangeSum f m | 1 => rangeSum g m | 2 => f (m + 1) | _ => g (m + 1))
      (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
      (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem rangeSum_const_mul (c : Int) (f : Nat → Int) :
    ∀ M : Nat, rangeSum (fun t => c * f t) M = c * rangeSum f M
  | 0 => rfl
  | m + 1 => by dsimp only [rangeSum]; rw [rangeSum_const_mul c f m, int_mul_add]

def wPrefixSum (k : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => wPrefixSum k n + wPow k ((n : Int) + 1)

private theorem wPrefixSum_closed (k : Nat) (hk : 1 ≤ k) :
    ∀ d : Nat, wPrefixSum k d = intPow ((d : Int) + 1) k - intPow (d : Int) k - 1
  | 0 => by
    dsimp only [wPrefixSum]
    change (0 : Int) = intPow 1 k - intPow 0 k - 1
    rw [int_one_pow k, int_zero_pow_pos hk]; rfl
  | n + 1 => by
    dsimp only [wPrefixSum, wPow]; rw [wPrefixSum_closed k hk n]
    have hc1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
    have hc0 : ((n : Int) + 1) - 1 = (n : Int) := mpoly_eq (fun _ => (n : Int)) (.sub (.add (.var 0) (.const 1)) (.const 1)) (.var 0) rfl
    rw [hc1, hc0]
    exact mpoly_eq (fun | 0 => intPow (n : Int) k | 1 => intPow ((n : Int) + 1) k | _ => intPow (((n : Int) + 1) + 1) k)
      (.add (.sub (.sub (.var 1) (.var 0)) (.const 1)) (.add (.sub (.var 2) (.mul (.const 2) (.var 1))) (.var 0)))
      (.sub (.sub (.var 2) (.var 1)) (.const 1)) rfl

def stepIndicator (n : Nat) : Nat → Int
  | 0 => 1
  | r + 1 => match Nat.ble (r + 1) n with | true => 2 | false => 0

private theorem ble_step_cases : ∀ (n r : Nat),
    (Nat.ble (r + 1) n = false ∧ Nat.ble n r = true ∧ Nat.ble n (r + 1) = true) ∨
    (Nat.ble (r + 1) n = true ∧ Nat.ble n r = false ∧ Nat.ble n (r + 1) = true ∧ n = r + 1) ∨
    (Nat.ble (r + 1) n = true ∧ Nat.ble n r = false ∧ Nat.ble n (r + 1) = false)
  | 0, _ => Or.inl ⟨rfl, rfl, rfl⟩
  | 1, 0 => Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  | _ + 2, 0 => Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  | n + 1, r + 1 =>
    match ble_step_cases n r with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl ⟨h1, h2, h3, heq⟩) => Or.inr (Or.inl ⟨h1, h2, h3, congrArg Nat.succ heq⟩)
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

private theorem termMu_diff (n t : Nat) : termMu (n + 1) t - termMu n t = stepIndicator n t := by
  cases t with
  | zero =>
    cases n with
    | zero => rfl
    | succ m =>
      dsimp only [termMu, stepIndicator, posSub, Nat.ble]
      exact mpoly_eq (fun _ => (m : Int)) (.sub (.sub (.add (.var 0) (.const 2)) (.const 0)) (.sub (.add (.var 0) (.const 1)) (.const 0))) (.const 1) rfl
  | succ r =>
    dsimp only [termMu, stepIndicator, posSub]
    have hble : Nat.ble (n + 1) (r + 1) = Nat.ble n r := rfl
    rw [hble]
    rcases ble_step_cases n r with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, heq⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2, h3]; rfl
    · rw [h1, h2, h3, heq]
      exact mpoly_eq (fun _ => (r : Int))
        (.sub (.mul (.const 2) (.sub (.add (.var 0) (.const 2)) (.add (.var 0) (.const 1)))) (.mul (.const 2) (.const 0)))
        (.const 2) rfl
    · rw [h1, h2, h3]
      exact mpoly_eq (fun | 0 => (n : Int) | _ => (r : Int))
        (.sub (.mul (.const 2) (.sub (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))))
              (.mul (.const 2) (.sub (.var 0) (.add (.var 1) (.const 1)))))
        (.const 2) rfl

private theorem ble_succ_cases : ∀ (s n : Nat),
    (Nat.ble (s + 1) n = true ∧ Nat.ble s n = true) ∨
    (Nat.ble (s + 1) n = false ∧ Nat.ble s n = true ∧ s = n) ∨
    (Nat.ble (s + 1) n = false ∧ Nat.ble s n = false)
  | 0, 0 => Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | 0, _ + 1 => Or.inl ⟨rfl, rfl⟩
  | _ + 1, 0 => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | s + 1, n + 1 =>
    match ble_succ_cases s n with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl ⟨h1, h2, heq⟩) => Or.inr (Or.inl ⟨h1, h2, congrArg Nat.succ heq⟩)
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

private theorem stepIndicator_weighted_sum (k n : Nat) :
    ∀ r : Nat, rangeSum (fun t => WPow k t * stepIndicator n t) r =
      match Nat.ble r n with
      | true => 2 + 2 * wPrefixSum k r
      | false => 2 + 2 * wPrefixSum k n
  | 0 => by cases n <;> rfl
  | s + 1 => by
    dsimp only [rangeSum]; rw [stepIndicator_weighted_sum k n s]; dsimp only [stepIndicator, WPow, wPrefixSum]
    rcases ble_succ_cases s n with ⟨h1, h2⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact mpoly_eq (fun | 0 => wPrefixSum k s | _ => wPow k ((s : Int) + 1))
        (.add (.add (.const 2) (.mul (.const 2) (.var 0))) (.mul (.var 1) (.const 2)))
        (.add (.const 2) (.mul (.const 2) (.add (.var 0) (.var 1)))) rfl
    · rw [h1, h2, heq, int_mul_zero, int_add_zero]
    · rw [h1, h2, int_mul_zero, int_add_zero]

private theorem ble_of_le_self_or_gt {n M : Nat} (h : n ≤ M) :
    (Nat.ble M n = true ∧ M = n) ∨ Nat.ble M n = false := by
  revert M; induction n with
  | zero => intro M _; cases M with | zero => exact Or.inl ⟨rfl, rfl⟩ | succ _ => exact Or.inr rfl
  | succ k ih =>
    intro M hle; cases M with
    | zero => exact False.elim (nat_not_lt_zero k hle)
    | succ m =>
      rcases ih (Nat.le_of_succ_le_succ hle) with ⟨hb, heq⟩ | hb
      · exact Or.inl ⟨hb, congrArg Nat.succ heq⟩
      · exact Or.inr hb

private theorem single_term_abel_identity (k : Nat) (hk : 1 ≤ k) :
    ∀ (d M : Nat), d ≤ M + 1 →
      rangeSum (fun t => WPow k t * termMu d t) M = 2 * intPow (d : Int) k
  | 0, M, _ => by
    have hz : rangeSum (fun t => WPow k t * termMu 0 t) M = rangeSum (fun _ => 0) M := by
      apply rangeSum_congr; intro t _
      cases t with
      | zero => dsimp only [termMu, posSub, Nat.ble]; exact int_mul_zero _
      | succ _ => dsimp only [termMu, posSub, Nat.ble]; change WPow k _ * (2 * 0) = 0; rw [int_mul_zero, int_mul_zero]
    rw [hz, rangeSum_zero]; change (0 : Int) = 2 * intPow 0 k; rw [int_zero_pow_pos hk, int_mul_zero]
  | n + 1, M, hle => by
    have hnM : n ≤ M := Nat.le_of_succ_le_succ hle
    have hprev := single_term_abel_identity k hk n M (Nat.le_trans hnM (Nat.le_succ M))
    have hdiff : rangeSum (fun t => WPow k t * termMu (n + 1) t) M - rangeSum (fun t => WPow k t * termMu n t) M =
        rangeSum (fun t => WPow k t * stepIndicator n t) M := by
      rw [← rangeSum_sub]; apply rangeSum_congr; intro t _; rw [← int_mul_sub, termMu_diff]
    have hrec : rangeSum (fun t => WPow k t * termMu (n + 1) t) M =
        (rangeSum (fun t => WPow k t * termMu (n + 1) t) M - rangeSum (fun t => WPow k t * termMu n t) M) +
        rangeSum (fun t => WPow k t * termMu n t) M :=
      (mpoly_eq
        (fun | 0 => rangeSum (fun t => WPow k t * termMu (n + 1) t) M | _ => rangeSum (fun t => WPow k t * termMu n t) M)
        (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl).symm
    rw [hrec, hdiff, stepIndicator_weighted_sum k n M, hprev]
    have hc : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
    rcases ble_of_le_self_or_gt hnM with ⟨hb, heqM⟩ | hb
    · rw [hb, heqM, wPrefixSum_closed k hk n, hc]
      exact mpoly_eq (fun | 0 => intPow (n : Int) k | _ => intPow ((n : Int) + 1) k)
        (.add (.add (.const 2) (.mul (.const 2) (.sub (.sub (.var 1) (.var 0)) (.const 1)))) (.mul (.const 2) (.var 0)))
        (.mul (.const 2) (.var 1)) rfl
    · rw [hb, wPrefixSum_closed k hk n, hc]
      exact mpoly_eq (fun | 0 => intPow (n : Int) k | _ => intPow ((n : Int) + 1) k)
        (.add (.add (.const 2) (.mul (.const 2) (.sub (.sub (.var 1) (.var 0)) (.const 1)))) (.mul (.const 2) (.var 0)))
        (.mul (.const 2) (.var 1)) rfl

private theorem listMu_cons (d : Nat) (rest : List Nat) :
    ∀ t : Nat, listMu (d :: rest) t = termMu d t + listMu rest t
  | 0 => rfl
  | _ + 1 => by dsimp only [listMu, listTail, termMu]; rw [int_mul_add]

private theorem list_abel_identity (k : Nat) (hk : 1 ≤ k) :
    ∀ (xs : List Nat) (M : Nat), (∀ d, d ∈ xs → d ≤ M + 1) →
      rangeSum (fun t => WPow k t * listMu xs t) M = 2 * sumPowList xs k
  | [], M, _ => by
    have hz : rangeSum (fun t => WPow k t * listMu [] t) M = rangeSum (fun _ => 0) M := by
      apply rangeSum_congr; intro t _
      cases t with | zero => exact int_mul_zero _ | succ _ => exact int_mul_zero _
    rw [hz, rangeSum_zero]; rfl
  | d :: rest, M, hbound => by
    dsimp only [sumPowList]
    have hsplit : rangeSum (fun t => WPow k t * listMu (d :: rest) t) M =
        rangeSum (fun t => WPow k t * termMu d t) M + rangeSum (fun t => WPow k t * listMu rest t) M := by
      rw [← rangeSum_add]; apply rangeSum_congr; intro t _; rw [listMu_cons, int_mul_add]
    rw [hsplit, single_term_abel_identity k hk d M (hbound d (.head _)),
        list_abel_identity k hk rest M (fun x hx => hbound x (.tail _ hx)), ← int_mul_add]

private theorem muWeight_eq_sub (T U : List Nat) : ∀ t : Nat, muWeight T U t = listMu T t - listMu U t
  | 0 => rfl
  | _ + 1 => by dsimp only [muWeight, kernelK, listMu]; rw [int_mul_sub]

/-- **Headline Theorem 7 (`two_mul_diff_eq_abel_all_k`)**:
Master pure-`Int` second-order discrete Abel summation identity:
`2 * (∑_{d ∈ T} d^k - ∑_{d ∈ U} d^k) = ∑_{t=0}^M WPow k t * muWeight T U t`
for **every** `k ≥ 1` and lists `T, U` bounded by `M + 1`! -/
theorem two_mul_diff_eq_abel_all_k (k : Nat) (hk : 1 ≤ k) (T U : List Nat) (M : Nat)
    (hT : ∀ d, d ∈ T → d ≤ M + 1) (hU : ∀ d, d ∈ U → d ≤ M + 1) :
    2 * (sumPowList T k - sumPowList U k) =
    rangeSum (fun t => WPow k t * muWeight T U t) M := by
  have hsub : rangeSum (fun t => WPow k t * muWeight T U t) M =
      rangeSum (fun t => WPow k t * listMu T t) M - rangeSum (fun t => WPow k t * listMu U t) M := by
    rw [← rangeSum_sub]; apply rangeSum_congr; intro t _; rw [muWeight_eq_sub, int_mul_sub]
  rw [hsub, list_abel_identity k hk T M hT, list_abel_identity k hk U M hU, ← int_mul_sub]

private theorem plancherel_implies_mu_sum_zero (T U : List Nat) (M : Nat)
    (hT : ∀ d, d ∈ T → d ≤ M + 1) (hU : ∀ d, d ∈ U → d ≤ M + 1)
    (hplanch : sumPowList T 2 = sumPowList U 2) :
    rangeSum (muWeight T U) M = 0 := by
  have h2 := two_mul_diff_eq_abel_all_k 2 (Nat.succ_le_succ (nat_zero_le 1)) T U M hT hU
  rw [hplanch, int_sub_self, int_mul_zero] at h2
  have hw2 : rangeSum (fun t => WPow 2 t * muWeight T U t) M = 2 * rangeSum (muWeight T U) M := by
    rw [← rangeSum_const_mul]; apply rangeSum_congr; intro t _; rw [WPow_two_const]
  rw [hw2] at h2; exact int_two_mul_cancel h2.symm

private theorem single_crossing_all_k_ge_3
    (T U : List Nat) (M tau t_pos k : Nat) (hk : 3 ≤ k)
    (hT : ∀ d, d ∈ T → d ≤ M + 1) (hU : ∀ d, d ∈ U → d ≤ M + 1)
    (hplanch : sumPowList T 2 = sumPowList U 2)
    (htpos_gt : tau < t_pos) (htpos_le : t_pos ≤ M)
    (h_left : ∀ t : Nat, t ≤ tau → muWeight T U t ≤ 0)
    (h_right : ∀ t : Nat, tau < t → t ≤ M → 0 ≤ muWeight T U t)
    (h_strict : 0 < muWeight T U t_pos) :
    sumPowList U k < sumPowList T k := by
  have h1lek : 1 ≤ k := Nat.le_trans (Nat.succ_le_succ (nat_zero_le 2)) hk
  have habel := two_mul_diff_eq_abel_all_k k h1lek T U M hT hU
  have hzero := plancherel_implies_mu_sum_zero T U M hT hU hplanch
  let g : Nat → Int := fun t => (WPow k t - WPow k tau) * muWeight T U t
  have hshift : rangeSum (fun t => WPow k t * muWeight T U t) M = rangeSum g M := by
    have hsub : rangeSum g M = rangeSum (fun t => WPow k t * muWeight T U t) M - WPow k tau * rangeSum (muWeight T U) M := by
      rw [← rangeSum_const_mul, ← rangeSum_sub]; apply rangeSum_congr; intro t _; dsimp only [g]; rw [int_sub_mul]
    rw [hsub, hzero, int_mul_zero]
    exact (mpoly_eq (fun _ => rangeSum (fun t => WPow k t * muWeight T U t) M) (.sub (.var 0) (.const 0)) (.var 0) rfl).symm
  have hterm_nn : ∀ t : Nat, t ≤ M → 0 ≤ g t := by
    intro t htM
    rcases nat_trichotomy t tau with hlt | heq | hgt
    · have hp := int_mul_nonneg (int_le_of_lt (int_sub_pos_of_lt (WPow_strict_mono_all_k_ge_3 k hk hlt)))
        (int_neg_nonneg_of_nonpos (h_left t (Nat.le_of_lt hlt)))
      have hid : (WPow k tau - WPow k t) * -(muWeight T U t) = g t :=
        mpoly_eq (fun | 0 => WPow k t | 1 => WPow k tau | _ => muWeight T U t)
          (.mul (.sub (.var 1) (.var 0)) (.neg (.var 2))) (.mul (.sub (.var 0) (.var 1)) (.var 2)) rfl
      rw [hid] at hp; exact hp
    · change 0 ≤ (WPow k t - WPow k tau) * muWeight T U t; rw [heq, int_sub_self, int_zero_mul]; exact int_le_refl 0
    · exact int_mul_nonneg (int_le_of_lt (int_sub_pos_of_lt (WPow_strict_mono_all_k_ge_3 k hk hgt))) (h_right t hgt htM)
  have hstar : 0 < g t_pos := int_mul_pos (int_sub_pos_of_lt (WPow_strict_mono_all_k_ge_3 k hk htpos_gt)) h_strict
  have hsum_nn : ∀ m : Nat, m ≤ M → 0 ≤ rangeSum g m := by
    intro m; induction m with
    | zero => intro hm; exact hterm_nn 0 hm
    | succ j ih =>
      intro hm; have h := int_add_le_add (ih (Nat.le_trans (Nat.le_succ j) hm)) (hterm_nn (j + 1) hm)
      rw [int_add_zero] at h; exact h
  have hsum_pos : ∀ m : Nat, m ≤ M → t_pos ≤ m → 0 < rangeSum g m := by
    intro m; induction m with
    | zero => intro _ h0; rw [nat_le_zero_eq h0] at htpos_gt; exact False.elim (nat_not_lt_zero tau htpos_gt)
    | succ j ih =>
      intro hmM htp; dsimp only [rangeSum]
      rcases nat_le_of_le_succ htp with hj | heq
      · have h := int_add_le_add (ih (Nat.le_trans (Nat.le_succ j) hmM) hj) (hterm_nn (j + 1) hmM)
        rw [int_add_zero] at h; exact h
      · rw [← heq]
        have h := int_add_le_add (hsum_nn j (Nat.le_trans (Nat.le_succ j) hmM)) hstar
        rw [int_zero_add] at h; exact h
  rw [hshift] at habel
  have h2pos : 0 < 2 * (sumPowList T k - sumPowList U k) := by rw [habel]; exact hsum_pos M (Nat.le_refl M) htpos_le
  exact int_lt_of_sub_pos (int_pos_of_two_mul_pos h2pos)

private def intEqB : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

private def intNonPosB : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => true

private def intNonNegB : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private def intPosB : Int → Bool
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

private theorem int_eq_of_intEqB : ∀ {x y : Int}, intEqB x y = true → x = y
  | Int.ofNat _, Int.ofNat _, h => congrArg Int.ofNat (nat_eq_of_beq h)
  | Int.negSucc _, Int.negSucc _, h => congrArg Int.negSucc (nat_eq_of_beq h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc _, Int.ofNat _, h => Bool.noConfusion h

private theorem int_le_zero_of_B : ∀ {x : Int}, intNonPosB x = true → x ≤ 0
  | Int.ofNat 0, _ => Int.NonNeg.mk 0
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc n, _ => by
    change Int.NonNeg ((0 : Int) - Int.negSucc n)
    rw [int_sub_eq_add_neg]; change Int.NonNeg (0 + Int.ofNat (n + 1)); rw [int_zero_add]
    exact Int.NonNeg.mk (n + 1)

private theorem int_nonneg_of_B : ∀ {x : Int}, intNonNegB x = true → 0 ≤ x
  | Int.ofNat n, _ => int_nonneg_ofNat n
  | Int.negSucc _, h => Bool.noConfusion h

private theorem int_pos_of_B : ∀ {x : Int}, intPosB x = true → 0 < x
  | Int.ofNat 0, h => Bool.noConfusion h
  | Int.ofNat (n + 1), _ => int_ofNat_succ_pos n
  | Int.negSucc _, h => Bool.noConfusion h

private def checkAllLe (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | m + 1 => checkAllLe p m && p (m + 1)

private theorem checkAllLe_sound (p : Nat → Bool) :
    ∀ {M : Nat}, checkAllLe p M = true → ∀ t : Nat, t ≤ M → p t = true
  | 0, h, t, ht => by rw [nat_le_zero_eq ht]; exact h
  | m + 1, h, t, ht => by
    dsimp only [checkAllLe] at h
    cases hm : checkAllLe p m with
    | false => rw [hm] at h; exact Bool.noConfusion h
    | true =>
      rw [hm] at h; dsimp only [Bool.and] at h
      rcases nat_le_of_le_succ ht with hl | he
      · exact checkAllLe_sound p hm t hl
      · rw [he]; exact h

private def listBoundB (M : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble d (M + 1) && listBoundB M ds

private theorem listBoundB_sound (M : Nat) : ∀ {xs : List Nat}, listBoundB M xs = true → ∀ d, d ∈ xs → d ≤ M + 1
  | [], _, _, hm => nomatch hm
  | x :: xs, h, d, hm => by
    dsimp only [listBoundB] at h
    cases hx : Nat.ble x (M + 1) with
    | false => rw [hx] at h; exact Bool.noConfusion h
    | true =>
      rw [hx] at h; dsimp only [Bool.and] at h
      cases hm with
      | head _ => exact nat_le_of_ble hx
      | tail _ ht => exact listBoundB_sound M h d ht

def checkSingleCrossingBool (A B : List Nat) (M tau t_star : Nat) : Bool :=
  listBoundB M A && listBoundB M B && intEqB (sumPowList A 2) (sumPowList B 2) &&
  Nat.ble (tau + 1) t_star && Nat.ble t_star M &&
  checkAllLe (fun t => intNonPosB (muWeight A B t)) tau &&
  checkAllLe (fun t => match Nat.ble t tau with | true => true | false => intNonNegB (muWeight A B t)) M &&
  intPosB (muWeight A B t_star)

private theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with | false => exact Bool.noConfusion h | true => cases b with | false => exact Bool.noConfusion h | true => exact ⟨rfl, rfl⟩

private theorem single_crossing_of_cert (A B : List Nat) (M tau t_star : Nat)
    (hcert : checkSingleCrossingBool A B M tau t_star = true) :
    ∀ k : Nat, 3 ≤ k → sumPowList B k < sumPowList A k := by
  rcases and_split hcert with ⟨c1, h8⟩
  rcases and_split c1 with ⟨c2, h7⟩
  rcases and_split c2 with ⟨c3, h6⟩
  rcases and_split c3 with ⟨c4, h5⟩
  rcases and_split c4 with ⟨c5, h4⟩
  rcases and_split c5 with ⟨c6, h3⟩
  rcases and_split c6 with ⟨h1, h2⟩
  intro k hk
  exact single_crossing_all_k_ge_3 A B M tau t_star k hk
    (listBoundB_sound M h1) (listBoundB_sound M h2) (int_eq_of_intEqB h3)
    (nat_le_of_ble h4) (nat_le_of_ble h5)
    (fun t ht => int_le_zero_of_B (checkAllLe_sound _ h6 t ht))
    (fun t hgt htM => by have hr := checkAllLe_sound _ h7 t htM; rw [nat_ble_of_lt hgt] at hr; exact int_nonneg_of_B hr)
    (int_pos_of_B h8)

/-- **Headline Theorem 8 (`plancherel_mu_sum_zero_and_all_k_ge_3_dichotomy`)**:
Certifies Plancherel cancellation `∑ μ = 0` plus **infinite-order `∀ k ≥ 3`** spectral moment
dichotomy on `2.A_5` (`>`), `2.PSL(2,7)` (`<`), and `3.PSL(3,4)` (`>`)! -/
theorem plancherel_mu_sum_zero_and_all_k_ge_3_dichotomy :
    (∀ T U M, (∀ d, d ∈ T → d ≤ M + 1) → (∀ d, d ∈ U → d ≤ M + 1) →
      sumPowList T 2 = sumPowList U 2 → rangeSum (muWeight T U) M = 0) ∧
    (∀ k : Nat, 3 ≤ k → sumPowList [1, 3, 3, 4, 5] k < sumPowList [2, 2, 4, 6] k) ∧
    (∀ k : Nat, 3 ≤ k → sumPowList [4, 4, 6, 6, 8] k < sumPowList [1, 3, 3, 6, 7, 8] k) ∧
    (∀ k : Nat, 3 ≤ k → sumPowList [1, 20, 35, 35, 35, 45, 45, 63, 63, 64] k <
      sumPowList [15, 15, 15, 21, 45, 45, 63, 63, 84] k) :=
  ⟨plancherel_implies_mu_sum_zero,
   single_crossing_of_cert [2, 2, 4, 6] [1, 3, 3, 4, 5] 6 2 3 rfl,
   single_crossing_of_cert [1, 3, 3, 6, 7, 8] [4, 4, 6, 6, 8] 8 3 4 rfl,
   single_crossing_of_cert [15, 15, 15, 21, 45, 45, 63, 63, 84]
     [1, 20, 35, 35, 35, 45, 45, 63, 63, 64] 84 28 29 rfl⟩

/-! ## 5. Exact Cayley–Dickson `CD3` Octonion `L₈` & `CD4` Sedenion (`CayleyDicksonLadder.lean`) -/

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
def qAdd (p q : QuatZ) : QuatZ := { w := p.w + q.w, x := p.x + q.x, y := p.y + q.y, z := p.z + q.z }
def qSub (p q : QuatZ) : QuatZ := { w := p.w - q.w, x := p.x - q.x, y := p.y - q.y, z := p.z - q.z }
def qNeg (p : QuatZ) : QuatZ := { w := -p.w, x := -p.x, y := -p.y, z := -p.z }
def qNorm (p : QuatZ) : Int := p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z
def qDot (p q : QuatZ) : Int := p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

/-- Exact Cayley–Dickson doubling matching `das-hypercomplex-matrix-agi/lean/CayleyDicksonLadder.lean`:
`(a, b) · (c, d) = (a·c − d̄·b, d·a + b·c̄)`, `conj(a, b) = (ā, −b)`. -/
structure OctZ where
  lo : QuatZ
  hi : QuatZ

def oMul (x y : OctZ) : OctZ :=
  { lo := qSub (qMul x.lo y.lo) (qMul (qConj y.hi) x.hi)
    hi := qAdd (qMul y.hi x.lo) (qMul x.hi (qConj y.lo)) }

def oConj (x : OctZ) : OctZ := { lo := qConj x.lo, hi := qNeg x.hi }
def oAdd (x y : OctZ) : OctZ := { lo := qAdd x.lo y.lo, hi := qAdd x.hi y.hi }
def oSub (x y : OctZ) : OctZ := { lo := qSub x.lo y.lo, hi := qSub x.hi y.hi }
def oNorm (x : OctZ) : Int := qNorm x.lo + qNorm x.hi
def oDot (x y : OctZ) : Int := qDot x.lo y.lo + qDot x.hi y.hi

def oZero : OctZ := { lo := ⟨0, 0, 0, 0⟩, hi := ⟨0, 0, 0, 0⟩ }
def oBasis : Nat → OctZ
  | 0 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 1 => ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 2 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 3 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩
  | 4 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 5 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 6 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | _ => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩⟩

structure SedZ where
  lo : OctZ
  hi : OctZ

def sMul (x y : SedZ) : SedZ :=
  { lo := oSub (oMul x.lo y.lo) (oMul (oConj y.hi) x.hi)
    hi := oAdd (oMul y.hi x.lo) (oMul x.hi (oConj y.lo)) }

def sNorm (x : SedZ) : Int := oNorm x.lo + oNorm x.hi

private theorem qMul_ext {p q : QuatZ} (hw : p.w = q.w) (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; dsimp at hw hx hy hz; rw [hw, hx, hy, hz]

private theorem qConj_conj (p : QuatZ) : qConj (qConj p) = p := by
  apply qMul_ext <;> first | rfl | exact int_neg_neg _

private theorem qConj_neg (p : QuatZ) : qConj (qNeg p) = qNeg (qConj p) := by
  apply qMul_ext <;> first | rfl | rfl

private theorem qNeg_sub (p q : QuatZ) : qNeg (qSub p q) = qSub (qNeg p) (qNeg q) := by
  apply qMul_ext
  · exact mpoly_eq (fun | 0 => p.w | _ => q.w) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl

private theorem qNeg_add (p q : QuatZ) : qNeg (qAdd p q) = qAdd (qNeg p) (qNeg q) := by
  apply qMul_ext
  · exact mpoly_eq (fun | 0 => p.w | _ => q.w) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.neg (.add (.var 0) (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))) rfl

private theorem qAdd_comm (p q : QuatZ) : qAdd p q = qAdd q p := by
  apply qMul_ext <;> exact int_add_comm _ _

private theorem qConj_sub (p q : QuatZ) : qConj (qSub p q) = qSub (qConj p) (qConj q) := by
  apply qMul_ext
  · rfl
  · exact mpoly_eq (fun | 0 => p.x | _ => q.x) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.y | _ => q.y) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl
  · exact mpoly_eq (fun | 0 => p.z | _ => q.z) (.neg (.sub (.var 0) (.var 1))) (.sub (.neg (.var 0)) (.neg (.var 1))) rfl

private theorem qConj_mul_anti (p q : QuatZ) : qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
  apply qMul_ext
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

private theorem qNeg_mul_q (p q : QuatZ) : qMul (qNeg p) q = qNeg (qMul p q) := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
  apply qMul_ext
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.neg (.var 0)) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.mul (.neg (.var 2)) (.var 6))) (.mul (.neg (.var 3)) (.var 7)))
      (.neg (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) rfl
  · exact mpoly_eq env
      (.sub (.add (.add (.mul (.neg (.var 0)) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.mul (.neg (.var 2)) (.var 7))) (.mul (.neg (.var 3)) (.var 6)))
      (.neg (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6)))) rfl
  · exact mpoly_eq env
      (.add (.add (.sub (.mul (.neg (.var 0)) (.var 6)) (.mul (.neg (.var 1)) (.var 7))) (.mul (.neg (.var 2)) (.var 4))) (.mul (.neg (.var 3)) (.var 5)))
      (.neg (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5)))) rfl
  · exact mpoly_eq env
      (.add (.sub (.add (.mul (.neg (.var 0)) (.var 7)) (.mul (.neg (.var 1)) (.var 6))) (.mul (.neg (.var 2)) (.var 5))) (.mul (.neg (.var 3)) (.var 4)))
      (.neg (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4)))) rfl

private theorem qMul_neg_q (p q : QuatZ) : qMul p (qNeg q) = qNeg (qMul p q) := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
  apply qMul_ext
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.neg (.var 4))) (.mul (.var 1) (.neg (.var 5)))) (.mul (.var 2) (.neg (.var 6)))) (.mul (.var 3) (.neg (.var 7))))
      (.neg (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) rfl
  · exact mpoly_eq env
      (.sub (.add (.add (.mul (.var 0) (.neg (.var 5))) (.mul (.var 1) (.neg (.var 4)))) (.mul (.var 2) (.neg (.var 7)))) (.mul (.var 3) (.neg (.var 6))))
      (.neg (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6)))) rfl
  · exact mpoly_eq env
      (.add (.add (.sub (.mul (.var 0) (.neg (.var 6))) (.mul (.var 1) (.neg (.var 7)))) (.mul (.var 2) (.neg (.var 4)))) (.mul (.var 3) (.neg (.var 5))))
      (.neg (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5)))) rfl
  · exact mpoly_eq env
      (.add (.sub (.add (.mul (.var 0) (.neg (.var 7))) (.mul (.var 1) (.neg (.var 6)))) (.mul (.var 2) (.neg (.var 5)))) (.mul (.var 3) (.neg (.var 4))))
      (.neg (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4)))) rfl

private theorem qNeg_neg (p : QuatZ) : qNeg (qNeg p) = p := by
  apply qMul_ext <;> exact int_neg_neg _

private theorem oExt (x y : OctZ)
    (h0 : x.lo.w = y.lo.w) (h1 : x.lo.x = y.lo.x) (h2 : x.lo.y = y.lo.y) (h3 : x.lo.z = y.lo.z)
    (h4 : x.hi.w = y.hi.w) (h5 : x.hi.x = y.hi.x) (h6 : x.hi.y = y.hi.y) (h7 : x.hi.z = y.hi.z) :
    x = y := by
  cases x with | mk xl xh =>
    cases y with | mk yl yh =>
      cases xl; cases xh; cases yl; cases yh
      dsimp at h0 h1 h2 h3 h4 h5 h6 h7
      rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Headline Theorem 9 (`octonion_cd3_conjugate_and_norm_form`)**:
Exact `CD3` conjugate anti-homomorphism `oConj (oMul a b) = oMul (oConj b) (oConj a)` and
conjugate norm invariance `oNorm (oConj a) = oNorm a` (proved algebraically via `qConj_mul_anti`). -/
theorem octonion_cd3_conjugate_and_norm_form (a b : OctZ) :
    oConj (oMul a b) = oMul (oConj b) (oConj a) ∧
    oNorm (oConj a) = oNorm a := by
  refine ⟨?_, ?_⟩
  · have hlo : (oConj (oMul a b)).lo = (oMul (oConj b) (oConj a)).lo := by
      dsimp only [oConj, oMul]
      rw [qConj_sub, qConj_mul_anti a.lo b.lo, qConj_mul_anti (qConj b.hi) a.hi,
          qConj_conj b.hi, qConj_neg a.hi, qNeg_mul_q, qMul_neg_q, qNeg_neg]
    have hhi : (oConj (oMul a b)).hi = (oMul (oConj b) (oConj a)).hi := by
      dsimp only [oConj, oMul]
      rw [qNeg_add, qConj_conj a.lo, qNeg_mul_q a.hi (qConj b.lo), qNeg_mul_q b.hi a.lo, qAdd_comm]
    cases p1 : oConj (oMul a b) with | mk l1 h1 =>
      cases p2 : oMul (oConj b) (oConj a) with | mk l2 h2 =>
        rw [p1, p2] at hlo hhi; dsimp at hlo hhi; rw [hlo, hhi]
  · let env : Nat → Int := fun
      | 0 => a.lo.w | 1 => a.lo.x | 2 => a.lo.y | 3 => a.lo.z
      | 4 => a.hi.w | 5 => a.hi.x | 6 => a.hi.y | _ => a.hi.z
    let qn (x0 x1 x2 x3 : MExpr) : MExpr := .add (.add (.add (.mul x0 x0) (.mul x1 x1)) (.mul x2 x2)) (.mul x3 x3)
    exact mpoly_eq env
      (.add (qn (.var 0) (.neg (.var 1)) (.neg (.var 2)) (.neg (.var 3))) (qn (.neg (.var 4)) (.neg (.var 5)) (.neg (.var 6)) (.neg (.var 7))))
      (.add (qn (.var 0) (.var 1) (.var 2) (.var 3)) (qn (.var 4) (.var 5) (.var 6) (.var 7))) rfl

private theorem oDot_symm (x y : OctZ) : oDot x y = oDot y x := by
  let e : Nat → Int := fun
    | 0 => x.lo.w | 1 => x.lo.x | 2 => x.lo.y | 3 => x.lo.z
    | 4 => x.hi.w | 5 => x.hi.x | 6 => x.hi.y | 7 => x.hi.z
    | 8 => y.lo.w | 9 => y.lo.x | 10 => y.lo.y | 11 => y.lo.z
    | 12 => y.hi.w | 13 => y.hi.x | 14 => y.hi.y | _ => y.hi.z
  exact mpoly_eq e
    (.add (.add (.add (.add (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))) (.mul (.var 3) (.var 11)))
          (.add (.add (.add (.mul (.var 4) (.var 12)) (.mul (.var 5) (.var 13))) (.mul (.var 6) (.var 14))) (.mul (.var 7) (.var 15))))
    (.add (.add (.add (.add (.mul (.var 8) (.var 0)) (.mul (.var 9) (.var 1))) (.mul (.var 10) (.var 2))) (.mul (.var 11) (.var 3)))
          (.add (.add (.add (.mul (.var 12) (.var 4)) (.mul (.var 13) (.var 5))) (.mul (.var 14) (.var 6))) (.mul (.var 15) (.var 7)))) rfl

/-- Exact column `L₈(a) · e_i` under `(a,b)·(c,d) = (ac − conj(d)b, da + b·conj(c))`. -/
private def oColVec (a : OctZ) : Nat → OctZ
  | 0 => ⟨⟨a.lo.w, a.lo.x, a.lo.y, a.lo.z⟩, ⟨a.hi.w, a.hi.x, a.hi.y, a.hi.z⟩⟩
  | 1 => ⟨⟨-a.lo.x, a.lo.w, a.lo.z, -a.lo.y⟩, ⟨a.hi.x, -a.hi.w, -a.hi.z, a.hi.y⟩⟩
  | 2 => ⟨⟨-a.lo.y, -a.lo.z, a.lo.w, a.lo.x⟩, ⟨a.hi.y, a.hi.z, -a.hi.w, -a.hi.x⟩⟩
  | 3 => ⟨⟨-a.lo.z, a.lo.y, -a.lo.x, a.lo.w⟩, ⟨a.hi.z, -a.hi.y, a.hi.x, -a.hi.w⟩⟩
  | 4 => ⟨⟨-a.hi.w, -a.hi.x, -a.hi.y, -a.hi.z⟩, ⟨a.lo.w, a.lo.x, a.lo.y, a.lo.z⟩⟩
  | 5 => ⟨⟨-a.hi.x, a.hi.w, -a.hi.z, a.hi.y⟩, ⟨-a.lo.x, a.lo.w, -a.lo.z, a.lo.y⟩⟩
  | 6 => ⟨⟨-a.hi.y, a.hi.z, a.hi.w, -a.hi.x⟩, ⟨-a.lo.y, a.lo.z, a.lo.w, -a.lo.x⟩⟩
  | _ => ⟨⟨-a.hi.z, -a.hi.y, a.hi.x, a.hi.w⟩, ⟨-a.lo.z, -a.lo.y, a.lo.x, a.lo.w⟩⟩

private def oColTuple (a : OctZ) (i : Nat) : OctZ := oMul a (oBasis i)

private theorem simp_lin_neg (x : Int) : x * (-1) = -x ∧ (-1) * x = -x :=
  ⟨(int_mul_neg x 1).trans (congrArg Neg.neg (int_mul_one x)), (int_neg_mul 1 x).trans (congrArg Neg.neg (int_one_mul x))⟩

private theorem nat_le7_cases : ∀ {x : Nat}, x ≤ 7 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | _ + 8, h => nomatch Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))

private theorem oColTuple_eq_vec (a : OctZ) (i : Nat) (hi : i ≤ 7) : oColTuple a i = oColVec a i := by
  have hz : ∀ x : Int, x * 0 = 0 := int_mul_zero
  have hzl : ∀ x : Int, 0 * x = 0 := int_zero_mul
  have ho : ∀ x : Int, x * 1 = x := int_mul_one
  have hol : ∀ x : Int, 1 * x = x := int_one_mul
  have hm : ∀ x : Int, x * (-1) = -x := fun x => (simp_lin_neg x).1
  have hml : ∀ x : Int, (-1) * x = -x := fun x => (simp_lin_neg x).2
  have hnn : ∀ x : Int, -(-x) = x := int_neg_neg
  have hn0 : -(0 : Int) = 0 := rfl
  have ha0 : ∀ x : Int, x + 0 = x := int_add_zero
  have h0a : ∀ x : Int, 0 + x = x := int_zero_add
  have hs0 : ∀ x : Int, x - 0 = x := int_add_zero
  have h0s : ∀ x : Int, 0 - x = -x := fun x => int_zero_add (-x)
  rcases nat_le7_cases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hb : oBasis 0 = ⟨⟨1,0,0,0⟩,⟨0,0,0,0⟩⟩ := rfl
    have hv : oColVec a 0 = ⟨⟨a.lo.w, a.lo.x, a.lo.y, a.lo.z⟩, ⟨a.hi.w, a.hi.x, a.hi.y, a.hi.z⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 1 = ⟨⟨0,1,0,0⟩,⟨0,0,0,0⟩⟩ := rfl
    have hv : oColVec a 1 = ⟨⟨-a.lo.x, a.lo.w, a.lo.z, -a.lo.y⟩, ⟨a.hi.x, -a.hi.w, -a.hi.z, a.hi.y⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 2 = ⟨⟨0,0,1,0⟩,⟨0,0,0,0⟩⟩ := rfl
    have hv : oColVec a 2 = ⟨⟨-a.lo.y, -a.lo.z, a.lo.w, a.lo.x⟩, ⟨a.hi.y, a.hi.z, -a.hi.w, -a.hi.x⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 3 = ⟨⟨0,0,0,1⟩,⟨0,0,0,0⟩⟩ := rfl
    have hv : oColVec a 3 = ⟨⟨-a.lo.z, a.lo.y, -a.lo.x, a.lo.w⟩, ⟨a.hi.z, -a.hi.y, a.hi.x, -a.hi.w⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 4 = ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩ := rfl
    have hv : oColVec a 4 = ⟨⟨-a.hi.w, -a.hi.x, -a.hi.y, -a.hi.z⟩, ⟨a.lo.w, a.lo.x, a.lo.y, a.lo.z⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 5 = ⟨⟨0,0,0,0⟩,⟨0,1,0,0⟩⟩ := rfl
    have hv : oColVec a 5 = ⟨⟨-a.hi.x, a.hi.w, -a.hi.z, a.hi.y⟩, ⟨-a.lo.x, a.lo.w, -a.lo.z, a.lo.y⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 6 = ⟨⟨0,0,0,0⟩,⟨0,0,1,0⟩⟩ := rfl
    have hv : oColVec a 6 = ⟨⟨-a.hi.y, a.hi.z, a.hi.w, -a.hi.x⟩, ⟨-a.lo.y, a.lo.z, a.lo.w, -a.lo.x⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
  · have hb : oBasis 7 = ⟨⟨0,0,0,0⟩,⟨0,0,0,1⟩⟩ := rfl
    have hv : oColVec a 7 = ⟨⟨-a.hi.z, -a.hi.y, a.hi.x, a.hi.w⟩, ⟨-a.lo.z, -a.lo.y, a.lo.x, a.lo.w⟩⟩ := rfl
    unfold oColTuple; rw [hb, hv]
    apply oExt
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])
    · dsimp only [oMul, qSub, qAdd, qMul, qConj]; repeat (first | rw [hz] | rw [hzl] | rw [ho] | rw [hol] | rw [hm] | rw [hml] | rw [hnn] | rw [hn0] | rw [ha0] | rw [h0a] | rw [hs0] | rw [h0s])

private theorem oDot_diag_norm (a : OctZ) (i : Nat) :
    oDot (oColVec a i) (oColVec a i) = oNorm a := by
  have hsq : ∀ x : Int, (-x) * (-x) = x * x := fun x => int_neg_mul_neg x x
  let e : Nat → Int := fun
    | 0 => a.lo.w * a.lo.w | 1 => a.lo.x * a.lo.x | 2 => a.lo.y * a.lo.y | 3 => a.lo.z * a.lo.z
    | 4 => a.hi.w * a.hi.w | 5 => a.hi.x * a.hi.x | 6 => a.hi.y * a.hi.y | _ => a.hi.z * a.hi.z
  let rhs : MExpr := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7))
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => change ((-a.lo.x) * (-a.lo.x) + a.lo.w * a.lo.w + a.lo.z * a.lo.z + (-a.lo.y) * (-a.lo.y)) + (a.hi.x * a.hi.x + (-a.hi.w) * (-a.hi.w) + (-a.hi.z) * (-a.hi.z) + a.hi.y * a.hi.y) = oNorm a
              repeat rw [hsq]
              exact mpoly_eq e (.add (.add (.add (.add (.var 1) (.var 0)) (.var 3)) (.var 2)) (.add (.add (.add (.var 5) (.var 4)) (.var 7)) (.var 6))) rhs rfl
    | succ i => cases i with
      | zero => change ((-a.lo.y) * (-a.lo.y) + (-a.lo.z) * (-a.lo.z) + a.lo.w * a.lo.w + a.lo.x * a.lo.x) + (a.hi.y * a.hi.y + a.hi.z * a.hi.z + (-a.hi.w) * (-a.hi.w) + (-a.hi.x) * (-a.hi.x)) = oNorm a
                repeat rw [hsq]
                exact mpoly_eq e (.add (.add (.add (.add (.var 2) (.var 3)) (.var 0)) (.var 1)) (.add (.add (.add (.var 6) (.var 7)) (.var 4)) (.var 5))) rhs rfl
      | succ i => cases i with
        | zero => change ((-a.lo.z) * (-a.lo.z) + a.lo.y * a.lo.y + (-a.lo.x) * (-a.lo.x) + a.lo.w * a.lo.w) + (a.hi.z * a.hi.z + (-a.hi.y) * (-a.hi.y) + a.hi.x * a.hi.x + (-a.hi.w) * (-a.hi.w)) = oNorm a
                  repeat rw [hsq]
                  exact mpoly_eq e (.add (.add (.add (.add (.var 3) (.var 2)) (.var 1)) (.var 0)) (.add (.add (.add (.var 7) (.var 6)) (.var 5)) (.var 4))) rhs rfl
        | succ i => cases i with
          | zero => change ((-a.hi.w) * (-a.hi.w) + (-a.hi.x) * (-a.hi.x) + (-a.hi.y) * (-a.hi.y) + (-a.hi.z) * (-a.hi.z)) + (a.lo.w * a.lo.w + a.lo.x * a.lo.x + a.lo.y * a.lo.y + a.lo.z * a.lo.z) = oNorm a
                    repeat rw [hsq]
                    exact mpoly_eq e (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)) (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))) rhs rfl
          | succ i => cases i with
            | zero => change ((-a.hi.x) * (-a.hi.x) + a.hi.w * a.hi.w + (-a.hi.z) * (-a.hi.z) + a.hi.y * a.hi.y) + ((-a.lo.x) * (-a.lo.x) + a.lo.w * a.lo.w + (-a.lo.z) * (-a.lo.z) + a.lo.y * a.lo.y) = oNorm a
                      repeat rw [hsq]
                      exact mpoly_eq e (.add (.add (.add (.add (.var 5) (.var 4)) (.var 7)) (.var 6)) (.add (.add (.add (.var 1) (.var 0)) (.var 3)) (.var 2))) rhs rfl
            | succ i => cases i with
              | zero => change ((-a.hi.y) * (-a.hi.y) + a.hi.z * a.hi.z + a.hi.w * a.hi.w + (-a.hi.x) * (-a.hi.x)) + ((-a.lo.y) * (-a.lo.y) + a.lo.z * a.lo.z + a.lo.w * a.lo.w + (-a.lo.x) * (-a.lo.x)) = oNorm a
                        repeat rw [hsq]
                        exact mpoly_eq e (.add (.add (.add (.add (.var 6) (.var 7)) (.var 4)) (.var 5)) (.add (.add (.add (.var 2) (.var 3)) (.var 0)) (.var 1))) rhs rfl
              | succ _ => change ((-a.hi.z) * (-a.hi.z) + (-a.hi.y) * (-a.hi.y) + a.hi.x * a.hi.x + a.hi.w * a.hi.w) + ((-a.lo.z) * (-a.lo.z) + (-a.lo.y) * (-a.lo.y) + a.lo.x * a.lo.x + a.lo.w * a.lo.w) = oNorm a
                          repeat rw [hsq]
                          exact mpoly_eq e (.add (.add (.add (.add (.var 7) (.var 6)) (.var 5)) (.var 4)) (.add (.add (.add (.var 3) (.var 2)) (.var 1)) (.var 0))) rhs rfl

private theorem oDot_off_zero (a : OctZ) (i j : Nat) (hi : i ≤ 7) (hj : j ≤ 7) (hne : i ≠ j) :
    oDot (oColVec a i) (oColVec a j) = 0 := by
  have hnm : ∀ x y : Int, (-x) * y = -(x * y) := int_neg_mul
  have hmn : ∀ x y : Int, x * (-y) = -(x * y) := int_mul_neg
  have hdn : ∀ x : Int, -(-x) = x := int_neg_neg
  have hlt_zero : ∀ u v : Nat, u < v → v ≤ 7 → oDot (oColVec a u) (oColVec a v) = 0 := by
    intro u v hlt hv7
    rcases nat_le7_cases (Nat.le_trans (Nat.le_of_lt hlt) hv7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 0 hlt)
      · change (a.lo.w * (-a.lo.x) + a.lo.x * a.lo.w + a.lo.y * a.lo.z + a.lo.z * (-a.lo.y)) + (a.hi.w * a.hi.x + a.hi.x * (-a.hi.w) + a.hi.y * (-a.hi.z) + a.hi.z * a.hi.y) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.lo.x a.lo.w, int_mul_comm a.lo.z a.lo.y, int_mul_comm a.hi.x a.hi.w, int_mul_comm a.hi.z a.hi.y]
        exact mpoly_eq (fun | 0 => a.lo.w * a.lo.x | 1 => a.lo.y * a.lo.z | 2 => a.hi.w * a.hi.x | _ => a.hi.y * a.hi.z) (.add (.add (.add (.add (.neg (.var 0)) (.var 0)) (.var 1)) (.neg (.var 1))) (.add (.add (.add (.var 2) (.neg (.var 2))) (.neg (.var 3))) (.var 3))) (.const 0) rfl
      · change (a.lo.w * (-a.lo.y) + a.lo.x * (-a.lo.z) + a.lo.y * a.lo.w + a.lo.z * a.lo.x) + (a.hi.w * a.hi.y + a.hi.x * a.hi.z + a.hi.y * (-a.hi.w) + a.hi.z * (-a.hi.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.lo.y a.lo.w, int_mul_comm a.lo.z a.lo.x, int_mul_comm a.hi.y a.hi.w, int_mul_comm a.hi.z a.hi.x]
        exact mpoly_eq (fun | 0 => a.lo.w * a.lo.y | 1 => a.lo.x * a.lo.z | 2 => a.hi.w * a.hi.y | _ => a.hi.x * a.hi.z) (.add (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 0)) (.var 1)) (.add (.add (.add (.var 2) (.var 3)) (.neg (.var 2))) (.neg (.var 3)))) (.const 0) rfl
      · change (a.lo.w * (-a.lo.z) + a.lo.x * a.lo.y + a.lo.y * (-a.lo.x) + a.lo.z * a.lo.w) + (a.hi.w * a.hi.z + a.hi.x * (-a.hi.y) + a.hi.y * a.hi.x + a.hi.z * (-a.hi.w)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.lo.y a.lo.x, int_mul_comm a.lo.z a.lo.w, int_mul_comm a.hi.y a.hi.x, int_mul_comm a.hi.z a.hi.w]
        exact mpoly_eq (fun | 0 => a.lo.w * a.lo.z | 1 => a.lo.x * a.lo.y | 2 => a.hi.w * a.hi.z | _ => a.hi.x * a.hi.y) (.add (.add (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 1))) (.var 0)) (.add (.add (.add (.var 2) (.neg (.var 3))) (.var 3)) (.neg (.var 2)))) (.const 0) rfl
      · change (a.lo.w * (-a.hi.w) + a.lo.x * (-a.hi.x) + a.lo.y * (-a.hi.y) + a.lo.z * (-a.hi.z)) + (a.hi.w * a.lo.w + a.hi.x * a.lo.x + a.hi.y * a.lo.y + a.hi.z * a.lo.z) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.w a.lo.w, int_mul_comm a.hi.x a.lo.x, int_mul_comm a.hi.y a.lo.y, int_mul_comm a.hi.z a.lo.z]
        exact mpoly_eq (fun | 0 => a.lo.w * a.hi.w | 1 => a.lo.x * a.hi.x | 2 => a.lo.y * a.hi.y | _ => a.lo.z * a.hi.z) (.add (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 2))) (.neg (.var 3))) (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))) (.const 0) rfl
      · change (a.lo.w * (-a.hi.x) + a.lo.x * a.hi.w + a.lo.y * (-a.hi.z) + a.lo.z * a.hi.y) + (a.hi.w * (-a.lo.x) + a.hi.x * a.lo.w + a.hi.y * (-a.lo.z) + a.hi.z * a.lo.y) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.w a.lo.x, int_mul_comm a.hi.x a.lo.w, int_mul_comm a.hi.y a.lo.z, int_mul_comm a.hi.z a.lo.y]
        exact mpoly_eq (fun | 0 => a.lo.w * a.hi.x | 1 => a.lo.x * a.hi.w | 2 => a.lo.y * a.hi.z | _ => a.lo.z * a.hi.y) (.add (.add (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) (.var 3)) (.add (.add (.add (.neg (.var 1)) (.var 0)) (.neg (.var 3))) (.var 2))) (.const 0) rfl
      · change (a.lo.w * (-a.hi.y) + a.lo.x * a.hi.z + a.lo.y * a.hi.w + a.lo.z * (-a.hi.x)) + (a.hi.w * (-a.lo.y) + a.hi.x * a.lo.z + a.hi.y * a.lo.w + a.hi.z * (-a.lo.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.w a.lo.y, int_mul_comm a.hi.x a.lo.z, int_mul_comm a.hi.y a.lo.w, int_mul_comm a.hi.z a.lo.x]
        exact mpoly_eq (fun | 0 => a.lo.w * a.hi.y | 1 => a.lo.x * a.hi.z | 2 => a.lo.y * a.hi.w | _ => a.lo.z * a.hi.x) (.add (.add (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.neg (.var 3))) (.add (.add (.add (.neg (.var 2)) (.var 3)) (.var 0)) (.neg (.var 1)))) (.const 0) rfl
      · change (a.lo.w * (-a.hi.z) + a.lo.x * (-a.hi.y) + a.lo.y * a.hi.x + a.lo.z * a.hi.w) + (a.hi.w * (-a.lo.z) + a.hi.x * (-a.lo.y) + a.hi.y * a.lo.x + a.hi.z * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.w a.lo.z, int_mul_comm a.hi.x a.lo.y, int_mul_comm a.hi.y a.lo.x, int_mul_comm a.hi.z a.lo.w]
        exact mpoly_eq (fun | 0 => a.lo.w * a.hi.z | 1 => a.lo.x * a.hi.y | 2 => a.lo.y * a.hi.x | _ => a.lo.z * a.hi.w) (.add (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.var 3)) (.add (.add (.add (.neg (.var 3)) (.neg (.var 2))) (.var 1)) (.var 0))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 1 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 1 hlt)
      · change ((-a.lo.x) * (-a.lo.y) + a.lo.w * (-a.lo.z) + a.lo.z * a.lo.w + (-a.lo.y) * a.lo.x) + (a.hi.x * a.hi.y + (-a.hi.w) * a.hi.z + (-a.hi.z) * (-a.hi.w) + a.hi.y * (-a.hi.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.lo.z a.lo.w, int_mul_comm a.lo.y a.lo.x, int_mul_comm a.hi.z a.hi.w, int_mul_comm a.hi.y a.hi.x]
        exact mpoly_eq (fun | 0 => a.lo.x * a.lo.y | 1 => a.lo.w * a.lo.z | 2 => a.hi.x * a.hi.y | _ => a.hi.w * a.hi.z) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 1)) (.neg (.var 0))) (.add (.add (.add (.var 2) (.neg (.var 3))) (.var 3)) (.neg (.var 2)))) (.const 0) rfl
      · change ((-a.lo.x) * (-a.lo.z) + a.lo.w * a.lo.y + a.lo.z * (-a.lo.x) + (-a.lo.y) * a.lo.w) + (a.hi.x * a.hi.z + (-a.hi.w) * (-a.hi.y) + (-a.hi.z) * a.hi.x + a.hi.y * (-a.hi.w)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.lo.z a.lo.x, int_mul_comm a.lo.y a.lo.w, int_mul_comm a.hi.z a.hi.x, int_mul_comm a.hi.y a.hi.w]
        exact mpoly_eq (fun | 0 => a.lo.x * a.lo.z | 1 => a.lo.w * a.lo.y | 2 => a.hi.x * a.hi.z | _ => a.hi.w * a.hi.y) (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 1))) (.add (.add (.add (.var 2) (.var 3)) (.neg (.var 2))) (.neg (.var 3)))) (.const 0) rfl
      · change ((-a.lo.x) * (-a.hi.w) + a.lo.w * (-a.hi.x) + a.lo.z * (-a.hi.y) + (-a.lo.y) * (-a.hi.z)) + (a.hi.x * a.lo.w + (-a.hi.w) * a.lo.x + (-a.hi.z) * a.lo.y + a.hi.y * a.lo.z) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.x a.lo.w, int_mul_comm a.hi.w a.lo.x, int_mul_comm a.hi.z a.lo.y, int_mul_comm a.hi.y a.lo.z]
        exact mpoly_eq (fun | 0 => a.lo.x * a.hi.w | 1 => a.lo.w * a.hi.x | 2 => a.lo.z * a.hi.y | _ => a.lo.y * a.hi.z) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 3)) (.add (.add (.add (.var 1) (.neg (.var 0))) (.neg (.var 3))) (.var 2))) (.const 0) rfl
      · change ((-a.lo.x) * (-a.hi.x) + a.lo.w * a.hi.w + a.lo.z * (-a.hi.z) + (-a.lo.y) * a.hi.y) + (a.hi.x * (-a.lo.x) + (-a.hi.w) * a.lo.w + (-a.hi.z) * (-a.lo.z) + a.hi.y * a.lo.y) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.x a.lo.x, int_mul_comm a.hi.w a.lo.w, int_mul_comm a.hi.z a.lo.z, int_mul_comm a.hi.y a.lo.y]
        exact mpoly_eq (fun | 0 => a.lo.x * a.hi.x | 1 => a.lo.w * a.hi.w | 2 => a.lo.z * a.hi.z | _ => a.lo.y * a.hi.y) (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))) (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.var 3))) (.const 0) rfl
      · change ((-a.lo.x) * (-a.hi.y) + a.lo.w * a.hi.z + a.lo.z * a.hi.w + (-a.lo.y) * (-a.hi.x)) + (a.hi.x * (-a.lo.y) + (-a.hi.w) * a.lo.z + (-a.hi.z) * a.lo.w + a.hi.y * (-a.lo.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.x a.lo.y, int_mul_comm a.hi.w a.lo.z, int_mul_comm a.hi.z a.lo.w, int_mul_comm a.hi.y a.lo.x]
        exact mpoly_eq (fun | 0 => a.lo.x * a.hi.y | 1 => a.lo.w * a.hi.z | 2 => a.lo.z * a.hi.w | _ => a.lo.y * a.hi.x) (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.add (.add (.add (.neg (.var 3)) (.neg (.var 2))) (.neg (.var 1))) (.neg (.var 0)))) (.const 0) rfl
      · change ((-a.lo.x) * (-a.hi.z) + a.lo.w * (-a.hi.y) + a.lo.z * a.hi.x + (-a.lo.y) * a.hi.w) + (a.hi.x * (-a.lo.z) + (-a.hi.w) * (-a.lo.y) + (-a.hi.z) * a.lo.x + a.hi.y * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.x a.lo.z, int_mul_comm a.hi.w a.lo.y, int_mul_comm a.hi.z a.lo.x, int_mul_comm a.hi.y a.lo.w]
        exact mpoly_eq (fun | 0 => a.lo.x * a.hi.z | 1 => a.lo.w * a.hi.y | 2 => a.lo.z * a.hi.x | _ => a.lo.y * a.hi.w) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.var 3))) (.add (.add (.add (.neg (.var 2)) (.var 3)) (.neg (.var 0))) (.var 1))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 2 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 2 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 2 hlt)
      · change ((-a.lo.y) * (-a.lo.z) + (-a.lo.z) * a.lo.y + a.lo.w * (-a.lo.x) + a.lo.x * a.lo.w) + (a.hi.y * a.hi.z + a.hi.z * (-a.hi.y) + (-a.hi.w) * a.hi.x + (-a.hi.x) * (-a.hi.w)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.lo.z a.lo.y, int_mul_comm a.lo.x a.lo.w, int_mul_comm a.hi.z a.hi.y, int_mul_comm a.hi.x a.hi.w]
        exact mpoly_eq (fun | 0 => a.lo.y * a.lo.z | 1 => a.lo.w * a.lo.x | 2 => a.hi.y * a.hi.z | _ => a.hi.w * a.hi.x) (.add (.add (.add (.add (.var 0) (.neg (.var 0))) (.neg (.var 1))) (.var 1)) (.add (.add (.add (.var 2) (.neg (.var 2))) (.neg (.var 3))) (.var 3))) (.const 0) rfl
      · change ((-a.lo.y) * (-a.hi.w) + (-a.lo.z) * (-a.hi.x) + a.lo.w * (-a.hi.y) + a.lo.x * (-a.hi.z)) + (a.hi.y * a.lo.w + a.hi.z * a.lo.x + (-a.hi.w) * a.lo.y + (-a.hi.x) * a.lo.z) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.y a.lo.w, int_mul_comm a.hi.z a.lo.x, int_mul_comm a.hi.w a.lo.y, int_mul_comm a.hi.x a.lo.z]
        exact mpoly_eq (fun | 0 => a.lo.y * a.hi.w | 1 => a.lo.z * a.hi.x | 2 => a.lo.w * a.hi.y | _ => a.lo.x * a.hi.z) (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))) (.add (.add (.add (.var 2) (.var 3)) (.neg (.var 0))) (.neg (.var 1)))) (.const 0) rfl
      · change ((-a.lo.y) * (-a.hi.x) + (-a.lo.z) * a.hi.w + a.lo.w * (-a.hi.z) + a.lo.x * a.hi.y) + (a.hi.y * (-a.lo.x) + a.hi.z * a.lo.w + (-a.hi.w) * (-a.lo.z) + (-a.hi.x) * a.lo.y) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.y a.lo.x, int_mul_comm a.hi.z a.lo.w, int_mul_comm a.hi.w a.lo.z, int_mul_comm a.hi.x a.lo.y]
        exact mpoly_eq (fun | 0 => a.lo.y * a.hi.x | 1 => a.lo.z * a.hi.w | 2 => a.lo.w * a.hi.z | _ => a.lo.x * a.hi.y) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 3)) (.add (.add (.add (.neg (.var 3)) (.var 2)) (.var 1)) (.neg (.var 0)))) (.const 0) rfl
      · change ((-a.lo.y) * (-a.hi.y) + (-a.lo.z) * a.hi.z + a.lo.w * a.hi.w + a.lo.x * (-a.hi.x)) + (a.hi.y * (-a.lo.y) + a.hi.z * a.lo.z + (-a.hi.w) * a.lo.w + (-a.hi.x) * (-a.lo.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.y a.lo.y, int_mul_comm a.hi.z a.lo.z, int_mul_comm a.hi.w a.lo.w, int_mul_comm a.hi.x a.lo.x]
        exact mpoly_eq (fun | 0 => a.lo.y * a.hi.y | 1 => a.lo.z * a.hi.z | 2 => a.lo.w * a.hi.w | _ => a.lo.x * a.hi.x) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.var 3))) (.add (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) (.var 3))) (.const 0) rfl
      · change ((-a.lo.y) * (-a.hi.z) + (-a.lo.z) * (-a.hi.y) + a.lo.w * a.hi.x + a.lo.x * a.hi.w) + (a.hi.y * (-a.lo.z) + a.hi.z * (-a.lo.y) + (-a.hi.w) * a.lo.x + (-a.hi.x) * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.y a.lo.z, int_mul_comm a.hi.z a.lo.y, int_mul_comm a.hi.w a.lo.x, int_mul_comm a.hi.x a.lo.w]
        exact mpoly_eq (fun | 0 => a.lo.y * a.hi.z | 1 => a.lo.z * a.hi.y | 2 => a.lo.w * a.hi.x | _ => a.lo.x * a.hi.w) (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.add (.add (.add (.neg (.var 1)) (.neg (.var 0))) (.neg (.var 3))) (.neg (.var 2)))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 3 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 3 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 3 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 3 hlt)
      · change ((-a.lo.z) * (-a.hi.w) + a.lo.y * (-a.hi.x) + (-a.lo.x) * (-a.hi.y) + a.lo.w * (-a.hi.z)) + (a.hi.z * a.lo.w + (-a.hi.y) * a.lo.x + a.hi.x * a.lo.y + (-a.hi.w) * a.lo.z) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.lo.w, int_mul_comm a.hi.y a.lo.x, int_mul_comm a.hi.x a.lo.y, int_mul_comm a.hi.w a.lo.z]
        exact mpoly_eq (fun | 0 => a.lo.z * a.hi.w | 1 => a.lo.y * a.hi.x | 2 => a.lo.x * a.hi.y | _ => a.lo.w * a.hi.z) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.var 3))) (.add (.add (.add (.var 3) (.neg (.var 2))) (.var 1)) (.neg (.var 0)))) (.const 0) rfl
      · change ((-a.lo.z) * (-a.hi.x) + a.lo.y * a.hi.w + (-a.lo.x) * (-a.hi.z) + a.lo.w * a.hi.y) + (a.hi.z * (-a.lo.x) + (-a.hi.y) * a.lo.w + a.hi.x * (-a.lo.z) + (-a.hi.w) * a.lo.y) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.lo.x, int_mul_comm a.hi.y a.lo.w, int_mul_comm a.hi.x a.lo.z, int_mul_comm a.hi.w a.lo.y]
        exact mpoly_eq (fun | 0 => a.lo.z * a.hi.x | 1 => a.lo.y * a.hi.w | 2 => a.lo.x * a.hi.z | _ => a.lo.w * a.hi.y) (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.add (.add (.add (.neg (.var 2)) (.neg (.var 3))) (.neg (.var 0))) (.neg (.var 1)))) (.const 0) rfl
      · change ((-a.lo.z) * (-a.hi.y) + a.lo.y * a.hi.z + (-a.lo.x) * a.hi.w + a.lo.w * (-a.hi.x)) + (a.hi.z * (-a.lo.y) + (-a.hi.y) * a.lo.z + a.hi.x * a.lo.w + (-a.hi.w) * (-a.lo.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.lo.y, int_mul_comm a.hi.y a.lo.z, int_mul_comm a.hi.x a.lo.w, int_mul_comm a.hi.w a.lo.x]
        exact mpoly_eq (fun | 0 => a.lo.z * a.hi.y | 1 => a.lo.y * a.hi.z | 2 => a.lo.x * a.hi.w | _ => a.lo.w * a.hi.x) (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))) (.add (.add (.add (.neg (.var 1)) (.neg (.var 0))) (.var 3)) (.var 2))) (.const 0) rfl
      · change ((-a.lo.z) * (-a.hi.z) + a.lo.y * (-a.hi.y) + (-a.lo.x) * a.hi.x + a.lo.w * a.hi.w) + (a.hi.z * (-a.lo.z) + (-a.hi.y) * (-a.lo.y) + a.hi.x * a.lo.x + (-a.hi.w) * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.lo.z, int_mul_comm a.hi.y a.lo.y, int_mul_comm a.hi.x a.lo.x, int_mul_comm a.hi.w a.lo.w]
        exact mpoly_eq (fun | 0 => a.lo.z * a.hi.z | 1 => a.lo.y * a.hi.y | 2 => a.lo.x * a.hi.x | _ => a.lo.w * a.hi.w) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 3)) (.add (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.neg (.var 3)))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 4 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 4 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 4 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 4 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 4 hlt)
      · change ((-a.hi.w) * (-a.hi.x) + (-a.hi.x) * a.hi.w + (-a.hi.y) * (-a.hi.z) + (-a.hi.z) * a.hi.y) + (a.lo.w * (-a.lo.x) + a.lo.x * a.lo.w + a.lo.y * (-a.lo.z) + a.lo.z * a.lo.y) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.x a.hi.w, int_mul_comm a.hi.z a.hi.y, int_mul_comm a.lo.x a.lo.w, int_mul_comm a.lo.z a.lo.y]
        exact mpoly_eq (fun | 0 => a.hi.w * a.hi.x | 1 => a.hi.y * a.hi.z | 2 => a.lo.w * a.lo.x | _ => a.lo.y * a.lo.z) (.add (.add (.add (.add (.var 0) (.neg (.var 0))) (.var 1)) (.neg (.var 1))) (.add (.add (.add (.neg (.var 2)) (.var 2)) (.neg (.var 3))) (.var 3))) (.const 0) rfl
      · change ((-a.hi.w) * (-a.hi.y) + (-a.hi.x) * a.hi.z + (-a.hi.y) * a.hi.w + (-a.hi.z) * (-a.hi.x)) + (a.lo.w * (-a.lo.y) + a.lo.x * a.lo.z + a.lo.y * a.lo.w + a.lo.z * (-a.lo.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.y a.hi.w, int_mul_comm a.hi.z a.hi.x, int_mul_comm a.lo.y a.lo.w, int_mul_comm a.lo.z a.lo.x]
        exact mpoly_eq (fun | 0 => a.hi.w * a.hi.y | 1 => a.hi.x * a.hi.z | 2 => a.lo.w * a.lo.y | _ => a.lo.x * a.lo.z) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 0))) (.var 1)) (.add (.add (.add (.neg (.var 2)) (.var 3)) (.var 2)) (.neg (.var 3)))) (.const 0) rfl
      · change ((-a.hi.w) * (-a.hi.z) + (-a.hi.x) * (-a.hi.y) + (-a.hi.y) * a.hi.x + (-a.hi.z) * a.hi.w) + (a.lo.w * (-a.lo.z) + a.lo.x * (-a.lo.y) + a.lo.y * a.lo.x + a.lo.z * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.y a.hi.x, int_mul_comm a.hi.z a.hi.w, int_mul_comm a.lo.y a.lo.x, int_mul_comm a.lo.z a.lo.w]
        exact mpoly_eq (fun | 0 => a.hi.w * a.hi.z | 1 => a.hi.x * a.hi.y | 2 => a.lo.w * a.lo.z | _ => a.lo.x * a.lo.y) (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 1))) (.neg (.var 0))) (.add (.add (.add (.neg (.var 2)) (.neg (.var 3))) (.var 3)) (.var 2))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 5 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 5 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 5 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 5 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 5 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 5 hlt)
      · change ((-a.hi.x) * (-a.hi.y) + a.hi.w * a.hi.z + (-a.hi.z) * a.hi.w + a.hi.y * (-a.hi.x)) + ((-a.lo.x) * (-a.lo.y) + a.lo.w * a.lo.z + (-a.lo.z) * a.lo.w + a.lo.y * (-a.lo.x)) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.hi.w, int_mul_comm a.hi.y a.hi.x, int_mul_comm a.lo.z a.lo.w, int_mul_comm a.lo.y a.lo.x]
        exact mpoly_eq (fun | 0 => a.hi.x * a.hi.y | 1 => a.hi.w * a.hi.z | 2 => a.lo.x * a.lo.y | _ => a.lo.w * a.lo.z) (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 1))) (.neg (.var 0))) (.add (.add (.add (.var 2) (.var 3)) (.neg (.var 3))) (.neg (.var 2)))) (.const 0) rfl
      · change ((-a.hi.x) * (-a.hi.z) + a.hi.w * (-a.hi.y) + (-a.hi.z) * a.hi.x + a.hi.y * a.hi.w) + ((-a.lo.x) * (-a.lo.z) + a.lo.w * (-a.lo.y) + (-a.lo.z) * a.lo.x + a.lo.y * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.hi.x, int_mul_comm a.hi.y a.hi.w, int_mul_comm a.lo.z a.lo.x, int_mul_comm a.lo.y a.lo.w]
        exact mpoly_eq (fun | 0 => a.hi.x * a.hi.z | 1 => a.hi.w * a.hi.y | 2 => a.lo.x * a.lo.z | _ => a.lo.w * a.lo.y) (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 0))) (.var 1)) (.add (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 2))) (.var 3))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 6 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 6 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 6 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 6 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 6 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 6 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 6 hlt)
      · change ((-a.hi.y) * (-a.hi.z) + a.hi.z * (-a.hi.y) + a.hi.w * a.hi.x + (-a.hi.x) * a.hi.w) + ((-a.lo.y) * (-a.lo.z) + a.lo.z * (-a.lo.y) + a.lo.w * a.lo.x + (-a.lo.x) * a.lo.w) = 0
        repeat (first | rw [hnm] | rw [hmn] | rw [hdn])
        rw [int_mul_comm a.hi.z a.hi.y, int_mul_comm a.hi.x a.hi.w, int_mul_comm a.lo.z a.lo.y, int_mul_comm a.lo.x a.lo.w]
        exact mpoly_eq (fun | 0 => a.hi.y * a.hi.z | 1 => a.hi.w * a.hi.x | 2 => a.lo.y * a.lo.z | _ => a.lo.w * a.lo.x) (.add (.add (.add (.add (.var 0) (.neg (.var 0))) (.var 1)) (.neg (.var 1))) (.add (.add (.add (.var 2) (.neg (.var 2))) (.var 3)) (.neg (.var 3)))) (.const 0) rfl
    · rcases nat_le7_cases hv7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 (Nat.le_trans hlt (nat_le_of_ble rfl)))
      · exact False.elim (nat_lt_irrefl 7 hlt)
  cases nat_trichotomy i j with
  | inl h => exact hlt_zero i j h hj
  | inr h =>
    cases h with
    | inl heq => exact False.elim (hne heq)
    | inr hgt => rw [oDot_symm]; exact hlt_zero j i hgt hi

/-- **Headline Theorem 10 (`octonion_left8_gram_eq_norm_I8`)**:
Full **8×8** scaled orthogonality `L₈(a)ᵀ L₈(a) = N(a) I₈` for ALL `a : OctZ`! -/
theorem octonion_left8_gram_eq_norm_I8 (a : OctZ) :
    (oDot (oColTuple a 0) (oColTuple a 0) = oNorm a ∧
     oDot (oColTuple a 1) (oColTuple a 1) = oNorm a ∧
     oDot (oColTuple a 2) (oColTuple a 2) = oNorm a ∧
     oDot (oColTuple a 3) (oColTuple a 3) = oNorm a ∧
     oDot (oColTuple a 4) (oColTuple a 4) = oNorm a ∧
     oDot (oColTuple a 5) (oColTuple a 5) = oNorm a ∧
     oDot (oColTuple a 6) (oColTuple a 6) = oNorm a ∧
     oDot (oColTuple a 7) (oColTuple a 7) = oNorm a) ∧
    (∀ i j : Fin 8, i.val ≠ j.val → oDot (oColTuple a i.val) (oColTuple a j.val) = 0) := by
  refine ⟨⟨by rw [oColTuple_eq_vec a 0 (nat_zero_le 7), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 1 (nat_le_of_ble rfl), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 2 (nat_le_of_ble rfl), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 3 (nat_le_of_ble rfl), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 4 (nat_le_of_ble rfl), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 5 (nat_le_of_ble rfl), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 6 (nat_le_of_ble rfl), oDot_diag_norm],
           by rw [oColTuple_eq_vec a 7 (Nat.le_refl 7), oDot_diag_norm]⟩, ?_⟩
  intro i j hne
  rw [oColTuple_eq_vec a i.val (Nat.le_of_lt_succ i.isLt), oColTuple_eq_vec a j.val (Nat.le_of_lt_succ j.isLt)]
  exact oDot_off_zero a i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hne

/-- **Headline Theorem 11 (`sedenion_cd4_zero_divisor_and_oct_cocycle`)**:
Exact `CD3` associator 3-cocycle obstruction `(e₁·e₂)·e₄ ≠ e₁·(e₂·e₄)` AND exact `CD4` sedenion
zero divisor `(e₁ + e₁₀)·(e₄ − e₁₅) = 0` with both factors having norm `2`! -/
theorem sedenion_cd4_zero_divisor_and_oct_cocycle :
    oMul (oMul (oBasis 1) (oBasis 2)) (oBasis 4) ≠ oMul (oBasis 1) (oMul (oBasis 2) (oBasis 4)) ∧
    let u : SedZ := { lo := oBasis 1, hi := oBasis 2 }
    let v : SedZ := { lo := oBasis 4, hi := { lo := ⟨0, 0, 0, 0⟩, hi := ⟨0, 0, 0, -1⟩ } }
    sNorm u = 2 ∧ sNorm v = 2 ∧ sMul u v = { lo := oZero, hi := oZero } := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro h
  have hz : (oMul (oMul (oBasis 1) (oBasis 2)) (oBasis 4)).hi.z =
      (oMul (oBasis 1) (oMul (oBasis 2) (oBasis 4))).hi.z :=
    congrArg (fun o => o.hi.z) h
  have hb : true = false := congrArg (fun z => match z with | Int.ofNat n => Nat.beq n 1 | Int.negSucc _ => false) hz
  exact Bool.noConfusion hb

/-! ## 6. Cross-Pollination Theorems from 8 Newly Deep-Harvested Repos (Theorems 12–20) -/

def sumSqZ : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqZ xs

def scale2SumSq : List Int → Int
  | [] => 0
  | x :: xs => (2 * x) * (2 * x) + scale2SumSq xs

private theorem scale2SumSq_eq_four : ∀ xs : List Int, scale2SumSq xs = 4 * sumSqZ xs
  | [] => rfl
  | x :: xs => by
    change (2 * x) * (2 * x) + scale2SumSq xs = 4 * (x * x + sumSqZ xs)
    rw [scale2SumSq_eq_four xs]
    exact mpoly_eq (fun | 0 => x | _ => sumSqZ xs)
      (.add (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))) (.mul (.const 4) (.var 1)))
      (.mul (.const 4) (.add (.mul (.var 0) (.var 0)) (.var 1))) rfl

/-- **Headline Theorem 12 (`inv_stereo_unit_sphere_identity`, `H2Q-MicroStream/sta_core.py`)**:
Arbitrary-dimension denominator-free inverse stereographic projection identity `ℝ^D → S^D`:
`∑ (2 x_i)² + (r² - 1)² = (r² + 1)²` where `r² = ∑ x_i²`! -/
theorem inv_stereo_unit_sphere_identity (xs : List Int) :
    scale2SumSq xs + (sumSqZ xs - 1) * (sumSqZ xs - 1) = (sumSqZ xs + 1) * (sumSqZ xs + 1) := by
  rw [scale2SumSq_eq_four xs]
  exact mpoly_eq (fun _ => sumSqZ xs)
    (.add (.mul (.const 4) (.var 0)) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
    (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) rfl

/-- **Headline Theorem 13 (`rank1_delta_contraction_and_divergence`, `das-distinction-foundations`)**:
Exact rank-1 delta-rule residual update `v - (s + α(v - s) n2) = (1 - α n2)(v - s)`, with strict
contraction witness (`α = 1, n2 = 1 → 0`) and amplification witness (`α = 3, n2 = 1 → -2e`)! -/
theorem rank1_delta_contraction_and_divergence (v s α n2 : Int) :
    v - (s + α * (v - s) * n2) = (1 - α * n2) * (v - s) ∧
    (1 - (1 : Int) * 1) = 0 ∧
    (1 - (3 : Int) * 1) = -2 :=
  ⟨mpoly_eq (fun | 0 => v | 1 => s | 2 => α | _ => n2)
      (.sub (.var 0) (.add (.var 1) (.mul (.mul (.var 2) (.sub (.var 0) (.var 1))) (.var 3))))
      (.mul (.sub (.const 1) (.mul (.var 2) (.var 3))) (.sub (.var 0) (.var 1))) rfl,
   rfl, rfl⟩

def iterInt (f : Int → Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => f (iterInt f n x)

def foldErrorSum (a b v : Int) : Nat → Int
  | 0 => 0
  | n + 1 => a * foldErrorSum a b v n + (a * v - v * b) * intPow b n

/-- **Headline Theorem 14 (`intertwining_fold_telescoping_error`, `quat-qft-sim/formal/Fold.lean`)**:
Exact operator-folding telescoping identity `a^N · v - v · b^N = ∑_{j=0}^{N-1} a^{N-1-j} (a·v - v·b) b^j`
(showing zero defect `a·v = v·b` preserves exact intertwining for all `N`). -/
theorem intertwining_fold_telescoping_error (a b v : Int) :
    ∀ n : Nat, intPow a n * v - v * intPow b n = foldErrorSum a b v n
  | 0 => by
    exact mpoly_eq (fun _ => v) (.sub (.mul (.const 1) (.var 0)) (.mul (.var 0) (.const 1))) (.const 0) rfl
  | n + 1 => by
    dsimp only [foldErrorSum, intPow]
    rw [← intertwining_fold_telescoping_error a b v n]
    exact mpoly_eq (fun | 0 => a | 1 => b | 2 => v | 3 => intPow a n | _ => intPow b n)
      (.sub (.mul (.mul (.var 3) (.var 0)) (.var 2)) (.mul (.var 2) (.mul (.var 4) (.var 1))))
      (.add (.mul (.var 0) (.sub (.mul (.var 3) (.var 2)) (.mul (.var 2) (.var 4))))
            (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 2) (.var 1))) (.var 4))) rfl

private theorem qMul_assoc (a b c : QuatZ) : qMul (qMul a b) c = qMul a (qMul b c) := by
  apply qMul_ext
  · let ew : Nat → Int := fun
      | 0 => a.w * b.w * c.w | 1 => a.x * b.x * c.w | 2 => a.y * b.y * c.w | 3 => a.z * b.z * c.w
      | 4 => a.w * b.x * c.x | 5 => a.x * b.w * c.x | 6 => a.y * b.z * c.x | 7 => a.z * b.y * c.x
      | 8 => a.w * b.y * c.y | 9 => a.x * b.z * c.y | 10 => a.y * b.w * c.y | 11 => a.z * b.x * c.y
      | 12 => a.w * b.z * c.z | 13 => a.x * b.y * c.z | 14 => a.y * b.x * c.z | _ => a.z * b.w * c.z
    change (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z) * c.w -
           (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y) * c.x -
           (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x) * c.y -
           (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w) * c.z =
           a.w * (b.w * c.w - b.x * c.x - b.y * c.y - b.z * c.z) -
           a.x * (b.w * c.x + b.x * c.w + b.y * c.z - b.z * c.y) -
           a.y * (b.w * c.y - b.x * c.z + b.y * c.w + b.z * c.x) -
           a.z * (b.w * c.z + b.x * c.y - b.y * c.x + b.z * c.w)
    repeat first | rw [int_sub_mul] | rw [int_add_mul] | rw [int_mul_sub] | rw [int_mul_add] | rw [← int_mul_assoc]
    exact mpoly_eq ew
      (.sub (.sub (.sub (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.var 3))
                              (.sub (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)))
                        (.add (.add (.sub (.var 8) (.var 9)) (.var 10)) (.var 11)))
                  (.add (.sub (.add (.var 12) (.var 13)) (.var 14)) (.var 15)))
      (.sub (.sub (.sub (.sub (.sub (.sub (.var 0) (.var 4)) (.var 8)) (.var 12))
                              (.sub (.add (.add (.var 5) (.var 1)) (.var 13)) (.var 9)))
                        (.add (.add (.sub (.var 10) (.var 14)) (.var 2)) (.var 6)))
                  (.add (.sub (.add (.var 15) (.var 11)) (.var 7)) (.var 3))) rfl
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

private theorem qMul_qConj_eq_scalar (p : QuatZ) :
    qMul p (qConj p) = { w := qNorm p, x := 0, y := 0, z := 0 } := by
  let env : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | _ => p.z
  apply qMul_ext
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.neg (.var 1)))) (.mul (.var 2) (.neg (.var 2)))) (.mul (.var 3) (.neg (.var 3))))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · exact mpoly_eq env
      (.sub (.add (.add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0))) (.mul (.var 2) (.neg (.var 3)))) (.mul (.var 3) (.neg (.var 2)))) (.const 0) rfl
  · exact mpoly_eq env
      (.add (.add (.sub (.mul (.var 0) (.neg (.var 2))) (.mul (.var 1) (.neg (.var 3)))) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.neg (.var 1)))) (.const 0) rfl
  · exact mpoly_eq env
      (.add (.sub (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.neg (.var 2)))) (.mul (.var 2) (.neg (.var 1)))) (.mul (.var 3) (.var 0))) (.const 0) rfl

private theorem qConj_mul_q_eq_scalar (p : QuatZ) :
    qMul (qConj p) p = { w := qNorm p, x := 0, y := 0, z := 0 } := by
  let env : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | _ => p.z
  apply qMul_ext
  · exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.var 1))) (.mul (.neg (.var 2)) (.var 2))) (.mul (.neg (.var 3)) (.var 3)))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · exact mpoly_eq env
      (.sub (.add (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 1)) (.var 0))) (.mul (.neg (.var 2)) (.var 3))) (.mul (.neg (.var 3)) (.var 2))) (.const 0) rfl
  · exact mpoly_eq env
      (.add (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.mul (.neg (.var 2)) (.var 0))) (.mul (.neg (.var 3)) (.var 1))) (.const 0) rfl
  · exact mpoly_eq env
      (.add (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.mul (.neg (.var 2)) (.var 1))) (.mul (.neg (.var 3)) (.var 0))) (.const 0) rfl

private theorem qMul_scalar_mid (p r : QuatZ) (s : Int) :
    qMul p (qMul { w := s, x := 0, y := 0, z := 0 } r) =
    { w := s * (qMul p r).w, x := s * (qMul p r).x,
      y := s * (qMul p r).y, z := s * (qMul p r).z } := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => r.w | 5 => r.x | 6 => r.y | 7 => r.z | _ => s
  apply qMul_ext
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

private theorem qNorm_mul_id (p q : QuatZ) : qNorm (qMul p q) = qNorm p * qNorm q := by
  have h1 : qNorm (qMul p q) = (qMul (qMul p q) (qConj (qMul p q))).w :=
    (congrArg QuatZ.w (qMul_qConj_eq_scalar (qMul p q))).symm
  rw [h1, qConj_mul_anti, qMul_assoc p q (qMul (qConj q) (qConj p)),
      ← qMul_assoc q (qConj q) (qConj p), qMul_qConj_eq_scalar q,
      qMul_scalar_mid p (qConj p) (qNorm q)]
  dsimp only
  rw [congrArg QuatZ.w (qMul_qConj_eq_scalar p), int_mul_comm]

private theorem qNorm_conj_eq (p : QuatZ) : qNorm (qConj p) = qNorm p := by
  let env : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | _ => p.z
  exact mpoly_eq env
    (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1)))) (.mul (.neg (.var 2)) (.neg (.var 2)))) (.mul (.neg (.var 3)) (.neg (.var 3))))
    (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl

private theorem qMul_one_right (p : QuatZ) : qMul p { w := 1, x := 0, y := 0, z := 0 } = p := by
  let env : Nat → Int := fun | 0 => p.w | 1 => p.x | 2 => p.y | _ => p.z
  apply qMul_ext
  · exact mpoly_eq env (.sub (.sub (.sub (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 0) rfl
  · exact mpoly_eq env (.sub (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 1) rfl
  · exact mpoly_eq env (.add (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 1))) (.mul (.var 3) (.const 0))) (.var 2) rfl
  · exact mpoly_eq env (.add (.sub (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 1))) (.var 3) rfl

private theorem qMul_scale_right_w (p q : QuatZ) (s : Int) :
    (qMul p { w := s * q.w, x := s * q.x, y := s * q.y, z := s * q.z }).w = s * (qMul p q).w := by
  let env : Nat → Int := fun
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z | _ => s
  exact mpoly_eq env
    (.sub (.sub (.sub (.mul (.var 0) (.mul (.var 8) (.var 4))) (.mul (.var 1) (.mul (.var 8) (.var 5))))
                (.mul (.var 2) (.mul (.var 8) (.var 6)))) (.mul (.var 3) (.mul (.var 8) (.var 7))))
    (.mul (.var 8) (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
                                (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) rfl

/-- **Headline Theorem 15 (`su2_overrelax_preserves_staple_trace`, `quat-qft-sim/exp_q2_lgt.py`)**:
Exact quaternion microcanonical overrelaxation: for ANY `U V : QuatZ` with `qNorm V = 1` and ANY
scalar `s : Int` (staple `S = s • V`), `U' = conj(V) · conj(U) · conj(V)` preserves BOTH
`qNorm U' = qNorm U` and exact Wilson trace `(U' · S).w = (U · S).w`! -/
theorem su2_overrelax_preserves_staple_trace (U V : QuatZ) (s : Int) (hV : qNorm V = 1) :
    let U' := qMul (qMul (qConj V) (qConj U)) (qConj V)
    let S : QuatZ := { w := s * V.w, x := s * V.x, y := s * V.y, z := s * V.z }
    qNorm U' = qNorm U ∧ (qMul U' S).w = (qMul U S).w := by
  refine ⟨?_, ?_⟩
  · rw [qNorm_mul_id, qNorm_mul_id, qNorm_conj_eq, qNorm_conj_eq, hV, int_one_mul, int_mul_one]
  · rw [qMul_scale_right_w, qMul_scale_right_w]
    rw [qMul_assoc (qMul (qConj V) (qConj U)) (qConj V) V, qConj_mul_q_eq_scalar V, hV,
        qMul_one_right, ← qConj_mul_anti U V]
    rfl

def Mat4 := Nat → Nat → Int

def matMul4 (A B : Mat4) : Mat4 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def matTrans4 (A : Mat4) : Mat4 := fun i j => A j i

def omega4 : Mat4 := fun
  | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0

def shearM4 : Mat4 := fun
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 0, 3 => 1 | _, _ => 0

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det4 (M : Mat4) : Int :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

/-- **Headline Theorem 16 (`two_shear_det_one_not_symplectic`, `das-tensegrity-os`)**:
Full `4×4` integer matrix counterexample `M = [[I, A], [0, I]]` (`A = [[0, 1], [0, 0]] ≠ Aᵀ`)
proving `det4 M = 1` yet `Mᵀ Ω M ≠ Ω` (explicit defect `(Mᵀ Ω M) 2 3 = -1 ≠ 0` and `(3,2) = 1 ≠ 0`)! -/
theorem two_shear_det_one_not_symplectic :
    let G := matMul4 (matMul4 (matTrans4 shearM4) omega4) shearM4
    det4 shearM4 = 1 ∧
    G 2 3 = -1 ∧
    G 3 2 = 1 ∧
    G 2 3 ≠ omega4 2 3 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  have hb : false = true := congrArg (fun z => match z with | Int.ofNat n => Nat.beq n 0 | Int.negSucc _ => false) h
  exact Bool.noConfusion hb

def sumPosPartZ : List Int → Int
  | [] => 0
  | x :: xs =>
    (match x with | Int.ofNat n => Int.ofNat n | Int.negSucc _ => 0) + sumPosPartZ xs

/-- **Headline Theorem 17 (`mean_masking_vs_positive_part_regression`, `das-autoevolve-agi/heldout_v2.py`)**:
For EVERY `xs : List Int`, `sumListZ xs ≤ sumPosPartZ xs`; concrete witness `[9, -3, -3, -3]`
has `sum = 0` (masked to zero by `max(0, mean)`) while `sumPosPartZ = 9 > 0`! -/
theorem mean_masking_vs_positive_part_regression :
    (∀ xs : List Int, sumListZ xs ≤ sumPosPartZ xs) ∧
    sumListZ [9, -3, -3, -3] = 0 ∧
    sumPosPartZ [9, -3, -3, -3] = 9 ∧
    (0 : Int) < sumPosPartZ [9, -3, -3, -3] := by
  refine ⟨?_, rfl, rfl, Int.NonNeg.mk 8⟩
  intro xs; induction xs with
  | nil => exact int_le_refl 0
  | cons x rest ih =>
    have hx : x ≤ (match x with | Int.ofNat n => Int.ofNat n | Int.negSucc _ => 0) := by
      cases x with
      | ofNat n => exact int_le_refl _
      | negSucc n =>
        change Int.NonNeg ((0 : Int) - Int.negSucc n)
        rw [int_sub_eq_add_neg]; change Int.NonNeg (0 + Int.ofNat (n + 1)); rw [int_zero_add]
        exact Int.NonNeg.mk (n + 1)
    exact int_add_le_add hx ih

/-- **Headline Theorem 18 (`atomic_budget_reservation_invariant`, `rlm` audit)**:
Atomic pre-deduction ledger invariant `spent + reserved ≤ budget` is preserved under BOTH
`reserve(cost)` (`cost ≤ budget - (spent + reserved)`) and `settle(cost, actual)` (`actual ≤ cost`),
whereas post-hoc checking permits overshoot (`4 + 4 = 8 > 5`). -/
theorem atomic_budget_reservation_invariant (spent reserved budget cost actual : Nat)
    (hinv : spent + reserved ≤ budget)
    (hfit : spent + reserved + cost ≤ budget)
    (hact : actual ≤ cost)
    (hres : cost ≤ reserved) :
    (spent + (reserved + cost) ≤ budget) ∧
    ((spent + actual) + (reserved - cost) ≤ budget) ∧
    (4 + 4 > 5 ∧ 4 ≤ 5) := by
  refine ⟨by rw [← nat_add_assoc]; exact hfit, ?_, ⟨nat_le_of_ble rfl, nat_le_of_ble rfl⟩⟩
  have h1 : (spent + actual) + (reserved - cost) ≤ (spent + cost) + (reserved - cost) :=
    Nat.add_le_add_right (Nat.add_le_add_left hact spent) _
  have h2 : (spent + cost) + (reserved - cost) = spent + ((reserved - cost) + cost) := by
    rw [nat_add_assoc, nat_add_comm cost (reserved - cost)]
  rw [h2, nat_sub_add_cancel hres] at h1
  exact Nat.le_trans h1 hinv

def cyclicRemAux (fuel x D : Nat) : Nat :=
  match fuel with
  | 0 => x
  | k + 1 => match Nat.ble D x with | true => cyclicRemAux k (x - D) D | false => x

/-- Pure-structural cyclic position shift (agrees with `x % D` for `D ≥ 1`, zero `WellFounded` axioms). -/
def cyclicSlot (x D : Nat) : Nat :=
  match D with
  | 0 => x
  | d + 1 => cyclicRemAux (x + 1) x (d + 1)

private theorem cyclicRemAux_ge (fuel x D : Nat) (h : D ≤ x) :
    cyclicRemAux (fuel + 1) x D = cyclicRemAux fuel (x - D) D := by
  have hb : Nat.ble D x = true := by
    revert x h; induction D with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro x hx; cases x with
      | zero => exact nomatch hx
      | succ y => exact ih y (Nat.le_of_succ_le_succ hx)
  change (match Nat.ble D x with | true => cyclicRemAux fuel (x - D) D | false => x) = cyclicRemAux fuel (x - D) D
  rw [hb]

private theorem cyclicRemAux_extra : ∀ (fuel1 fuel2 x D : Nat),
    x < fuel1 * D → x < fuel2 * D → D > 0 →
    cyclicRemAux fuel1 x D = cyclicRemAux fuel2 x D
  | 0, _, x, _, h1, _, _ => by change x < 0 * _ at h1; rw [nat_zero_mul] at h1; exact nomatch h1
  | _, 0, x, _, _, h2, _ => by change x < 0 * _ at h2; rw [nat_zero_mul] at h2; exact nomatch h2
  | f1 + 1, f2 + 1, x, D, h1, h2, hD => by
    unfold cyclicRemAux
    cases hb : Nat.ble D x with
    | false => rfl
    | true =>
      have hle : D ≤ x := nat_le_of_ble hb
      have hsub1 : x - D < f1 * D := by
        have hx : (x - D) + D = x := nat_sub_add_cancel hle
        rw [← hx] at h1
        have hs : (f1 + 1) * D = f1 * D + D := nat_succ_mul f1 D
        rw [hs] at h1
        exact (by
          cases nat_lt_or_ge (x - D) (f1 * D) with
          | inl ok => exact ok
          | inr bad =>
            have : f1 * D + D ≤ (x - D) + D := Nat.add_le_add_right bad D
            exact False.elim (nat_lt_irrefl _ (Nat.le_trans h1 this)))
      have hsub2 : x - D < f2 * D := by
        have hx : (x - D) + D = x := nat_sub_add_cancel hle
        rw [← hx] at h2
        have hs : (f2 + 1) * D = f2 * D + D := nat_succ_mul f2 D
        rw [hs] at h2
        exact (by
          cases nat_lt_or_ge (x - D) (f2 * D) with
          | inl ok => exact ok
          | inr bad =>
            have : f2 * D + D ≤ (x - D) + D := Nat.add_le_add_right bad D
            exact False.elim (nat_lt_irrefl _ (Nat.le_trans h2 this)))
      exact cyclicRemAux_extra f1 f2 (x - D) D hsub1 hsub2 hD

private theorem nat_lt_succ_mul (x d : Nat) : x < (x + 1) * (d + 1) := by
  have : x + 1 ≤ (x + 1) * (d + 1) := by
    rw [nat_mul_succ]
    have h1 : x + 1 = 0 + (x + 1) := (nat_zero_add (x + 1)).symm
    exact Nat.le_add_left (x + 1) ((x + 1) * d)
  exact this

private theorem nat_add_sub_cancel_r (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih => rw [← nat_add_assoc a k 1, Nat.succ_sub_succ (a + k) k]; exact ih

/-- **Headline Theorem 19 (`hdc_cyclic_wraparound_collision`, `das-vital-agi`)**:
Because cyclic shift permutation satisfies `P^D = I`, positions `1` and `1 + D` collide identically
under `cyclicSlot` for ALL `D : Nat` (plus concrete `Nat.mod` witness `(1 + 10240) % 10240 = 1 % 10240`
at `D = 10240`), giving zero-distance sequence swap collision. -/
theorem hdc_cyclic_wraparound_collision (D : Nat) :
    cyclicSlot (1 + D) D = cyclicSlot 1 D ∧
    (1 + 10240) % 10240 = 1 % 10240 := by
  refine ⟨?_, rfl⟩
  cases D with
  | zero => rfl
  | succ d =>
    change cyclicRemAux (1 + (d + 1) + 1) (1 + (d + 1)) (d + 1) = cyclicRemAux (1 + 1) 1 (d + 1)
    have hle : d + 1 ≤ 1 + (d + 1) := Nat.le_add_left (d + 1) 1
    rw [cyclicRemAux_ge (1 + (d + 1)) (1 + (d + 1)) (d + 1) hle, nat_add_sub_cancel_r 1 (d + 1)]
    have hf1 : 1 < (1 + (d + 1)) * (d + 1) := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right 1 d)) (nat_lt_succ_mul (1 + d) d)
    have hf2 : 1 < (1 + 1) * (d + 1) := nat_lt_succ_mul 1 d
    exact cyclicRemAux_extra (1 + (d + 1)) (1 + 1) 1 (d + 1) hf1 hf2 (Nat.succ_le_succ (nat_zero_le d))

def edges9Q : List (Nat × Nat × Nat) :=
  [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (1, 5, 6), (2, 7, 8)]

def hitsEdge (c : List Nat) (e : Nat × Nat × Nat) : Bool :=
  c.any (fun v => Nat.beq v e.1 || Nat.beq v e.2.1 || Nat.beq v e.2.2)

/-- **Headline Theorem 20 (`greedy_vs_opt_hitting_set_9q`, `das-quantum-advantage`)**:
Exact 9Q CCZ-IQP hypergraph witness where greedy `{0, 1, 2}` (`r = 3`, `2³ = 8` branches) and
optimal `{1, 2}` (`r = 2`, `2² = 4` branches) cover all 6 cubic hyperedges, NO singleton `{v}`
(`v ≤ 8`) covers all 6 hyperedges (certifying `r = 2` is truly minimum!), and `2² < 2³` (`4 < 8`)! -/
theorem greedy_vs_opt_hitting_set_9q :
    edges9Q.all (hitsEdge [0, 1, 2]) = true ∧
    edges9Q.all (hitsEdge [1, 2]) = true ∧
    checkAllLe (fun v => !(edges9Q.all (hitsEdge [v]))) 8 = true ∧
    ([1, 2] : List Nat).length < ([0, 1, 2] : List Nat).length ∧
    (2 ^ 2 : Nat) < 2 ^ 3 :=
  ⟨rfl, rfl, rfl, nat_le_of_ble rfl, nat_le_of_ble rfl⟩

end DAS.MathToolkit.M30
