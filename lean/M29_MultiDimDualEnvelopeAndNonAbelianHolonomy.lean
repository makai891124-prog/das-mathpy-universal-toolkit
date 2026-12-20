/-!
# M29_MultiDimDualEnvelopeAndNonAbelianHolonomy.lean

**MULTI-DIMENSIONAL DUAL ENVELOPE, NON-ABELIAN `Q₈` HOLONOMY, SCHUR-COMPLEMENT ENERGY,
SIGNED-CYCLE VERTEX-POTENTIAL DUALITY & DISCRETE ABEL SINGLE-CROSSING (`M29`)**

Cycle 2 extension closing `M28`'s 1D `Nat`-slope and abelian-holonomy boundaries,
cross-pollinated constructively (zero external imports, `Mathlib`-free) from:
- `Xinghan-Project` (`arithmetic/r27shape.md` Schur-complement energy & `AxisSwap`;
  `arithmetic/lean/Hpq18mSignPrice.lean` signed-edge vertex-potential duality);
- `finite-simple-group-obstruction-forcing` (`lean/SpectralSieveAndSingleCrossing.lean`
  discrete Abel single-crossing moments & `lean/ZeroAxiomCore.lean` literal `[]` style);
- `DAS-AGI` (non-commutative Hamilton `Q₈` ordered path holonomy);
- `das-hypercomplex-matrix-agi` (`L(q)ᵀ L(q) = N(q) I₄` scaled-orthogonality left-envelope);
- `HyperSSM` (non-commutative affine pair scan `(a2, b2) ∘ (a1, b1)`);
- `qwen4-hyperstream` (speculative token-drop TV bias identity negative control);
- `gr-qc` (pure-gauge covariance separating canonical vs. mechanical momentum).

Zero external imports (`Mathlib`-free), **literal zero-axiom** (`[]` — zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorry`, zero `admit`, zero
`native_decide`, zero custom axioms) Lean 4.36.0 formalization of 16 headline theorems.
-/

namespace DAS.MathToolkit.M29

/-! ## 0. Self-Contained Literal Zero-Axiom `Nat` / `Int` / `MPoly` Micro-Kernel (`[]`) -/

private theorem nat_add_zero : ∀ a : Nat, a + 0 = a | _ => rfl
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
  | 0 => (nat_zero_add a).symm
  | b + 1 => by rw [Nat.add_succ, nat_add_comm a b, nat_succ_add]
private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← nat_add_assoc, nat_add_comm a b, nat_add_assoc]
private theorem nat_add_right_comm (a b c : Nat) : (a + b) + c = (a + c) + b := by
  rw [nat_add_assoc, nat_add_comm b c, ← nat_add_assoc]
private theorem nat_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, c + 1, h => nat_add_right_cancel (c := c) (Nat.succ.inj h)
private theorem nat_mul_zero : ∀ a : Nat, a * 0 = 0 | _ => rfl
private theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; rw [nat_zero_mul a]
private theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b, nat_add_assoc, nat_add_left_comm b a 1, ← nat_add_assoc]
private theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (nat_zero_mul a).symm
  | b + 1 => by change a * b + a = (b + 1) * a; rw [nat_mul_comm a b, nat_succ_mul]
private theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]
private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add, nat_mul_comm c a, nat_mul_comm c b]
private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add]

/-! Tiny reflective Nat additive AC normalizer (`[]`, zero `ac_rfl` / `simp`!) -/
private inductive NAdd where
  | v : Nat → NAdd
  | add : NAdd → NAdd → NAdd

private def NAdd.eval (env : Nat → Nat) : NAdd → Nat
  | .v i => env i
  | .add a b => a.eval env + b.eval env

private def nIns (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: nIns x ys

private def nMerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => nIns x (nMerge xs ys)

private def NAdd.norm : NAdd → List Nat
  | .v i => [i]
  | .add a b => nMerge a.norm b.norm

private def evalNList (env : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => env i + evalNList env is

private theorem evalNIns (env : Nat → Nat) (x : Nat) :
    ∀ xs : List Nat, evalNList env (nIns x xs) = env x + evalNList env xs
  | [] => rfl
  | y :: ys => by
    unfold nIns
    cases Nat.ble x y with
    | true => rfl
    | false =>
      change env y + evalNList env (nIns x ys) = env x + (env y + evalNList env ys)
      rw [evalNIns env x ys, nat_add_left_comm]

private theorem evalNMerge (env : Nat → Nat) :
    ∀ xs ys : List Nat, evalNList env (nMerge xs ys) = evalNList env xs + evalNList env ys
  | [], ys => by change evalNList env ys = 0 + evalNList env ys; exact (nat_zero_add _).symm
  | x :: xs, ys => by
    change evalNList env (nIns x (nMerge xs ys)) = (env x + evalNList env xs) + evalNList env ys
    rw [evalNIns, evalNMerge env xs ys, nat_add_assoc]

private theorem evalNAdd (env : Nat → Nat) :
    ∀ e : NAdd, evalNList env e.norm = e.eval env
  | .v i => nat_add_zero (env i)
  | .add a b => by rw [NAdd.norm, evalNMerge, evalNAdd env a, evalNAdd env b]; rfl

private theorem nat_ac_eq (env : Nat → Nat) (e1 e2 : NAdd) (h : e1.norm = e2.norm) :
    e1.eval env = e2.eval env := by
  rw [← evalNAdd env e1, h, evalNAdd env e2]

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have step1 : ∀ {x y : Nat} (z : Nat), x ≤ y → x + z ≤ y + z := by
    intro x y z hxy
    induction z with
    | zero => exact hxy
    | succ z ih => exact Nat.succ_le_succ ih
  have step2 : ∀ (x : Nat) {y z : Nat}, y ≤ z → x + y ≤ x + z := by
    intro x y z hyz
    induction hyz with
    | refl => exact Nat.le.refl
    | step _ ih => exact Nat.le.step ih
  exact Nat.le_trans (step1 c h1) (step2 b h2)

private theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => by
    cases b with
    | zero => rfl
    | succ b => exact Nat.zero_sub (b + 1)
  | a + 1, 0, h => False.elim (Nat.not_lt_zero a h)
  | a + 1, b + 1, h => by
    have : Nat.succ a - Nat.succ b = a - b := Nat.succ_sub_succ a b
    rw [this]; exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_lt_zero b h)
  | a + 1, b + 1, h => by
    have hs : Nat.succ a - Nat.succ b = a - b := Nat.succ_sub_succ a b
    rw [hs, Nat.add_succ, nat_sub_add_cancel (Nat.le_of_succ_le_succ h)]

private theorem nat_add_lt_add_left : ∀ (a : Nat) {b c : Nat}, b < c → a + b < a + c
  | 0, _, _, h => by rw [nat_zero_add, nat_zero_add]; exact h
  | a + 1, _, _, h => by
    rw [nat_succ_add, nat_succ_add]; exact Nat.succ_lt_succ (nat_add_lt_add_left a h)

private theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => exact Or.inl (Nat.zero_le b)
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (a + 1))
    | succ b =>
      cases ih b with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

private theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
    match nat_lt_or_ge a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_sub_pos_of_lt : ∀ {a b : Nat}, a < b → 1 ≤ b - a
  | a, b, h => by
    have hadd := nat_sub_add_cancel (Nat.le_of_lt h)
    cases hsub : b - a with
    | zero =>
      rw [hsub, nat_zero_add] at hadd
      exact False.elim (Nat.not_lt_of_ge (by rw [hadd]; exact Nat.le.refl) h)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-! ### Constructive `Int` via `Int.subNatNat` (`[]`) -/

private def iPos : Int → Nat | Int.ofNat n => n | Int.negSucc _ => 0
private def iNeg : Int → Nat | Int.ofNat _ => 0 | Int.negSucc n => n + 1

private theorem subNatNat_of_ge {m n : Nat} (h : n ≤ m) :
    Int.subNatNat m n = Int.ofNat (m - n) := by
  unfold Int.subNatNat
  rw [nat_sub_eq_zero_of_le h]

private theorem subNatNat_of_lt {m n : Nat} (h : m < n) :
    Int.subNatNat m n = Int.negSucc (n - m - 1) := by
  unfold Int.subNatNat
  have hp : 1 ≤ n - m := nat_sub_pos_of_lt h
  cases hk : n - m with
  | zero =>
    rw [hk] at hp; exact False.elim (Nat.not_lt_zero 0 hp)
  | succ k => rfl

private theorem subNatNat_eq_of_add_eq {a b c d : Nat} (heq : a + d = b + c) :
    Int.subNatNat a b = Int.subNatNat c d := by
  cases nat_lt_or_ge a b with
  | inr hba =>
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_ge hba, subNatNat_of_ge hdc]
      apply congrArg Int.ofNat
      apply nat_add_right_cancel (c := b + d)
      calc
        (a - b) + (b + d) = ((a - b) + b) + d := (nat_add_assoc _ _ _).symm
        _ = a + d := by rw [nat_sub_add_cancel hba]
        _ = b + c := heq
        _ = b + ((c - d) + d) := by rw [nat_sub_add_cancel hdc]
        _ = (c - d) + (b + d) := by rw [nat_add_left_comm]
    | inl hlt =>
      have h1 : a + c < a + d := nat_add_lt_add_left a hlt
      have h2 : b + c ≤ a + c := nat_add_le_add hba Nat.le.refl
      rw [heq] at h1
      exact False.elim (Nat.not_lt_of_ge h2 h1)
  | inl hlt1 =>
    cases nat_lt_or_ge c d with
    | inr hdc =>
      have h1 : c + a < c + b := nat_add_lt_add_left c hlt1
      have h2 : d + a ≤ c + a := nat_add_le_add hdc Nat.le.refl
      rw [nat_add_comm c b, ← heq, nat_add_comm a d] at h1
      exact False.elim (Nat.not_lt_of_ge h2 h1)
    | inl hlt2 =>
      rw [subNatNat_of_lt hlt1, subNatNat_of_lt hlt2]
      apply congrArg Int.negSucc
      apply nat_add_right_cancel (c := 1 + a + c)
      have hp1 := nat_sub_pos_of_lt hlt1
      have hp2 := nat_sub_pos_of_lt hlt2
      calc
        (b - a - 1) + (1 + a + c) = ((b - a - 1) + 1) + a + c := by
          rw [← nat_add_assoc, ← nat_add_assoc]
        _ = ((b - a) + a) + c := by rw [nat_sub_add_cancel hp1]
        _ = b + c := by rw [nat_sub_add_cancel (Nat.le_of_lt hlt1)]
        _ = a + d := heq.symm
        _ = a + ((d - c) + c) := by rw [nat_sub_add_cancel (Nat.le_of_lt hlt2)]
        _ = (d - c) + a + c := by rw [nat_add_left_comm a (d - c) c, nat_add_assoc]
        _ = ((d - c - 1) + 1) + a + c := by rw [nat_sub_add_cancel hp2]
        _ = (d - c - 1) + (1 + a + c) := by rw [nat_add_assoc, nat_add_assoc, nat_add_assoc]

private theorem int_eq_subNatNat : ∀ z : Int, z = Int.subNatNat (iPos z) (iNeg z)
  | Int.ofNat n => by change Int.ofNat n = Int.subNatNat n 0; rw [subNatNat_of_ge (Nat.zero_le n)]; rfl
  | Int.negSucc n => by
    change Int.negSucc n = Int.subNatNat 0 (n + 1)
    rw [subNatNat_of_lt (Nat.succ_le_succ (Nat.zero_le n))]; rfl

private theorem int_neg_subNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  cases nat_lt_or_ge a b with
  | inl hlt =>
    rw [subNatNat_of_lt hlt, subNatNat_of_ge (Nat.le_of_lt hlt)]
    change Int.ofNat ((b - a - 1) + 1) = Int.ofNat (b - a)
    exact congrArg Int.ofNat (nat_sub_add_cancel (nat_sub_pos_of_lt hlt))
  | inr hba =>
    rw [subNatNat_of_ge hba]
    cases nat_lt_or_ge b a with
    | inl hlt =>
      rw [subNatNat_of_lt hlt]
      have hp := nat_sub_pos_of_lt hlt
      have hsucc : a - b = (a - b - 1) + 1 := (nat_sub_add_cancel hp).symm
      rw [hsucc]; rfl
    | inr hab =>
      rw [subNatNat_of_ge hab]
      have hz1 : a - b = 0 := nat_sub_eq_zero_of_le hab
      have hz2 : b - a = 0 := nat_sub_eq_zero_of_le hba
      rw [hz1, hz2]; rfl

private theorem ofNat_eq_subNatNat_zero (n : Nat) : Int.ofNat n = Int.subNatNat n 0 := by
  rw [subNatNat_of_ge (Nat.zero_le n)]; rfl

private theorem int_add_subNatNat (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases nat_lt_or_ge a b with
  | inr hba =>
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_ge hba, subNatNat_of_ge hdc]
      change Int.ofNat ((a - b) + (c - d)) = Int.subNatNat (a + c) (b + d)
      rw [ofNat_eq_subNatNat_zero]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      calc
        ((a - b) + (c - d)) + (b + d) = ((a - b) + b) + ((c - d) + d) := by
          rw [nat_add_assoc, nat_add_left_comm (c - d) b d, ← nat_add_assoc]
        _ = a + c := by rw [nat_sub_add_cancel hba, nat_sub_add_cancel hdc]
    | inl hlt =>
      rw [subNatNat_of_ge hba, subNatNat_of_lt hlt]
      change Int.subNatNat (a - b) ((d - c - 1) + 1) = Int.subNatNat (a + c) (b + d)
      rw [nat_sub_add_cancel (nat_sub_pos_of_lt hlt)]
      apply subNatNat_eq_of_add_eq
      calc
        (a - b) + (b + d) = ((a - b) + b) + d := (nat_add_assoc _ _ _).symm
        _ = a + d := by rw [nat_sub_add_cancel hba]
        _ = a + ((d - c) + c) := by rw [nat_sub_add_cancel (Nat.le_of_lt hlt)]
        _ = (d - c) + (a + c) := nat_add_left_comm a (d - c) c
  | inl hlt1 =>
    rw [subNatNat_of_lt hlt1]
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_ge hdc]
      change Int.subNatNat (c - d) ((b - a - 1) + 1) = Int.subNatNat (a + c) (b + d)
      rw [nat_sub_add_cancel (nat_sub_pos_of_lt hlt1)]
      apply subNatNat_eq_of_add_eq
      calc
        (c - d) + (b + d) = ((c - d) + d) + b := by rw [nat_add_comm b d, ← nat_add_assoc]
        _ = c + b := by rw [nat_sub_add_cancel hdc]
        _ = ((b - a) + a) + c := by rw [nat_sub_add_cancel (Nat.le_of_lt hlt1), nat_add_comm]
        _ = (b - a) + (a + c) := nat_add_assoc _ _ _
    | inl hlt2 =>
      rw [subNatNat_of_lt hlt2]
      change Int.negSucc ((b - a - 1) + (d - c - 1) + 1) = Int.subNatNat (a + c) (b + d)
      have hpos : 0 < ((b - a - 1) + 1) + ((d - c - 1) + 1) := by
        rw [Nat.add_succ]; exact Nat.succ_le_succ (Nat.zero_le _)
      have hns : Int.negSucc ((b - a - 1) + (d - c - 1) + 1) =
          Int.subNatNat 0 (((b - a - 1) + 1) + ((d - c - 1) + 1)) := by
        rw [subNatNat_of_lt hpos]
        apply congrArg Int.negSucc
        have heq_n : ((b - a - 1) + 1) + ((d - c - 1) + 1) =
            ((b - a - 1) + (d - c - 1) + 1) + 1 := by
          rw [nat_add_assoc (b - a - 1) 1, nat_add_left_comm 1 (d - c - 1) 1, ← nat_add_assoc]
        rw [heq_n]; rfl
      rw [hns, nat_sub_add_cancel (nat_sub_pos_of_lt hlt1),
          nat_sub_add_cancel (nat_sub_pos_of_lt hlt2)]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      calc
        b + d = ((b - a) + a) + ((d - c) + c) := by
          rw [nat_sub_add_cancel (Nat.le_of_lt hlt1), nat_sub_add_cancel (Nat.le_of_lt hlt2)]
        _ = ((b - a) + (d - c)) + (a + c) := by
          rw [nat_add_assoc, nat_add_left_comm a (d - c) c, ← nat_add_assoc]

private theorem int_mul_subNatNat (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  have hmul_eq : ∀ x y u v : Nat, x ≤ y → u ≤ v →
      (y - x) * (v - u) + (y * u + x * v) = y * v + x * u := by
    intro x y u v hxy huv
    have h1 := nat_sub_add_cancel hxy
    have h2 := nat_sub_add_cancel huv
    let env : Nat → Nat := fun
      | 0 => (y - x) * (v - u) | 1 => (y - x) * u | 2 => x * (v - u) | _ => x * u
    calc
      (y - x) * (v - u) + (y * u + x * v)
        = (y - x) * (v - u) + (((y - x) + x) * u + x * ((v - u) + u)) := by rw [h1, h2]
      _ = (y - x) * (v - u) + (((y - x) * u + x * u) + (x * (v - u) + x * u)) := by
          rw [nat_add_mul, nat_mul_add]
      _ = (((y - x) * (v - u) + (y - x) * u) + (x * (v - u) + x * u)) + x * u :=
          nat_ac_eq env
            (.add (.v 0) (.add (.add (.v 1) (.v 3)) (.add (.v 2) (.v 3))))
            (.add (.add (.add (.v 0) (.v 1)) (.add (.v 2) (.v 3))) (.v 3)) rfl
      _ = ((y - x) * ((v - u) + u) + x * ((v - u) + u)) + x * u := by
          rw [← nat_mul_add, ← nat_mul_add]
      _ = ((y - x) + x) * ((v - u) + u) + x * u := by rw [← nat_add_mul]
      _ = y * v + x * u := by rw [h1, h2]
  have hneg : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n := by
    intro n; cases n with
    | zero => rfl
    | succ k => rw [subNatNat_of_lt (Nat.succ_le_succ (Nat.zero_le k))]; rfl
  cases nat_lt_or_ge a b with
  | inr hba =>
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_ge hba, subNatNat_of_ge hdc]
      change Int.ofNat ((a - b) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [ofNat_eq_subNatNat_zero]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have hm := hmul_eq b a d c hba hdc
      rw [nat_add_comm (a * d) (b * c), nat_add_comm (a * c) (b * d)] at hm ⊢
      exact hm
    | inl hlt =>
      rw [subNatNat_of_ge hba, subNatNat_of_lt hlt]
      change Int.negOfNat ((a - b) * ((d - c - 1) + 1)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [nat_sub_add_cancel (nat_sub_pos_of_lt hlt), hneg]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have hm := hmul_eq b a c d hba (Nat.le_of_lt hlt)
      rw [nat_add_comm (a * c) (b * d), nat_add_comm (a * d) (b * c)] at hm ⊢
      exact hm.symm
  | inl hlt1 =>
    rw [subNatNat_of_lt hlt1]
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_ge hdc]
      change Int.negOfNat (((b - a - 1) + 1) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [nat_sub_add_cancel (nat_sub_pos_of_lt hlt1), hneg]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have hm := hmul_eq a b d c (Nat.le_of_lt hlt1) hdc
      rw [nat_add_comm (b * c) (a * d), nat_add_comm (b * d) (a * c)] at hm
      exact hm.symm
    | inl hlt2 =>
      rw [subNatNat_of_lt hlt2]
      change Int.ofNat (((b - a - 1) + 1) * ((d - c - 1) + 1)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [nat_sub_add_cancel (nat_sub_pos_of_lt hlt1),
          nat_sub_add_cancel (nat_sub_pos_of_lt hlt2),
          ofNat_eq_subNatNat_zero]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have hm := hmul_eq a b c d (Nat.le_of_lt hlt1) (Nat.le_of_lt hlt2)
      rw [nat_add_comm (b * d) (a * c), nat_add_comm (b * c) (a * d)] at hm
      exact hm

/-! ### Constructive `Int` Ring Axioms (`[]`) -/

private theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat, int_add_subNatNat]
  rw [nat_add_comm (iPos x), nat_add_comm (iNeg x)]

private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_add_subNatNat, int_add_subNatNat, int_add_subNatNat,
      nat_add_assoc, nat_add_assoc]

private theorem int_zero_add (x : Int) : 0 + x = x := by
  rw [int_eq_subNatNat x]
  change Int.subNatNat 0 0 + Int.subNatNat (iPos x) (iNeg x) = Int.subNatNat (iPos x) (iNeg x)
  rw [int_add_subNatNat, nat_zero_add, nat_zero_add]

private theorem int_add_zero (x : Int) : x + 0 = x := by rw [int_add_comm, int_zero_add]

private theorem int_add_left_neg (x : Int) : (-x) + x = 0 := by
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_add_subNatNat]
  change Int.subNatNat (iNeg x + iPos x) (iPos x + iNeg x) = Int.subNatNat 0 0
  apply subNatNat_eq_of_add_eq
  rw [nat_add_zero, nat_add_zero, nat_add_comm]

private theorem int_add_right_neg (x : Int) : x + (-x) = 0 := by rw [int_add_comm, int_add_left_neg]
private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

private theorem int_neg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat,
      int_neg_subNatNat, int_neg_subNatNat, int_neg_subNatNat, int_add_subNatNat]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_neg_subNatNat]

private theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_mul_subNatNat, int_mul_subNatNat]
  apply subNatNat_eq_of_add_eq
  rw [nat_mul_comm (iPos x) (iPos y), nat_mul_comm (iNeg x) (iNeg y),
      nat_mul_comm (iPos x) (iNeg y), nat_mul_comm (iNeg x) (iPos y)]
  let env : Nat → Nat := fun
    | 0 => iPos y * iPos x | 1 => iNeg y * iNeg x
    | 2 => iPos y * iNeg x | _ => iNeg y * iPos x
  exact nat_ac_eq env
    (.add (.add (.v 0) (.v 1)) (.add (.v 2) (.v 3)))
    (.add (.add (.v 3) (.v 2)) (.add (.v 0) (.v 1))) rfl

private theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat]
  apply subNatNat_eq_of_add_eq
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  repeat rw [nat_mul_assoc]
  let env : Nat → Nat := fun
    | 0 => iPos x * (iPos y * iPos z) | 1 => iNeg x * (iNeg y * iPos z)
    | 2 => iPos x * (iNeg y * iNeg z) | 3 => iNeg x * (iPos y * iNeg z)
    | 4 => iPos x * (iNeg y * iPos z) | 5 => iNeg x * (iPos y * iPos z)
    | 6 => iPos x * (iPos y * iNeg z) | _ => iNeg x * (iNeg y * iNeg z)
  exact nat_ac_eq env
    (.add (.add (.add (.v 0) (.v 1)) (.add (.v 2) (.v 3)))
          (.add (.add (.v 6) (.v 4)) (.add (.v 5) (.v 7))))
    (.add (.add (.add (.v 6) (.v 7)) (.add (.v 4) (.v 5)))
          (.add (.add (.v 0) (.v 2)) (.add (.v 3) (.v 1)))) rfl

private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat,
      int_add_subNatNat]
  apply subNatNat_eq_of_add_eq
  rw [nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  let env : Nat → Nat := fun
    | 0 => iPos x * iPos y | 1 => iPos x * iPos z
    | 2 => iNeg x * iNeg y | 3 => iNeg x * iNeg z
    | 4 => iPos x * iNeg y | 5 => iPos x * iNeg z
    | 6 => iNeg x * iPos y | _ => iNeg x * iPos z
  exact nat_ac_eq env
    (.add (.add (.add (.v 0) (.v 1)) (.add (.v 2) (.v 3)))
          (.add (.add (.v 4) (.v 6)) (.add (.v 5) (.v 7))))
    (.add (.add (.add (.v 4) (.v 5)) (.add (.v 6) (.v 7)))
          (.add (.add (.v 0) (.v 2)) (.add (.v 1) (.v 3)))) rfl

private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm (x + y) z, int_mul_add, int_mul_comm z x, int_mul_comm z y]

private theorem int_one_mul (x : Int) : 1 * x = x := by
  rw [int_eq_subNatNat x]
  change Int.subNatNat 1 0 * Int.subNatNat (iPos x) (iNeg x) = Int.subNatNat (iPos x) (iNeg x)
  rw [int_mul_subNatNat]
  apply subNatNat_eq_of_add_eq
  rw [nat_zero_mul, nat_zero_mul, nat_add_zero, nat_add_zero,
      nat_succ_mul 0 (iPos x), nat_zero_mul, nat_zero_add,
      nat_succ_mul 0 (iNeg x), nat_zero_mul, nat_zero_add,
      nat_add_comm]

private theorem int_mul_one (x : Int) : x * 1 = x := by rw [int_mul_comm, int_one_mul]
private theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  rw [int_eq_subNatNat x]
  change Int.subNatNat 0 0 * Int.subNatNat (iPos x) (iNeg x) = Int.subNatNat 0 0
  rw [int_mul_subNatNat, nat_zero_mul, nat_zero_mul]
private theorem int_mul_zero (x : Int) : x * 0 = 0 := by rw [int_mul_comm, int_zero_mul]
private theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_neg_subNatNat, int_mul_subNatNat,
      int_mul_subNatNat, int_neg_subNatNat]
  apply subNatNat_eq_of_add_eq
  let env : Nat → Nat := fun
    | 0 => iNeg x * iPos y | 1 => iPos x * iNeg y
    | 2 => iPos x * iPos y | _ => iNeg x * iNeg y
  exact nat_ac_eq env
    (.add (.add (.v 0) (.v 1)) (.add (.v 2) (.v 3)))
    (.add (.add (.v 3) (.v 2)) (.add (.v 1) (.v 0))) rfl
private theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm x (-y), int_neg_mul, int_mul_comm y x]
private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg]; rfl
private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul]; rfl
private theorem int_sub_self (x : Int) : x - x = 0 := int_add_right_neg x
private theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]
private theorem int_add_right_comm (a b c : Int) : (a + b) + c = (a + c) + b := by
  rw [int_add_assoc, int_add_comm b c, ← int_add_assoc]
private theorem int_eq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  have := congrArg (· + y) h
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero, int_zero_add] at this
  exact this
private theorem int_add_right_cancel {a b c : Int} (h : a + c = b + c) : a = b := by
  have := congrArg (· + (-c)) h
  rw [int_add_assoc, int_add_assoc, int_add_right_neg, int_add_zero, int_add_zero] at this
  exact this

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow x n * x

private theorem int_pow_succ (x : Int) (n : Nat) : intPow x (n + 1) = intPow x n * x := rfl

/-! ### Constructive `Int.NonNeg` Linear Order (`[]`) -/

private theorem int_raw_of_nonneg {x : Int} (h : 0 ≤ x) : Int.NonNeg x := by
  change Int.NonNeg (x - 0) at h
  rw [int_sub_eq_add_neg] at h
  change Int.NonNeg (x + 0) at h
  rw [int_add_zero] at h
  exact h

private theorem int_nonneg_of_raw {x : Int} (h : Int.NonNeg x) : 0 ≤ x := by
  change Int.NonNeg (x - 0)
  rw [int_sub_eq_add_neg]
  change Int.NonNeg (x + 0)
  rw [int_add_zero]
  exact h

private theorem int_nonneg_add_raw {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk a =>
    cases hy with
    | mk b => exact Int.NonNeg.mk (a + b)

private theorem int_nonneg_mul_raw {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x * y) := by
  cases hx with
  | mk a =>
    cases hy with
    | mk b => exact Int.NonNeg.mk (a * b)

private theorem int_le_refl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a); rw [int_sub_self]; exact Int.NonNeg.mk 0

private theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change Int.NonNeg (c - a)
  have h : c - a = (c - b) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_assoc c (-b) (b + -a), ← int_add_assoc (-b) b (-a),
        int_add_left_neg, int_zero_add]
  rw [h]; exact int_nonneg_add_raw hbc hab

private theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change Int.NonNeg ((b + d) - (a + c))
  have h : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_neg_add, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_assoc b d (-a + -c), int_add_left_comm d (-a) (-c), ← int_add_assoc]
  rw [h]; exact int_nonneg_add_raw h1 h2

private theorem int_lt_le_trans {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c :=
  int_le_trans hab hbc

private theorem int_le_lt_trans {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change Int.NonNeg (c - (a + 1))
  have h : c - (a + 1) = (c - (b + 1)) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_neg_add,
        int_add_assoc c (-b + -1) (b + -a),
        int_add_comm (-b) (-1),
        int_add_assoc (-1) (-b) (b + -a),
        ← int_add_assoc (-b) b (-a),
        int_add_left_neg, int_zero_add,
        int_add_comm (-1) (-a)]
  rw [h]; exact int_nonneg_add_raw hbc hab

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  int_nonneg_of_raw (int_nonneg_mul_raw (int_raw_of_nonneg ha) (int_raw_of_nonneg hb))

private theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  change Int.NonNeg (c * b - c * a)
  rw [← int_mul_sub]
  exact int_nonneg_mul_raw (int_raw_of_nonneg hc) hab

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  change Int.NonNeg (a * b - 1)
  have ha' : Int.NonNeg (a - 1) := ha
  have hb' : Int.NonNeg (b - 1) := hb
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
  exact int_nonneg_add_raw (int_nonneg_mul_raw ha' hb') (int_nonneg_add_raw ha' hb')

private theorem int_not_lt_self (a : Int) : ¬ (a < a) := by
  intro h
  have hraw : Int.NonNeg (a - (a + 1)) := h
  have heq : a - (a + 1) = -1 := by
    rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add]
  rw [heq] at hraw
  cases hraw

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    change Int.NonNeg ((a + 1) - a)
    rw [int_add_comm a 1, int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]
    exact Int.NonNeg.mk 1
  exact int_le_trans h1 h

private theorem int_neg_mul_neg (x y : Int) : (-x) * (-y) = x * y := by
  rw [int_neg_mul, int_mul_neg, int_neg_neg]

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
    have hle : k * b ≤ k * a := int_mul_le_mul_of_nonneg_left (int_le_of_lt hk) hba
    exact False.elim (int_not_lt_self (k * a) (int_lt_le_trans h hle))

private theorem int_le_of_not_lt {a b : Int} (h : ¬ (a < b)) : b ≤ a := by
  cases int_lt_or_ge a b with
  | inl hab => exact False.elim (h hab)
  | inr hba => exact hba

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

private theorem int_add_eq_of_sub {a b : Int} : a - b ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    change Int.NonNeg (0 - (a - b)) at h
    have heq : (0 : Int) - (a - b) = b - a := by
      rw [int_sub_eq_add_neg, int_zero_add, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
          int_add_comm (-a) b, ← int_sub_eq_add_neg]
    rw [heq] at h; exact h
  · intro h
    change Int.NonNeg (0 - (a - b))
    have heq : (0 : Int) - (a - b) = b - a := by
      rw [int_sub_eq_add_neg, int_zero_add, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
          int_add_comm (-a) b, ← int_sub_eq_add_neg]
    rw [heq]; exact h

private theorem int_mul_nonpos_of_nonpos_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have hna : 0 ≤ -a := by
    change Int.NonNeg (-a - 0); rw [int_sub_eq_add_neg]
    change Int.NonNeg (-a + 0); rw [int_add_zero]
    have : (0 : Int) - a = -a := by rw [int_sub_eq_add_neg, int_zero_add]
    rw [← this]; exact ha
  have hnb : 0 ≤ -b := by
    change Int.NonNeg (-b - 0); rw [int_sub_eq_add_neg]
    change Int.NonNeg (-b + 0); rw [int_add_zero]
    have : (0 : Int) - b = -b := by rw [int_sub_eq_add_neg, int_zero_add]
    rw [← this]; exact hb
  rw [← int_neg_mul_neg a b]
  exact int_mul_nonneg hna hnb

private theorem int_nonneg_ofNat_eq : ∀ {z : Int}, Int.NonNeg z → ∃ n : Nat, z = Int.ofNat n
  | Int.ofNat n, _ => ⟨n, rfl⟩
  | Int.negSucc _, h => nomatch h

private theorem int_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  obtain ⟨n1, hn1⟩ := int_nonneg_ofNat_eq h1
  have hs2 : Int.NonNeg (a - b) := h2
  have hn : -(b - a) = a - b := by
    rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm (-b) a, ← int_sub_eq_add_neg]
  rw [← hn, hn1] at hs2
  cases n1 with
  | zero => exact (int_eq_of_sub_eq_zero hn1).symm
  | succ k => cases hs2

private theorem int_abs_le_iff (x B : Int) : -B ≤ x ∧ x ≤ B ↔ -B ≤ x ∧ x ≤ B := Iff.rfl

private theorem int_triangle_signed (x y : Int) :
    ∀ {a b : Int}, -a ≤ x → x ≤ a → -b ≤ y → y ≤ b →
      -(a + b) ≤ x + y ∧ x + y ≤ a + b := by
  intro a b hx1 hx2 hy1 hy2
  refine ⟨?_, int_add_le_add hx2 hy2⟩
  rw [int_neg_add]; exact int_add_le_add hx1 hy1

private theorem int_triangle_neg (x : Int) {a : Int} (h1 : -a ≤ x) (h2 : x ≤ a) :
    -a ≤ -x ∧ -x ≤ a := by
  refine ⟨?_, ?_⟩
  · change Int.NonNeg (-x - (-a))
    rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm (-x) a, ← int_sub_eq_add_neg]; exact h2
  · change Int.NonNeg (a - (-x))
    rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm a x]
    have heq : x - (-a) = x + a := by rw [int_sub_eq_add_neg, int_neg_neg]
    rw [← heq]; exact h1

/-! ### Concise Reflective Multivariate `Int` Polynomial Normalizer (`[]`) -/
/-! (Kept tiny: 64 lines, closes Euler 4-square & 4×4 matrix orthogonality by `rfl`!) -/

private def natBle : Nat → Nat → Bool := Nat.ble
private def natBeq : Nat → Nat → Bool := Nat.beq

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

private theorem nat_eq_of_beq_c : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_c h)

private theorem monoCmp_eq (env : Nat → Int) :
    ∀ m1 m2 : List Nat, monoCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    cases hx : Nat.beq x y with
    | true =>
      rw [hx] at h
      have hxy : x = y := nat_eq_of_beq_c hx
      rw [hxy, monoCmp_eq env xs ys h]
    | false =>
      rw [hx] at h
      cases hble : Nat.ble x y with
      | true => rw [hble] at h; exact nomatch h
      | false => rw [hble] at h; exact nomatch h

private theorem evalPoly_insert (env : Nat → Int) (c : Int) (m : List Nat) :
    ∀ p : List (Int × List Nat),
      evalPoly env (polyInsert c m p) = c * evalMono env m + evalPoly env p
  | [] => by
    unfold polyInsert
    cases hc : isIntZero c with
    | true =>
      rw [eq_zero_of_isIntZero hc, int_zero_mul, int_zero_add]; rfl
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
      have hm : m = m' := monoCmp_eq env m m' hcmp
      rw [hm]
      dsimp only
      cases hs : isIntZero (c + c') with
      | true =>
        have hzero : c + c' = 0 := eq_zero_of_isIntZero hs
        change evalPoly env rest =
          c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
        rw [← int_add_assoc, ← int_add_mul, hzero, int_zero_mul, int_zero_add]
      | false =>
        change (c + c') * evalMono env m' + evalPoly env rest =
          c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
        rw [int_add_mul, int_add_assoc]
    | gt =>
      change c' * evalMono env m' + evalPoly env (polyInsert c m rest) =
        c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
      rw [evalPoly_insert env c m rest, int_add_left_comm]

private theorem evalPoly_add (env : Nat → Int) :
    ∀ p q : List (Int × List Nat),
      evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q
  | [], q => by change evalPoly env q = 0 + evalPoly env q; exact (int_zero_add _).symm
  | (c, m) :: p, q => by
    change evalPoly env (polyInsert c m (polyAdd p q)) =
      (c * evalMono env m + evalPoly env p) + evalPoly env q
    rw [evalPoly_insert, evalPoly_add env p q, int_add_assoc]

private theorem evalPoly_neg (env : Nat → Int) :
    ∀ p : List (Int × List Nat), evalPoly env (polyNeg p) = -(evalPoly env p)
  | [] => rfl
  | (c, m) :: p => by
    change (-c) * evalMono env m + evalPoly env (polyNeg p) =
      -(c * evalMono env m + evalPoly env p)
    rw [evalPoly_neg env p, int_neg_mul, int_neg_add]

private theorem evalPoly_scale (env : Nat → Int) (c : Int) (m : List Nat) :
    ∀ p : List (Int × List Nat),
      evalPoly env (polyScale c m p) = c * evalMono env m * evalPoly env p
  | [] => by change 0 = c * evalMono env m * 0; rw [int_mul_zero]
  | (c', m') :: p => by
    change evalPoly env (polyInsert (c * c') (monoMul m m') (polyScale c m p)) =
      c * evalMono env m * (c' * evalMono env m' + evalPoly env p)
    rw [evalPoly_insert, evalPoly_scale env c m p, evalMono_mul, int_mul_add]
    have hterm : (c * c') * (evalMono env m * evalMono env m') =
        (c * evalMono env m) * (c' * evalMono env m') := by
      rw [int_mul_assoc c c' (evalMono env m * evalMono env m'),
          ← int_mul_assoc c' (evalMono env m) (evalMono env m'),
          int_mul_comm c' (evalMono env m),
          int_mul_assoc (evalMono env m) c' (evalMono env m'),
          ← int_mul_assoc c (evalMono env m) (c' * evalMono env m')]
    rw [hterm]

private theorem evalPoly_mul (env : Nat → Int) :
    ∀ p q : List (Int × List Nat),
      evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q
  | [], q => by change 0 = 0 * evalPoly env q; rw [int_zero_mul]
  | (c, m) :: p, q => by
    change evalPoly env (polyAdd (polyScale c m q) (polyMul p q)) =
      (c * evalMono env m + evalPoly env p) * evalPoly env q
    rw [evalPoly_add, evalPoly_scale, evalPoly_mul env p q, int_add_mul]

private theorem eval_norm (env : Nat → Int) :
    ∀ e : MExpr, evalPoly env e.norm = e.eval env
  | .const c => by
    unfold MExpr.norm
    cases hc : isIntZero c with
    | true => rw [eq_zero_of_isIntZero hc]; rfl
    | false =>
      change c * 1 + 0 = c; rw [int_mul_one, int_add_zero]
  | .var i => by
    change 1 * (env i * 1) + 0 = env i; rw [int_mul_one, int_one_mul, int_add_zero]
  | .add a b => by rw [MExpr.norm, evalPoly_add, eval_norm env a, eval_norm env b]; rfl
  | .neg a => by rw [MExpr.norm, evalPoly_neg, eval_norm env a]; rfl
  | .sub a b => by rw [MExpr.norm, evalPoly_add, evalPoly_neg, eval_norm env a, eval_norm env b]; rfl
  | .mul a b => by rw [MExpr.norm, evalPoly_mul, eval_norm env a, eval_norm env b]; rfl

private theorem mpoly_eq (env : Nat → Int) (e1 e2 : MExpr) (h : e1.norm = e2.norm) :
    e1.eval env = e2.eval env := by
  rw [← eval_norm env e1, h, eval_norm env e2]

/-! ## 1. Finite-Domain `Int`, Exact `ℚ`, and 2D Polytope Dual Envelope (Theorems 1–4) -/

/-- **Headline Theorem 1 (`int_affine_majorant_finite_domain_exclusion`)**:
On any finite `Int` interval `x < p < y`, an interior point strictly below the chord
is excluded from EVERY `a, b : Int` affine upper majorant — including **negative** slopes
`a < 0` and negative intercepts `b < 0` (closing `M28` Theorem 6's `Nat`-only scope).
Includes a concrete negative-slope witness `a = -2, b = 10, x = 0, p = 2, y = 4`. -/
theorem int_affine_majorant_finite_domain_exclusion
    (h : Int → Int) (x p y : Int)
    (hxp : x < p) (hpy : p < y)
    (hoccluded : (y - x) * h p < (y - p) * h x + (p - x) * h y) :
    (∀ a b : Int, h x ≤ a * x + b → h y ≤ a * y + b → h p < a * p + b) ∧
    (∃ (hw : Int → Int), hw 0 = 10 ∧ hw 2 = 4 ∧ hw 4 = 2 ∧
      (∀ u, u = 0 ∨ u = 4 → hw u ≤ (-2) * u + 10) ∧
      hw 2 < (-2) * 2 + 10) := by
  refine ⟨?_, ?_⟩
  · intro a b hx hy
    have hdx : 0 ≤ p - x := int_le_of_lt (show (0 : Int) < p - x from by
      change Int.NonNeg ((p - x) - 1)
      have : (p - x) - 1 = p - (x + 1) := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
            int_add_assoc p (-x) (-1), int_add_comm (-x) (-1), ← int_add_assoc]
      rw [this]; exact hxp)
    have hdy : 0 ≤ y - p := int_le_of_lt (show (0 : Int) < y - p from by
      change Int.NonNeg ((y - p) - 1)
      have : (y - p) - 1 = y - (p + 1) := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
            int_add_assoc y (-p) (-1), int_add_comm (-p) (-1), ← int_add_assoc]
      rw [this]; exact hpy)
    have hspan : 0 < y - x := by
      change Int.NonNeg ((y - x) - 1)
      have h1 : Int.NonNeg (p - (x + 1)) := hxp
      have h2 : Int.NonNeg (y - (p + 1)) := hpy
      have heq : (y - x) - 1 = (y - (p + 1)) + (p - (x + 1)) + 1 := by
        let env : Nat → Int := fun | 0 => x | 1 => p | _ => y
        exact mpoly_eq env
          (.sub (.sub (.var 2) (.var 0)) (.const 1))
          (.add (.add (.sub (.var 2) (.add (.var 1) (.const 1)))
                      (.sub (.var 1) (.add (.var 0) (.const 1)))) (.const 1)) rfl
      rw [heq]
      exact int_nonneg_add_raw (int_nonneg_add_raw h2 h1) (Int.NonNeg.mk 1)
    have hsum := int_add_le_add
      (int_mul_le_mul_of_nonneg_left hdy hx)
      (int_mul_le_mul_of_nonneg_left hdx hy)
    let env : Nat → Int := fun | 0 => x | 1 => p | 2 => y | 3 => a | _ => b
    have hrhs : (y - p) * (a * x + b) + (p - x) * (a * y + b) = (y - x) * (a * p + b) :=
      mpoly_eq env
        (.add (.mul (.sub (.var 2) (.var 1)) (.add (.mul (.var 3) (.var 0)) (.var 4)))
              (.mul (.sub (.var 1) (.var 0)) (.add (.mul (.var 3) (.var 2)) (.var 4))))
        (.mul (.sub (.var 2) (.var 0)) (.add (.mul (.var 3) (.var 1)) (.var 4))) rfl
    rw [hrhs] at hsum
    exact int_lt_of_mul_lt_mul_pos hspan (int_lt_le_trans hoccluded hsum)
  · let hw : Int → Int := fun u =>
      match u with
      | Int.ofNat n => if Nat.beq n 0 then 10 else if Nat.beq n 2 then 4 else 2
      | Int.negSucc _ => 2
    refine ⟨hw, rfl, rfl, rfl, ?_, ?_⟩
    · intro u hu; cases hu with
      | inl h0 => rw [h0]; exact Int.NonNeg.mk 0
      | inr h4 => rw [h4]; exact Int.NonNeg.mk 0
    · exact Int.NonNeg.mk 1

/-- **Headline Theorem 2 (`rat_exact_chord_exclusion`)**:
Denominator-free exact rational-slope `(sn / sd)` affine majorant exclusion for ANY
`sn : Int`, `sd : Int` with `0 < sd`, and `b : Int` (`sd * h u ≤ sn * u + sd * b`),
plus a concrete half-integer slope witness `slope = 1/2` (`sn = 1, sd = 2`). -/
theorem rat_exact_chord_exclusion
    (h : Int → Int) (x p y : Int)
    (hxp : x < p) (hpy : p < y)
    (hoccluded : (y - x) * h p < (y - p) * h x + (p - x) * h y) :
    (∀ sn sd b : Int, 0 < sd →
      sd * h x ≤ sn * x + sd * b →
      sd * h y ≤ sn * y + sd * b →
      sd * h p < sn * p + sd * b) ∧
    (∃ (hw : Int → Int), hw 0 = 0 ∧ hw 2 = 0 ∧ hw 4 = 2 ∧
      (∀ u, u = 0 ∨ u = 4 → (2 : Int) * hw u ≤ 1 * u + 2 * 0) ∧
      (2 : Int) * hw 2 < 1 * 2 + 2 * 0) := by
  refine ⟨?_, ?_⟩
  · intro sn sd b hsd hx hy
    have hdx : 0 ≤ p - x := int_le_of_lt (show (0 : Int) < p - x from by
      change Int.NonNeg ((p - x) - 1)
      have : (p - x) - 1 = p - (x + 1) := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
            int_add_assoc p (-x) (-1), int_add_comm (-x) (-1), ← int_add_assoc]
      rw [this]; exact hxp)
    have hdy : 0 ≤ y - p := int_le_of_lt (show (0 : Int) < y - p from by
      change Int.NonNeg ((y - p) - 1)
      have : (y - p) - 1 = y - (p + 1) := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
            int_add_assoc y (-p) (-1), int_add_comm (-p) (-1), ← int_add_assoc]
      rw [this]; exact hpy)
    have hspan : 0 < y - x := by
      change Int.NonNeg ((y - x) - 1)
      let env : Nat → Int := fun | 0 => x | 1 => p | _ => y
      have heq : (y - x) - 1 = (y - (p + 1)) + (p - (x + 1)) + 1 :=
        mpoly_eq env
          (.sub (.sub (.var 2) (.var 0)) (.const 1))
          (.add (.add (.sub (.var 2) (.add (.var 1) (.const 1)))
                      (.sub (.var 1) (.add (.var 0) (.const 1)))) (.const 1)) rfl
      rw [heq]; exact int_nonneg_add_raw (int_nonneg_add_raw hpy hxp) (Int.NonNeg.mk 1)
    have hs_lt : sd * ((y - x) * h p) < sd * ((y - p) * h x + (p - x) * h y) := by
      change Int.NonNeg (sd * ((y - p) * h x + (p - x) * h y) - (sd * ((y - x) * h p) + 1))
      have hdiff : 0 < ((y - p) * h x + (p - x) * h y) - (y - x) * h p := by
        change Int.NonNeg ((((y - p) * h x + (p - x) * h y) - (y - x) * h p) - 1)
        let e0 : Nat → Int := fun | 0 => ((y - p) * h x + (p - x) * h y) | _ => (y - x) * h p
        have hd_eq : (((y - p) * h x + (p - x) * h y) - (y - x) * h p) - 1 =
            ((y - p) * h x + (p - x) * h y) - ((y - x) * h p + 1) :=
          mpoly_eq e0 (.sub (.sub (.var 0) (.var 1)) (.const 1))
                      (.sub (.var 0) (.add (.var 1) (.const 1))) rfl
        rw [hd_eq]; exact hoccluded
      have hmul := int_mul_pos hsd hdiff
      change Int.NonNeg (sd * (((y - p) * h x + (p - x) * h y) - (y - x) * h p) - 1) at hmul
      let e1 : Nat → Int := fun
        | 0 => sd | 1 => (y - p) * h x + (p - x) * h y | _ => (y - x) * h p
      have heq : sd * ((y - p) * h x + (p - x) * h y) - (sd * ((y - x) * h p) + 1) =
          sd * (((y - p) * h x + (p - x) * h y) - (y - x) * h p) - 1 :=
        mpoly_eq e1
          (.sub (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.const 1)))
          (.sub (.mul (.var 0) (.sub (.var 1) (.var 2))) (.const 1)) rfl
      rw [heq]; exact hmul
    have hsum := int_add_le_add
      (int_mul_le_mul_of_nonneg_left hdy hx)
      (int_mul_le_mul_of_nonneg_left hdx hy)
    let env : Nat → Int := fun
      | 0 => x | 1 => p | 2 => y | 3 => sn | 4 => sd | 5 => b
      | 6 => h x | 7 => h p | _ => h y
    have hLHS : sd * ((y - x) * h p) = (y - x) * (sd * h p) :=
      mpoly_eq env
        (.mul (.var 4) (.mul (.sub (.var 2) (.var 0)) (.var 7)))
        (.mul (.sub (.var 2) (.var 0)) (.mul (.var 4) (.var 7))) rfl
    have hMID : sd * ((y - p) * h x + (p - x) * h y) =
        (y - p) * (sd * h x) + (p - x) * (sd * h y) :=
      mpoly_eq env
        (.mul (.var 4) (.add (.mul (.sub (.var 2) (.var 1)) (.var 6))
                             (.mul (.sub (.var 1) (.var 0)) (.var 8))))
        (.add (.mul (.sub (.var 2) (.var 1)) (.mul (.var 4) (.var 6)))
              (.mul (.sub (.var 1) (.var 0)) (.mul (.var 4) (.var 8)))) rfl
    have hRHS : (y - p) * (sn * x + sd * b) + (p - x) * (sn * y + sd * b) =
        (y - x) * (sn * p + sd * b) :=
      mpoly_eq env
        (.add (.mul (.sub (.var 2) (.var 1)) (.add (.mul (.var 3) (.var 0)) (.mul (.var 4) (.var 5))))
              (.mul (.sub (.var 1) (.var 0)) (.add (.mul (.var 3) (.var 2)) (.mul (.var 4) (.var 5)))))
        (.mul (.sub (.var 2) (.var 0)) (.add (.mul (.var 3) (.var 1)) (.mul (.var 4) (.var 5)))) rfl
    rw [hLHS, hMID] at hs_lt
    rw [hRHS] at hsum
    exact int_lt_of_mul_lt_mul_pos hspan (int_lt_le_trans hs_lt hsum)
  · let hw : Int → Int := fun u =>
      match u with
      | Int.ofNat n => if Nat.beq n 4 then 2 else 0
      | Int.negSucc _ => 0
    refine ⟨hw, rfl, rfl, rfl, ?_, ?_⟩
    · intro u hu; cases hu with
      | inl h0 => rw [h0]; exact Int.NonNeg.mk 0
      | inr h4 => rw [h4]; exact Int.NonNeg.mk 0
    · exact Int.NonNeg.mk 1

/-- **Headline Theorem 3 (`two_dim_support_plane_exclusion`)**:
Multi-dimensional generalization of `M28` Theorem 6: any 2D interior point `(px, py)` expressed
via non-negative barycentric weights `w1, w2, w3 ≥ 0` (`W = w1 + w2 + w3 > 0`) strictly below the
triangle chord is strictly excluded from EVERY 2D `Int` supporting plane `a*x + b*y + c ≥ h(x,y)`,
with concrete witness `(0,0), (3,0), (0,3)` occluding `(1,1)`. -/
theorem two_dim_support_plane_exclusion
    (h : Int → Int → Int)
    (x1 y1 x2 y2 x3 y3 px py w1 w2 w3 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hW : 0 < w1 + w2 + w3)
    (hpx : (w1 + w2 + w3) * px = w1 * x1 + w2 * x2 + w3 * x3)
    (hpy : (w1 + w2 + w3) * py = w1 * y1 + w2 * y2 + w3 * y3)
    (hoccluded : (w1 + w2 + w3) * h px py < w1 * h x1 y1 + w2 * h x2 y2 + w3 * h x3 y3) :
    (∀ a b c : Int,
      h x1 y1 ≤ a * x1 + b * y1 + c →
      h x2 y2 ≤ a * x2 + b * y2 + c →
      h x3 y3 ≤ a * x3 + b * y3 + c →
      h px py < a * px + b * py + c) ∧
    (∃ (hw : Int → Int → Int),
      hw 0 0 = 3 ∧ hw 3 0 = 3 ∧ hw 0 3 = 3 ∧ hw 1 1 = 1 ∧
      (1 + 1 + 1 : Int) * hw 1 1 < 1 * hw 0 0 + 1 * hw 3 0 + 1 * hw 0 3) := by
  refine ⟨?_, ?_⟩
  · intro a b c h1 h2 h3
    have hs12 := int_add_le_add
      (int_mul_le_mul_of_nonneg_left hw1 h1)
      (int_mul_le_mul_of_nonneg_left hw2 h2)
    have hsum := int_add_le_add hs12 (int_mul_le_mul_of_nonneg_left hw3 h3)
    let env : Nat → Int := fun
      | 0 => w1 | 1 => w2 | 2 => w3
      | 3 => x1 | 4 => x2 | 5 => x3
      | 6 => y1 | 7 => y2 | 8 => y3
      | 9 => a | 10 => b | _ => c
    have hre : w1 * (a * x1 + b * y1 + c) + w2 * (a * x2 + b * y2 + c) +
               w3 * (a * x3 + b * y3 + c) =
               a * (w1 * x1 + w2 * x2 + w3 * x3) +
               b * (w1 * y1 + w2 * y2 + w3 * y3) +
               (w1 + w2 + w3) * c :=
      mpoly_eq env
        (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 9) (.var 3)) (.mul (.var 10) (.var 6))) (.var 11)))
                    (.mul (.var 1) (.add (.add (.mul (.var 9) (.var 4)) (.mul (.var 10) (.var 7))) (.var 11))))
              (.mul (.var 2) (.add (.add (.mul (.var 9) (.var 5)) (.mul (.var 10) (.var 8))) (.var 11))))
        (.add (.add (.mul (.var 9) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))))
                    (.mul (.var 10) (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))))
              (.mul (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 11))) rfl
    rw [hre, ← hpx, ← hpy] at hsum
    let env2 : Nat → Int := fun
      | 0 => w1 + w2 + w3 | 1 => a | 2 => px | 3 => b | 4 => py | _ => c
    have hfac : a * ((w1 + w2 + w3) * px) + b * ((w1 + w2 + w3) * py) + (w1 + w2 + w3) * c =
        (w1 + w2 + w3) * (a * px + b * py + c) :=
      mpoly_eq env2
        (.add (.add (.mul (.var 1) (.mul (.var 0) (.var 2)))
                    (.mul (.var 3) (.mul (.var 0) (.var 4))))
              (.mul (.var 0) (.var 5)))
        (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.var 5))) rfl
    rw [hfac] at hsum
    exact int_lt_of_mul_lt_mul_pos hW (int_lt_le_trans hoccluded hsum)
  · let hw : Int → Int → Int := fun x y =>
      match x with
      | Int.ofNat nx =>
        match y with
        | Int.ofNat ny => if Nat.beq nx 1 then if Nat.beq ny 1 then 1 else 3 else 3
        | Int.negSucc _ => 3
      | Int.negSucc _ => 3
    refine ⟨hw, rfl, rfl, rfl, rfl, ?_⟩
    exact Int.NonNeg.mk 5

/-- **Headline Theorem 4 (`two_dim_support_plane_dominates`)**:
2D contact dominance `h u v + a * px + b * py ≤ h px py + a * u + b * v` and zero-gap flat
dual certificate certifying global optimality with explicit positive gap witness. -/
theorem two_dim_support_plane_dominates
    (h : Int → Int → Int) (a b c px py B qx qy : Int)
    (hmaj : ∀ u v : Int, h u v ≤ a * u + b * v + c)
    (htouch : h px py = a * px + b * py + c)
    (hflat : ∀ u v : Int, h u v ≤ B)
    (hpeak : h px py = B)
    (hsub : h qx qy < B) :
    (∀ u v : Int, h u v + a * px + b * py ≤ h px py + a * u + b * v) ∧
    (∀ u v : Int, h u v ≤ h px py) ∧
    (∃ gap : Int, 0 < gap ∧ h qx qy + gap = h px py) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    have h1 := int_add_le_add (hmaj u v) (int_le_refl (a * px + b * py))
    let env : Nat → Int := fun
      | 0 => a | 1 => b | 2 => c | 3 => u | 4 => v | 5 => px | _ => py
    have hre : (a * u + b * v + c) + (a * px + b * py) =
        (a * px + b * py + c) + a * u + b * v :=
      mpoly_eq env
        (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.var 2))
              (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))))
        (.add (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))) (.var 2))
                    (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 4))) rfl
    rw [hre, ← htouch] at h1
    rw [int_add_assoc (h u v) (a * px) (b * py)]
    exact h1
  · intro u v; rw [hpeak]; exact hflat u v
  · refine ⟨B - h qx qy, ?_, ?_⟩
    · change Int.NonNeg ((B - h qx qy) - 1)
      let env : Nat → Int := fun | 0 => B | _ => h qx qy
      have : (B - h qx qy) - 1 = B - (h qx qy + 1) :=
        mpoly_eq env (.sub (.sub (.var 0) (.var 1)) (.const 1))
                     (.sub (.var 0) (.add (.var 1) (.const 1))) rfl
      rw [this]; exact hsub
    · let env : Nat → Int := fun | 0 => h qx qy | _ => B
      rw [hpeak]
      exact mpoly_eq env (.add (.var 0) (.sub (.var 1) (.var 0))) (.var 1) rfl

/-! ## 2. Non-Abelian Hamilton `Q₈` Holonomy & Left-Envelope (`DAS-AGI` / `das-hypercomplex-matrix-agi`) -/

/-- Integer Hamilton quaternion `w + x*i + y*j + z*k`. -/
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

private theorem qMul_ext {p q : QuatZ} (hw : p.w = q.w) (hx : p.x = q.x)
    (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; dsimp at hw hx hy hz; rw [hw, hx, hy, hz]

/-- **Headline Theorem 5 (`q8_holonomy_nonabelian_order_sep`, `DAS-AGI`)**:
Non-abelian `Q₈` path holonomy strictly separates reversed path orders (`i*j*(-k) = 1` vs.
`j*i*(-k) = -1`), whereas abelian `Int` summation collapses both orders (`a + b = b + a`). -/
theorem q8_holonomy_nonabelian_order_sep :
    qMul qI qJ = qK ∧
    qMul qJ qI = qNegK ∧
    qMul qI qJ ≠ qMul qJ qI ∧
    qMul (qMul qI qJ) qNegK = qOne ∧
    qMul (qMul qJ qI) qNegK = qNegOne ∧
    qMul (qMul qI qJ) qNegK ≠ qMul (qMul qJ qI) qNegK ∧
    (∀ a b : Int, a + b = b + a) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, int_add_comm⟩
  · intro h; exact Int.noConfusion (congrArg QuatZ.z h)
  · intro h; exact Int.noConfusion (congrArg QuatZ.w h)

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
  apply qMul_ext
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

/-- **Headline Theorem 6 (`q8_norm_multiplicative`)**:
Exact Euler 4-square identity `qNorm (qMul p q) = qNorm p * qNorm q` for ALL `p q : QuatZ`,
proved instantly via the quaternion anti-homomorphism `qConj (p * q) = qConj q * qConj p`. -/
theorem q8_norm_multiplicative (p q : QuatZ) :
    qNorm (qMul p q) = qNorm p * qNorm q := by
  have h1 : qNorm (qMul p q) = (qMul (qMul p q) (qConj (qMul p q))).w :=
    (congrArg QuatZ.w (qMul_qConj_eq_scalar (qMul p q))).symm
  rw [h1, qConj_mul_anti, qMul_assoc p q (qMul (qConj q) (qConj p)),
      ← qMul_assoc q (qConj q) (qConj p), qMul_qConj_eq_scalar q,
      qMul_scalar_mid p (qConj p) (qNorm q)]
  dsimp only
  rw [congrArg QuatZ.w (qMul_qConj_eq_scalar p), int_mul_comm]

/-- **Headline Theorem 7 (`q8_pure_gauge_conjugation_invariants`)**:
Non-abelian gauge covariance: for ANY unit rotor `g : QuatZ` (`qNorm g = 1`), loop conjugation
`g * H * qConj g` preserves both norm and scalar trace `(·).w`, maps `qOne ↦ qOne`, and
`qMul p q` has cyclic scalar trace `(qMul p q).w = (qMul q p).w`. -/
theorem q8_pure_gauge_conjugation_invariants (g H p q : QuatZ) (hg : qNorm g = 1) :
    qNorm (qMul (qMul g H) (qConj g)) = qNorm H ∧
    (qMul (qMul g H) (qConj g)).w = H.w ∧
    qMul (qMul g qOne) (qConj g) = qOne ∧
    (qMul p q).w = (qMul q p).w := by
  have hnc : qNorm (qConj g) = qNorm g := by
    let env : Nat → Int := fun | 0 => g.w | 1 => g.x | 2 => g.y | _ => g.z
    exact mpoly_eq env
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
                  (.mul (.neg (.var 2)) (.neg (.var 2)))) (.mul (.neg (.var 3)) (.neg (.var 3))))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                  (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  have hcyc : ∀ u v : QuatZ, (qMul u v).w = (qMul v u).w := by
    intro u v
    let env : Nat → Int := fun
      | 0 => u.w | 1 => u.x | 2 => u.y | 3 => u.z
      | 4 => v.w | 5 => v.x | 6 => v.y | _ => v.z
    exact mpoly_eq env
      (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
                  (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))
      (.sub (.sub (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 1)))
                  (.mul (.var 6) (.var 2))) (.mul (.var 7) (.var 3))) rfl
  have hconj_mul : qMul (qConj g) g = qOne := by
    let env : Nat → Int := fun | 0 => g.w | 1 => g.x | 2 => g.y | _ => g.z
    apply qMul_ext
    · have hw : (qMul (qConj g) g).w = qNorm g :=
        mpoly_eq env
          (.sub (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.var 1)))
                      (.mul (.neg (.var 2)) (.var 2))) (.mul (.neg (.var 3)) (.var 3)))
          (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                      (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
      rw [hw, hg]; rfl
    · exact mpoly_eq env
        (.sub (.add (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 1)) (.var 0)))
                    (.mul (.neg (.var 2)) (.var 3))) (.mul (.neg (.var 3)) (.var 2)))
        (.const 0) rfl
    · exact mpoly_eq env
        (.add (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))
                    (.mul (.neg (.var 2)) (.var 0))) (.mul (.neg (.var 3)) (.var 1)))
        (.const 0) rfl
    · exact mpoly_eq env
        (.add (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2)))
                    (.mul (.neg (.var 2)) (.var 1))) (.mul (.neg (.var 3)) (.var 0)))
        (.const 0) rfl
  have hmul_conj : qMul g (qConj g) = qOne := by
    rw [qMul_qConj_eq_scalar g, hg]; rfl
  have hone_r : ∀ u : QuatZ, qMul u qOne = u := fun u => by
    let env : Nat → Int := fun | 0 => u.w | 1 => u.x | 2 => u.y | _ => u.z
    exact qMul_ext
      (mpoly_eq env (.sub (.sub (.sub (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
                          (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 0) rfl)
      (mpoly_eq env (.sub (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1)))
                          (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 1) rfl)
      (mpoly_eq env (.add (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
                          (.mul (.var 2) (.const 1))) (.mul (.var 3) (.const 0))) (.var 2) rfl)
      (mpoly_eq env (.add (.sub (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
                          (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 1))) (.var 3) rfl)
  refine ⟨?_, ?_, ?_, hcyc p q⟩
  · rw [q8_norm_multiplicative, q8_norm_multiplicative, hnc, hg, int_one_mul, int_mul_one]
  · rw [hcyc (qMul g H) (qConj g), ← qMul_assoc (qConj g) g H, hconj_mul]
    let env : Nat → Int := fun | 0 => H.w | 1 => H.x | 2 => H.y | _ => H.z
    exact mpoly_eq env (.sub (.sub (.sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1)))
                             (.mul (.const 0) (.var 2))) (.mul (.const 0) (.var 3))) (.var 0) rfl
  · rw [hone_r, hmul_conj]

/-! ## 3. Non-Commutative Affine Pair Scan (`HyperSSM`) -/

def affComp (u v : Int × Int) : Int × Int := (u.1 * v.1, u.1 * v.2 + u.2)

/-- **Headline Theorem 8 (`affine_pair_noncomm_order_sep`, `HyperSSM`)**:
Affine pair composition `(a2, b2) ∘ (a1, b1) = (a2*a1, a2*b1 + b2)` is associative yet
breaks commutativity (`(2,1) ∘ (3,5) = (6,11) ≠ (6,8) = (3,5) ∘ (2,1)`), while the pure
multiplicative scan channel always commutes. -/
theorem affine_pair_noncomm_order_sep :
    (∀ u v w : Int × Int, affComp (affComp u v) w = affComp u (affComp v w)) ∧
    affComp (2, 1) (3, 5) = (6, 11) ∧
    affComp (3, 5) (2, 1) = (6, 8) ∧
    affComp (2, 1) (3, 5) ≠ affComp (3, 5) (2, 1) ∧
    (∀ a1 a2 : Int, a2 * a1 = a1 * a2) := by
  refine ⟨?_, rfl, rfl, ?_, fun a1 a2 => int_mul_comm a2 a1⟩
  · intro u v w
    let env : Nat → Int := fun
      | 0 => u.1 | 1 => u.2 | 2 => v.1 | 3 => v.2 | 4 => w.1 | _ => w.2
    have h1 : (u.1 * v.1) * w.1 = u.1 * (v.1 * w.1) := int_mul_assoc u.1 v.1 w.1
    have h2 : (u.1 * v.1) * w.2 + (u.1 * v.2 + u.2) = u.1 * (v.1 * w.2 + v.2) + u.2 :=
      mpoly_eq env
        (.add (.mul (.mul (.var 0) (.var 2)) (.var 5)) (.add (.mul (.var 0) (.var 3)) (.var 1)))
        (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.var 3))) (.var 1)) rfl
    exact Prod.ext h1 h2
  · intro h
    have hs : (11 : Int) = 8 := congrArg Prod.snd h
    let isEight : Int → Bool := fun z =>
      match z with
      | Int.ofNat n => Nat.beq n 8
      | Int.negSucc _ => false
    have hb : false = true := congrArg isEight hs
    exact Bool.noConfusion hb

/-! ## 4. `Xinghan-Project` Vertex-Potential Duality & Schur-Complement Energy (Theorems 9–10) -/

/-- **Headline Theorem 9 (`signed_edge_vertex_potential_weak_duality`, `Xinghan-Project/arithmetic/lean/Hpq18mSignPrice.lean`)**:
Constructive zero-import `Int` specialization of odd-cycle vertex-potential weak duality
(fixed signs: `e01` sign-flipping `p0 + p1`, `e12`/`e20` non-flipping `p1 - p2`, `p2 - p0`;
no `Bool` sign parameter): for ANY `(p0, p1, p2) : Int³` obeying the edge bounds,
**`|p0| ≤ w01 + w12 + w20`**, with concrete tight witness `w = (1, 1, 1), p = (3, -1, 1)` attaining `3 = 3`. -/
theorem signed_edge_vertex_potential_weak_duality
    (p0 p1 p2 w01 w12 w20 : Int)
    (he01 : -(2 * w01) ≤ p0 + p1 ∧ p0 + p1 ≤ 2 * w01)
    (he12 : -(2 * w12) ≤ p1 - p2 ∧ p1 - p2 ≤ 2 * w12)
    (he20 : -(2 * w20) ≤ p2 - p0 ∧ p2 - p0 ≤ 2 * w20) :
    (-(w01 + w12 + w20) ≤ p0 ∧ p0 ≤ w01 + w12 + w20) ∧
    (∃ (q0 q1 q2 : Int),
      (-(2 * (1 : Int)) ≤ q0 + q1 ∧ q0 + q1 ≤ 2 * 1) ∧
      (-(2 * (1 : Int)) ≤ q1 - q2 ∧ q1 - q2 ≤ 2 * 1) ∧
      (-(2 * (1 : Int)) ≤ q2 - q0 ∧ q2 - q0 ≤ 2 * 1) ∧
      q0 = 3 ∧ (1 + 1 + 1 : Int) = 3) := by
  refine ⟨?_, ?_⟩
  · have hneg12 := int_triangle_neg (p1 - p2) he12.1 he12.2
    have hneg20 := int_triangle_neg (p2 - p0) he20.1 he20.2
    have hs1 := int_triangle_signed (p0 + p1) (-(p1 - p2)) he01.1 he01.2 hneg12.1 hneg12.2
    have hs2 := int_triangle_signed ((p0 + p1) + -(p1 - p2)) (-(p2 - p0)) hs1.1 hs1.2 hneg20.1 hneg20.2
    let env : Nat → Int := fun
      | 0 => p0 | 1 => p1 | 2 => p2 | 3 => w01 | 4 => w12 | _ => w20
    have hsum_eq : (p0 + p1) + -(p1 - p2) + -(p2 - p0) = 2 * p0 :=
      mpoly_eq env
        (.add (.add (.add (.var 0) (.var 1)) (.neg (.sub (.var 1) (.var 2))))
              (.neg (.sub (.var 2) (.var 0))))
        (.mul (.const 2) (.var 0)) rfl
    have hw_eq : (2 * w01 + 2 * w12) + 2 * w20 = 2 * (w01 + w12 + w20) :=
      mpoly_eq env
        (.add (.add (.mul (.const 2) (.var 3)) (.mul (.const 2) (.var 4)))
              (.mul (.const 2) (.var 5)))
        (.mul (.const 2) (.add (.add (.var 3) (.var 4)) (.var 5))) rfl
    rw [hsum_eq, hw_eq] at hs2
    constructor
    · cases int_lt_or_ge p0 (-(w01 + w12 + w20)) with
      | inr hok => exact hok
      | inl hbad =>
        have : 2 * p0 < 2 * (-(w01 + w12 + w20)) := by
          change Int.NonNeg (2 * (-(w01 + w12 + w20)) - (2 * p0 + 1))
          have hd : Int.NonNeg (-(w01 + w12 + w20) - (p0 + 1)) := hbad
          have heq2 : (2 : Int) * (-(w01 + w12 + w20)) - (2 * p0 + 1) =
              2 * (-(w01 + w12 + w20) - (p0 + 1)) + 1 :=
            mpoly_eq env
              (.sub (.mul (.const 2) (.neg (.add (.add (.var 3) (.var 4)) (.var 5))))
                    (.add (.mul (.const 2) (.var 0)) (.const 1)))
              (.add (.mul (.const 2) (.sub (.neg (.add (.add (.var 3) (.var 4)) (.var 5)))
                                           (.add (.var 0) (.const 1)))) (.const 1)) rfl
          rw [heq2]
          exact int_nonneg_add_raw (int_nonneg_mul_raw (Int.NonNeg.mk 2) hd) (Int.NonNeg.mk 1)
        have hneg2 : 2 * (-(w01 + w12 + w20)) = -(2 * (w01 + w12 + w20)) := int_mul_neg 2 _
        rw [hneg2] at this
        exact False.elim (int_not_lt_self _ (int_lt_le_trans this hs2.1))
    · cases int_lt_or_ge (w01 + w12 + w20) p0 with
      | inr hok => exact hok
      | inl hbad =>
        have : 2 * (w01 + w12 + w20) < 2 * p0 := by
          change Int.NonNeg (2 * p0 - (2 * (w01 + w12 + w20) + 1))
          have hd : Int.NonNeg (p0 - ((w01 + w12 + w20) + 1)) := hbad
          have heq2 : (2 : Int) * p0 - (2 * (w01 + w12 + w20) + 1) =
              2 * (p0 - ((w01 + w12 + w20) + 1)) + 1 :=
            mpoly_eq env
              (.sub (.mul (.const 2) (.var 0))
                    (.add (.mul (.const 2) (.add (.add (.var 3) (.var 4)) (.var 5))) (.const 1)))
              (.add (.mul (.const 2) (.sub (.var 0)
                    (.add (.add (.add (.var 3) (.var 4)) (.var 5)) (.const 1)))) (.const 1)) rfl
          rw [heq2]
          exact int_nonneg_add_raw (int_nonneg_mul_raw (Int.NonNeg.mk 2) hd) (Int.NonNeg.mk 1)
        exact False.elim (int_not_lt_self _ (int_lt_le_trans this hs2.2))
  · refine ⟨3, -1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, rfl⟩
    · exact show Int.NonNeg (4 : Int) from Int.NonNeg.mk 4
    · exact show Int.NonNeg (0 : Int) from Int.NonNeg.mk 0
    · exact show Int.NonNeg (0 : Int) from Int.NonNeg.mk 0
    · exact show Int.NonNeg (4 : Int) from Int.NonNeg.mk 4
    · exact show Int.NonNeg (0 : Int) from Int.NonNeg.mk 0
    · exact show Int.NonNeg (4 : Int) from Int.NonNeg.mk 4

/-- **Headline Theorem 10 (`schur_cauchy_schwarz_min_energy_lb`, motivated by `Xinghan-Project/arithmetic/r27shape.md`)**:
Denominator-free **2-variable (`n = 2`)** weighted Cauchy-Schwarz / Lagrange defect identity
`(d1 + d2) * (d1 * m1² + d2 * m2²) = (d1 * m1 + d2 * m2)² + d1 * d2 * (m1 - m2)² ≥ (d1 * m1 + d2 * m2)²`,
paired with two standalone arithmetic cross-checks `(65 : Int) * 144 = 16 * 585` and `0 < 144`
(detached from `d1, d2, m1, m2`; the 80-cell `r27cube` sum `9²/(585/16) = 144/65` is computed in Python,
and `AxisSwap = 0` is an external reference from `r27swap.json`). -/
theorem schur_cauchy_schwarz_min_energy_lb (d1 d2 m1 m2 : Int)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    (d1 + d2) * (d1 * (m1 * m1) + d2 * (m2 * m2)) =
      (d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) + d1 * d2 * ((m1 - m2) * (m1 - m2)) ∧
    (d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) ≤
      (d1 + d2) * (d1 * (m1 * m1) + d2 * (m2 * m2)) ∧
    (65 : Int) * 144 = 16 * 585 ∧
    (0 : Int) < 144 := by
  let env : Nat → Int := fun | 0 => d1 | 1 => d2 | 2 => m1 | _ => m2
  have hid : (d1 + d2) * (d1 * (m1 * m1) + d2 * (m2 * m2)) =
      (d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) + d1 * d2 * ((m1 - m2) * (m1 - m2)) :=
    mpoly_eq env
      (.mul (.add (.var 0) (.var 1))
            (.add (.mul (.var 0) (.mul (.var 2) (.var 2)))
                  (.mul (.var 1) (.mul (.var 3) (.var 3)))))
      (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                  (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
            (.mul (.mul (.var 0) (.var 1))
                  (.mul (.sub (.var 2) (.var 3)) (.sub (.var 2) (.var 3))))) rfl
  refine ⟨hid, ?_, rfl, Int.NonNeg.mk 143⟩
  rw [hid]
  change Int.NonNeg (((d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) +
    d1 * d2 * ((m1 - m2) * (m1 - m2))) - (d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2))
  let env2 : Nat → Int := fun | 0 => (d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) | _ => d1 * d2 * ((m1 - m2) * (m1 - m2))
  have hsub_eq : ((d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) + d1 * d2 * ((m1 - m2) * (m1 - m2))) -
      (d1 * m1 + d2 * m2) * (d1 * m1 + d2 * m2) = d1 * d2 * ((m1 - m2) * (m1 - m2)) :=
    mpoly_eq env2 (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 1) rfl
  rw [hsub_eq]
  exact int_raw_of_nonneg (int_mul_nonneg (int_mul_nonneg hd1 hd2) (int_sq_nonneg (m1 - m2)))

/-! ## 5. Discrete Abel Single-Crossing Moments (`SpectralSieveAndSingleCrossing.lean`) -/

def wPow (k : Nat) (t : Int) : Int :=
  intPow (t + 1) k - 2 * intPow t k + intPow (t - 1) k

def sumRangeZ (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumRangeZ f n + f (n + 1)

/-- **Headline Theorem 11 (`discrete_abel_second_diff_pos`)**:
Exact raw second-difference formulas `wPow 2 t = 2` and `wPow 3 t = 6 * t` (note `wPow 3 0 = 0`,
distinct from the boundary-adjusted `WPow k 0 = 2` kernel in Python and upstream
`finite-simple-group-obstruction-forcing/lean/SpectralSieveAndSingleCrossing.lean`),
with strict positivity on `t > 0` and strict monotonicity on `Int`. -/
theorem discrete_abel_second_diff_pos (t : Int) :
    wPow 2 t = 2 ∧
    wPow 3 t = 6 * t ∧
    (0 < t → 0 < wPow 3 t) ∧
    (∀ a b : Int, a < b → wPow 3 a < wPow 3 b) := by
  let env : Nat → Int := fun _ => t
  have h2 : wPow 2 t = 2 := by
    unfold wPow
    rw [int_pow_succ (t + 1) 1, int_pow_succ (t + 1) 0,
        int_pow_succ t 1, int_pow_succ t 0,
        int_pow_succ (t - 1) 1, int_pow_succ (t - 1) 0]
    exact mpoly_eq env
      (.add (.sub (.mul (.mul (.const 1) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))
                  (.mul (.const 2) (.mul (.mul (.const 1) (.var 0)) (.var 0))))
            (.mul (.mul (.const 1) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))))
      (.const 2) rfl
  have h3 : wPow 3 t = 6 * t := by
    unfold wPow
    rw [int_pow_succ (t + 1) 2, int_pow_succ (t + 1) 1, int_pow_succ (t + 1) 0,
        int_pow_succ t 2, int_pow_succ t 1, int_pow_succ t 0,
        int_pow_succ (t - 1) 2, int_pow_succ (t - 1) 1, int_pow_succ (t - 1) 0]
    exact mpoly_eq env
      (.add (.sub (.mul (.mul (.mul (.const 1) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))
                  (.mul (.const 2) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0))))
            (.mul (.mul (.mul (.const 1) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))))
      (.mul (.const 6) (.var 0)) rfl
  have h3_any : ∀ u : Int, wPow 3 u = 6 * u := by
    intro u
    let eu : Nat → Int := fun _ => u
    unfold wPow
    rw [int_pow_succ (u + 1) 2, int_pow_succ (u + 1) 1, int_pow_succ (u + 1) 0,
        int_pow_succ u 2, int_pow_succ u 1, int_pow_succ u 0,
        int_pow_succ (u - 1) 2, int_pow_succ (u - 1) 1, int_pow_succ (u - 1) 0]
    exact mpoly_eq eu
      (.add (.sub (.mul (.mul (.mul (.const 1) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))
                  (.mul (.const 2) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0))))
            (.mul (.mul (.mul (.const 1) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))) (.sub (.var 0) (.const 1))))
      (.mul (.const 6) (.var 0)) rfl
  refine ⟨h2, h3, ?_, ?_⟩
  · intro ht; rw [h3]; exact int_mul_pos (Int.NonNeg.mk 5) ht
  · intro a b hab
    rw [h3_any a, h3_any b]
    change Int.NonNeg (6 * b - (6 * a + 1))
    let eab : Nat → Int := fun | 0 => a | _ => b
    have : 6 * b - (6 * a + 1) = 6 * (b - (a + 1)) + 5 :=
      mpoly_eq eab
        (.sub (.mul (.const 6) (.var 1)) (.add (.mul (.const 6) (.var 0)) (.const 1)))
        (.add (.mul (.const 6) (.sub (.var 1) (.add (.var 0) (.const 1)))) (.const 5)) rfl
    rw [this]; exact int_nonneg_add_raw (int_nonneg_mul_raw (Int.NonNeg.mk 6) hab) (Int.NonNeg.mk 5)

/-- **Headline Theorem 12 (`discrete_abel_single_crossing_moment3_dom`)**:
Abstract single-crossing positivity lemma: for ANY finite horizon `M`, ANY strictly increasing
`w : Nat → Int`, and ANY zero-sum `μ : Nat → Int` with `μ t ≤ 0` (`t ≤ τ`), `0 ≤ μ t` (`τ < t`),
and `0 < μ t_star` (`τ < t_star ≤ M`), we have `0 < ∑_{t=0}^M w t * μ t`. Bundled with two
standalone numeric checks for `[0, 4, 5]` vs `[3, 4, 4]` (`∑ d² = 41`, `∑ d³: 155 < 189`);
the list-level Abel summation bridge lives in upstream `SpectralSieveAndSingleCrossing.lean`. -/
theorem discrete_abel_single_crossing_moment3_dom
    (w μ : Nat → Int) (M τ t_star : Nat)
    (hmono : ∀ a b : Nat, a < b → w a < w b)
    (hsum0 : sumRangeZ μ M = 0)
    (hneg : ∀ t : Nat, t ≤ τ → μ t ≤ 0)
    (hpos : ∀ t : Nat, τ < t → 0 ≤ μ t)
    (ht_gt : τ < t_star) (ht_le : t_star ≤ M)
    (hstrict : 0 < μ t_star) :
    0 < sumRangeZ (fun t => w t * μ t) M ∧
    ((0 : Int) * 0 + 4 * 4 + 5 * 5 = 3 * 3 + 4 * 4 + 4 * 4) ∧
    ((3 : Int) * 3 * 3 + 4 * 4 * 4 + 4 * 4 * 4 < 0 * 0 * 0 + 4 * 4 * 4 + 5 * 5 * 5) := by
  have hshift : ∀ n : Nat,
      sumRangeZ (fun t => (w t - w τ) * μ t) n =
      sumRangeZ (fun t => w t * μ t) n - w τ * sumRangeZ μ n := by
    intro n
    induction n with
    | zero => exact int_sub_mul (w 0) (w τ) (μ 0)
    | succ n ih =>
      change sumRangeZ (fun t => (w t - w τ) * μ t) n + (w (n + 1) - w τ) * μ (n + 1) =
        (sumRangeZ (fun t => w t * μ t) n + w (n + 1) * μ (n + 1)) -
        w τ * (sumRangeZ μ n + μ (n + 1))
      rw [ih, int_sub_mul, int_mul_add]
      let e : Nat → Int := fun
        | 0 => sumRangeZ (fun t => w t * μ t) n
        | 1 => w τ * sumRangeZ μ n
        | 2 => w (n + 1) * μ (n + 1)
        | _ => w τ * μ (n + 1)
      exact mpoly_eq e
        (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
        (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  have hterm_nn : ∀ t : Nat, 0 ≤ (w t - w τ) * μ t := by
    intro t
    cases nat_lt_or_ge τ t with
    | inl hgt =>
      have hwt : 0 ≤ w t - w τ := by
        change Int.NonNeg ((w t - w τ) - 0)
        rw [int_sub_eq_add_neg]; change Int.NonNeg ((w t - w τ) + 0); rw [int_add_zero]
        exact int_le_of_lt (hmono τ t hgt)
      exact int_mul_nonneg hwt (hpos t hgt)
    | inr hle =>
      have hwt : w t - w τ ≤ 0 := by
        cases nat_lt_or_ge t τ with
        | inl hlt =>
          exact int_add_eq_of_sub.mpr (int_le_of_lt (hmono t τ hlt))
        | inr hge =>
          have heq : t = τ := Nat.eq_iff_le_and_ge.mpr ⟨hle, hge⟩
          rw [heq, int_sub_self]; exact int_le_refl 0
      exact int_mul_nonpos_of_nonpos_nonpos hwt (hneg t hle)
  have hstar_pos : 0 < (w t_star - w τ) * μ t_star := by
    have hwt : 0 < w t_star - w τ := by
      change Int.NonNeg ((w t_star - w τ) - 1)
      let e : Nat → Int := fun | 0 => w t_star | _ => w τ
      have heq_w : (w t_star - w τ) - 1 = w t_star - (w τ + 1) :=
        mpoly_eq e (.sub (.sub (.var 0) (.var 1)) (.const 1))
                   (.sub (.var 0) (.add (.var 1) (.const 1))) rfl
      rw [heq_w]
      exact hmono τ t_star ht_gt
    exact int_mul_pos hwt hstrict
  have hsum_pos : ∀ n : Nat, t_star ≤ n → 0 < sumRangeZ (fun t => (w t - w τ) * μ t) n := by
    intro n
    induction n with
    | zero =>
      intro h0
      have ht0 : t_star = 0 := Nat.eq_zero_of_le_zero h0
      change 0 < (w 0 - w τ) * μ 0
      rw [← ht0]; exact hstar_pos
    | succ n ih =>
      intro hle
      change 0 < sumRangeZ (fun t => (w t - w τ) * μ t) n + (w (n + 1) - w τ) * μ (n + 1)
      cases nat_lt_or_ge n t_star with
      | inl hlt =>
        have heq : t_star = n + 1 := Nat.eq_iff_le_and_ge.mpr ⟨hle, hlt⟩
        have hnn : ∀ k : Nat, 0 ≤ sumRangeZ (fun t => (w t - w τ) * μ t) k := by
          intro k; induction k with
          | zero => exact hterm_nn 0
          | succ k ihk => exact int_nonneg_of_raw (int_nonneg_add_raw (int_raw_of_nonneg ihk) (int_raw_of_nonneg (hterm_nn (k + 1))))
        rw [← heq]
        change Int.NonNeg ((sumRangeZ (fun t => (w t - w τ) * μ t) n + (w t_star - w τ) * μ t_star) - 1)
        let e : Nat → Int := fun | 0 => sumRangeZ (fun t => (w t - w τ) * μ t) n | _ => (w t_star - w τ) * μ t_star
        have heq_a : (sumRangeZ (fun t => (w t - w τ) * μ t) n + (w t_star - w τ) * μ t_star) - 1 =
            sumRangeZ (fun t => (w t - w τ) * μ t) n + ((w t_star - w τ) * μ t_star - 1) :=
          mpoly_eq e (.sub (.add (.var 0) (.var 1)) (.const 1))
                     (.add (.var 0) (.sub (.var 1) (.const 1))) rfl
        rw [heq_a]
        exact int_nonneg_add_raw (int_raw_of_nonneg (hnn n)) hstar_pos
      | inr hge =>
        have hih := ih hge
        have hnn := int_raw_of_nonneg (hterm_nn (n + 1))
        change Int.NonNeg ((sumRangeZ (fun t => (w t - w τ) * μ t) n + (w (n + 1) - w τ) * μ (n + 1)) - 1)
        let e : Nat → Int := fun | 0 => sumRangeZ (fun t => (w t - w τ) * μ t) n | _ => (w (n + 1) - w τ) * μ (n + 1)
        have heq_b : (sumRangeZ (fun t => (w t - w τ) * μ t) n + (w (n + 1) - w τ) * μ (n + 1)) - 1 =
            (sumRangeZ (fun t => (w t - w τ) * μ t) n - 1) + (w (n + 1) - w τ) * μ (n + 1) :=
          mpoly_eq e (.sub (.add (.var 0) (.var 1)) (.const 1))
                     (.add (.sub (.var 0) (.const 1)) (.var 1)) rfl
        rw [heq_b]
        exact int_nonneg_add_raw hih hnn
  have hfin := hsum_pos M ht_le
  rw [hshift M, hsum0, int_mul_zero] at hfin
  have hsub0 : sumRangeZ (fun t => w t * μ t) M - 0 = sumRangeZ (fun t => w t * μ t) M := by
    rw [int_sub_eq_add_neg]; change sumRangeZ (fun t => w t * μ t) M + 0 = _; exact int_add_zero _
  rw [hsub0] at hfin
  exact ⟨hfin, rfl, Int.NonNeg.mk 33⟩

/-- **Headline Theorem 13 (`discrete_abel_plancherel_mu_sum_zero`)**:
Factor-of-2 cancellation lemma: under an *assumed* constant-weight-2 representation `habel`
and matched second moments `s2T = s2U`, `sumRangeZ μ M = 0` over ANY finite horizon `M`
(`M29` does not prove `habel` itself; the list-level Abel proof is in upstream
`SpectralSieveAndSingleCrossing.lean`). -/
theorem discrete_abel_plancherel_mu_sum_zero
    (μ : Nat → Int) (M : Nat) (s2T s2U : Int)
    (hmatch : s2T = s2U)
    (habel : 2 * (s2T - s2U) = sumRangeZ (fun t => 2 * μ t) M) :
    sumRangeZ μ M = 0 := by
  have hscale : ∀ n : Nat, sumRangeZ (fun t => 2 * μ t) n = 2 * sumRangeZ μ n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      change sumRangeZ (fun t => 2 * μ t) n + 2 * μ (n + 1) = 2 * (sumRangeZ μ n + μ (n + 1))
      rw [ih, int_mul_add]
  rw [hmatch, int_sub_self, int_mul_zero, hscale M] at habel
  have hzero : 2 * sumRangeZ μ M = 0 := habel.symm
  have h2pos : (0 : Int) < 2 := Int.NonNeg.mk 1
  cases int_nonneg_or_neg (sumRangeZ μ M) with
  | inl hnn =>
    cases int_lt_or_ge 0 (sumRangeZ μ M) with
    | inl hpos =>
      have := int_mul_pos h2pos hpos
      rw [hzero] at this; exact False.elim (int_not_lt_self 0 this)
    | inr hle => exact int_le_antisymm hle hnn
  | inr hneg =>
    have hp : 0 < -(sumRangeZ μ M) := by
      change Int.NonNeg (-(sumRangeZ μ M) - 1)
      let e : Nat → Int := fun _ => sumRangeZ μ M
      have heq_n : -(sumRangeZ μ M) - 1 = 0 - (sumRangeZ μ M + 1) :=
        mpoly_eq e (.sub (.neg (.var 0)) (.const 1)) (.sub (.const 0) (.add (.var 0) (.const 1))) rfl
      rw [heq_n]
      exact hneg
    have := int_mul_pos h2pos hp
    rw [int_mul_neg, hzero] at this
    exact False.elim (int_not_lt_self 0 this)

/-! ## 6. Left-Envelope Scaled Orthogonality (`das-hypercomplex-matrix-agi`) -/

def qLeftVec (q v : QuatZ) : QuatZ := qMul q v

def quatLeftDotCol (q : QuatZ) (c1 c2 : Nat) : Int :=
  let col (c : Nat) : QuatZ :=
    match c with
    | 0 => qMul q qOne
    | 1 => qMul q qI
    | 2 => qMul q qJ
    | _ => qMul q qK
  let u := col c1
  let v := col c2
  u.w * v.w + u.x * v.x + u.y * v.y + u.z * v.z

/-- **Headline Theorem 14 (`left_envelope_norm_preserve_quat`, `das-hypercomplex-matrix-agi`)**:
Exact scaled-orthogonality `L(q)ᵀ L(q) = N(q) I₄` across all diagonal and off-diagonal Gram
entries of the 4×4 integer left-multiplication matrix `L(q)`, restoring associative parallel
prefix scan `L(p * q) v = L(p) (L(q) v)`. -/
theorem left_envelope_norm_preserve_quat (p q v : QuatZ) :
    (quatLeftDotCol q 0 0 = qNorm q ∧ quatLeftDotCol q 1 1 = qNorm q ∧
     quatLeftDotCol q 2 2 = qNorm q ∧ quatLeftDotCol q 3 3 = qNorm q) ∧
    (quatLeftDotCol q 0 1 = 0 ∧ quatLeftDotCol q 0 2 = 0 ∧ quatLeftDotCol q 0 3 = 0 ∧
     quatLeftDotCol q 1 2 = 0 ∧ quatLeftDotCol q 1 3 = 0 ∧ quatLeftDotCol q 2 3 = 0) ∧
    qLeftVec (qMul p q) v = qLeftVec p (qLeftVec q v) := by
  let envQ : Nat → Int := fun | 0 => q.w | 1 => q.x | 2 => q.y | _ => q.z
  have hq0 : qMul q qOne = { w := q.w, x := q.x, y := q.y, z := q.z } := by
    apply qMul_ext
    · exact mpoly_eq envQ (.sub (.sub (.sub (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 0) rfl
    · exact mpoly_eq envQ (.sub (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 1) rfl
    · exact mpoly_eq envQ (.add (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 1))) (.mul (.var 3) (.const 0))) (.var 2) rfl
    · exact mpoly_eq envQ (.add (.sub (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 1))) (.var 3) rfl
  have hq1 : qMul q qI = { w := -q.x, x := q.w, y := q.z, z := -q.y } := by
    apply qMul_ext
    · exact mpoly_eq envQ (.sub (.sub (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.neg (.var 1)) rfl
    · exact mpoly_eq envQ (.sub (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 0) rfl
    · exact mpoly_eq envQ (.add (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 1))) (.var 3) rfl
    · exact mpoly_eq envQ (.add (.sub (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 1))) (.mul (.var 3) (.const 0))) (.neg (.var 2)) rfl
  have hq2 : qMul q qJ = { w := -q.y, x := -q.z, y := q.w, z := q.x } := by
    apply qMul_ext
    · exact mpoly_eq envQ (.sub (.sub (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 1))) (.mul (.var 3) (.const 0))) (.neg (.var 2)) rfl
    · exact mpoly_eq envQ (.sub (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 1))) (.neg (.var 3)) rfl
    · exact mpoly_eq envQ (.add (.add (.sub (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 0) rfl
    · exact mpoly_eq envQ (.add (.sub (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 1) rfl
  have hq3 : qMul q qK = { w := -q.z, x := q.y, y := -q.x, z := q.w } := by
    apply qMul_ext
    · exact mpoly_eq envQ (.sub (.sub (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 1))) (.neg (.var 3)) rfl
    · exact mpoly_eq envQ (.sub (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 1))) (.mul (.var 3) (.const 0))) (.var 2) rfl
    · exact mpoly_eq envQ (.add (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.neg (.var 1)) rfl
    · exact mpoly_eq envQ (.add (.sub (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.const 0))) (.mul (.var 3) (.const 0))) (.var 0) rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, qMul_assoc p q v⟩
  · rw [show quatLeftDotCol q 0 0 = qNorm (qMul q qOne) from rfl, q8_norm_multiplicative]
    exact mpoly_eq envQ (.mul (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.const 1))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · rw [show quatLeftDotCol q 1 1 = qNorm (qMul q qI) from rfl, q8_norm_multiplicative]
    exact mpoly_eq envQ (.mul (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.const 1))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · rw [show quatLeftDotCol q 2 2 = qNorm (qMul q qJ) from rfl, q8_norm_multiplicative]
    exact mpoly_eq envQ (.mul (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.const 1))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · rw [show quatLeftDotCol q 3 3 = qNorm (qMul q qK) from rfl, q8_norm_multiplicative]
    exact mpoly_eq envQ (.mul (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.const 1))
      (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) rfl
  · unfold quatLeftDotCol; dsimp only; rw [hq0, hq1]
    exact mpoly_eq envQ (.add (.add (.add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0))) (.mul (.var 2) (.var 3))) (.mul (.var 3) (.neg (.var 2)))) (.const 0) rfl
  · unfold quatLeftDotCol; dsimp only; rw [hq0, hq2]
    exact mpoly_eq envQ (.add (.add (.add (.mul (.var 0) (.neg (.var 2))) (.mul (.var 1) (.neg (.var 3)))) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.var 1))) (.const 0) rfl
  · unfold quatLeftDotCol; dsimp only; rw [hq0, hq3]
    exact mpoly_eq envQ (.add (.add (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.neg (.var 1)))) (.mul (.var 3) (.var 0))) (.const 0) rfl
  · unfold quatLeftDotCol; dsimp only; rw [hq1, hq2]
    exact mpoly_eq envQ (.add (.add (.add (.mul (.neg (.var 1)) (.neg (.var 2))) (.mul (.var 0) (.neg (.var 3)))) (.mul (.var 3) (.var 0))) (.mul (.neg (.var 2)) (.var 1))) (.const 0) rfl
  · unfold quatLeftDotCol; dsimp only; rw [hq1, hq3]
    exact mpoly_eq envQ (.add (.add (.add (.mul (.neg (.var 1)) (.neg (.var 3))) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.neg (.var 1)))) (.mul (.neg (.var 2)) (.var 0))) (.const 0) rfl
  · unfold quatLeftDotCol; dsimp only; rw [hq2, hq3]
    exact mpoly_eq envQ (.add (.add (.add (.mul (.neg (.var 2)) (.neg (.var 3))) (.mul (.neg (.var 3)) (.var 2))) (.mul (.var 0) (.neg (.var 1)))) (.mul (.var 1) (.var 0))) (.const 0) rfl

/-! ## 7. Negative Controls & Pure-Gauge Covariance (`qwen4-hyperstream` / `gr-qc`) -/

/-- **Headline Theorem 15 (`speculative_drop_bias_identity`, `qwen4-hyperstream`)**:
Denominator-free integer TV bias of dropping the target token from a speculative draft branch:
`(a * D + (D - a) * a) - a * D = a * (D - a)`, strictly positive for ALL `0 < a < D`. -/
theorem speculative_drop_bias_identity (a D : Int) (ha : 0 < a) (hD : a < D) :
    (a * D + (D - a) * a) - a * D = a * (D - a) ∧ 0 < a * (D - a) := by
  let env : Nat → Int := fun | 0 => a | _ => D
  refine ⟨mpoly_eq env
    (.sub (.add (.mul (.var 0) (.var 1)) (.mul (.sub (.var 1) (.var 0)) (.var 0)))
          (.mul (.var 0) (.var 1)))
    (.mul (.var 0) (.sub (.var 1) (.var 0))) rfl, ?_⟩
  have hDa : 0 < D - a := by
    change Int.NonNeg ((D - a) - 1)
    have heq_da : (D - a) - 1 = D - (a + 1) :=
      mpoly_eq env (.sub (.sub (.var 1) (.var 0)) (.const 1))
                   (.sub (.var 1) (.add (.var 0) (.const 1))) rfl
    rw [heq_da]
    exact hD
  exact int_mul_pos ha hDa

/-- **Headline Theorem 16 (`canonical_vs_mechanical_gauge_shift`, `gr-qc`)**:
Under any pure gauge transformation `χ : Int` shifting both canonical momentum `p ↦ p + χ`
and vector potential `A ↦ A + χ`, mechanical momentum `p - A` is strictly invariant while
canonical momentum shifts (`p + χ ≠ p`) whenever `χ ≠ 0`. -/
theorem canonical_vs_mechanical_gauge_shift (p A χ : Int) :
    (p + χ) - (A + χ) = p - A ∧ (χ ≠ 0 → p + χ ≠ p) := by
  let env : Nat → Int := fun | 0 => p | 1 => A | _ => χ
  refine ⟨mpoly_eq env
    (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
    (.sub (.var 0) (.var 1)) rfl, ?_⟩
  intro hχ hp
  have : p + χ = p + 0 := by rw [hp, int_add_zero]
  rw [int_add_comm p χ, int_add_comm p 0] at this
  exact hχ (int_add_right_cancel this)

end DAS.MathToolkit.M29

#print axioms DAS.MathToolkit.M29.int_affine_majorant_finite_domain_exclusion
#print axioms DAS.MathToolkit.M29.rat_exact_chord_exclusion
#print axioms DAS.MathToolkit.M29.two_dim_support_plane_exclusion
#print axioms DAS.MathToolkit.M29.two_dim_support_plane_dominates
#print axioms DAS.MathToolkit.M29.q8_holonomy_nonabelian_order_sep
#print axioms DAS.MathToolkit.M29.q8_norm_multiplicative
#print axioms DAS.MathToolkit.M29.q8_pure_gauge_conjugation_invariants
#print axioms DAS.MathToolkit.M29.affine_pair_noncomm_order_sep
#print axioms DAS.MathToolkit.M29.signed_edge_vertex_potential_weak_duality
#print axioms DAS.MathToolkit.M29.schur_cauchy_schwarz_min_energy_lb
#print axioms DAS.MathToolkit.M29.discrete_abel_second_diff_pos
#print axioms DAS.MathToolkit.M29.discrete_abel_single_crossing_moment3_dom
#print axioms DAS.MathToolkit.M29.discrete_abel_plancherel_mu_sum_zero
#print axioms DAS.MathToolkit.M29.left_envelope_norm_preserve_quat
#print axioms DAS.MathToolkit.M29.speculative_drop_bias_identity
#print axioms DAS.MathToolkit.M29.canonical_vs_mechanical_gauge_shift

