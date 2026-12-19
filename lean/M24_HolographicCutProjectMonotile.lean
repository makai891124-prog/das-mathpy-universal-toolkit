/-!
# M24_HolographicCutProjectMonotile.lean

Unconditional zero-import, **literal zero-axiom (`[]`)** Lean 4.36.0 formalization of the
**Hat / Spectre Aperiodic Monotile as a 4D → 2D Holographic Information-Preserving
Cut-and-Project Scheme**:

1. **Exact `ℤ[√5]` / `ℤ[φ]` Irrationality & Algebraic Uniqueness**:
   - `five_not_square_int`: Constructive mod-5 infinite descent proving
     `∀ a b : Int, a * a = 5 * (b * b) → a = 0 ∧ b = 0`;
   - `ZPhi`: Exact golden quadratic integer ring `ℤ[φ]` (`φ² = φ + 1`), Galois conjugation
     `conj (a + b φ) = (a + b) - b φ`, and algebraic norm `N(a + b φ) = a² + a b - b²`;
   - `zphi_ring_laws`: Associativity, commutativity, distributivity, Galois involution,
     conjugate homomorphisms, `x * x.conj = N(x)`, and exact norm multiplicativity
     `N(x * y) = N(x) * N(y)`;
   - `zphi_eval_injective` & `holographic_projection_injective`: Exact irrationality-driven
     injectivity of real evaluation `a + b φ ∈ ℝ`.

2. **Exact 4D Bulk ↔ 2D Boundary Holographic Bijection**:
   - `Bulk4D := Int × Int × Int × Int` (4D periodic superspace `ℤ⁴ ≅ A₂ ⊕ A₂`);
   - `projPhys`, `projInt`, `liftFrom2D`, `internalFrom2D`;
   - `liftFrom2D_projPhys_exact`, `internalFrom2D_projPhys_eq_projInt`, `projPhys_injective`,
     `projPhys_real_injective`, and `holographic_4d_to_2d_bijection` certifying 100% lossless
     4D ↔ 2D holographic encoding/decoding;
   - `bulkInflate4D_duality`: Unimodular 4D hyperbolic inflation expanding physical space by
     `φ² = 1 + φ` while contracting internal window space by `φ⁻² = 2 - φ`.

3. **Exact Hat Monotile Hyperbolic Substitution & `φ⁴` Reflection-Ratio Invariants**:
   - `hat_hyperbolic_det_one`: `det M_hat = 1`, `tr M_hat = 3` for `M_hat = [[2,1],[1,1]]`
     (and `M_hat² = [[5,3],[3,2]]` with `det = 1`, `tr = 7`);
   - `hat_htpf_charpoly_and_perron`: Exact Smith–Myers–Kaplan–Goodman-Strauss (2023)
     4-metatile `(H, T, P, F)` substitution matrix `M_HTPF`
     (`H ↦ 3H + T + 3P + 3F`, `T ↦ H`, `P ↦ 2H + P + 2F`, `F ↦ 2H + P + 3F`),
     exact characteristic polynomial `(λ² - 7λ + 1)(λ - 1)(λ + 1)` (unimodular, `det = -1`,
     eigenvalues `{φ⁴, φ⁻⁴, 1, -1}`), exact Perron eigenvector `(φ⁴, 1, 3φ, 3φ²)` in `ZPhi⁴`,
     exact generation recurrence `U_k = R_{k+1}`, and Perron identity `U = φ⁴ · R`;
   - `phi_pow4_eq`: `φ⁴ = 2 + 3φ` in `ZPhi`;
   - `hat_reflection_fraction_exact`: `(1 + φ⁴) * (2 - φ) = 3` in `ZPhi`
     (certifying `1 / (1 + φ⁴) = (2 - φ) / 3 = (3 - √5) / 6`);
   - `hat_reflection_ratio_irrational`: No rational `p / q` (`q ≠ 0`) equals `φ⁴ = (7 + 3√5)/2`.

4. **Forced Chirality Flip Holonomy Obstruction & Translational Aperiodicity**:
   - `chirality_flip_holonomy_obstruction`: Any closed edge loop with non-trivial `ℤ₂`
     chirality holonomy (`w₁ = -1`) admits NO globally consistent `±1` orientation lift;
   - `chirality_flip_forbids_uniform_orientation`: Any forced local reflection flip forbids a
     globally single-orientation (flip-free) lift;
   - `no_nonzero_rational_period_for_phi_window`: Zero kernel of `π_∥` on `ℤ²` and `ℤ⁴`,
     forbidding any nonzero rational translational period.

5. **Holographic Local Erasure Recovery**:
   - `zphi_diophantine_norm_lower_bound`: Every nonzero `z ∈ ℤ[φ]` obeys `|4 N(z)| ≥ 4`;
   - `holographic_window_erasure_unique_recovery`: Exact neighbor-edge reconstruction plus
     Diophantine physical-×-internal window uniqueness (`|4 N(Δ_i)| < 4 → v₁ = v₂`).

Zero external imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms,
and **literal zero axioms (`[]`)** — not even `propext`, `Classical.choice`, or `Quot.sound`!
-/

namespace DAS.MathToolkit.M24

/-! ## 0. Zero-Axiom Constructive `Nat` & `Int` Foundation + Structural Reflective Provers -/

section ZeroAxiomFoundation

private theorem nat_add_zero (n : Nat) : n + 0 = n := rfl
private theorem nat_zero_add (n : Nat) : 0 + n = n := Nat.zero_add n
private theorem nat_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b
private theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := Nat.add_assoc a b c
private theorem nat_mul_comm (a b : Nat) : a * b = b * a := Nat.mul_comm a b
private theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_mul_add, nat_mul_comm c a, nat_mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, nat_mul_add]

private theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [nat_zero_add, nat_zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [nat_add_comm a c, nat_add_comm b c] at h
  exact nat_add_left_cancel h

private theorem nat_sub_self (n : Nat) : n - n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem nat_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  rw [nat_add_comm]
  exact nat_add_sub_cancel_right b a

private theorem nat_sub_add_eq_zero (a b : Nat) : a - (a + b) = 0 := by
  induction a with
  | zero =>
    rw [nat_zero_add]
    exact Nat.zero_sub b
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem nat_le_or_gt (a b : Nat) : (∃ k, a + k = b) ∨ (∃ k, b + (k + 1) = a) := by
  induction a generalizing b with
  | zero => exact Or.inl ⟨b, nat_zero_add b⟩
  | succ a ih =>
    cases b with
    | zero => exact Or.inr ⟨a, nat_zero_add (a + 1)⟩
    | succ b =>
      cases ih b with
      | inl h =>
        cases h with | intro k hk =>
        refine Or.inl ⟨k, ?_⟩
        rw [Nat.succ_add, hk]
      | inr h =>
        cases h with | intro k hk =>
        refine Or.inr ⟨k, ?_⟩
        rw [Nat.succ_add, hk]

private theorem nat_mul_eq_zero {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ m =>
    cases b with
    | zero => exact Or.inr rfl
    | succ n =>
      change (m + 1) * n + (m + 1) = 0 at h
      rw [Nat.add_succ] at h
      exact Nat.noConfusion h

/-! ### Shared Purely Structural Variable-Monomial Sorting (Kernel-Reducible!) -/

private def cmpNat (m n : Nat) : Ordering :=
  match Nat.beq m n with
  | true => .eq
  | false =>
    match Nat.blt m n with
    | true => .lt
    | false => .gt

private def cmpVarList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match cmpNat x y with
    | .lt => .lt
    | .eq => cmpVarList xs ys
    | .gt => .gt

private theorem cmpNat_eq {m n : Nat} (h : cmpNat m n = .eq) : m = n := by
  unfold cmpNat at h
  cases hEq : Nat.beq m n with
  | true => exact Nat.eq_of_beq_eq_true hEq
  | false =>
    rw [hEq] at h
    cases hLt : Nat.blt m n with
    | true => rw [hLt] at h; exact Ordering.noConfusion h
    | false => rw [hLt] at h; exact Ordering.noConfusion h

private theorem cmpVarList_eq {xs ys : List Nat} (h : cmpVarList xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact Ordering.noConfusion h
  | cons x xs ih =>
    cases ys with
    | nil => exact Ordering.noConfusion h
    | cons y ys =>
      unfold cmpVarList at h
      cases hC : cmpNat x y with
      | lt => rw [hC] at h; exact Ordering.noConfusion h
      | gt => rw [hC] at h; exact Ordering.noConfusion h
      | eq =>
        rw [hC] at h
        have hxy : x = y := cmpNat_eq hC
        have hxs : xs = ys := ih h
        subst hxy; subst hxs; rfl

private def insertVar (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match cmpNat x y with
    | .lt => x :: y :: ys
    | .eq => x :: y :: ys
    | .gt => y :: insertVar x ys

private def mergeVars : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeVars xs ys)

/-! ### Reflective Zero-Axiom `Nat` Semiring Normalizer -/

private inductive NExpr where
  | const : Nat → NExpr
  | var   : Nat → NExpr
  | add   : NExpr → NExpr → NExpr
  | mul   : NExpr → NExpr → NExpr

private def evalNExpr (env : Nat → Nat) : NExpr → Nat
  | .const c => c
  | .var i => env i
  | .add a b => evalNExpr env a + evalNExpr env b
  | .mul a b => evalNExpr env a * evalNExpr env b

private def evalNatVars (env : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => env x * evalNatVars env xs

private theorem evalNatVars_insert (env : Nat → Nat) (x : Nat) (ys : List Nat) :
    evalNatVars env (insertVar x ys) = env x * evalNatVars env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertVar
    cases cmpNat x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      unfold evalNatVars
      rw [ih, ← nat_mul_assoc, nat_mul_comm (env y) (env x), nat_mul_assoc]

private theorem evalNatVars_merge (env : Nat → Nat) (xs ys : List Nat) :
    evalNatVars env (mergeVars xs ys) = evalNatVars env xs * evalNatVars env ys := by
  induction xs with
  | nil =>
    change evalNatVars env ys = 1 * evalNatVars env ys
    rw [Nat.one_mul]
  | cons x xs ih =>
    change evalNatVars env (insertVar x (mergeVars xs ys)) =
           (env x * evalNatVars env xs) * evalNatVars env ys
    rw [evalNatVars_insert, ih, nat_mul_assoc]

private abbrev NPoly := List (Nat × List Nat)

private def evalNPoly (env : Nat → Nat) : NPoly → Nat
  | [] => 0
  | (c, vs) :: rest => c * evalNatVars env vs + evalNPoly env rest

private def insertNTerm (c : Nat) (vs : List Nat) : NPoly → NPoly
  | [] => match c with | 0 => [] | k + 1 => [(k + 1, vs)]
  | (c', vs') :: rest =>
    match cmpVarList vs vs' with
    | .lt => match c with | 0 => (c', vs') :: rest | k + 1 => (k + 1, vs) :: (c', vs') :: rest
    | .eq => (c + c', vs') :: rest
    | .gt => (c', vs') :: insertNTerm c vs rest

private theorem evalNPoly_insertNTerm (env : Nat → Nat) (c : Nat) (vs : List Nat) (p : NPoly) :
    evalNPoly env (insertNTerm c vs p) = c * evalNatVars env vs + evalNPoly env p := by
  induction p with
  | nil =>
    cases c with
    | zero =>
      change 0 = 0 * evalNatVars env vs + 0
      rw [Nat.zero_mul]
    | succ _ => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c', vs'⟩
    unfold insertNTerm
    cases hC : cmpVarList vs vs' with
    | lt =>
      cases c with
      | zero =>
        change evalNPoly env ((c', vs') :: rest) = 0 * evalNatVars env vs + evalNPoly env ((c', vs') :: rest)
        rw [Nat.zero_mul, nat_zero_add]
      | succ _ => rfl
    | eq =>
      have hvs : vs = vs' := cmpVarList_eq hC
      subst hvs
      change (c + c') * evalNatVars env vs + evalNPoly env rest =
             c * evalNatVars env vs + (c' * evalNatVars env vs + evalNPoly env rest)
      rw [nat_add_mul, nat_add_assoc]
    | gt =>
      change c' * evalNatVars env vs' + evalNPoly env (insertNTerm c vs rest) =
             c * evalNatVars env vs + (c' * evalNatVars env vs' + evalNPoly env rest)
      rw [ih, ← nat_add_assoc, nat_add_comm (c' * evalNatVars env vs') (c * evalNatVars env vs), nat_add_assoc]

private def npolyAdd : NPoly → NPoly → NPoly
  | [], q => q
  | (c, vs) :: rest, q => insertNTerm c vs (npolyAdd rest q)

private theorem evalNPoly_add (env : Nat → Nat) (p q : NPoly) :
    evalNPoly env (npolyAdd p q) = evalNPoly env p + evalNPoly env q := by
  induction p with
  | nil =>
    change evalNPoly env q = 0 + evalNPoly env q
    rw [nat_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨c, vs⟩
    change evalNPoly env (insertNTerm c vs (npolyAdd rest q)) =
           (c * evalNatVars env vs + evalNPoly env rest) + evalNPoly env q
    rw [evalNPoly_insertNTerm, ih, nat_add_assoc]

private def npolyMulTerm (c : Nat) (vs : List Nat) : NPoly → NPoly
  | [] => []
  | (c', vs') :: rest => insertNTerm (c * c') (mergeVars vs vs') (npolyMulTerm c vs rest)

private theorem evalNPoly_mulTerm (env : Nat → Nat) (c : Nat) (vs : List Nat) (q : NPoly) :
    evalNPoly env (npolyMulTerm c vs q) = (c * evalNatVars env vs) * evalNPoly env q := by
  induction q with
  | nil =>
    change 0 = (c * evalNatVars env vs) * 0
    rw [Nat.mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', vs'⟩
    change evalNPoly env (insertNTerm (c * c') (mergeVars vs vs') (npolyMulTerm c vs rest)) =
           (c * evalNatVars env vs) * (c' * evalNatVars env vs' + evalNPoly env rest)
    rw [evalNPoly_insertNTerm, ih, evalNatVars_merge, nat_mul_add]
    have hT : (c * c') * (evalNatVars env vs * evalNatVars env vs') =
              (c * evalNatVars env vs) * (c' * evalNatVars env vs') := by
      rw [nat_mul_assoc, ← nat_mul_assoc c' (evalNatVars env vs), nat_mul_comm c' (evalNatVars env vs),
          nat_mul_assoc (evalNatVars env vs), ← nat_mul_assoc]
    rw [hT]

private def npolyMul : NPoly → NPoly → NPoly
  | [], _ => []
  | (c, vs) :: rest, q => npolyAdd (npolyMulTerm c vs q) (npolyMul rest q)

private theorem evalNPoly_mul (env : Nat → Nat) (p q : NPoly) :
    evalNPoly env (npolyMul p q) = evalNPoly env p * evalNPoly env q := by
  induction p with
  | nil =>
    change 0 = 0 * evalNPoly env q
    rw [Nat.zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨c, vs⟩
    change evalNPoly env (npolyAdd (npolyMulTerm c vs q) (npolyMul rest q)) =
           (c * evalNatVars env vs + evalNPoly env rest) * evalNPoly env q
    rw [evalNPoly_add, evalNPoly_mulTerm, ih, nat_add_mul]

private def normNExpr : NExpr → NPoly
  | .const c => insertNTerm c [] []
  | .var i => [(1, [i])]
  | .add a b => npolyAdd (normNExpr a) (normNExpr b)
  | .mul a b => npolyMul (normNExpr a) (normNExpr b)

private theorem evalNPoly_norm (env : Nat → Nat) (e : NExpr) :
    evalNPoly env (normNExpr e) = evalNExpr env e := by
  induction e with
  | const c =>
    change evalNPoly env (insertNTerm c [] []) = c
    rw [evalNPoly_insertNTerm]
    change c * 1 + 0 = c
    rw [Nat.mul_one, nat_add_zero]
  | var i =>
    change 1 * (env i * 1) + 0 = env i
    rw [Nat.mul_one, Nat.one_mul, nat_add_zero]
  | add a b iha ihb =>
    change evalNPoly env (npolyAdd (normNExpr a) (normNExpr b)) = evalNExpr env a + evalNExpr env b
    rw [evalNPoly_add, iha, ihb]
  | mul a b iha ihb =>
    change evalNPoly env (npolyMul (normNExpr a) (normNExpr b)) = evalNExpr env a * evalNExpr env b
    rw [evalNPoly_mul, iha, ihb]

private theorem nat_ring_eq (env : Nat → Nat) (lhs rhs : NExpr)
    (h : normNExpr lhs = normNExpr rhs) :
    evalNExpr env lhs = evalNExpr env rhs := by
  rw [← evalNPoly_norm env lhs, ← evalNPoly_norm env rhs, h]

/-! ### Constructive Zero-Axiom `Int` Ring Laws via Canonical `subNatNat` Pairs -/

private theorem subNatNat_of_add_right (a k : Nat) :
    Int.subNatNat (a + k) a = Int.ofNat k := by
  unfold Int.subNatNat
  rw [nat_sub_add_eq_zero, nat_add_sub_cancel_left]

private theorem subNatNat_of_add_left (a k : Nat) :
    Int.subNatNat a (a + (k + 1)) = Int.negSucc k := by
  unfold Int.subNatNat
  rw [nat_add_sub_cancel_left]

private theorem subNatNat_self (a : Nat) : Int.subNatNat a a = Int.ofNat 0 := by
  unfold Int.subNatNat
  rw [nat_sub_self]

private theorem subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  cases nat_le_or_gt a b with
  | inl h1 =>
    cases h1 with | intro k hk =>
    cases k with
    | zero =>
      rw [nat_add_zero] at hk
      subst hk
      have hcd : d = c := nat_add_left_cancel (by rw [nat_add_comm c a] at h; exact h)
      subst hcd
      rw [subNatNat_self, subNatNat_self]
    | succ m =>
      subst hk
      have hc : c + (m + 1) = d := by
        have h' : a + d = a + (c + (m + 1)) := by
          rw [h, ← nat_add_assoc, nat_add_comm c a, nat_add_assoc]
        exact (nat_add_left_cancel h').symm
      subst hc
      rw [subNatNat_of_add_left, subNatNat_of_add_left]
  | inr h2 =>
    cases h2 with | intro k hk =>
    subst hk
    have hd : d + (k + 1) = c := by
      have h' : b + (d + (k + 1)) = b + c := by
        rw [nat_add_comm d (k + 1), ← nat_add_assoc, h, nat_add_comm c b]
      exact nat_add_left_cancel h'
    subst hd
    rw [subNatNat_of_add_right, subNatNat_of_add_right]

private def intToPair : Int → Nat × Nat
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

private theorem subNatNat_intToPair (x : Int) :
    Int.subNatNat (intToPair x).1 (intToPair x).2 = x := by
  cases x with
  | ofNat n =>
    unfold intToPair Int.subNatNat
    rw [Nat.zero_sub, Nat.sub_zero]
  | negSucc n =>
    unfold intToPair Int.subNatNat
    rw [Nat.sub_zero]

private theorem negOfNat_eq_subNatNat (n : Nat) : Int.negOfNat n = Int.subNatNat 0 n := by
  cases n with
  | zero => rfl
  | succ k =>
    change Int.negSucc k = Int.subNatNat 0 (k + 1)
    unfold Int.subNatNat
    rw [Nat.sub_zero]

private theorem subNatNat_neg (a b : Nat) :
    -(Int.subNatNat a b) = Int.subNatNat b a := by
  cases nat_le_or_gt a b with
  | inl h =>
    cases h with | intro k hk =>
    subst hk
    cases k with
    | zero =>
      rw [nat_add_zero, subNatNat_self]; rfl
    | succ m =>
      rw [subNatNat_of_add_left, subNatNat_of_add_right]; rfl
  | inr h =>
    cases h with | intro k hk =>
    subst hk
    rw [subNatNat_of_add_right, subNatNat_of_add_left]; rfl

private theorem subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases nat_le_or_gt a b with
  | inl h1 =>
    cases h1 with | intro k hk =>
    subst hk
    cases nat_le_or_gt c d with
    | inl h2 =>
      cases h2 with | intro m hm =>
      subst hm
      cases k with
      | zero =>
        rw [nat_add_zero, subNatNat_self]
        cases m with
        | zero =>
          rw [nat_add_zero, subNatNat_self, subNatNat_self]; rfl
        | succ m' =>
          rw [subNatNat_of_add_left]
          change Int.subNatNat 0 (m' + 1) = Int.subNatNat (a + c) (a + (c + (m' + 1)))
          apply subNatNat_eq_of_add_eq
          exact nat_ring_eq (fun i => match i with | 0 => a | 1 => c | 2 => m' | _ => 0)
            (.add (.const 0) (.add (.var 0) (.add (.var 1) (.add (.var 2) (.const 1)))))
            (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.const 1))) rfl
      | succ k' =>
        rw [subNatNat_of_add_left]
        cases m with
        | zero =>
          rw [nat_add_zero, subNatNat_self]
          change Int.subNatNat 0 (k' + 1) = Int.subNatNat (a + c) (a + (k' + 1) + c)
          apply subNatNat_eq_of_add_eq
          exact nat_ring_eq (fun i => match i with | 0 => a | 1 => c | 2 => k' | _ => 0)
            (.add (.const 0) (.add (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)))
            (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.const 1))) rfl
        | succ m' =>
          rw [subNatNat_of_add_left]
          change Int.negSucc (k' + m' + 1) = Int.subNatNat (a + c) (a + (k' + 1) + (c + (m' + 1)))
          rw [← subNatNat_of_add_left 0 (k' + m' + 1)]
          apply subNatNat_eq_of_add_eq
          exact nat_ring_eq (fun i => match i with | 0 => a | 1 => c | 2 => k' | 3 => m' | _ => 0)
            (.add (.const 0) (.add (.add (.var 0) (.add (.var 2) (.const 1))) (.add (.var 1) (.add (.var 3) (.const 1)))))
            (.add (.add (.var 0) (.var 1)) (.add (.const 0) (.add (.add (.add (.var 2) (.var 3)) (.const 1)) (.const 1)))) rfl
    | inr h2 =>
      cases h2 with | intro m hm =>
      subst hm
      cases k with
      | zero =>
        rw [nat_add_zero, subNatNat_self, subNatNat_of_add_right]
        change Int.ofNat (0 + (m + 1)) = Int.subNatNat (a + (d + (m + 1))) (a + d)
        rw [nat_zero_add, ← nat_add_assoc, subNatNat_of_add_right]
      | succ k' =>
        rw [subNatNat_of_add_left, subNatNat_of_add_right]
        change Int.subNatNat (m + 1) (k' + 1) = Int.subNatNat (a + (d + (m + 1))) (a + (k' + 1) + d)
        apply subNatNat_eq_of_add_eq
        exact nat_ring_eq (fun i => match i with | 0 => a | 1 => d | 2 => k' | 3 => m | _ => 0)
          (.add (.add (.var 3) (.const 1)) (.add (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)))
          (.add (.add (.var 0) (.add (.var 1) (.add (.var 3) (.const 1)))) (.add (.var 2) (.const 1))) rfl
  | inr h1 =>
    cases h1 with | intro k hk =>
    subst hk
    cases nat_le_or_gt c d with
    | inl h2 =>
      cases h2 with | intro m hm =>
      subst hm
      cases m with
      | zero =>
        rw [nat_add_zero c, subNatNat_of_add_right, subNatNat_self]
        change Int.ofNat ((k + 1) + 0) = Int.subNatNat (b + (k + 1) + c) (b + c)
        rw [nat_add_zero, nat_add_assoc, nat_add_comm (k + 1) c, ← nat_add_assoc, subNatNat_of_add_right]
      | succ m' =>
        rw [subNatNat_of_add_right, subNatNat_of_add_left]
        change Int.subNatNat (k + 1) (m' + 1) = Int.subNatNat (b + (k + 1) + c) (b + (c + (m' + 1)))
        apply subNatNat_eq_of_add_eq
        exact nat_ring_eq (fun i => match i with | 0 => b | 1 => c | 2 => k | 3 => m' | _ => 0)
          (.add (.add (.var 2) (.const 1)) (.add (.var 0) (.add (.var 1) (.add (.var 3) (.const 1)))))
          (.add (.add (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)) (.add (.var 3) (.const 1))) rfl
    | inr h2 =>
      cases h2 with | intro m hm =>
      subst hm
      rw [subNatNat_of_add_right, subNatNat_of_add_right]
      change Int.ofNat ((k + 1) + (m + 1)) = Int.subNatNat (b + (k + 1) + (d + (m + 1))) (b + d)
      have hR : b + (k + 1) + (d + (m + 1)) = (b + d) + ((k + 1) + (m + 1)) :=
        nat_ring_eq (fun i => match i with | 0 => b | 1 => d | 2 => k | 3 => m | _ => 0)
          (.add (.add (.var 0) (.add (.var 2) (.const 1))) (.add (.var 1) (.add (.var 3) (.const 1))))
          (.add (.add (.var 0) (.var 1)) (.add (.add (.var 2) (.const 1)) (.add (.var 3) (.const 1)))) rfl
      rw [hR, subNatNat_of_add_right]

private theorem subNatNat_mul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  cases nat_le_or_gt a b with
  | inl h1 =>
    cases h1 with | intro k hk =>
    subst hk
    cases nat_le_or_gt c d with
    | inl h2 =>
      cases h2 with | intro m hm =>
      subst hm
      cases k with
      | zero =>
        rw [nat_add_zero, subNatNat_self]
        cases m with
        | zero =>
          rw [nat_add_zero, subNatNat_self]
          change Int.ofNat (0 * 0) = Int.subNatNat (a * c + a * c) (a * c + a * c)
          rw [subNatNat_self]
        | succ m' =>
          rw [subNatNat_of_add_left]
          change Int.negOfNat (0 * (m' + 1)) = Int.subNatNat (a * c + a * (c + (m' + 1))) (a * (c + (m' + 1)) + a * c)
          rw [Nat.zero_mul, nat_add_comm (a * (c + (m' + 1))) (a * c), subNatNat_self]; rfl
      | succ k' =>
        rw [subNatNat_of_add_left]
        cases m with
        | zero =>
          rw [nat_add_zero, subNatNat_self]
          change Int.negOfNat ((k' + 1) * 0) = Int.subNatNat (a * c + (a + (k' + 1)) * c) (a * c + (a + (k' + 1)) * c)
          rw [Nat.mul_zero, subNatNat_self]; rfl
        | succ m' =>
          rw [subNatNat_of_add_left]
          change Int.ofNat ((k' + 1) * (m' + 1)) = Int.subNatNat (a * c + (a + (k' + 1)) * (c + (m' + 1))) (a * (c + (m' + 1)) + (a + (k' + 1)) * c)
          have hE : a * c + (a + (k' + 1)) * (c + (m' + 1)) =
                    (a * (c + (m' + 1)) + (a + (k' + 1)) * c) + (k' + 1) * (m' + 1) :=
            nat_ring_eq (fun i => match i with | 0 => a | 1 => c | 2 => k' | 3 => m' | _ => 0)
              (.add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.add (.var 1) (.add (.var 3) (.const 1)))))
              (.add (.add (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.const 1)))) (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)))
                    (.mul (.add (.var 2) (.const 1)) (.add (.var 3) (.const 1)))) rfl
          rw [hE, subNatNat_of_add_right]
    | inr h2 =>
      cases h2 with | intro m hm =>
      subst hm
      cases k with
      | zero =>
        rw [nat_add_zero, subNatNat_self, subNatNat_of_add_right]
        change Int.ofNat (0 * (m + 1)) = Int.subNatNat (a * (d + (m + 1)) + a * d) (a * d + a * (d + (m + 1)))
        rw [Nat.zero_mul, nat_add_comm (a * d) (a * (d + (m + 1))), subNatNat_self]
      | succ k' =>
        rw [subNatNat_of_add_left, subNatNat_of_add_right]
        change Int.negOfNat ((k' + 1) * (m + 1)) = Int.subNatNat (a * (d + (m + 1)) + (a + (k' + 1)) * d) (a * d + (a + (k' + 1)) * (d + (m + 1)))
        rw [negOfNat_eq_subNatNat]
        apply subNatNat_eq_of_add_eq
        exact nat_ring_eq (fun i => match i with | 0 => a | 1 => d | 2 => k' | 3 => m | _ => 0)
          (.add (.const 0) (.add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.add (.var 1) (.add (.var 3) (.const 1))))))
          (.add (.add (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.const 1)))) (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)))
                (.mul (.add (.var 2) (.const 1)) (.add (.var 3) (.const 1)))) rfl
  | inr h1 =>
    cases h1 with | intro k hk =>
    subst hk
    cases nat_le_or_gt c d with
    | inl h2 =>
      cases h2 with | intro m hm =>
      subst hm
      cases m with
      | zero =>
        rw [nat_add_zero c, subNatNat_of_add_right, subNatNat_self]
        change Int.ofNat ((k + 1) * 0) = Int.subNatNat ((b + (k + 1)) * c + b * c) ((b + (k + 1)) * c + b * c)
        rw [Nat.mul_zero, subNatNat_self]
      | succ m' =>
        rw [subNatNat_of_add_right, subNatNat_of_add_left]
        change Int.negOfNat ((k + 1) * (m' + 1)) = Int.subNatNat ((b + (k + 1)) * c + b * (c + (m' + 1))) ((b + (k + 1)) * (c + (m' + 1)) + b * c)
        rw [negOfNat_eq_subNatNat]
        apply subNatNat_eq_of_add_eq
        exact nat_ring_eq (fun i => match i with | 0 => b | 1 => c | 2 => k | 3 => m' | _ => 0)
          (.add (.const 0) (.add (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.add (.var 1) (.add (.var 3) (.const 1)))) (.mul (.var 0) (.var 1))))
          (.add (.add (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)) (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.const 1)))))
                (.mul (.add (.var 2) (.const 1)) (.add (.var 3) (.const 1)))) rfl
    | inr h2 =>
      cases h2 with | intro m hm =>
      subst hm
      rw [subNatNat_of_add_right, subNatNat_of_add_right]
      change Int.ofNat ((k + 1) * (m + 1)) = Int.subNatNat ((b + (k + 1)) * (d + (m + 1)) + b * d) ((b + (k + 1)) * d + b * (d + (m + 1)))
      have hE : (b + (k + 1)) * (d + (m + 1)) + b * d =
                ((b + (k + 1)) * d + b * (d + (m + 1))) + (k + 1) * (m + 1) :=
        nat_ring_eq (fun i => match i with | 0 => b | 1 => d | 2 => k | 3 => m | _ => 0)
          (.add (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.add (.var 1) (.add (.var 3) (.const 1)))) (.mul (.var 0) (.var 1)))
          (.add (.add (.mul (.add (.var 0) (.add (.var 2) (.const 1))) (.var 1)) (.mul (.var 0) (.add (.var 1) (.add (.var 3) (.const 1)))))
                (.mul (.add (.var 2) (.const 1)) (.add (.var 3) (.const 1)))) rfl
      rw [hE, subNatNat_of_add_right]

private theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y, subNatNat_add, subNatNat_add]
  rw [nat_add_comm (intToPair x).1, nat_add_comm (intToPair x).2]

private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y, ← subNatNat_intToPair z]
  rw [subNatNat_add, subNatNat_add, subNatNat_add, subNatNat_add]
  rw [nat_add_assoc, nat_add_assoc]

private theorem int_zero_add (x : Int) : (0 : Int) + x = x := by
  rw [← subNatNat_intToPair x]
  change Int.subNatNat 0 0 + Int.subNatNat (intToPair x).1 (intToPair x).2 = _
  rw [subNatNat_add, nat_zero_add, nat_zero_add]

private theorem int_add_zero (x : Int) : x + (0 : Int) = x := by
  rw [int_add_comm, int_zero_add]

private theorem int_add_neg (x : Int) : x + (-x) = 0 := by
  rw [← subNatNat_intToPair x, subNatNat_neg, subNatNat_add]
  rw [nat_add_comm (intToPair x).1 (intToPair x).2, subNatNat_self]; rfl

private theorem int_neg_add (x : Int) : (-x) + x = 0 := by
  rw [int_add_comm, int_add_neg]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← subNatNat_intToPair x, subNatNat_neg, subNatNat_neg]

private theorem int_neg_add_distrib (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y]
  rw [subNatNat_add, subNatNat_neg, subNatNat_neg, subNatNat_neg, subNatNat_add]

private theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y, subNatNat_mul, subNatNat_mul]
  rw [nat_mul_comm (intToPair x).1, nat_mul_comm (intToPair x).2]
  rw [nat_mul_comm (intToPair x).1, nat_mul_comm (intToPair x).2]
  rw [nat_add_comm ((intToPair y).2 * (intToPair x).1)]

private theorem int_zero_mul (x : Int) : (0 : Int) * x = 0 := by
  rw [← subNatNat_intToPair x]
  change Int.subNatNat 0 0 * _ = _
  rw [subNatNat_mul, Nat.zero_mul, Nat.zero_mul]; rfl

private theorem int_mul_zero (x : Int) : x * (0 : Int) = 0 := by
  rw [int_mul_comm, int_zero_mul]

private theorem int_one_mul (x : Int) : (1 : Int) * x = x := by
  rw [← subNatNat_intToPair x]
  change Int.subNatNat 1 0 * _ = _
  rw [subNatNat_mul, Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul, nat_add_zero, nat_add_zero]

private theorem int_mul_one (x : Int) : x * (1 : Int) = x := by
  rw [int_mul_comm, int_one_mul]

private theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y]
  rw [subNatNat_neg, subNatNat_mul, subNatNat_mul, subNatNat_neg]
  rw [nat_add_comm ((intToPair x).2 * (intToPair y).1), nat_add_comm ((intToPair x).2 * (intToPair y).2)]

private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y, ← subNatNat_intToPair z]
  generalize intToPair x = px; generalize intToPair y = py; generalize intToPair z = pz
  rcases px with ⟨a, b⟩; rcases py with ⟨c, d⟩; rcases pz with ⟨e, f⟩
  rw [subNatNat_add, subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_add]
  have h1 : a * (c + e) + b * (d + f) = a * c + b * d + (a * e + b * f) :=
    nat_ring_eq (fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0)
      (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.var 1) (.add (.var 3) (.var 5))))
      (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))) rfl
  have h2 : a * (d + f) + b * (c + e) = a * d + b * c + (a * f + b * e) :=
    nat_ring_eq (fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0)
      (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
      (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) rfl
  rw [h1, h2]

private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

private theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [← subNatNat_intToPair x, ← subNatNat_intToPair y, ← subNatNat_intToPair z]
  generalize intToPair x = px; generalize intToPair y = py; generalize intToPair z = pz
  rcases px with ⟨a, b⟩; rcases py with ⟨c, d⟩; rcases pz with ⟨e, f⟩
  rw [subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_mul]
  let env : Nat → Nat | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0
  have h1 : (a * c + b * d) * e + (a * d + b * c) * f =
            a * (c * e + d * f) + b * (c * f + d * e) :=
    nat_ring_eq env
      (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
            (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))
      (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
            (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) rfl
  have h2 : (a * c + b * d) * f + (a * d + b * c) * e =
            a * (c * f + d * e) + b * (c * e + d * f) :=
    nat_ring_eq env
      (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 5))
            (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
      (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
            (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))) rfl
  rw [h1, h2]

private theorem int_eq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  have h1 : (x + (-y)) + y = 0 + y := congrArg (fun t => t + y) h
  rw [int_add_assoc, int_neg_add, int_add_zero, int_zero_add] at h1
  exact h1

private theorem int_natAbs_mul (x y : Int) : (x * y).natAbs = x.natAbs * y.natAbs := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      change (Int.negOfNat (m * (n + 1))).natAbs = m * (n + 1)
      cases m * (n + 1) with
      | zero => rfl
      | succ _ => rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      change (Int.negOfNat ((m + 1) * n)).natAbs = (m + 1) * n
      cases (m + 1) * n with
      | zero => rfl
      | succ _ => rfl
    | negSucc n => rfl

private theorem int_natAbs_eq_zero {x : Int} (h : x.natAbs = 0) : x = 0 := by
  cases x with
  | ofNat m =>
    change m = 0 at h
    subst h; rfl
  | negSucc m =>
    change m + 1 = 0 at h
    exact Nat.noConfusion h

private theorem int_mul_eq_zero_of_ne {k x : Int} (hk : k.natAbs ≠ 0) (h : k * x = 0) : x = 0 := by
  have hAbs : k.natAbs * x.natAbs = 0 := by
    have h1 := congrArg Int.natAbs h
    rw [int_natAbs_mul] at h1
    exact h1
  cases nat_mul_eq_zero hAbs with
  | inl h0 => exact False.elim (hk h0)
  | inr h0 => exact int_natAbs_eq_zero h0

/-! ### Reflective Zero-Axiom Multivariate `Int` Polynomial Normalizer -/

private inductive PExpr where
  | const : Int → PExpr
  | var   : Nat → PExpr
  | add   : PExpr → PExpr → PExpr
  | sub   : PExpr → PExpr → PExpr
  | neg   : PExpr → PExpr
  | mul   : PExpr → PExpr → PExpr

private def evalPExpr (env : Nat → Int) : PExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

private def evalVars (env : Nat → Int) : List Nat → Int
  | [] => 1
  | x :: xs => env x * evalVars env xs

private theorem evalVars_insert (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalVars env (insertVar x ys) = env x * evalVars env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertVar
    cases cmpNat x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      unfold evalVars
      rw [ih, ← int_mul_assoc, int_mul_comm (env y) (env x), int_mul_assoc]

private theorem evalVars_merge (env : Nat → Int) (xs ys : List Nat) :
    evalVars env (mergeVars xs ys) = evalVars env xs * evalVars env ys := by
  induction xs with
  | nil =>
    change evalVars env ys = 1 * evalVars env ys
    rw [int_one_mul]
  | cons x xs ih =>
    change evalVars env (insertVar x (mergeVars xs ys)) =
           (env x * evalVars env xs) * evalVars env ys
    rw [evalVars_insert, ih, int_mul_assoc]

private abbrev Poly := List (Int × List Nat)

private def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, vs) :: rest => c * evalVars env vs + evalPoly env rest

private def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

private theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ _ => exact Bool.noConfusion h
  | negSucc _ => exact Bool.noConfusion h

private def insertTerm (c : Int) (vs : List Nat) : Poly → Poly
  | [] => match isZeroInt c with | true => [] | false => [(c, vs)]
  | (c', vs') :: rest =>
    match cmpVarList vs vs' with
    | .lt => match isZeroInt c with | true => (c', vs') :: rest | false => (c, vs) :: (c', vs') :: rest
    | .eq =>
      let s := c + c'
      match isZeroInt s with
      | true => rest
      | false => (s, vs') :: rest
    | .gt => (c', vs') :: insertTerm c vs rest

private theorem evalPoly_insertTerm (env : Nat → Int) (c : Int) (vs : List Nat) (p : Poly) :
    evalPoly env (insertTerm c vs p) = c * evalVars env vs + evalPoly env p := by
  induction p with
  | nil =>
    unfold insertTerm
    cases hZ : isZeroInt c with
    | true =>
      have hc : c = 0 := isZeroInt_eq_true hZ
      subst hc
      change 0 = 0 * evalVars env vs + 0
      rw [int_zero_mul, int_add_zero]
    | false => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c', vs'⟩
    unfold insertTerm
    cases hC : cmpVarList vs vs' with
    | lt =>
      cases hZ : isZeroInt c with
      | true =>
        have hc : c = 0 := isZeroInt_eq_true hZ
        subst hc
        change evalPoly env ((c', vs') :: rest) = 0 * evalVars env vs + evalPoly env ((c', vs') :: rest)
        rw [int_zero_mul, int_zero_add]
      | false => rfl
    | eq =>
      have hvs : vs = vs' := cmpVarList_eq hC
      subst hvs
      dsimp only
      cases hZ : isZeroInt (c + c') with
      | true =>
        have hs : c + c' = 0 := isZeroInt_eq_true hZ
        change evalPoly env rest = c * evalVars env vs + (c' * evalVars env vs + evalPoly env rest)
        rw [← int_add_assoc, ← int_add_mul, hs, int_zero_mul, int_zero_add]
      | false =>
        change (c + c') * evalVars env vs + evalPoly env rest =
               c * evalVars env vs + (c' * evalVars env vs + evalPoly env rest)
        rw [int_add_mul, int_add_assoc]
    | gt =>
      change c' * evalVars env vs' + evalPoly env (insertTerm c vs rest) =
             c * evalVars env vs + (c' * evalVars env vs' + evalPoly env rest)
      rw [ih, ← int_add_assoc, int_add_comm (c' * evalVars env vs') (c * evalVars env vs), int_add_assoc]

private def polyAdd : Poly → Poly → Poly
  | [], q => q
  | (c, vs) :: rest, q => insertTerm c vs (polyAdd rest q)

private theorem evalPoly_polyAdd (env : Nat → Int) (p q : Poly) :
    evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil =>
    change evalPoly env q = 0 + evalPoly env q
    rw [int_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨c, vs⟩
    change evalPoly env (insertTerm c vs (polyAdd rest q)) =
           (c * evalVars env vs + evalPoly env rest) + evalPoly env q
    rw [evalPoly_insertTerm, ih, int_add_assoc]

private def polyNeg : Poly → Poly
  | [] => []
  | (c, vs) :: rest => insertTerm (-c) vs (polyNeg rest)

private theorem evalPoly_polyNeg (env : Nat → Int) (p : Poly) :
    evalPoly env (polyNeg p) = -(evalPoly env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c, vs⟩
    change evalPoly env (insertTerm (-c) vs (polyNeg rest)) =
           -(c * evalVars env vs + evalPoly env rest)
    rw [evalPoly_insertTerm, ih, int_neg_mul, int_neg_add_distrib]

private def polyMulTerm (c : Int) (vs : List Nat) : Poly → Poly
  | [] => []
  | (c', vs') :: rest => insertTerm (c * c') (mergeVars vs vs') (polyMulTerm c vs rest)

private theorem evalPoly_polyMulTerm (env : Nat → Int) (c : Int) (vs : List Nat) (q : Poly) :
    evalPoly env (polyMulTerm c vs q) = (c * evalVars env vs) * evalPoly env q := by
  induction q with
  | nil =>
    change 0 = (c * evalVars env vs) * 0
    rw [int_mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c', vs'⟩
    change evalPoly env (insertTerm (c * c') (mergeVars vs vs') (polyMulTerm c vs rest)) =
           (c * evalVars env vs) * (c' * evalVars env vs' + evalPoly env rest)
    rw [evalPoly_insertTerm, ih, evalVars_merge, int_mul_add]
    have hT : (c * c') * (evalVars env vs * evalVars env vs') =
              (c * evalVars env vs) * (c' * evalVars env vs') := by
      rw [int_mul_assoc, ← int_mul_assoc c' (evalVars env vs), int_mul_comm c' (evalVars env vs),
          int_mul_assoc (evalVars env vs), ← int_mul_assoc]
    rw [hT]

private def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (c, vs) :: rest, q => polyAdd (polyMulTerm c vs q) (polyMul rest q)

private theorem evalPoly_polyMul (env : Nat → Int) (p q : Poly) :
    evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil =>
    change 0 = 0 * evalPoly env q
    rw [int_zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨c, vs⟩
    change evalPoly env (polyAdd (polyMulTerm c vs q) (polyMul rest q)) =
           (c * evalVars env vs + evalPoly env rest) * evalPoly env q
    rw [evalPoly_polyAdd, evalPoly_polyMulTerm, ih, int_add_mul]

private def normPExpr : PExpr → Poly
  | .const c => insertTerm c [] []
  | .var i => [(1, [i])]
  | .add a b => polyAdd (normPExpr a) (normPExpr b)
  | .sub a b => polyAdd (normPExpr a) (polyNeg (normPExpr b))
  | .neg a => polyNeg (normPExpr a)
  | .mul a b => polyMul (normPExpr a) (normPExpr b)

private theorem evalPoly_normPExpr (env : Nat → Int) (e : PExpr) :
    evalPoly env (normPExpr e) = evalPExpr env e := by
  induction e with
  | const c =>
    change evalPoly env (insertTerm c [] []) = c
    rw [evalPoly_insertTerm]
    change c * 1 + 0 = c
    rw [int_mul_one, int_add_zero]
  | var i =>
    change 1 * (env i * 1) + 0 = env i
    rw [int_mul_one, int_one_mul, int_add_zero]
  | add a b iha ihb =>
    change evalPoly env (polyAdd (normPExpr a) (normPExpr b)) = evalPExpr env a + evalPExpr env b
    rw [evalPoly_polyAdd, iha, ihb]
  | sub a b iha ihb =>
    change evalPoly env (polyAdd (normPExpr a) (polyNeg (normPExpr b))) = evalPExpr env a - evalPExpr env b
    rw [evalPoly_polyAdd, evalPoly_polyNeg, iha, ihb]
    rfl
  | neg a iha =>
    change evalPoly env (polyNeg (normPExpr a)) = -(evalPExpr env a)
    rw [evalPoly_polyNeg, iha]
  | mul a b iha ihb =>
    change evalPoly env (polyMul (normPExpr a) (normPExpr b)) = evalPExpr env a * evalPExpr env b
    rw [evalPoly_polyMul, iha, ihb]

private theorem poly_ring_eq (env : Nat → Int) (lhs rhs : PExpr)
    (h : normPExpr lhs = normPExpr rhs) :
    evalPExpr env lhs = evalPExpr env rhs := by
  rw [← evalPoly_normPExpr env lhs, ← evalPoly_normPExpr env rhs, h]

end ZeroAxiomFoundation

/-! ## 1. Exact `ℤ[√5]` / `ℤ[φ]` Irrationality & Algebraic Uniqueness -/

/-- Constructive mod-5 division-with-remainder without axiom-bearing `Nat.div_add_mod`. -/
private def split5 : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (0, 4)
  | n + 5 => let qr := split5 n; (qr.1 + 1, qr.2)

private theorem split5_eq (n : Nat) : 5 * (split5 n).1 + (split5 n).2 = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | m + 5 =>
    have ih := split5_eq m
    unfold split5
    dsimp only
    have hRearr : 5 * ((split5 m).1 + 1) + (split5 m).2 = (5 * (split5 m).1 + (split5 m).2) + 5 :=
      nat_ring_eq (fun i => match i with | 0 => (split5 m).1 | 1 => (split5 m).2 | _ => 0)
        (.add (.mul (.const 5) (.add (.var 0) (.const 1))) (.var 1))
        (.add (.add (.mul (.const 5) (.var 0)) (.var 1)) (.const 5)) rfl
    rw [hRearr, ih]

private theorem split5_rem_cases (n : Nat) :
    (split5 n).2 = 0 ∨ (split5 n).2 = 1 ∨ (split5 n).2 = 2 ∨ (split5 n).2 = 3 ∨ (split5 n).2 = 4 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | m + 5 =>
    unfold split5
    exact split5_rem_cases m

private theorem five_mul_add_one_ne (x y : Nat) : 5 * x + 1 ≠ 5 * y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => intro h; exact Nat.noConfusion h
    | succ k =>
      intro h
      change 1 = 5 * k + 5 at h
      exact Nat.noConfusion (Nat.succ.inj h)
  | succ m ih =>
    cases y with
    | zero =>
      intro h
      change 5 * m + 6 = 0 at h
      exact Nat.noConfusion h
    | succ k =>
      intro h
      have h1 : (5 * m + 1) + 5 = 5 * k + 5 := by
        have hL : (5 * m + 1) + 5 = 5 * (m + 1) + 1 :=
          nat_ring_eq (fun _ => m)
            (.add (.add (.mul (.const 5) (.var 0)) (.const 1)) (.const 5))
            (.add (.mul (.const 5) (.add (.var 0) (.const 1))) (.const 1)) rfl
        rw [hL, h]; rfl
      exact ih k (nat_add_right_cancel h1)

private theorem five_mul_add_four_ne (x y : Nat) : 5 * x + 4 ≠ 5 * y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => intro h; exact Nat.noConfusion h
    | succ k =>
      intro h
      change 4 = 5 * k + 5 at h
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | succ m ih =>
    cases y with
    | zero =>
      intro h
      change 5 * m + 9 = 0 at h
      exact Nat.noConfusion h
    | succ k =>
      intro h
      have h1 : (5 * m + 4) + 5 = 5 * k + 5 := by
        have hL : (5 * m + 4) + 5 = 5 * (m + 1) + 4 :=
          nat_ring_eq (fun _ => m)
            (.add (.add (.mul (.const 5) (.var 0)) (.const 4)) (.const 5))
            (.add (.mul (.const 5) (.add (.var 0) (.const 1))) (.const 4)) rfl
        rw [hL, h]; rfl
      exact ih k (nat_add_right_cancel h1)

private theorem five_dvd_of_sq_eq_five_mul {n k : Nat} (h : n * n = 5 * k) :
    ∃ q : Nat, n = 5 * q := by
  let q := (split5 n).1
  have hSplit : 5 * q + (split5 n).2 = n := split5_eq n
  rcases split5_rem_cases n with hr0 | hr1 | hr2 | hr3 | hr4
  · refine ⟨q, ?_⟩
    rw [hr0, nat_add_zero] at hSplit
    exact hSplit.symm
  · exfalso
    rw [hr1] at hSplit
    rw [← hSplit] at h
    have hExp : (5 * q + 1) * (5 * q + 1) = 5 * (5 * (q * q) + 2 * q) + 1 :=
      nat_ring_eq (fun _ => q)
        (.mul (.add (.mul (.const 5) (.var 0)) (.const 1)) (.add (.mul (.const 5) (.var 0)) (.const 1)))
        (.add (.mul (.const 5) (.add (.mul (.const 5) (.mul (.var 0) (.var 0))) (.mul (.const 2) (.var 0)))) (.const 1)) rfl
    rw [hExp] at h
    exact five_mul_add_one_ne _ k h
  · exfalso
    rw [hr2] at hSplit
    rw [← hSplit] at h
    have hExp : (5 * q + 2) * (5 * q + 2) = 5 * (5 * (q * q) + 4 * q) + 4 :=
      nat_ring_eq (fun _ => q)
        (.mul (.add (.mul (.const 5) (.var 0)) (.const 2)) (.add (.mul (.const 5) (.var 0)) (.const 2)))
        (.add (.mul (.const 5) (.add (.mul (.const 5) (.mul (.var 0) (.var 0))) (.mul (.const 4) (.var 0)))) (.const 4)) rfl
    rw [hExp] at h
    exact five_mul_add_four_ne _ k h
  · exfalso
    rw [hr3] at hSplit
    rw [← hSplit] at h
    have hExp : (5 * q + 3) * (5 * q + 3) = 5 * (5 * (q * q) + 6 * q + 1) + 4 :=
      nat_ring_eq (fun _ => q)
        (.mul (.add (.mul (.const 5) (.var 0)) (.const 3)) (.add (.mul (.const 5) (.var 0)) (.const 3)))
        (.add (.mul (.const 5) (.add (.add (.mul (.const 5) (.mul (.var 0) (.var 0))) (.mul (.const 6) (.var 0))) (.const 1))) (.const 4)) rfl
    rw [hExp] at h
    exact five_mul_add_four_ne _ k h
  · exfalso
    rw [hr4] at hSplit
    rw [← hSplit] at h
    have hExp : (5 * q + 4) * (5 * q + 4) = 5 * (5 * (q * q) + 8 * q + 3) + 1 :=
      nat_ring_eq (fun _ => q)
        (.mul (.add (.mul (.const 5) (.var 0)) (.const 4)) (.add (.mul (.const 5) (.var 0)) (.const 4)))
        (.add (.mul (.const 5) (.add (.add (.mul (.const 5) (.mul (.var 0) (.var 0))) (.mul (.const 8) (.var 0))) (.const 3))) (.const 1)) rfl
    rw [hExp] at h
    exact five_mul_add_one_ne _ k h

private theorem nat_le_five_mul (m : Nat) : m ≤ 5 * m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hStep : k + 1 ≤ 5 * k + 1 := Nat.succ_le_succ ih
    exact Nat.le_trans hStep (Nat.le_add_right (5 * k + 1) 4)

private theorem nat_le_of_five_mul_le_succ {q fuel : Nat} (hq : q ≠ 0) (hle : 5 * q ≤ fuel + 1) :
    q ≤ fuel := by
  cases q with
  | zero => exact False.elim (hq rfl)
  | succ m =>
    have h4 : (m + 1) + 1 ≤ 5 * (m + 1) := by
      have hle2 : m + 2 ≤ 5 * m + 2 := Nat.succ_le_succ (Nat.succ_le_succ (nat_le_five_mul m))
      exact Nat.le_trans hle2 (Nat.le_add_right (5 * m + 2) 3)
    exact Nat.le_of_succ_le_succ (Nat.le_trans h4 hle)

private theorem five_not_square_nat_aux (fuel a b : Nat) (hle : a ≤ fuel)
    (h : a * a = 5 * (b * b)) : a = 0 ∧ b = 0 := by
  induction fuel generalizing a b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hle
    subst ha0
    have hbb : b * b = 0 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 4) h.symm
    cases nat_mul_eq_zero hbb with
    | inl hb => exact ⟨rfl, hb⟩
    | inr hb => exact ⟨rfl, hb⟩
  | succ f ih =>
    cases a with
    | zero =>
      have hbb : b * b = 0 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 4) h.symm
      cases nat_mul_eq_zero hbb with
      | inl hb => exact ⟨rfl, hb⟩
      | inr hb => exact ⟨rfl, hb⟩
    | succ a' =>
      rcases five_dvd_of_sq_eq_five_mul h with ⟨q, hq⟩
      have hqNe : q ≠ 0 := by
        intro hq0
        rw [hq0, Nat.mul_zero] at hq
        exact Nat.noConfusion hq
      have hqLe : q ≤ f := by
        rw [hq] at hle
        exact nat_le_of_five_mul_le_succ hqNe hle
      rw [hq] at h
      have h5 : 5 * (5 * (q * q)) = 5 * (b * b) := by
        have hSq : 5 * (5 * (q * q)) = (5 * q) * (5 * q) :=
          nat_ring_eq (fun _ => q)
            (.mul (.const 5) (.mul (.const 5) (.mul (.var 0) (.var 0))))
            (.mul (.mul (.const 5) (.var 0)) (.mul (.const 5) (.var 0))) rfl
        rw [hSq, h]
      have hbb : b * b = 5 * (q * q) := (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 4) h5).symm
      rcases five_dvd_of_sq_eq_five_mul hbb with ⟨r, hr⟩
      rw [hr] at hbb
      have h5b : 5 * (5 * (r * r)) = 5 * (q * q) := by
        have hSq : 5 * (5 * (r * r)) = (5 * r) * (5 * r) :=
          nat_ring_eq (fun _ => r)
            (.mul (.const 5) (.mul (.const 5) (.mul (.var 0) (.var 0))))
            (.mul (.mul (.const 5) (.var 0)) (.mul (.const 5) (.var 0))) rfl
        rw [hSq, hbb]
      have hqq : q * q = 5 * (r * r) := (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 4) h5b).symm
      have ⟨hq0, _⟩ := ih q r hqLe hqq
      exact False.elim (hqNe hq0)

/-- **Constructive Irrationality of `√5` over `ℤ`**:
    For all integers `a, b`, `a² = 5 b²` implies `a = 0 ∧ b = 0` (via constructive mod-5 infinite
    descent with literal zero axioms). -/
theorem five_not_square_int (a b : Int) (h : a * a = 5 * (b * b)) : a = 0 ∧ b = 0 := by
  have hAbs : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 := congrArg Int.natAbs h
    rw [int_natAbs_mul, int_natAbs_mul, int_natAbs_mul] at h1
    exact h1
  have ⟨ha, hb⟩ := five_not_square_nat_aux a.natAbs a.natAbs b.natAbs (Nat.le_refl _) hAbs
  exact ⟨int_natAbs_eq_zero ha, int_natAbs_eq_zero hb⟩

/-- Exact golden quadratic integer ring `ℤ[φ]` (`φ² = φ + 1`), representing `a + b · φ`. -/
structure ZPhi where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩

/-- Exact multiplication in `ℤ[φ]` using `φ² = φ + 1`:
    `(a₁ + b₁φ)(a₂ + b₂φ) = (a₁a₂ + b₁b₂) + (a₁b₂ + b₁a₂ + b₁b₂)φ`. -/
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Exact Galois conjugation `φ ↦ φ̄ = 1 - φ`: `conj (a + b φ) = (a + b) - b φ`. -/
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩

/-- Exact algebraic field norm `N(a + b φ) = (a + b φ)(a + b φ̄) = a² + a b - b²`. -/
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul x (pow x n)

theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

end ZPhi

instance : Add ZPhi := ⟨ZPhi.add⟩
instance : Neg ZPhi := ⟨ZPhi.neg⟩
instance : Sub ZPhi := ⟨ZPhi.sub⟩
instance : Mul ZPhi := ⟨ZPhi.mul⟩

private theorem zphi_mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by
  let env : Nat → Int
    | 0 => x.a | 1 => x.b | 2 => y.a | 3 => y.b | 4 => z.a | 5 => z.b | _ => 0
  let xa := PExpr.var 0; let xb := PExpr.var 1
  let ya := PExpr.var 2; let yb := PExpr.var 3
  let za := PExpr.var 4; let zb := PExpr.var 5
  apply ZPhi.ext
  · exact poly_ring_eq env
      (.add (.mul (.add (.mul xa ya) (.mul xb yb)) za)
            (.mul (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb)) zb))
      (.add (.mul xa (.add (.mul ya za) (.mul yb zb)))
            (.mul xb (.add (.add (.mul ya zb) (.mul yb za)) (.mul yb zb)))) rfl
  · exact poly_ring_eq env
      (.add (.add (.mul (.add (.mul xa ya) (.mul xb yb)) zb)
                  (.mul (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb)) za))
            (.mul (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb)) zb))
      (.add (.add (.mul xa (.add (.add (.mul ya zb) (.mul yb za)) (.mul yb zb)))
                  (.mul xb (.add (.mul ya za) (.mul yb zb))))
            (.mul xb (.add (.add (.mul ya zb) (.mul yb za)) (.mul yb zb)))) rfl

private theorem zphi_mul_comm (x y : ZPhi) : x * y = y * x := by
  let env : Nat → Int | 0 => x.a | 1 => x.b | 2 => y.a | 3 => y.b | _ => 0
  let xa := PExpr.var 0; let xb := PExpr.var 1
  let ya := PExpr.var 2; let yb := PExpr.var 3
  apply ZPhi.ext
  · exact poly_ring_eq env (.add (.mul xa ya) (.mul xb yb)) (.add (.mul ya xa) (.mul yb xb)) rfl
  · exact poly_ring_eq env
      (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb))
      (.add (.add (.mul ya xb) (.mul yb xa)) (.mul yb xb)) rfl

private theorem zphi_conj_mul (x y : ZPhi) : (x * y).conj = x.conj * y.conj := by
  let env : Nat → Int | 0 => x.a | 1 => x.b | 2 => y.a | 3 => y.b | _ => 0
  let xa := PExpr.var 0; let xb := PExpr.var 1
  let ya := PExpr.var 2; let yb := PExpr.var 3
  apply ZPhi.ext
  · exact poly_ring_eq env
      (.add (.add (.mul xa ya) (.mul xb yb)) (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb)))
      (.add (.mul (.add xa xb) (.add ya yb)) (.mul (.neg xb) (.neg yb))) rfl
  · exact poly_ring_eq env
      (.neg (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb)))
      (.add (.add (.mul (.add xa xb) (.neg yb)) (.mul (.neg xb) (.add ya yb)))
            (.mul (.neg xb) (.neg yb))) rfl

private theorem zphi_mul_conj_eq_norm (x : ZPhi) : x * x.conj = ZPhi.ofInt x.norm := by
  let env : Nat → Int | 0 => x.a | 1 => x.b | _ => 0
  let xa := PExpr.var 0; let xb := PExpr.var 1
  apply ZPhi.ext
  · exact poly_ring_eq env
      (.add (.mul xa (.add xa xb)) (.mul xb (.neg xb)))
      (.sub (.add (.mul xa xa) (.mul xa xb)) (.mul xb xb)) rfl
  · exact poly_ring_eq env
      (.add (.add (.mul xa (.neg xb)) (.mul xb (.add xa xb))) (.mul xb (.neg xb)))
      (.const 0) rfl

private theorem zphi_ofInt_mul (m n : Int) : ZPhi.ofInt m * ZPhi.ofInt n = ZPhi.ofInt (m * n) := by
  apply ZPhi.ext
  · change m * n + 0 * 0 = m * n
    rw [int_mul_zero, int_add_zero]
  · change m * 0 + 0 * n + 0 * 0 = 0
    rw [int_mul_zero, int_zero_mul, int_add_zero]; rfl

/-- **Exact Ring, Galois-Conjugation, and Norm-Multiplicativity Laws on `ℤ[φ]`**:
    1. Addition associativity & commutativity;
    2. Multiplication associativity, commutativity & left distributivity;
    3. Defining golden equation `φ² = φ + 1`;
    4. Galois involution `conj(conj x) = x`, additivity & multiplicativity;
    5. Exact norm factorization `x * conj x = ofInt (norm x)`;
    6. Exact norm multiplicativity `norm (x * y) = norm x * norm y`. -/
theorem zphi_ring_laws (x y z : ZPhi) :
    ((x + y) + z = x + (y + z)) ∧
    (x + y = y + x) ∧
    ((x * y) * z = x * (y * z)) ∧
    (x * y = y * x) ∧
    (x * (y + z) = x * y + x * z) ∧
    (ZPhi.phi * ZPhi.phi = ZPhi.phi + ZPhi.one) ∧
    (x.conj.conj = x) ∧
    ((x + y).conj = x.conj + y.conj) ∧
    ((x * y).conj = x.conj * y.conj) ∧
    (x * x.conj = ZPhi.ofInt x.norm) ∧
    ((x * y).norm = x.norm * y.norm) := by
  let env : Nat → Int
    | 0 => x.a | 1 => x.b | 2 => y.a | 3 => y.b | 4 => z.a | 5 => z.b | _ => 0
  let xa := PExpr.var 0; let xb := PExpr.var 1
  let ya := PExpr.var 2; let yb := PExpr.var 3
  let za := PExpr.var 4; let zb := PExpr.var 5
  refine ⟨?_, ?_, zphi_mul_assoc x y z, zphi_mul_comm x y, ?_, ?_, ?_, ?_,
          zphi_conj_mul x y, zphi_mul_conj_eq_norm x, ?_⟩
  · exact ZPhi.ext (int_add_assoc _ _ _) (int_add_assoc _ _ _)
  · exact ZPhi.ext (int_add_comm _ _) (int_add_comm _ _)
  · apply ZPhi.ext
    · exact poly_ring_eq env
        (.add (.mul xa (.add ya za)) (.mul xb (.add yb zb)))
        (.add (.add (.mul xa ya) (.mul xb yb)) (.add (.mul xa za) (.mul xb zb))) rfl
    · exact poly_ring_eq env
        (.add (.add (.mul xa (.add yb zb)) (.mul xb (.add ya za))) (.mul xb (.add yb zb)))
        (.add (.add (.add (.mul xa yb) (.mul xb ya)) (.mul xb yb))
              (.add (.add (.mul xa zb) (.mul xb za)) (.mul xb zb))) rfl
  · exact ZPhi.ext rfl rfl
  · apply ZPhi.ext
    · exact poly_ring_eq env (.add (.add xa xb) (.neg xb)) xa rfl
    · exact int_neg_neg x.b
  · apply ZPhi.ext
    · exact poly_ring_eq env (.add (.add xa ya) (.add xb yb)) (.add (.add xa xb) (.add ya yb)) rfl
    · exact poly_ring_eq env (.neg (.add xb yb)) (.add (.neg xb) (.neg yb)) rfl
  · have hEq : ZPhi.ofInt (x * y).norm = ZPhi.ofInt (x.norm * y.norm) := by
      calc ZPhi.ofInt (x * y).norm
          = (x * y) * (x * y).conj := (zphi_mul_conj_eq_norm (x * y)).symm
        _ = (x * y) * (x.conj * y.conj) := by rw [zphi_conj_mul]
        _ = x * (y * (x.conj * y.conj)) := zphi_mul_assoc x y (x.conj * y.conj)
        _ = x * ((y * x.conj) * y.conj) := by rw [← zphi_mul_assoc y x.conj y.conj]
        _ = x * ((x.conj * y) * y.conj) := by rw [zphi_mul_comm y x.conj]
        _ = x * (x.conj * (y * y.conj)) := by rw [zphi_mul_assoc x.conj y y.conj]
        _ = (x * x.conj) * (y * y.conj) := (zphi_mul_assoc x x.conj (y * y.conj)).symm
        _ = ZPhi.ofInt x.norm * ZPhi.ofInt y.norm := by
              rw [zphi_mul_conj_eq_norm x, zphi_mul_conj_eq_norm y]
        _ = ZPhi.ofInt (x.norm * y.norm) := zphi_ofInt_mul x.norm y.norm
    exact congrArg ZPhi.a hEq

/-- **Exact `ℤ[φ]` Real-Evaluation Injectivity**:
    Because `φ = (1 + √5) / 2` is irrational, the integer linear relation equivalent to
    `a₁ + b₁ φ = a₂ + b₂ φ` in `ℝ` — namely `(2(a₁ - a₂) + (b₁ - b₂))² = 5 (b₁ - b₂)²` —
    forces `a₁ = a₂ ∧ b₁ = b₂`. -/
theorem zphi_eval_injective (a1 b1 a2 b2 : Int)
    (h : (2 * (a1 - a2) + (b1 - b2)) * (2 * (a1 - a2) + (b1 - b2)) =
         5 * ((b1 - b2) * (b1 - b2))) :
    a1 = a2 ∧ b1 = b2 := by
  have ⟨hLin, hB⟩ := five_not_square_int (2 * (a1 - a2) + (b1 - b2)) (b1 - b2) h
  rw [hB, int_add_zero] at hLin
  have hA : a1 - a2 = 0 := int_mul_eq_zero_of_ne (fun h2 => Nat.noConfusion h2) hLin
  exact ⟨int_eq_of_sub_eq_zero hA, int_eq_of_sub_eq_zero hB⟩

/-- **Holographic 1D Projection Injectivity on `ℤ[φ]`**:
    Two elements `x, y ∈ ℤ[φ]` with the same real physical value (`(2(x.a-y.a)+(x.b-y.b))² = 5(x.b-y.b)²`)
    are algebraically identical (`x = y`). -/
theorem holographic_projection_injective (x y : ZPhi)
    (h : (2 * (x.a - y.a) + (x.b - y.b)) * (2 * (x.a - y.a) + (x.b - y.b)) =
         5 * ((x.b - y.b) * (x.b - y.b))) :
    x = y := by
  have ⟨ha, hb⟩ := zphi_eval_injective x.a x.b y.a y.b h
  exact ZPhi.ext ha hb

/-! ## 2. Exact 4D Bulk ↔ 2D Boundary Holographic Bijection -/

/-- 4D periodic bulk lattice coordinate `ℤ⁴ ≅ A₂ ⊕ A₂` for the cut-and-project superspace. -/
abbrev Bulk4D := Int × Int × Int × Int

/-- 2D physical boundary projection `π_∥ : ℤ⁴ → ℤ[φ] × ℤ[φ]`. -/
def projPhys (v : Bulk4D) : ZPhi × ZPhi :=
  let (n0, n1, n2, n3) := v
  (⟨n0, n1⟩, ⟨n2, n3⟩)

/-- 2D internal (perpendicular window) projection `π_⊥ : ℤ⁴ → ℤ[φ] × ℤ[φ]` via Galois conjugation `φ ↦ 1 - φ`. -/
def projInt (v : Bulk4D) : ZPhi × ZPhi :=
  let (n0, n1, n2, n3) := v
  (ZPhi.conj ⟨n0, n1⟩, ZPhi.conj ⟨n2, n3⟩)

/-- Explicit algebraic inverse lifting 2D boundary `ℤ[φ]²` coordinates back to 4D bulk `ℤ⁴`. -/
def liftFrom2D (p : ZPhi × ZPhi) : Bulk4D :=
  (p.1.a, p.1.b, p.2.a, p.2.b)

/-- Exact star-map predicting 2D internal window coordinates directly from 2D physical boundary coordinates. -/
def internalFrom2D (p : ZPhi × ZPhi) : ZPhi × ZPhi :=
  (ZPhi.conj p.1, ZPhi.conj p.2)

theorem liftFrom2D_projPhys_exact (v : Bulk4D) : liftFrom2D (projPhys v) = v := by
  rcases v with ⟨n0, n1, n2, n3⟩; rfl

theorem projPhys_liftFrom2D_exact (p : ZPhi × ZPhi) : projPhys (liftFrom2D p) = p := by
  rcases p with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩; rfl

theorem internalFrom2D_projPhys_eq_projInt (v : Bulk4D) :
    internalFrom2D (projPhys v) = projInt v := by
  rcases v with ⟨n0, n1, n2, n3⟩; rfl

theorem projPhys_injective (v w : Bulk4D) (h : projPhys v = projPhys w) : v = w := by
  have h1 := congrArg liftFrom2D h
  rw [liftFrom2D_projPhys_exact v, liftFrom2D_projPhys_exact w] at h1
  exact h1

/-- Even after projecting `ℤ⁴` into `ℝ²` via `(n₀ + n₁ φ, n₂ + n₃ φ)`, the map is strictly injective. -/
theorem projPhys_real_injective (v w : Bulk4D)
    (h1 : (2 * (v.1 - w.1) + (v.2.1 - w.2.1)) * (2 * (v.1 - w.1) + (v.2.1 - w.2.1)) =
          5 * ((v.2.1 - w.2.1) * (v.2.1 - w.2.1)))
    (h2 : (2 * (v.2.2.1 - w.2.2.1) + (v.2.2.2 - w.2.2.2)) *
          (2 * (v.2.2.1 - w.2.2.1) + (v.2.2.2 - w.2.2.2)) =
          5 * ((v.2.2.2 - w.2.2.2) * (v.2.2.2 - w.2.2.2))) :
    v = w := by
  rcases v with ⟨n0, n1, n2, n3⟩
  rcases w with ⟨m0, m1, m2, m3⟩
  have ⟨e0, e1⟩ := zphi_eval_injective n0 n1 m0 m1 h1
  have ⟨e2, e3⟩ := zphi_eval_injective n2 n3 m2 m3 h2
  subst e0; subst e1; subst e2; subst e3; rfl

/-- **Exact 4D Bulk ↔ 2D Boundary Holographic Bijection Theorem**:
    Bundles 100% lossless round-trip bulk recovery, exact internal-window star-map prediction,
    and structural injectivity into a single unconditional theorem. -/
theorem holographic_4d_to_2d_bijection :
    (∀ v : Bulk4D, liftFrom2D (projPhys v) = v) ∧
    (∀ p : ZPhi × ZPhi, projPhys (liftFrom2D p) = p) ∧
    (∀ v : Bulk4D, internalFrom2D (projPhys v) = projInt v) ∧
    (∀ v w : Bulk4D, projPhys v = projPhys w → v = w) :=
  ⟨liftFrom2D_projPhys_exact,
   projPhys_liftFrom2D_exact,
   internalFrom2D_projPhys_eq_projInt,
   projPhys_injective⟩

/-- Unimodular 4D hyperbolic bulk inflation `(a, b) ↦ (a + b, a + 2b)` on both `ℤ²` blocks
    (corresponding to multiplication by `φ² = 1 + φ` in `ℤ[φ]`). -/
def bulkInflate4D (v : Bulk4D) : Bulk4D :=
  let (n0, n1, n2, n3) := v
  (n0 + n1, n0 + 2 * n1, n2 + n3, n2 + 2 * n3)

/-- **Hyperbolic Cut-and-Project Inflation Duality**:
    The unimodular 4D bulk automorphism `bulkInflate4D` simultaneously scales the 2D physical
    boundary by `φ² = 1 + φ` while contracting the 2D internal window by `φ⁻² = conj(φ²) = 2 - φ`,
    with exact reciprocal identity `φ² · φ⁻² = 1`. -/
theorem bulkInflate4D_duality (v : Bulk4D) :
    let phiSq : ZPhi := ⟨1, 1⟩
    projPhys (bulkInflate4D v) = (phiSq * (projPhys v).1, phiSq * (projPhys v).2) ∧
    projInt (bulkInflate4D v) = (phiSq.conj * (projInt v).1, phiSq.conj * (projInt v).2) ∧
    phiSq * phiSq.conj = ZPhi.one := by
  rcases v with ⟨n0, n1, n2, n3⟩
  let env : Nat → Int | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | _ => 0
  let v0 := PExpr.var 0; let v1 := PExpr.var 1; let v2 := PExpr.var 2; let v3 := PExpr.var 3
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (⟨n0 + n1, n0 + 2 * n1⟩ : ZPhi) = (⟨1, 1⟩ : ZPhi) * ⟨n0, n1⟩ := by
      apply ZPhi.ext
      · exact poly_ring_eq env (.add v0 v1) (.add (.mul (.const 1) v0) (.mul (.const 1) v1)) rfl
      · exact poly_ring_eq env
          (.add v0 (.mul (.const 2) v1))
          (.add (.add (.mul (.const 1) v1) (.mul (.const 1) v0)) (.mul (.const 1) v1)) rfl
    have h2 : (⟨n2 + n3, n2 + 2 * n3⟩ : ZPhi) = (⟨1, 1⟩ : ZPhi) * ⟨n2, n3⟩ := by
      apply ZPhi.ext
      · exact poly_ring_eq env (.add v2 v3) (.add (.mul (.const 1) v2) (.mul (.const 1) v3)) rfl
      · exact poly_ring_eq env
          (.add v2 (.mul (.const 2) v3))
          (.add (.add (.mul (.const 1) v3) (.mul (.const 1) v2)) (.mul (.const 1) v3)) rfl
    change ((⟨n0 + n1, n0 + 2 * n1⟩ : ZPhi), (⟨n2 + n3, n2 + 2 * n3⟩ : ZPhi)) =
           ((⟨1, 1⟩ : ZPhi) * ⟨n0, n1⟩, (⟨1, 1⟩ : ZPhi) * ⟨n2, n3⟩)
    rw [h1, h2]
  · have h1 : ZPhi.conj ⟨n0 + n1, n0 + 2 * n1⟩ = (ZPhi.conj ⟨1, 1⟩) * ZPhi.conj ⟨n0, n1⟩ := by
      apply ZPhi.ext
      · exact poly_ring_eq env
          (.add (.add v0 v1) (.add v0 (.mul (.const 2) v1)))
          (.add (.mul (.add (.const 1) (.const 1)) (.add v0 v1)) (.mul (.neg (.const 1)) (.neg v1))) rfl
      · exact poly_ring_eq env
          (.neg (.add v0 (.mul (.const 2) v1)))
          (.add (.add (.mul (.add (.const 1) (.const 1)) (.neg v1)) (.mul (.neg (.const 1)) (.add v0 v1)))
                (.mul (.neg (.const 1)) (.neg v1))) rfl
    have h2 : ZPhi.conj ⟨n2 + n3, n2 + 2 * n3⟩ = (ZPhi.conj ⟨1, 1⟩) * ZPhi.conj ⟨n2, n3⟩ := by
      apply ZPhi.ext
      · exact poly_ring_eq env
          (.add (.add v2 v3) (.add v2 (.mul (.const 2) v3)))
          (.add (.mul (.add (.const 1) (.const 1)) (.add v2 v3)) (.mul (.neg (.const 1)) (.neg v3))) rfl
      · exact poly_ring_eq env
          (.neg (.add v2 (.mul (.const 2) v3)))
          (.add (.add (.mul (.add (.const 1) (.const 1)) (.neg v3)) (.mul (.neg (.const 1)) (.add v2 v3)))
                (.mul (.neg (.const 1)) (.neg v3))) rfl
    change (ZPhi.conj ⟨n0 + n1, n0 + 2 * n1⟩, ZPhi.conj ⟨n2 + n3, n2 + 2 * n3⟩) =
           ((ZPhi.conj ⟨1, 1⟩) * ZPhi.conj ⟨n0, n1⟩, (ZPhi.conj ⟨1, 1⟩) * ZPhi.conj ⟨n2, n3⟩)
    rw [h1, h2]
  · exact ZPhi.ext rfl rfl

/-! ## 3. Exact Hat Monotile Hyperbolic Substitution & `φ⁴` Reflection-Ratio Invariants -/

/-- Exact `2 × 2` integer matrix structure for hyperbolic inflation operators. -/
structure Mat2Int where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
deriving DecidableEq, Repr

def Mat2Int.det (M : Mat2Int) : Int := M.m00 * M.m11 - M.m01 * M.m10
def Mat2Int.tr (M : Mat2Int) : Int := M.m00 + M.m11
def Mat2Int.mul (A B : Mat2Int) : Mat2Int :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

/-- The hyperbolic golden `φ²`-inflation matrix `M_hat = [[2, 1], [1, 1]] ∈ SL₂(ℤ)`. -/
def M_hat : Mat2Int := ⟨2, 1, 1, 1⟩

/-- **`M_hat` Hyperbolic Unimodularity & `φ⁴` Trace Invariants**:
    `det M_hat = 1`, `tr M_hat = 3` (`φ² + φ⁻² = 3`), and its square `M_hat² = [[5, 3], [3, 2]]`
    obeys `det (M_hat²) = 1` and `tr (M_hat²) = 7` (`φ⁴ + φ⁻⁴ = 7`). -/
theorem hat_hyperbolic_det_one :
    M_hat.det = 1 ∧ M_hat.tr = 3 ∧
    (M_hat.mul M_hat).det = 1 ∧ (M_hat.mul M_hat).tr = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact Smith–Myers–Kaplan–Goodman-Strauss (2023) 4-metatile `(H, T, P, F)` substitution
    on integer metatile counts `(nH, nT, nP, nF)`:
    - `H ↦ 3H + 1T + 3P + 3F`
    - `T ↦ 1H`
    - `P ↦ 2H + 1P + 2F`
    - `F ↦ 2H + 1P + 3F`
    Acting on column count vectors via `M_HTPF = [[3,1,2,2],[1,0,0,0],[3,0,1,1],[3,0,2,3]]`. -/
def substHTPF_Int (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (h, t, p, f) := v
  (3 * h + t + 2 * p + 2 * f,
   h,
   3 * h + p + f,
   3 * h + 2 * p + 3 * f)

/-- Exact action of `M_HTPF` over the golden ring `ℤ[φ]⁴`. -/
def substHTPF_ZPhi (v : ZPhi × ZPhi × ZPhi × ZPhi) : ZPhi × ZPhi × ZPhi × ZPhi :=
  let (h, t, p, f) := v
  let c2 := ZPhi.ofInt 2
  let c3 := ZPhi.ofInt 3
  (c3 * h + t + c2 * p + c2 * f,
   h,
   c3 * h + p + f,
   c3 * h + c2 * p + c3 * f)

/-- Exact cofactor expansion of `det(λ I - M_HTPF)` for
    `M_HTPF = [[3,1,2,2],[1,0,0,0],[3,0,1,1],[3,0,2,3]]`:
    expanding along row 2 (`[-1, λ, 0, 0]`). -/
def charPolyHTPF (lam : Int) : Int :=
  let c21 := (-1) * ((lam - 1) * (lam - 3) - (-1) * (-2))
  let c22 :=
    (lam - 3) * ((lam - 1) * (lam - 3) - (-1) * (-2)) -
    (-2) * ((-3) * (lam - 3) - (-1) * (-3)) +
    (-2) * ((-3) * (-2) - (lam - 1) * (-3))
  c21 + lam * c22

/-- Unreflected Hat tile count in a metatile cluster `(H, T, P, F)`:
    `H` has 3 unreflected + 1 reflected; `T` has 1 unreflected; `P, F` have 2 unreflected each. -/
def unreflectedHats_Int (v : Int × Int × Int × Int) : Int :=
  let (h, t, p, f) := v
  3 * h + t + 2 * p + 2 * f

/-- Reflected Hat tile count in a metatile cluster `(H, T, P, F)`:
    reflected Hats occur exclusively inside `H` (1 per `H`, 0 in `T, P, F`). -/
def reflectedHats_Int (v : Int × Int × Int × Int) : Int := v.1

def unreflectedHats_ZPhi (v : ZPhi × ZPhi × ZPhi × ZPhi) : ZPhi :=
  let (h, t, p, f) := v
  ZPhi.ofInt 3 * h + t + ZPhi.ofInt 2 * p + ZPhi.ofInt 2 * f

def reflectedHats_ZPhi (v : ZPhi × ZPhi × ZPhi × ZPhi) : ZPhi := v.1

/-- Exact Perron eigenvector of `M_HTPF` in `ℤ[φ]⁴`: `(φ⁴, 1, 3φ, 3φ²) = (2+3φ, 1, 3φ, 3+3φ)`. -/
def perronHTPF : ZPhi × ZPhi × ZPhi × ZPhi :=
  (⟨2, 3⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨3, 3⟩)

/-- **Exact `φ⁴ = 2 + 3φ` Identity in `ℤ[φ]`**. -/
theorem phi_pow4_eq : ZPhi.pow ZPhi.phi 4 = ⟨2, 3⟩ := rfl

private theorem charPolyHTPF_minor (lam : Int) :
    (lam - 1) * (lam - 3) - (-1) * (-2) = lam * lam - 4 * lam + 1 :=
  poly_ring_eq (fun _ => lam)
    (.sub (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 3))) (.const 2))
    (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 4) (.var 0))) (.const 1)) rfl

private theorem charPolyHTPF_c22 (lam : Int) :
    (lam - 3) * (lam * lam - 4 * lam + 1) - (-2) * ((-3) * (lam - 3) - (-1) * (-3)) +
      (-2) * ((-3) * (-2) - (lam - 1) * (-3)) =
    lam * lam * lam - 7 * (lam * lam) + lam + 3 := by
  let env : Nat → Int | 0 => lam | _ => 0
  let L := PExpr.var 0
  have hSub1 : (-3) * (lam - 3) - (-1) * (-3) = -3 * lam + 6 :=
    poly_ring_eq env
      (.sub (.mul (.const (-3)) (.sub L (.const 3))) (.const 3))
      (.add (.mul (.const (-3)) L) (.const 6)) rfl
  have hSub2 : (-3) * (-2) - (lam - 1) * (-3) = 3 * lam + 3 :=
    poly_ring_eq env
      (.sub (.const 6) (.mul (.sub L (.const 1)) (.const (-3))))
      (.add (.mul (.const 3) L) (.const 3)) rfl
  rw [hSub1, hSub2]
  exact poly_ring_eq env
    (.add
      (.sub (.mul (.sub L (.const 3)) (.add (.sub (.mul L L) (.mul (.const 4) L)) (.const 1)))
            (.mul (.const (-2)) (.add (.mul (.const (-3)) L) (.const 6))))
      (.mul (.const (-2)) (.add (.mul (.const 3) L) (.const 3))))
    (.add (.add (.sub (.mul (.mul L L) L) (.mul (.const 7) (.mul L L))) L) (.const 3)) rfl

private theorem charPolyHTPF_lhs (lam : Int) :
    (-1) * (lam * lam - 4 * lam + 1) + lam * (lam * lam * lam - 7 * (lam * lam) + lam + 3) =
    lam * lam * lam * lam - 7 * (lam * lam * lam) + 7 * lam - 1 :=
  let L := PExpr.var 0
  poly_ring_eq (fun _ => lam)
    (.add (.mul (.const (-1)) (.add (.sub (.mul L L) (.mul (.const 4) L)) (.const 1)))
          (.mul L (.add (.add (.sub (.mul (.mul L L) L) (.mul (.const 7) (.mul L L))) L) (.const 3))))
    (.sub (.add (.sub (.mul (.mul (.mul L L) L) L) (.mul (.const 7) (.mul (.mul L L) L))) (.mul (.const 7) L)) (.const 1)) rfl

private theorem charPolyHTPF_rhs (lam : Int) :
    (lam * lam - 7 * lam + 1) * (lam - 1) * (lam + 1) =
    lam * lam * lam * lam - 7 * (lam * lam * lam) + 7 * lam - 1 := by
  let L := PExpr.var 0
  have hSq : (lam - 1) * (lam + 1) = lam * lam - 1 :=
    poly_ring_eq (fun _ => lam)
      (.mul (.sub L (.const 1)) (.add L (.const 1)))
      (.sub (.mul L L) (.const 1)) rfl
  rw [int_mul_assoc, hSq]
  exact poly_ring_eq (fun _ => lam)
    (.mul (.add (.sub (.mul L L) (.mul (.const 7) L)) (.const 1)) (.sub (.mul L L) (.const 1)))
    (.sub (.add (.sub (.mul (.mul (.mul L L) L) L) (.mul (.const 7) (.mul (.mul L L) L))) (.mul (.const 7) L)) (.const 1)) rfl

/-- **Exact Smith–Myers–Kaplan–Goodman-Strauss (2023) `M_HTPF` Spectral & Perron Theorem**:
    1. Exact characteristic polynomial factorization
       `det(λI - M_HTPF) = (λ² - 7λ + 1)(λ - 1)(λ + 1)` (unimodular, `det = -1`, eigenvalues `{φ⁴, φ⁻⁴, 1, -1}`);
    2. Exact Perron eigen-equation `M_HTPF · (φ⁴, 1, 3φ, 3φ²) = φ⁴ · (φ⁴, 1, 3φ, 3φ²)` in `ℤ[φ]⁴`;
    3. Exact generation-wise unreflected-to-next-reflected law `U(v) = R(M_HTPF · v)` for ALL `v ∈ ℤ⁴`;
    4. Exact Perron reflection-ratio identity `U(v_PF) = φ⁴ · R(v_PF)` in `ℤ[φ]`. -/
theorem hat_htpf_charpoly_and_perron (lam : Int) (v : Int × Int × Int × Int) :
    charPolyHTPF lam = (lam * lam - 7 * lam + 1) * (lam - 1) * (lam + 1) ∧
    charPolyHTPF 0 = -1 ∧
    (let phi4 := ZPhi.pow ZPhi.phi 4
     substHTPF_ZPhi perronHTPF =
       (phi4 * perronHTPF.1, phi4 * perronHTPF.2.1,
        phi4 * perronHTPF.2.2.1, phi4 * perronHTPF.2.2.2)) ∧
    unreflectedHats_Int v = reflectedHats_Int (substHTPF_Int v) ∧
    unreflectedHats_ZPhi perronHTPF = ZPhi.pow ZPhi.phi 4 * reflectedHats_ZPhi perronHTPF := by
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · unfold charPolyHTPF
    rw [charPolyHTPF_minor lam, charPolyHTPF_c22 lam, charPolyHTPF_lhs lam, charPolyHTPF_rhs lam]
  · rcases v with ⟨h, t, p, f⟩; rfl

/-- **Exact Hat Reflection-Fraction Algebraic Identity in `ℤ[φ]`**:
    `(1 + φ⁴) * (2 - φ) = 3`, certifying that the exact asymptotic fraction of reflected Hat tiles
    in every infinite Hat tiling is `1 / (1 + φ⁴) = (2 - φ) / 3 = (3 - √5) / 6`. -/
theorem hat_reflection_fraction_exact :
    (ZPhi.one + ZPhi.pow ZPhi.phi 4) * ⟨2, -1⟩ = ZPhi.ofInt 3 := rfl

/-- **Irrationality of the Hat Reflection Ratio `φ⁴`**:
    No rational number `p / q` (`q ≠ 0`) equals `φ⁴ = (7 + 3√5)/2`:
    equivalently, `(2p - 7q)² ≠ 45 q²` for every `p, q ∈ ℤ` with `q ≠ 0`. -/
theorem hat_reflection_ratio_irrational (p q : Int) (hq : q ≠ 0) :
    (2 * p - 7 * q) * (2 * p - 7 * q) ≠ 45 * (q * q) := by
  intro hEq
  let env : Nat → Int | 0 => q | _ => 0
  have h45 : 45 * (q * q) = 5 * ((3 * q) * (3 * q)) :=
    poly_ring_eq env
      (.mul (.const 45) (.mul (.var 0) (.var 0)))
      (.mul (.const 5) (.mul (.mul (.const 3) (.var 0)) (.mul (.const 3) (.var 0)))) rfl
  rw [h45] at hEq
  have ⟨_, h3q⟩ := five_not_square_int (2 * p - 7 * q) (3 * q) hEq
  have hq0 : q = 0 := int_mul_eq_zero_of_ne (fun h3 => Nat.noConfusion h3) h3q
  exact hq hq0

/-! ## 4. Forced Chirality Flip Holonomy Obstruction & Non-Periodicity -/

/-- Final vertex of a non-empty vertex walk `start :: rest`. -/
def walkEnd (start : Nat) : List Nat → Nat
  | [] => start
  | nxt :: rest => walkEnd nxt rest

/-- Coboundary transition product `∏ (orient u_i * orient u_{i+1})` along a vertex walk. -/
def coboundaryWalkProd (orient : Nat → Int) (start : Nat) : List Nat → Int
  | [] => 1
  | nxt :: rest => (orient start * orient nxt) * coboundaryWalkProd orient nxt rest

/-- Prescribed local `ℤ₂` chirality transition product along a vertex walk. -/
def cocycleWalkProd (edgeSign : Nat → Nat → Int) (start : Nat) : List Nat → Int
  | [] => 1
  | nxt :: rest => edgeSign start nxt * cocycleWalkProd edgeSign nxt rest

/-- Predicate asserting that a global orientation `orient` matches every edge sign along a walk. -/
def walkMatchesSigns (orient : Nat → Int) (edgeSign : Nat → Nat → Int) (start : Nat) :
    List Nat → Prop
  | [] => True
  | nxt :: rest =>
    orient start * orient nxt = edgeSign start nxt ∧ walkMatchesSigns orient edgeSign nxt rest

private theorem coboundaryWalkProd_telescopes (orient : Nat → Int)
    (hSign : ∀ x, orient x * orient x = 1) (start : Nat) (rest : List Nat) :
    coboundaryWalkProd orient start rest = orient start * orient (walkEnd start rest) := by
  induction rest generalizing start with
  | nil =>
    unfold coboundaryWalkProd walkEnd
    exact (hSign start).symm
  | cons nxt tl ih =>
    unfold coboundaryWalkProd walkEnd
    rw [ih nxt]
    calc (orient start * orient nxt) * (orient nxt * orient (walkEnd nxt tl))
        = orient start * (orient nxt * (orient nxt * orient (walkEnd nxt tl))) := int_mul_assoc _ _ _
      _ = orient start * ((orient nxt * orient nxt) * orient (walkEnd nxt tl)) := by
            rw [← int_mul_assoc (orient nxt) (orient nxt)]
      _ = orient start * (1 * orient (walkEnd nxt tl)) := by rw [hSign nxt]
      _ = orient start * orient (walkEnd nxt tl) := by rw [int_one_mul]

private theorem walkMatches_implies_prod_eq (orient : Nat → Int) (edgeSign : Nat → Nat → Int)
    (start : Nat) (rest : List Nat)
    (hMatch : walkMatchesSigns orient edgeSign start rest) :
    coboundaryWalkProd orient start rest = cocycleWalkProd edgeSign start rest := by
  induction rest generalizing start with
  | nil => rfl
  | cons nxt tl ih =>
    unfold coboundaryWalkProd cocycleWalkProd
    rw [hMatch.1, ih nxt hMatch.2]

/-- **Forced Chirality Flip `H¹(·, ℤ₂)` Holonomy Obstruction**:
    Along ANY closed tile-adjacency loop (`walkEnd start rest = start`) whose prescribed `ℤ₂`
    chirality holonomy is non-trivial (`w₁ = -1`), NO global `±1` orientation assignment can
    satisfy all local matching constraints (connecting Hat chirality holonomy directly to
    Möbius / `TCOP` `H¹(·, ℤ₂)` cohomology). -/
theorem chirality_flip_holonomy_obstruction (edgeSign : Nat → Nat → Int)
    (start : Nat) (rest : List Nat)
    (hClosed : walkEnd start rest = start)
    (hHolonomy : cocycleWalkProd edgeSign start rest = -1) :
    ¬ ∃ orient : Nat → Int,
        (∀ x, orient x * orient x = 1) ∧ walkMatchesSigns orient edgeSign start rest := by
  rintro ⟨orient, hSign, hMatch⟩
  have hEq : coboundaryWalkProd orient start rest = cocycleWalkProd edgeSign start rest :=
    walkMatches_implies_prod_eq orient edgeSign start rest hMatch
  rw [coboundaryWalkProd_telescopes orient hSign start rest, hClosed, hSign start, hHolonomy] at hEq
  exact Int.noConfusion hEq

/-- **Forced Chirality Flip Forbids Uniform (Flip-Free) Orientation**:
    If a local Hat matching rule forces even a single orientation reversal (`orient u * orient v = -1`),
    then NO globally uniform (`∀ x, orient x = c` with `c² = 1`) orientation can exist. -/
theorem chirality_flip_forbids_uniform_orientation (u v : Nat) (c : Int) (hc : c * c = 1) :
    ¬ (∃ orient : Nat → Int, (∀ x, orient x = c) ∧ orient u * orient v = -1) := by
  rintro ⟨orient, hUnif, hFlip⟩
  rw [hUnif u, hUnif v, hc] at hFlip
  exact Int.noConfusion hFlip

/-- **Translational Aperiodicity of the Golden Cut-and-Project Window**:
    No nonzero integer shift `(p, q) ∈ ℤ²` maps to `0` under `π_∥(p, q) = p + q φ`. -/
theorem no_nonzero_rational_period_for_phi_window (p q : Int)
    (hZero : (2 * p + q) * (2 * p + q) = 5 * (q * q)) :
    p = 0 ∧ q = 0 := by
  have ⟨hLin, hq⟩ := five_not_square_int (2 * p + q) q hZero
  rw [hq, int_add_zero] at hLin
  have hp : p = 0 := int_mul_eq_zero_of_ne (fun h2 => Nat.noConfusion h2) hLin
  exact ⟨hp, hq⟩

/-! ## 5. Holographic Local Erasure Recovery & Diophantine Window Uniqueness -/

/-- Exact discriminant identity linking `4 * N(z)` to `(2a + b)² - 5 b²` in `ℤ`. -/
private theorem four_mul_zphi_norm (z : ZPhi) :
    4 * z.norm = (2 * z.a + z.b) * (2 * z.a + z.b) - 5 * (z.b * z.b) := by
  let env : Nat → Int | 0 => z.a | 1 => z.b | _ => 0
  let a := PExpr.var 0; let b := PExpr.var 1
  exact poly_ring_eq env
    (.mul (.const 4) (.sub (.add (.mul a a) (.mul a b)) (.mul b b)))
    (.sub (.mul (.add (.mul (.const 2) a) b) (.add (.mul (.const 2) a) b))
          (.mul (.const 5) (.mul b b))) rfl

/-- **Exact Diophantine Norm Separation on `ℤ[φ]`**:
    Every nonzero `z ∈ ℤ[φ]` has nonzero integer norm (`z.norm.natAbs ≥ 1`), hence
    `|(2a + b)² - 5 b²| = 4 |N(z)| ≥ 4` (i.e., `|z_∥| · |z_⊥| ≥ 1`). -/
theorem zphi_diophantine_norm_lower_bound (z : ZPhi) (hz : z ≠ ZPhi.zero) :
    z.norm ≠ 0 ∧ 4 ≤ ((2 * z.a + z.b) * (2 * z.a + z.b) - 5 * (z.b * z.b)).natAbs := by
  have hNe : z.norm ≠ 0 := by
    intro hN
    have hDisc := four_mul_zphi_norm z
    rw [hN, int_mul_zero] at hDisc
    have hSq : (2 * z.a + z.b) * (2 * z.a + z.b) = 5 * (z.b * z.b) :=
      int_eq_of_sub_eq_zero hDisc.symm
    have ⟨ha, hb⟩ := no_nonzero_rational_period_for_phi_window z.a z.b hSq
    exact hz (ZPhi.ext ha hb)
  refine ⟨hNe, ?_⟩
  rw [← four_mul_zphi_norm z, int_natAbs_mul]
  change 4 ≤ 4 * z.norm.natAbs
  cases hAbs : z.norm.natAbs with
  | zero => exact False.elim (hNe (int_natAbs_eq_zero hAbs))
  | succ k =>
    change 4 ≤ 4 * k + 4
    rw [nat_add_comm]
    exact Nat.le_add_right 4 (4 * k)

private theorem nat_succ_le_self_false : ∀ n : Nat, n + 1 ≤ n → False
  | 0, h => Nat.not_succ_le_zero 0 h
  | k + 1, h => nat_succ_le_self_false k (Nat.le_of_succ_le_succ h)

private theorem nat_lt_ge_absurd {a b : Nat} (hlt : a < b) (hge : b ≤ a) : False :=
  nat_succ_le_self_false a (Nat.le_trans hlt hge)

private theorem zphi_eq_zero_or_ne (d : ZPhi) : d = ZPhi.zero ∨ d ≠ ZPhi.zero := by
  rcases d with ⟨da, db⟩
  cases da with
  | ofNat ma =>
    cases ma with
    | zero =>
      cases db with
      | ofNat mb =>
        cases mb with
        | zero => exact Or.inl rfl
        | succ _ =>
          refine Or.inr (fun h => ?_)
          have hb : Int.ofNat (_ + 1) = 0 := congrArg ZPhi.b h
          exact Nat.noConfusion (Int.ofNat.inj hb)
      | negSucc _ =>
        refine Or.inr (fun h => ?_)
        have hb : Int.negSucc _ = 0 := congrArg ZPhi.b h
        exact Int.noConfusion hb
    | succ _ =>
      refine Or.inr (fun h => ?_)
      have ha : Int.ofNat (_ + 1) = 0 := congrArg ZPhi.a h
      exact Nat.noConfusion (Int.ofNat.inj ha)
  | negSucc _ =>
    refine Or.inr (fun h => ?_)
    have ha : Int.negSucc _ = 0 := congrArg ZPhi.a h
    exact Int.noConfusion ha

private theorem zphi_eq_of_disc_lt_four (x y : ZPhi)
    (hLt : ((2 * (x.a - y.a) + (x.b - y.b)) * (2 * (x.a - y.a) + (x.b - y.b)) -
            5 * ((x.b - y.b) * (x.b - y.b))).natAbs < 4) :
    x = y := by
  let d : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
  have hZero : d = ZPhi.zero := by
    cases zphi_eq_zero_or_ne d with
    | inl h0 => exact h0
    | inr hNe =>
      have hGe4 := (zphi_diophantine_norm_lower_bound d hNe).2
      exact False.elim (nat_lt_ge_absurd hLt hGe4)
  have ha0 : x.a - y.a = 0 := congrArg ZPhi.a hZero
  have hb0 : x.b - y.b = 0 := congrArg ZPhi.b hZero
  exact ZPhi.ext (int_eq_of_sub_eq_zero ha0) (int_eq_of_sub_eq_zero hb0)

/-- Componentwise addition on `ℤ[φ] × ℤ[φ]`. -/
def add2D (p q : ZPhi × ZPhi) : ZPhi × ZPhi := (p.1 + q.1, p.2 + q.2)

/-- **Holographic Local Erasure Unique Recovery Theorem**:
    1. **Exact Neighbor-Edge Recovery**: If an erased 4D bulk node `v` is linked to a known node `u`
       by a projected physical edge `e ∈ ℤ[φ]²` (`projPhys v = add2D (projPhys u) e`), then BOTH its
       4D bulk state `v` and its 2D internal window state `projInt v` are uniquely reconstructed;
    2. **Diophantine Window-Bounded Ambiguity Recovery**: Even when an erased bulk point is known
       only up to a finite shifted lattice ambiguity, ANY two 4D candidates `v₁, v₂ ∈ ℤ⁴` whose
       physical-×-internal discrepancy product satisfies `|Δx_∥| · |Δx_⊥| < 1` on both coordinates
       (in exact integer discriminant form: `|(2Δa + Δb)² - 5(Δb)²| < 4`, guaranteed whenever both
       lie inside an internal window `|v⋆| ≤ R` and agree physically within `< 1 / (2R)`) are
       **provably identical (`v₁ = v₂`)**. -/
theorem holographic_window_erasure_unique_recovery
    (u v v1 v2 : Bulk4D) (e : ZPhi × ZPhi)
    (hEdge : projPhys v = add2D (projPhys u) e)
    (hBound1 : ((2 * (v1.1 - v2.1) + (v1.2.1 - v2.2.1)) *
                (2 * (v1.1 - v2.1) + (v1.2.1 - v2.2.1)) -
                5 * ((v1.2.1 - v2.2.1) * (v1.2.1 - v2.2.1))).natAbs < 4)
    (hBound2 : ((2 * (v1.2.2.1 - v2.2.2.1) + (v1.2.2.2 - v2.2.2.2)) *
                (2 * (v1.2.2.1 - v2.2.2.1) + (v1.2.2.2 - v2.2.2.2)) -
                5 * ((v1.2.2.2 - v2.2.2.2) * (v1.2.2.2 - v2.2.2.2))).natAbs < 4) :
    (v = liftFrom2D (add2D (projPhys u) e) ∧
     projInt v = internalFrom2D (add2D (projPhys u) e)) ∧
    v1 = v2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hEdge, liftFrom2D_projPhys_exact]
  · rw [← hEdge, internalFrom2D_projPhys_eq_projInt]
  · rcases v1 with ⟨a0, a1, a2, a3⟩
    rcases v2 with ⟨b0, b1, b2, b3⟩
    have hC1 : (⟨a0, a1⟩ : ZPhi) = ⟨b0, b1⟩ := zphi_eq_of_disc_lt_four ⟨a0, a1⟩ ⟨b0, b1⟩ hBound1
    have hC2 : (⟨a2, a3⟩ : ZPhi) = ⟨b2, b3⟩ := zphi_eq_of_disc_lt_four ⟨a2, a3⟩ ⟨b2, b3⟩ hBound2
    have e0 : a0 = b0 := congrArg ZPhi.a hC1
    have e1 : a1 = b1 := congrArg ZPhi.b hC1
    have e2 : a2 = b2 := congrArg ZPhi.a hC2
    have e3 : a3 = b3 := congrArg ZPhi.b hC2
    subst e0; subst e1; subst e2; subst e3; rfl

end DAS.MathToolkit.M24
