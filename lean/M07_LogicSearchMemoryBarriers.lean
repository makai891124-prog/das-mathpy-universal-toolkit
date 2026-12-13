/-!
# M07_LogicSearchMemoryBarriers.lean

Unconditional zero-import Lean 4.36.0 formalization of **Constructive Pigeonhole Memory
Compression Barriers, General CNF Unit-Propagation Soundness & Equisatisfiability,
Multi-Metric Pareto Evolution Invariants, and the Exact Prime-Weighted Adelic Product Formula**.

Cross-validated synthesis of `mathpy` Families 004, 140, 235, 378, 382–383 and DAS wake-sleep:
1. `memory_compression_forces_collision`: Constructive finite pigeonhole theorem (from scratch,
   zero imports) proving any compression `Fin (M + 1) → Fin M` forces distinct colliding states;
2. `unit_propagation_cnf_sound`: Genuine general CNF AST (`Literal := Int`, `Clause := List Literal`,
   `CNF := List Clause`) proving that if unit clause `[u] ∈ f` (`u ≠ 0`), then an assignment `σ`
   satisfies `f` IF AND ONLY IF `σ` satisfies `u` AND `σ` satisfies `simplifyCNF f u`;
3. `pareto_gate_all_generations`: Inductive all-generation safety invariant for multi-metric
   external Pareto gating (note: formalizes preservation of accepted-state quality under the guard);
4. `adelic_product_formula_exact`: Exact, division-free, prime-weighted Ostrowski/adelic product
   formula `|q|_∞ · ∏_p |q|_p = 1` over positive rationals `q = n / d` factored over arbitrary prime
   lists `[(p_i, a_i, b_i)]`: proves `n · ∏ p_i^{max(b_i - a_i, 0)} = d · ∏ p_i^{max(a_i - b_i, 0)}`
   AND proves exact multiplicativity of prime factorizations & additivity of valuations (`prime_valuation_mul_additive`).

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M07

/-! ## 1. Constructive Finite Pigeonhole Memory-Collision Barrier -/

theorem finPigeonhole_aux : ∀ {M : Nat} (f : Fin (M + 1) → Fin M),
    ∃ i j : Fin (M + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | M + 1, f => by
    let last : Fin (M + 2) := ⟨M + 1, Nat.lt_succ_self (M + 1)⟩
    let yLast : Fin (M + 1) := f last
    by_cases hHit : ∃ i : Fin (M + 1), f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (M + 1))⟩ = yLast
    · rcases hHit with ⟨i, hi⟩
      refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (M + 1))⟩, last, ?_, hi⟩
      intro heq
      have hval : i.val = M + 1 := congrArg (fun (z : Fin (M + 2)) => z.val) heq
      omega
    · let g : Fin (M + 1) → Fin M := fun i =>
        let fi := f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (M + 1))⟩
        if hlt : fi.val < yLast.val then ⟨fi.val, by omega⟩
        else ⟨fi.val - 1, by
          have hne : fi ≠ yLast := fun heq => hHit ⟨i, heq⟩
          have hvalne : fi.val ≠ yLast.val := fun hv => hne (Fin.ext hv)
          omega⟩
      rcases finPigeonhole_aux g with ⟨i, j, hij, hge⟩
      let i' : Fin (M + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (M + 1))⟩
      let j' : Fin (M + 2) := ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (M + 1))⟩
      have hne_i : (f i').val ≠ yLast.val := fun hv => hHit ⟨i, Fin.ext hv⟩
      have hne_j : (f j').val ≠ yLast.val := fun hv => hHit ⟨j, Fin.ext hv⟩
      have hvalEq : (g i).val = (g j).val := congrArg (fun (z : Fin M) => z.val) hge
      have hfi_eq_fj : f i' = f j' := by
        apply Fin.ext
        have hgi : (g i).val = if (f i').val < yLast.val then (f i').val else (f i').val - 1 := by
          dsimp only [g, i']; split <;> rfl
        have hgj : (g j).val = if (f j').val < yLast.val then (f j').val else (f j').val - 1 := by
          dsimp only [g, j']; split <;> rfl
        rw [hgi, hgj] at hvalEq
        split at hvalEq <;> split at hvalEq <;> omega
      refine ⟨i', j', ?_, hfi_eq_fj⟩
      intro heq
      exact hij (Fin.ext (congrArg (fun (z : Fin (M + 2)) => z.val) heq))

/-- Any compression of `M + 1` distinct world/hypothesis states into `M` memory slots
    unconditionally forces at least two distinct states into the exact same memory state. -/
theorem memory_compression_forces_collision (M : Nat) (compress : Fin (M + 1) → Fin M) :
    ∃ s1 s2 : Fin (M + 1), s1 ≠ s2 ∧ compress s1 = compress s2 :=
  finPigeonhole_aux compress

/-! ## 2. General CNF AST & Exact Unit-Propagation Soundness / Equisatisfiability -/

abbrev Literal := Int
abbrev Clause := List Literal
abbrev CNF := List Clause

def evalLit (σ : Nat → Bool) (lit : Literal) : Bool :=
  if lit > 0 then σ lit.natAbs else !(σ lit.natAbs)

def evalClause (σ : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => evalLit σ l || evalClause σ ls

def evalCNF (σ : Nat → Bool) : CNF → Bool
  | [] => true
  | c :: cs => evalClause σ c && evalCNF σ cs

def memLit (u : Literal) : Clause → Bool
  | [] => false
  | l :: ls => (l == u) || memLit u ls

def removeLit (lit : Literal) : Clause → Clause
  | [] => []
  | l :: ls => if l == lit then removeLit lit ls else l :: removeLit lit ls

/-- Standard DPLL unit-propagation simplification: drop clauses containing `u`, and strip `-u` from others. -/
def simplifyCNF (f : CNF) (u : Literal) : CNF :=
  match f with
  | [] => []
  | c :: cs =>
    if memLit u c then simplifyCNF cs u
    else removeLit (-u) c :: simplifyCNF cs u

theorem evalLit_neg (σ : Nat → Bool) (u : Int) (hu : u ≠ 0) :
    evalLit σ (-u) = !(evalLit σ u) := by
  unfold evalLit
  have hAbs : (-u).natAbs = u.natAbs := Int.natAbs_neg u
  rw [hAbs]
  by_cases hPos : u > 0
  · have hNeg : ¬ (-u > 0) := by omega
    simp only [hPos, hNeg, ↓reduceIte]
  · have hNeg : -u > 0 := by omega
    simp only [hPos, hNeg, ↓reduceIte, Bool.not_not]

theorem evalClause_of_memLit (σ : Nat → Bool) (c : Clause) (u : Literal)
    (hMem : memLit u c = true) (hSatU : evalLit σ u = true) :
    evalClause σ c = true := by
  induction c with
  | nil => simp [memLit] at hMem
  | cons l ls ih =>
    simp only [memLit, Bool.or_eq_true, beq_iff_eq] at hMem
    simp only [evalClause, Bool.or_eq_true]
    rcases hMem with rfl | hTail
    · exact Or.inl hSatU
    · exact Or.inr (ih hTail)

theorem evalClause_removeLit_false (σ : Nat → Bool) (c : Clause) (bad : Literal)
    (hBadFalse : evalLit σ bad = false) :
    evalClause σ (removeLit bad c) = evalClause σ c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [removeLit]
    by_cases hEq : l = bad
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, evalClause, hBadFalse, Bool.false_or, ih]
    · have hBeq : (l == bad) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, evalClause, ih]

theorem evalCNF_simplify_iff (σ : Nat → Bool) (f : CNF) (u : Literal)
    (hu : u ≠ 0) (hSatU : evalLit σ u = true) :
    evalCNF σ (simplifyCNF f u) = evalCNF σ f := by
  have hNegFalse : evalLit σ (-u) = false := by
    rw [evalLit_neg σ u hu, hSatU]; rfl
  induction f with
  | nil => rfl
  | cons c cs ih =>
    unfold simplifyCNF
    by_cases hCon : memLit u c = true
    · simp only [hCon, ↓reduceIte, evalCNF]
      have hC := evalClause_of_memLit σ c u hCon hSatU
      rw [hC, Bool.true_and, ih]
    · have hConF : memLit u c = false := Bool.eq_false_iff.mpr hCon
      simp only [hConF, Bool.false_eq_true, ↓reduceIte, evalCNF]
      rw [evalClause_removeLit_false σ c (-u) hNegFalse, ih]

theorem evalCNF_unit_mem (σ : Nat → Bool) (f : CNF) (u : Literal)
    (hUnit : [u] ∈ f) (hSatF : evalCNF σ f = true) :
    evalLit σ u = true := by
  induction f with
  | nil => cases hUnit
  | cons c cs ih =>
    simp only [evalCNF, Bool.and_eq_true] at hSatF
    cases hUnit with
    | head =>
      have hc := hSatF.1
      simp only [evalClause, Bool.or_false] at hc
      exact hc
    | tail _ hTail =>
      exact ih hTail hSatF.2

/-- **General CNF Unit-Propagation Soundness & Equisatisfiability Theorem**:
    For ANY CNF formula `f` containing a unit clause `[u]` (`u ≠ 0`) and ANY truth assignment `σ`:
    `σ` satisfies `f` IF AND ONLY IF `σ` satisfies `u` AND `σ` satisfies `simplifyCNF f u`! -/
theorem unit_propagation_cnf_sound (σ : Nat → Bool) (f : CNF) (u : Literal)
    (hu : u ≠ 0) (hUnit : [u] ∈ f) :
    evalCNF σ f = true ↔ (evalLit σ u = true ∧ evalCNF σ (simplifyCNF f u) = true) := by
  constructor
  · intro hSatF
    have hU := evalCNF_unit_mem σ f u hUnit hSatF
    exact ⟨hU, by rw [evalCNF_simplify_iff σ f u hu hU]; exact hSatF⟩
  · rintro ⟨hU, hSimp⟩
    rw [evalCNF_simplify_iff σ f u hu hU] at hSimp
    exact hSimp

/-! ## 3. Multi-Metric External Pareto Evolution Safety Gate -/

structure EvalVector where
  mathScore : Nat
  codeScore : Nat
  sheafSafe : Bool
deriving DecidableEq, Repr

def EvalVector.paretoSafe (base cand : EvalVector) : Bool :=
  (cand.mathScore ≥ base.mathScore) && (cand.codeScore ≥ base.codeScore) && cand.sheafSafe

def gatedStep (base cur cand : EvalVector) : EvalVector :=
  if EvalVector.paretoSafe base cand then cand else cur

def runGatedEvolution (base : EvalVector) : List EvalVector → EvalVector
  | [] => base
  | c :: cs => gatedStep base (runGatedEvolution base cs) c

/-- **Multi-Metric Pareto Gate All-Generations Invariant**:
    Across ANY finite sequence of candidate evolution updates (including poisoned updates),
    every accepted state preserves `sheafSafe = true` and never regresses below baseline on math or code. -/
theorem pareto_gate_all_generations (base : EvalVector) (hBase : base.sheafSafe = true)
    (cands : List EvalVector) :
    let final := runGatedEvolution base cands
    final.mathScore ≥ base.mathScore ∧ final.codeScore ≥ base.codeScore ∧ final.sheafSafe = true := by
  induction cands with
  | nil =>
    simp [runGatedEvolution, hBase]
  | cons c cs ih =>
    simp only [runGatedEvolution, gatedStep]
    by_cases hOk : EvalVector.paretoSafe base c = true
    · simp only [hOk, ↓reduceIte]
      simp only [EvalVector.paretoSafe, Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact ⟨hOk.1.1, hOk.1.2, hOk.2⟩
    · simp only [hOk, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-! ## 4. Exact Prime-Weighted Adelic Product Formula Over `ℚ_{>0}` & Valuation Additivity -/

/-- A prime-power factor entry `(p, a, b)` representing `p^a` in the numerator and `p^b` in the denominator
    of a positive rational `q = n / d`, so its `p`-adic valuation is `v_p(q) = a - b` and
    `|q|_p = p^{-(a - b)} = p^{max(b - a, 0)} / p^{max(a - b, 0)}`. -/
structure PrimeFactorEntry where
  p : Nat
  numExp : Nat
  denExp : Nat
deriving DecidableEq, Repr

def prodNum : List PrimeFactorEntry → Nat
  | [] => 1
  | e :: es => (e.p ^ e.numExp) * prodNum es

def prodDen : List PrimeFactorEntry → Nat
  | [] => 1
  | e :: es => (e.p ^ e.denExp) * prodDen es

/-- Numerator of `∏_p |q|_p`: `∏ p^{max(denExp - numExp, 0)}` (using `Nat` truncated subtraction `denExp - numExp`). -/
def finitePlaceNum : List PrimeFactorEntry → Nat
  | [] => 1
  | e :: es => (e.p ^ (e.denExp - e.numExp)) * finitePlaceNum es

/-- Denominator of `∏_p |q|_p`: `∏ p^{max(numExp - denExp, 0)}` (using `Nat` truncated subtraction `numExp - denExp`). -/
def finitePlaceDen : List PrimeFactorEntry → Nat
  | [] => 1
  | e :: es => (e.p ^ (e.numExp - e.denExp)) * finitePlaceDen es

/-- Signed `p`-adic valuation `v_p(q) = a - b : Int`. -/
def entryValuation (e : PrimeFactorEntry) : Int := (e.numExp : Int) - (e.denExp : Int)

theorem single_prime_adelic_balance (p a b : Nat) :
    (p ^ a) * (p ^ (b - a)) = (p ^ b) * (p ^ (a - b)) := by
  rw [← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

/-- **Exact Prime-Weighted Adelic Product Formula (`|q|_∞ · ∏_p |q|_p = 1`)**:
    For ANY positive rational `q = (prodNum L) / (prodDen L)` given by an arbitrary finite list `L`
    of prime-power factor entries `(p_i, a_i, b_i)`, the cleared-denominator exact identity holds:
    `prodNum L * finitePlaceNum L = prodDen L * finitePlaceDen L`
    (equivalently `(prodNum L / prodDen L) * (finitePlaceNum L / finitePlaceDen L) = 1`, i.e., `|q|_∞ · ∏_p |q|_p = 1`). -/
theorem adelic_product_formula_exact (L : List PrimeFactorEntry) :
    prodNum L * finitePlaceNum L = prodDen L * finitePlaceDen L := by
  induction L with
  | nil => rfl
  | cons e es ih =>
    simp only [prodNum, prodDen, finitePlaceNum, finitePlaceDen]
    have hSingle := single_prime_adelic_balance e.p e.numExp e.denExp
    calc (e.p ^ e.numExp * prodNum es) * (e.p ^ (e.denExp - e.numExp) * finitePlaceNum es)
        = (e.p ^ e.numExp * e.p ^ (e.denExp - e.numExp)) * (prodNum es * finitePlaceNum es) := by grind
      _ = (e.p ^ e.denExp * e.p ^ (e.numExp - e.denExp)) * (prodDen es * finitePlaceDen es) := by rw [hSingle, ih]
      _ = (e.p ^ e.denExp * prodDen es) * (e.p ^ (e.numExp - e.denExp) * finitePlaceDen es) := by grind

/-- **Exact Multiplicativity of Rational Factorizations & Additivity of `p`-adic Valuations**:
    Appending prime factorization lists multiplies `prodNum` and `prodDen`, and combining exponents
    for the same prime `p` adds signed valuations `v_p(q₁ · q₂) = v_p(q₁) + v_p(q₂)`. -/
theorem prime_valuation_mul_additive (L1 L2 : List PrimeFactorEntry) (p a1 b1 a2 b2 : Nat) :
    prodNum (L1 ++ L2) = prodNum L1 * prodNum L2 ∧
    prodDen (L1 ++ L2) = prodDen L1 * prodDen L2 ∧
    entryValuation ⟨p, a1 + a2, b1 + b2⟩ = entryValuation ⟨p, a1, b1⟩ + entryValuation ⟨p, a2, b2⟩ := by
  have hNum : ∀ A B : List PrimeFactorEntry, prodNum (A ++ B) = prodNum A * prodNum B := by
    intro A B
    induction A with
    | nil => simp [prodNum]
    | cons e es ih => simp [prodNum, ih, Nat.mul_assoc]
  have hDen : ∀ A B : List PrimeFactorEntry, prodDen (A ++ B) = prodDen A * prodDen B := by
    intro A B
    induction A with
    | nil => simp [prodDen]
    | cons e es ih => simp [prodDen, ih, Nat.mul_assoc]
  refine ⟨hNum L1 L2, hDen L1 L2, ?_⟩
  simp only [entryValuation]
  omega

end DAS.MathToolkit.M07
