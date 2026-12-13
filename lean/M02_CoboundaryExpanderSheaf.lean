/-!
# M02_CoboundaryExpanderSheaf.lean

Unconditional zero-import Lean 4.36.0 formalization of **Exact `ℤ₂` Simplicial Coboundary
Expansion on `K_4` & Graph 2-Lift 1-WL Indistinguishability Obstruction**.

Cross-validated synthesis of `mathpy` Families 133, 177, 178 and TCOP (`H¹` Čech obstruction):
1. `d1_comp_d0_eq_zero`: Exact cochain complex law `d₁ ∘ d₀ = 0` on `K_4` over `ℤ₂`;
2. `k4_exact_h1_zero`: Exactness `H¹(K_4, ℤ₂) = 0` (`d₁ w = 0 ↔ ∃ f, w = d₀ f`);
3. `k4_exact_sharp_coboundary_expansion`: **Sharp** unnormalized coboundary expansion law on `K_4`:
   for every 1-cochain `w ∈ C¹(K_4, ℤ₂)`, `min_{f} (2 · dist(w, d₀ f)) = weight(d₁ w)`, i.e.,
   the exact unnormalized coboundary expansion constant of `K_4` is **`2`** (normalized constant `3`);
4. `inconsistent_evidence_triggers_at_least_two_triangles`: Every non-coboundary `w ∉ Im(d₀)`
   forces at least 2 inconsistent triangles (`weight(d₁ w) ≥ 2`);
5. `two_lift_regular_nonisomorphic`: Genuine 6-vertex graph 2-lift obstruction comparing the
   trivial lift `C_3 ⊔ C_3` (`adjTrivial`) and twisted `ℤ₂`-lift `C_6` (`adjTwisted`) on `Fin 6`:
   both are undirected, loopless, and **2-regular at every vertex** (hence locally indistinguishable
   by 1-WL / degree color refinement), yet `adjTrivial` contains a triangle while `adjTwisted` is
   triangle-free — proving **no graph isomorphism exists** between them!

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M02

/-! ## 1. `ℤ₂` Simplicial Cochain Complex on `K_4` (4 vertices, 6 edges, 4 triangles) -/

structure C0 where
  v0 : Bool
  v1 : Bool
  v2 : Bool
  v3 : Bool
deriving DecidableEq, Repr

structure C1 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool
deriving DecidableEq, Repr

structure C2 where
  t012 : Bool
  t013 : Bool
  t023 : Bool
  t123 : Bool
deriving DecidableEq, Repr

def b2n (b : Bool) : Nat := if b then 1 else 0

def C1.add (a b : C1) : C1 :=
  ⟨xor a.e01 b.e01, xor a.e02 b.e02, xor a.e03 b.e03,
   xor a.e12 b.e12, xor a.e13 b.e13, xor a.e23 b.e23⟩

def C1.weight (w : C1) : Nat :=
  b2n w.e01 + b2n w.e02 + b2n w.e03 + b2n w.e12 + b2n w.e13 + b2n w.e23

def C2.zero : C2 := ⟨false, false, false, false⟩

def C2.weight (t : C2) : Nat :=
  b2n t.t012 + b2n t.t013 + b2n t.t023 + b2n t.t123

/-- Coboundary operator `d₀ : C⁰(K_4) → C¹(K_4)`. -/
def d0 (f : C0) : C1 :=
  ⟨xor f.v0 f.v1, xor f.v0 f.v2, xor f.v0 f.v3,
   xor f.v1 f.v2, xor f.v1 f.v3, xor f.v2 f.v3⟩

/-- Coboundary operator `d₁ : C¹(K_4) → C²(K_4)` (holonomy around each triangle). -/
def d1 (w : C1) : C2 :=
  ⟨xor (xor w.e01 w.e12) w.e02,
   xor (xor w.e01 w.e13) w.e03,
   xor (xor w.e02 w.e23) w.e03,
   xor (xor w.e12 w.e23) w.e13⟩

/-- Exact complex identity `d₁ ∘ d₀ = 0` on `K_4`. -/
theorem d1_comp_d0_eq_zero (f : C0) : d1 (d0 f) = C2.zero := by
  cases f with | mk v0 v1 v2 v3 =>
    cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- Exactness `H¹(K_4, ℤ₂) = 0`: every cocycle is a coboundary. -/
theorem k4_exact_h1_zero (w : C1) :
    d1 w = C2.zero ↔ ∃ f : C0, w = d0 f := by
  constructor
  · intro h
    cases w with | mk e01 e02 e03 e12 e13 e23 =>
      refine ⟨⟨false, e01, e02, e03⟩, ?_⟩
      cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;>
        simp [d1, d0, C2.zero] at h ⊢
  · rintro ⟨f, rfl⟩
    exact d1_comp_d0_eq_zero f

/-! ## 2. Exact Sharp Coboundary Expansion Constant `h₁(K_4) = 2` -/

/-- All 16 elements of `C⁰(K_4, ℤ₂)` as an explicit list for exhaustive distance verification. -/
def allC0 : List C0 :=
  let bs := [false, true]
  bs.flatMap fun v0 => bs.flatMap fun v1 => bs.flatMap fun v2 => bs.map fun v3 => ⟨v0, v1, v2, v3⟩

def existsExactSharp (w : C1) : Bool :=
  allC0.any (fun f => 2 * (C1.add w (d0 f)).weight == (d1 w).weight)

def allLowerSharp (w : C1) : Bool :=
  allC0.all (fun f => (d1 w).weight ≤ 2 * (C1.add w (d0 f)).weight)

theorem k4_exact_sharp_check (w : C1) :
    existsExactSharp w = true ∧ allLowerSharp w = true := by
  cases w with | mk e01 e02 e03 e12 e13 e23 =>
    cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> decide

/-- **Sharp Quantitative Coboundary Expansion on `K_4`**:
    For EVERY 1-cochain `w ∈ C¹(K_4, ℤ₂)`,
    1. `(d₁ w).weight ≤ 2 * dist(w, d₀ f)` for every `f ∈ C⁰(K_4)`, AND
    2. There exists a gauge potential `f ∈ C⁰(K_4)` attaining exact equality `2 * (w + d₀ f).weight = (d₁ w).weight`.
    Thus `weight(d₁ w) = 2 · dist(w, Im d₀)` identically across all 64 cochains (sharp constant `2`). -/
theorem k4_exact_sharp_coboundary_expansion (w : C1) :
    (∃ f : C0, 2 * (C1.add w (d0 f)).weight = (d1 w).weight) ∧
    (∀ f : C0, (d1 w).weight ≤ 2 * (C1.add w (d0 f)).weight) := by
  have h := k4_exact_sharp_check w
  constructor
  · have h1 : existsExactSharp w = true := h.1
    simp only [existsExactSharp, List.any_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨f, _, hf⟩
    exact ⟨f, hf⟩
  · intro f
    have h2 : allLowerSharp w = true := h.2
    simp only [allLowerSharp, List.all_eq_true, decide_eq_true_eq] at h2
    have hmem : f ∈ allC0 := by
      cases f with | mk v0 v1 v2 v3 =>
        cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> decide
    exact h2 f hmem

/-- Every inconsistent 1-cochain (`w ∉ Im d₀`) triggers at least 2 inconsistent triangles on `K_4`. -/
theorem inconsistent_evidence_triggers_at_least_two_triangles (w : C1)
    (hInc : ¬ ∃ f : C0, w = d0 f) : (d1 w).weight ≥ 2 := by
  have hnz : d1 w ≠ C2.zero := by
    intro h0
    exact hInc ((k4_exact_h1_zero w).mp h0)
  cases w with | mk e01 e02 e03 e12 e13 e23 =>
    cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;>
      first | exact absurd rfl hnz | decide

/-! ## 3. Genuine 6-Vertex Graph 2-Lift Obstruction (`C_3 ⊔ C_3` vs `C_6`, 1-WL Equivalent Yet Non-Isomorphic) -/

/-- Trivial `ℤ₂` 2-lift of `K_3` on 6 vertices (`{0,1,2}` and `{3,4,5}`): disjoint union `C_3 ⊔ C_3`. -/
def adjTrivial (u v : Fin 6) : Bool :=
  let x := u.val
  let y := v.val
  ((x < 3 && y < 3) || (x ≥ 3 && y ≥ 3)) && (x != y)

/-- Twisted `ℤ₂` 2-lift of `K_3` on 6 vertices (single fiber-flip on edge `(2,0)`): the 6-cycle `C_6`
    with cycle order `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
def adjTwisted (u v : Fin 6) : Bool :=
  let x := u.val
  let y := v.val
  ((x + 1) % 6 == y) || ((y + 1) % 6 == x)

def allFin6 : List (Fin 6) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

def deg6 (adj : Fin 6 → Fin 6 → Bool) (u : Fin 6) : Nat :=
  (allFin6.filter (fun v => adj u v)).length

def hasTriangle6 (adj : Fin 6 → Fin 6 → Bool) : Prop :=
  ∃ a b c : Fin 6, adj a b = true ∧ adj b c = true ∧ adj c a = true

theorem trivial_lift_properties :
    (∀ u : Fin 6, adjTrivial u u = false) ∧
    (∀ u v : Fin 6, adjTrivial u v = adjTrivial v u) ∧
    (∀ u : Fin 6, deg6 adjTrivial u = 2) := by
  decide

theorem twisted_lift_properties :
    (∀ u : Fin 6, adjTwisted u u = false) ∧
    (∀ u v : Fin 6, adjTwisted u v = adjTwisted v u) ∧
    (∀ u : Fin 6, deg6 adjTwisted u = 2) := by
  decide

theorem trivial_lift_has_triangle : hasTriangle6 adjTrivial :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩

theorem twisted_lift_triangle_free : ¬ hasTriangle6 adjTwisted := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  revert a b c h1 h2 h3
  decide

/-- **Graph 2-Lift 1-WL Obstruction Theorem**:
    The trivial `ℤ₂`-lift (`C_3 ⊔ C_3`) and twisted `ℤ₂`-lift (`C_6`) of `K_3` are both simple,
    undirected, and strictly 2-regular at every vertex (so 1-WL color refinement assigns the identical
    constant color class to every vertex in both graphs), yet **no adjacency-preserving map**
    `σ : Fin 6 → Fin 6` can map `adjTrivial` into `adjTwisted` (hence they are non-isomorphic)! -/
theorem two_lift_regular_nonisomorphic :
    (∀ u : Fin 6, deg6 adjTrivial u = 2 ∧ deg6 adjTwisted u = 2) ∧
    ¬ ∃ σ : Fin 6 → Fin 6, ∀ u v : Fin 6, adjTrivial u v = true → adjTwisted (σ u) (σ v) = true := by
  constructor
  · intro u
    exact ⟨trivial_lift_properties.2.2 u, twisted_lift_properties.2.2 u⟩
  · rintro ⟨σ, hσ⟩
    rcases trivial_lift_has_triangle with ⟨a, b, c, hab, hbc, hca⟩
    exact twisted_lift_triangle_free ⟨σ a, σ b, σ c, hσ a b hab, hσ b c hbc, hσ c a hca⟩

end DAS.MathToolkit.M02
