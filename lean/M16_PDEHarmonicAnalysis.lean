/-!
# M16_PDEHarmonicAnalysis.lean

Unconditional zero-import Lean 4.36.0 formalization of **Partial Differential Equations,
Graph Laplacian Variational Calculus & Discrete Complex Harmonic Analysis**
(covering `mathpy` Disciplines 13 & 15: Partial differential equations + Real & complex analysis —
32 families, 56 preprints).

1. `graph_laplacian_greens_first_identity`: Exact arbitrary-dimension **Green's First Identity**
   (discrete summation by parts) for ANY symmetric weight matrix `W : Fin n → Fin n → Int`:
   `2 · ⟨u, L v⟩ = ∑_i ∑_j W_{ij} (u_i - u_j)(v_i - v_j)` — unconditionally implying exact
   **self-adjointness** `⟨u, L v⟩ = ⟨L u, v⟩` AND **Dirichlet energy non-negativity** `2 · ⟨u, L u⟩ ≥ 0`
   whenever `W_{ij} ≥ 0`;
2. `graph_laplacian_mass_conservation`: Exact **discrete divergence theorem / heat mass conservation**
   `∑_i (L u)_i = 0` for EVERY symmetric graph Laplacian `L` and EVERY state `u : Fin n → Int`;
3. `discrete_harmonic_maximum_principle`: Exact **strong discrete maximum principle** on the 2D
   5-point Laplacian stencil `4 u₀ = u_N + u_S + u_E + u_W`: if `u₀` is a local maximum `≥` all 4
   neighbors, then `u₀` equals ALL 4 neighbors identically;
4. `discrete_cauchy_riemann_implies_harmonic`: Exact **Ferrand–Duffin–Smirnov dual-grid discrete
   Cauchy–Riemann ⇒ harmonicity theorem**: any discrete holomorphic pair `(u, v : Int → Int → Int)`
   obeying `u(x+1,y) - u(x,y) = v(x,y) - v(x,y-1)` and `u(x,y+1) - u(x,y) = -(v(x,y) - v(x-1,y))`
   satisfies BOTH `Δ_5 u(x, y) = 0` AND `Δ_5 v(x, y) = 0` everywhere on `ℤ²`!

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M16

/-! ## 1. Arbitrary-Dimension Graph Laplacian Green's First Identity & Mass Conservation -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum]; exact finSum_zero.symm
  | succ k ih => simp only [finSum]; rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -t := by omega
    have h2 : 0 ≤ (-t) * (-t) := Int.mul_nonneg hn hn
    have h3 : (-t) * (-t) = t * t := by grind
    omega

/-- Combinatorial / weighted graph Laplacian `(L u)_i = ∑_j W_{ij} (u_i - u_j)`. -/
def graphLap {n : Nat} (W : Fin n → Fin n → Int) (u : Fin n → Int) (i : Fin n) : Int :=
  finSum (fun j => W i j * (u i - u j))

def dot {n : Nat} (u v : Fin n → Int) : Int :=
  finSum (fun i => u i * v i)

/-- **Arbitrary-Dimension Green's First Identity, Self-Adjointness & Dirichlet Energy Positivity**:
    For ANY symmetric weight matrix `W` (`W i j = W j i`):
    1. `2 · ⟨u, L v⟩ = ∑_i ∑_j W_{ij} (u_i - u_j)(v_i - v_j)`;
    2. Self-adjointness: `⟨u, L v⟩ = ⟨L u, v⟩`;
    3. If `W i j ≥ 0` everywhere, Dirichlet energy is nonnegative: `0 ≤ ⟨u, L u⟩`. -/
theorem graph_laplacian_greens_first_identity {n : Nat} (W : Fin n → Fin n → Int)
    (hSym : ∀ i j, W i j = W j i) (u v : Fin n → Int) :
    2 * dot u (graphLap W v) = finSum (fun i => finSum (fun j => W i j * (u i - u j) * (v i - v j))) ∧
    dot u (graphLap W v) = dot (graphLap W u) v ∧
    ((∀ i j, 0 ≤ W i j) → 0 ≤ dot u (graphLap W u)) := by
  have hGreen : ∀ a b : Fin n → Int,
      2 * dot a (graphLap W b) = finSum (fun i => finSum (fun j => W i j * (a i - a j) * (b i - b j))) := by
    intro a b
    unfold dot graphLap
    have h1 : finSum (fun i => a i * finSum (fun j => W i j * (b i - b j))) =
              finSum (fun i => finSum (fun j => a i * (W i j * (b i - b j)))) := by
      apply finSum_congr; intro i; exact (finSum_mul_left _ _).symm
    have h2 : finSum (fun i => finSum (fun j => a i * (W i j * (b i - b j)))) =
              finSum (fun i => finSum (fun j => -(a j * (W i j * (b i - b j))))) := by
      rw [finSum_swap]
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      rw [hSym j i]
      grind
    rw [h1]
    have hSum : 2 * finSum (fun i => finSum (fun j => a i * (W i j * (b i - b j)))) =
                finSum (fun i => finSum (fun j => a i * (W i j * (b i - b j)))) +
                finSum (fun i => finSum (fun j => -(a j * (W i j * (b i - b j))))) := by
      rw [← h2]; omega
    rw [hSum, ← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_add]
    apply finSum_congr; intro j
    grind
  have hGuv := hGreen u v
  have hGvu := hGreen v u
  have hSymForm : finSum (fun i => finSum (fun j => W i j * (u i - u j) * (v i - v j))) =
                  finSum (fun i => finSum (fun j => W i j * (v i - v j) * (u i - u j))) := by
    apply finSum_congr; intro i; apply finSum_congr; intro j; grind
  have hDotComm : dot (graphLap W u) v = dot v (graphLap W u) := by
    unfold dot; apply finSum_congr; intro i; exact Int.mul_comm _ _
  have hSelfAdj : dot u (graphLap W v) = dot (graphLap W u) v := by
    rw [hDotComm]; omega
  refine ⟨hGuv, hSelfAdj, ?_⟩
  intro hNonneg
  have hGuu := hGreen u u
  have hPos : 0 ≤ finSum (fun i => finSum (fun j => W i j * (u i - u j) * (u i - u j))) := by
    apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    have hSq := int_sq_nonneg (u i - u j)
    have hProd := Int.mul_nonneg (hNonneg i j) hSq
    have hEq : W i j * (u i - u j) * (u i - u j) = W i j * ((u i - u j) * (u i - u j)) := by grind
    omega
  omega

/-- **Exact Discrete Divergence Theorem / Heat Mass Conservation**:
    For ANY symmetric weight matrix `W` and ANY field `u : Fin n → Int`, `∑_i (L u)_i = 0`. -/
theorem graph_laplacian_mass_conservation {n : Nat} (W : Fin n → Fin n → Int)
    (hSym : ∀ i j, W i j = W j i) (u : Fin n → Int) :
    finSum (graphLap W u) = 0 := by
  unfold graphLap
  have hFlip : finSum (fun i => finSum (fun j => W i j * (u i - u j))) =
               finSum (fun i => finSum (fun j => -(W i j * (u i - u j)))) := by
    rw [finSum_swap]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    rw [hSym j i]
    grind
  have hZero : finSum (fun i => finSum (fun j => W i j * (u i - u j))) +
               finSum (fun i => finSum (fun j => -(W i j * (u i - u j)))) = 0 := by
    rw [← finSum_add]
    have hZ : finSum (fun i => finSum (fun j => W i j * (u i - u j)) +
                               finSum (fun j => -(W i j * (u i - u j)))) =
              finSum (fun _ : Fin n => (0 : Int)) := by
      apply finSum_congr; intro i
      rw [← finSum_add]
      have hInner : finSum (fun j => W i j * (u i - u j) + -(W i j * (u i - u j))) =
                    finSum (fun _ : Fin n => (0 : Int)) := by
        apply finSum_congr; intro j; omega
      rw [hInner, finSum_zero]
    rw [hZ, finSum_zero]
  omega

/-! ## 2. Strong Discrete Maximum Principle & Dual-Grid Cauchy–Riemann ⇒ Harmonicity -/

/-- **Strong Discrete Maximum Principle on the 2D 5-Point Stencil**:
    If `4 u₀ = u_N + u_S + u_E + u_W` and `u₀` is at least as large as all 4 neighbors,
    then `u₀` equals ALL 4 neighbors identically. -/
theorem discrete_harmonic_maximum_principle (u0 uN uS uE uW : Int)
    (hHarm : 4 * u0 = uN + uS + uE + uW)
    (hN : uN ≤ u0) (hS : uS ≤ u0) (hE : uE ≤ u0) (hW : uW ≤ u0) :
    uN = u0 ∧ uS = u0 ∧ uE = u0 ∧ uW = u0 := by
  omega

/-- Exact 2D 5-point discrete Laplacian `Δ_5 f(x, y)`. -/
def lap5 (f : Int → Int → Int) (x y : Int) : Int :=
  f (x + 1) y + f (x - 1) y + f x (y + 1) + f x (y - 1) - 4 * f x y

/-- **Exact Ferrand–Duffin–Smirnov Dual-Grid Discrete Cauchy–Riemann ⇒ Harmonicity Theorem**:
    If `(u, v)` on `ℤ²` satisfies the exact dual-grid Cauchy–Riemann equations everywhere:
    `u(x+1, y) - u(x, y) = v(x, y) - v(x, y-1)` and `u(x, y+1) - u(x, y) = -(v(x, y) - v(x-1, y))`,
    then BOTH `u` and `v` are identically discrete harmonic (`Δ_5 u(x, y) = 0` and `Δ_5 v(x, y) = 0`)! -/
theorem discrete_cauchy_riemann_implies_harmonic (u v : Int → Int → Int)
    (hCR1 : ∀ x y, u (x + 1) y - u x y = v x y - v x (y - 1))
    (hCR2 : ∀ x y, u x (y + 1) - u x y = -(v x y - v (x - 1) y))
    (x y : Int) :
    lap5 u x y = 0 ∧ lap5 v x y = 0 := by
  constructor
  · unfold lap5
    have e1 := hCR1 x y
    have e2 := hCR1 (x - 1) y
    have e3 := hCR2 x y
    have e4 := hCR2 x (y - 1)
    have hxm : (x - 1) + 1 = x := by omega
    have hym : (y - 1) + 1 = y := by omega
    rw [hxm] at e2
    rw [hym] at e4
    omega
  · unfold lap5
    have e1 := hCR2 (x + 1) y
    have e2 := hCR2 x y
    have e3 := hCR1 x (y + 1)
    have e4 := hCR1 x y
    have hxp : (x + 1) - 1 = x := by omega
    have hyp : (y + 1) - 1 = y := by omega
    rw [hxp] at e1
    rw [hyp] at e3
    omega

end DAS.MathToolkit.M16
