/-!
# M04_ConvexDualityPolytope.lean

Unconditional zero-import Lean 4.36.0 formalization of **Arbitrary-Dimension Linear Programming
Weak Duality, Farkas Infeasibility Refutation & Primal-Dual Zero-Gap Optimality Certificates** over `ℤ`.

Cross-validated synthesis of `mathpy` Families 095, 102, 104, 380 and DAS optimization/planning:
1. `dot_matVec_eq_dot_matTVec`: Exact finite-dimensional bilinear adjoint identity `⟨y, A x⟩ = ⟨Aᵀ y, x⟩`
   for ALL `m, n : Nat` over `ℤ`;
2. `lp_weak_duality`: Arbitrary-dimension LP weak duality (`A x ≤ b, x ≥ 0, Aᵀ y ≥ c, y ≥ 0 → cᵀ x ≤ bᵀ y`);
3. `farkas_certificate_refutes_feasibility`: Exact soundness of Farkas infeasibility certificates over `ℤ`
   (`y ≥ 0, Aᵀ y ≥ 0, bᵀ y < 0 → ¬ ∃ x ≥ 0, A x ≤ b`);
4. `primal_dual_zero_gap_optimal`: Exact primal-dual zero-gap optimality certificate: any feasible primal `x*`
   matching a feasible dual `y*` with `cᵀ x* = bᵀ y*` attains the global maximum `cᵀ x ≤ cᵀ x*` over all
   feasible `x` (note: primal feasibility of `x*` is included explicitly in the hypothesis so optimality is
   self-contained).

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M04

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_le_finSum {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

def dot {n : Nat} (u v : Fin n → Int) : Int :=
  finSum (fun i => u i * v i)

def matVec {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) (i : Fin m) : Int :=
  finSum (fun j => A i j * x j)

def matTVec {m n : Nat} (A : Fin m → Fin n → Int) (y : Fin m → Int) (j : Fin n) : Int :=
  finSum (fun i => A i j * y i)

/-- Exact finite-dimensional bilinear adjoint identity `⟨y, A x⟩ = ⟨Aᵀ y, x⟩`. -/
theorem dot_matVec_eq_dot_matTVec {m n : Nat} (A : Fin m → Fin n → Int)
    (x : Fin n → Int) (y : Fin m → Int) :
    dot y (matVec A x) = dot (matTVec A y) x := by
  unfold dot matVec matTVec
  calc finSum (fun i => y i * finSum (fun j => A i j * x j))
      = finSum (fun i => finSum (fun j => y i * (A i j * x j))) := by
          apply finSum_congr; intro i; exact (finSum_mul_left (y i) (fun j => A i j * x j)).symm
    _ = finSum (fun j => finSum (fun i => y i * (A i j * x j))) := finSum_swap _
    _ = finSum (fun j => finSum (fun i => (A i j * y i) * x j)) := by
          apply finSum_congr; intro j; apply finSum_congr; intro i; grind
    _ = finSum (fun j => finSum (fun i => A i j * y i) * x j) := by
          apply finSum_congr; intro j; exact finSum_mul_right (fun i => A i j * y i) (x j)

theorem dot_le_of_nonneg_left {n : Nat} (u v w : Fin n → Int)
    (hu : ∀ i, 0 ≤ u i) (hvw : ∀ i, v i ≤ w i) : dot u v ≤ dot u w := by
  unfold dot
  apply finSum_le_finSum
  intro i
  have h1 : 0 ≤ u i * (w i - v i) := Int.mul_nonneg (hu i) (by have := hvw i; omega)
  have h2 : u i * (w i - v i) = u i * w i - u i * v i := Int.mul_sub (u i) (w i) (v i)
  omega

theorem dot_le_of_nonneg_right {n : Nat} (u v w : Fin n → Int)
    (hw : ∀ i, 0 ≤ w i) (huv : ∀ i, u i ≤ v i) : dot u w ≤ dot v w := by
  unfold dot
  apply finSum_le_finSum
  intro i
  have h1 : 0 ≤ (v i - u i) * w i := Int.mul_nonneg (by have := huv i; omega) (hw i)
  have h2 : (v i - u i) * w i = v i * w i - u i * w i := Int.sub_mul (v i) (u i) (w i)
  omega

/-- **Arbitrary-Dimension LP Weak Duality Theorem**:
    For primal `max cᵀ x` s.t. `A x ≤ b, x ≥ 0` and dual `min bᵀ y` s.t. `Aᵀ y ≥ c, y ≥ 0`,
    EVERY feasible pair `(x, y)` satisfies `cᵀ x ≤ bᵀ y`. -/
theorem lp_weak_duality {m n : Nat} (A : Fin m → Fin n → Int)
    (b : Fin m → Int) (c : Fin n → Int) (x : Fin n → Int) (y : Fin m → Int)
    (hx0 : ∀ j, 0 ≤ x j) (hAx : ∀ i, matVec A x i ≤ b i)
    (hy0 : ∀ i, 0 ≤ y i) (hATy : ∀ j, c j ≤ matTVec A y j) :
    dot c x ≤ dot b y := by
  have h1 : dot c x ≤ dot (matTVec A y) x := dot_le_of_nonneg_right c (matTVec A y) x hx0 hATy
  have h2 : dot (matTVec A y) x = dot y (matVec A x) := (dot_matVec_eq_dot_matTVec A x y).symm
  have h3 : dot y (matVec A x) ≤ dot y b := dot_le_of_nonneg_left y (matVec A x) b hy0 hAx
  have h4 : dot y b = dot b y := by
    unfold dot; apply finSum_congr; intro i; exact Int.mul_comm (y i) (b i)
  omega

theorem dot_zero_left {n : Nat} (x : Fin n → Int) : dot (fun _ => 0) x = 0 := by
  unfold dot
  have h : finSum (fun i : Fin n => (0 : Int) * x i) = finSum (fun _ : Fin n => (0 : Int)) := by
    apply finSum_congr; intro i; exact Int.zero_mul (x i)
  rw [h, finSum_zero]

/-- **Exact Farkas Infeasibility Refutation Soundness** (over `ℤ`):
    Any witness `y ≥ 0` with `Aᵀ y ≥ 0` and `bᵀ y < 0` unconditionally refutes the existence
    of any integer solution `x ≥ 0, A x ≤ b`. -/
theorem farkas_certificate_refutes_feasibility {m n : Nat} (A : Fin m → Fin n → Int)
    (b : Fin m → Int) (y : Fin m → Int)
    (hy0 : ∀ i, 0 ≤ y i) (hATy : ∀ j, 0 ≤ matTVec A y j) (hby : dot b y < 0) :
    ¬ ∃ x : Fin n → Int, (∀ j, 0 ≤ x j) ∧ (∀ i, matVec A x i ≤ b i) := by
  rintro ⟨x, hx0, hAx⟩
  have hw := lp_weak_duality A b (fun _ => 0) x y hx0 hAx hy0 hATy
  rw [dot_zero_left] at hw
  omega

/-- **Exact Primal-Dual Zero-Gap Global Optimality Theorem**:
    If `x*` is primal feasible, `y*` is dual feasible, and `cᵀ x* = bᵀ y*`, then `x*` is
    globally optimal: every primal feasible `x` satisfies `cᵀ x ≤ cᵀ x*`. -/
theorem primal_dual_zero_gap_optimal {m n : Nat} (A : Fin m → Fin n → Int)
    (b : Fin m → Int) (c : Fin n → Int) (xStar : Fin n → Int) (yStar : Fin m → Int)
    (_hxStar0 : ∀ j, 0 ≤ xStar j) (_hAxStar : ∀ i, matVec A xStar i ≤ b i)
    (hy0 : ∀ i, 0 ≤ yStar i) (hATy : ∀ j, c j ≤ matTVec A yStar j)
    (hZeroGap : dot c xStar = dot b yStar) :
    ∀ x : Fin n → Int, (∀ j, 0 ≤ x j) → (∀ i, matVec A x i ≤ b i) → dot c x ≤ dot c xStar := by
  intro x hx0 hAx
  have hw := lp_weak_duality A b c x yStar hx0 hAx hy0 hATy
  omega

end DAS.MathToolkit.M04
