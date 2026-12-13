/-!
# M09_AlgebraHomologicalRings.lean

Unconditional zero-import Lean 4.36.0 formalization of **Core Algebra, Lie Algebras,
Matrix Invariants & Module Homomorphism Kernel Exactness** (covering `mathpy` Discipline 01:
Algebra — 18 families, 29 preprints).

1. `lie_jacobi_mat2`: Exact Lie-algebra antisymmetry `[A, A] = 0`, skew-symmetry `[A, B] = -[B, A]`,
   and the 12-variable **Jacobi identity** `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0` on `M_2(ℤ)`;
2. `cayley_hamilton_mat2`: Exact universal **Cayley–Hamilton theorem** `A² - tr(A)·A + det(A)·I = 0`
   for EVERY `A ∈ M_2(ℤ)`;
3. `det_mul_mat2`: Exact **determinant multiplicativity** `det(A * B) = det(A) * det(B)` on `M_2(ℤ)`
   (yielding the multiplicative monoid homomorphism `det : M_2(ℤ) → ℤ`);
4. `linear_kernel_submodule`: For ANY finite-dimensional `ℤ`-linear map `T : (Fin n → Int) → (Fin m → Int)`
   represented by a matrix `A : Fin m → Fin n → Int`, its kernel `ker(A)` contains `0`, is closed under
   addition and scalar multiplication, and `A` is injective IF AND ONLY IF `ker(A) = {0}`!

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M09

/-! ## 1. 2×2 Matrix Ring, Lie Bracket, Trace, Determinant & Cayley–Hamilton -/

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq, Repr

def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩
def Mat2.one  : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.add (A B : Mat2) : Mat2 :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

def Mat2.sub (A B : Mat2) : Mat2 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

def Mat2.neg (A : Mat2) : Mat2 :=
  ⟨-A.a11, -A.a12, -A.a21, -A.a22⟩

def Mat2.smul (c : Int) (A : Mat2) : Mat2 :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨ A.a11 * B.a11 + A.a12 * B.a21,
    A.a11 * B.a12 + A.a12 * B.a22,
    A.a21 * B.a11 + A.a22 * B.a21,
    A.a21 * B.a12 + A.a22 * B.a22 ⟩

def Mat2.comm (A B : Mat2) : Mat2 := Mat2.sub (Mat2.mul A B) (Mat2.mul B A)
def Mat2.tr (A : Mat2) : Int := A.a11 + A.a22
def Mat2.det (A : Mat2) : Int := A.a11 * A.a22 - A.a12 * A.a21

/-- **Exact Lie Algebra Laws & Jacobi Identity on `gl_2(ℤ)`**:
    `[A, A] = 0`, `[A, B] = -[B, A]`, and `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`. -/
theorem lie_jacobi_mat2 (A B C : Mat2) :
    Mat2.comm A A = Mat2.zero ∧
    Mat2.comm A B = Mat2.neg (Mat2.comm B A) ∧
    Mat2.add (Mat2.add (Mat2.comm A (Mat2.comm B C)) (Mat2.comm B (Mat2.comm C A)))
             (Mat2.comm C (Mat2.comm A B)) = Mat2.zero := by
  cases A; cases B; cases C
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mat2.comm, Mat2.mul, Mat2.sub, Mat2.zero, Mat2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [Mat2.comm, Mat2.mul, Mat2.sub, Mat2.neg, Mat2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [Mat2.comm, Mat2.mul, Mat2.sub, Mat2.add, Mat2.zero, Mat2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Exact Universal Cayley–Hamilton Theorem on `M_2(ℤ)`**:
    Every 2×2 integer matrix annihilates its own characteristic polynomial:
    `A² - tr(A)·A + det(A)·I = 0`. -/
theorem cayley_hamilton_mat2 (A : Mat2) :
    Mat2.add (Mat2.sub (Mat2.mul A A) (Mat2.smul A.tr A)) (Mat2.smul A.det Mat2.one) = Mat2.zero := by
  cases A
  simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.tr, Mat2.det, Mat2.one, Mat2.zero, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Exact Multiplicativity of the Determinant Homomorphism**:
    `det(A * B) = det(A) * det(B)` for all `A, B ∈ M_2(ℤ)`. -/
theorem det_mul_mat2 (A B : Mat2) :
    Mat2.det (Mat2.mul A B) = Mat2.det A * Mat2.det B := by
  cases A; cases B
  simp only [Mat2.det, Mat2.mul]
  grind

/-! ## 2. Arbitrary-Dimension `ℤ`-Module Homomorphism Kernel & Injectivity Criterion -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; omega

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

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

def matVec {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) (i : Fin m) : Int :=
  finSum (fun j => A i j * x j)

def inKernel {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) : Prop :=
  ∀ i : Fin m, matVec A x i = 0

/-- **Arbitrary-Dimension `ℤ`-Module Kernel Submodule & Exact Injectivity Characterization**:
    For ANY matrix `A : ℤ^{m × n}`, `ker(A)` is a `ℤ`-submodule (`0 ∈ ker A`, closed under addition and
    scalar multiplication), AND `matVec A` is injective IF AND ONLY IF `ker(A) = {0}`! -/
theorem linear_kernel_submodule {m n : Nat} (A : Fin m → Fin n → Int) :
    inKernel A (fun _ => 0) ∧
    (∀ x y, inKernel A x → inKernel A y → inKernel A (fun j => x j + y j)) ∧
    (∀ c x, inKernel A x → inKernel A (fun j => c * x j)) ∧
    ((∀ x y, (∀ i, matVec A x i = matVec A y i) → (∀ j, x j = y j)) ↔
     (∀ x, inKernel A x → ∀ j, x j = 0)) := by
  have hZero : inKernel A (fun _ => 0) := by
    intro i; unfold matVec
    have h : finSum (fun j => A i j * (0 : Int)) = finSum (fun _ : Fin n => (0 : Int)) := by
      apply finSum_congr; intro j; exact Int.mul_zero _
    rw [h, finSum_zero]
  have hAdd : ∀ x y, inKernel A x → inKernel A y → inKernel A (fun j => x j + y j) := by
    intro x y hx hy i; unfold matVec
    have h : finSum (fun j => A i j * (x j + y j)) =
             finSum (fun j => A i j * x j + A i j * y j) := by
      apply finSum_congr; intro j; exact Int.mul_add _ _ _
    rw [h, finSum_add]
    have hx' := hx i; have hy' := hy i; unfold matVec at hx' hy'; omega
  have hSmul : ∀ c x, inKernel A x → inKernel A (fun j => c * x j) := by
    intro c x hx i; unfold matVec
    have h : finSum (fun j => A i j * (c * x j)) = finSum (fun j => (A i j * x j) * c) := by
      apply finSum_congr; intro j; grind
    rw [h, finSum_mul_right]
    have hx' := hx i; unfold matVec at hx'; rw [hx']; simp
  refine ⟨hZero, hAdd, hSmul, ?_⟩
  constructor
  · intro hInj x hx
    exact hInj x (fun _ => 0) (fun i => by rw [hx i, hZero i])
  · intro hTriv x y hEq j
    have hDiff : inKernel A (fun k => x k - y k) := by
      intro i; unfold matVec
      have h : finSum (fun k => A i k * (x k - y k)) =
               finSum (fun k => A i k * x k - A i k * y k) := by
        apply finSum_congr; intro k; exact Int.mul_sub _ _ _
      rw [h, finSum_sub]
      have hi := hEq i; unfold matVec at hi; omega
    have hz := hTriv (fun k => x k - y k) hDiff j
    omega

end DAS.MathToolkit.M09
