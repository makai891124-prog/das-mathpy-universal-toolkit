/-!
# M15_OperatorAlgebrasFreeProb.lean

Unconditional zero-import Lean 4.36.0 formalization of **Operator Algebras (`*-Algebras`,
Faithful Tracial States, Commutator Trace Obstruction & Orthogonal Projection Splitting)**
(covering `mathpy` Discipline 12: Operator algebras — 19 families, 31 preprints).

1. `mat2c_star_algebra_laws`: Exact `*-algebra` involution axioms on `M_2(ComplexZ)`:
   `(A*)* = A`, `(A + B)* = A* + B*`, and anti-multiplicativity `(A * B)* = B* * A*`;
2. `tracial_state_faithful_positive`: Exact trace cyclicity `tr(A * B) = tr(B * A)` AND
   strict positivity & faithfulness of the Hilbert–Schmidt tracial form `tr(A* * A)`:
   `(tr(A* * A)).im = 0`, `(tr(A* * A)).re ≥ 0`, and `tr(A* * A) = 0 ↔ A = 0`!
3. `commutator_trace_obstruction`: Proves `tr([A, B]) = 0` identically for ALL `A, B ∈ M_2(ComplexZ)`,
   and therefore `[A, B] ≠ I` unconditionally (the finite-dimensional tracial obstruction separating
   finite / Type `II₁` factors from infinite-dimensional CCR/Weyl algebras);
4. `orthogonal_projection_pythagorean`: For ANY orthogonal projection `P ∈ M_2(ComplexZ)`
   (`P* = P ∧ P * P = P`), its complement `Q = I - P` is also an orthogonal projection with `P * Q = 0`,
   AND for EVERY vector `v ∈ Vec2C`, `‖v‖² = ‖P v‖² + ‖(I - P) v‖²`!

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M15

structure ComplexZ where
  re : Int
  im : Int
deriving DecidableEq, Repr

def ComplexZ.zero : ComplexZ := ⟨0, 0⟩
def ComplexZ.one  : ComplexZ := ⟨1, 0⟩
def ComplexZ.add (a b : ComplexZ) : ComplexZ := ⟨a.re + b.re, a.im + b.im⟩
def ComplexZ.sub (a b : ComplexZ) : ComplexZ := ⟨a.re - b.re, a.im - b.im⟩
def ComplexZ.conj (a : ComplexZ) : ComplexZ := ⟨a.re, -a.im⟩
def ComplexZ.mul (a b : ComplexZ) : ComplexZ :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def ComplexZ.normSq (a : ComplexZ) : Int := a.re * a.re + a.im * a.im

structure Mat2C where
  a11 : ComplexZ
  a12 : ComplexZ
  a21 : ComplexZ
  a22 : ComplexZ
deriving DecidableEq, Repr

def Mat2C.zero : Mat2C := ⟨ComplexZ.zero, ComplexZ.zero, ComplexZ.zero, ComplexZ.zero⟩
def Mat2C.one  : Mat2C := ⟨ComplexZ.one,  ComplexZ.zero, ComplexZ.zero, ComplexZ.one⟩

def Mat2C.add (A B : Mat2C) : Mat2C :=
  ⟨ComplexZ.add A.a11 B.a11, ComplexZ.add A.a12 B.a12,
   ComplexZ.add A.a21 B.a21, ComplexZ.add A.a22 B.a22⟩

def Mat2C.sub (A B : Mat2C) : Mat2C :=
  ⟨ComplexZ.sub A.a11 B.a11, ComplexZ.sub A.a12 B.a12,
   ComplexZ.sub A.a21 B.a21, ComplexZ.sub A.a22 B.a22⟩

def Mat2C.mul (A B : Mat2C) : Mat2C :=
  ⟨ ComplexZ.add (ComplexZ.mul A.a11 B.a11) (ComplexZ.mul A.a12 B.a21),
    ComplexZ.add (ComplexZ.mul A.a11 B.a12) (ComplexZ.mul A.a12 B.a22),
    ComplexZ.add (ComplexZ.mul A.a21 B.a11) (ComplexZ.mul A.a22 B.a21),
    ComplexZ.add (ComplexZ.mul A.a21 B.a12) (ComplexZ.mul A.a22 B.a22) ⟩

/-- Conjugate-transpose (adjoint involution) `A*`. -/
def Mat2C.star (A : Mat2C) : Mat2C :=
  ⟨ComplexZ.conj A.a11, ComplexZ.conj A.a21,
   ComplexZ.conj A.a12, ComplexZ.conj A.a22⟩

def Mat2C.tr (A : Mat2C) : ComplexZ := ComplexZ.add A.a11 A.a22
def Mat2C.comm (A B : Mat2C) : Mat2C := Mat2C.sub (Mat2C.mul A B) (Mat2C.mul B A)

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -t := by omega
    have h2 : 0 ≤ (-t) * (-t) := Int.mul_nonneg hn hn
    have h3 : (-t) * (-t) = t * t := by grind
    omega

/-- **Exact Matrix `*-Algebra` Involution Laws on `M_2(ComplexZ)`**:
    `(A*)* = A`, `(A + B)* = A* + B*`, and `(A * B)* = B* * A*`. -/
theorem mat2c_star_algebra_laws (A B : Mat2C) :
    A.star.star = A ∧
    (Mat2C.add A B).star = Mat2C.add A.star B.star ∧
    (Mat2C.mul A B).star = Mat2C.mul B.star A.star := by
  rcases A with ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩
  rcases B with ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩,⟨c4,d4⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mat2C.star, ComplexZ.conj, Mat2C.mk.injEq, ComplexZ.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · simp only [Mat2C.star, Mat2C.add, ComplexZ.conj, ComplexZ.add, Mat2C.mk.injEq, ComplexZ.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · simp only [Mat2C.star, Mat2C.mul, ComplexZ.conj, ComplexZ.mul, ComplexZ.add, Mat2C.mk.injEq, ComplexZ.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- **Exact Tracial Cyclicity, Positivity & Faithfulness on `M_2(ComplexZ)`**:
    1. `tr(A * B) = tr(B * A)`;
    2. `tr(A* * A)` is strictly real (`im = 0`) and nonnegative (`re ≥ 0`);
    3. Faithfulness: `tr(A* * A) = 0 ↔ A = 0`. -/
theorem tracial_state_faithful_positive (A B : Mat2C) :
    Mat2C.tr (Mat2C.mul A B) = Mat2C.tr (Mat2C.mul B A) ∧
    (Mat2C.tr (Mat2C.mul A.star A)).im = 0 ∧
    0 ≤ (Mat2C.tr (Mat2C.mul A.star A)).re ∧
    (Mat2C.tr (Mat2C.mul A.star A) = ComplexZ.zero ↔ A = Mat2C.zero) := by
  rcases A with ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩
  rcases B with ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩,⟨c4,d4⟩⟩
  have hCyc : Mat2C.tr (Mat2C.mul ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩ ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩,⟨c4,d4⟩⟩) =
              Mat2C.tr (Mat2C.mul ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩,⟨c4,d4⟩⟩ ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩) := by
    simp only [Mat2C.tr, Mat2C.mul, ComplexZ.add, ComplexZ.mul, ComplexZ.mk.injEq]
    constructor <;> grind
  have hIm : (Mat2C.tr (Mat2C.mul (Mat2C.star ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩) ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩)).im = 0 := by
    simp only [Mat2C.tr, Mat2C.mul, Mat2C.star, ComplexZ.add, ComplexZ.mul, ComplexZ.conj]; grind
  have hReEq : (Mat2C.tr (Mat2C.mul (Mat2C.star ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩) ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩)).re =
      a1*a1 + b1*b1 + a2*a2 + b2*b2 + a3*a3 + b3*b3 + a4*a4 + b4*b4 := by
    simp only [Mat2C.tr, Mat2C.mul, Mat2C.star, ComplexZ.add, ComplexZ.mul, ComplexZ.conj]; grind
  have h1 := int_sq_nonneg a1; have h2 := int_sq_nonneg b1
  have h3 := int_sq_nonneg a2; have h4 := int_sq_nonneg b2
  have h5 := int_sq_nonneg a3; have h6 := int_sq_nonneg b3
  have h7 := int_sq_nonneg a4; have h8 := int_sq_nonneg b4
  have hRePos : 0 ≤ (Mat2C.tr (Mat2C.mul (Mat2C.star ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩) ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩)).re := by
    omega
  refine ⟨hCyc, hIm, hRePos, ?_⟩
  constructor
  · intro hZero
    have hRe0 : (Mat2C.tr (Mat2C.mul (Mat2C.star ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩) ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩)).re = 0 :=
      congrArg ComplexZ.re hZero
    have sq0 : ∀ t : Int, t * t = 0 → t = 0 := fun t ht => by
      rcases Int.mul_eq_zero.mp ht with h | h <;> exact h
    have ha1 := sq0 a1 (by omega); have hb1 := sq0 b1 (by omega)
    have ha2 := sq0 a2 (by omega); have hb2 := sq0 b2 (by omega)
    have ha3 := sq0 a3 (by omega); have hb3 := sq0 b3 (by omega)
    have ha4 := sq0 a4 (by omega); have hb4 := sq0 b4 (by omega)
    subst ha1; subst hb1; subst ha2; subst hb2; subst ha3; subst hb3; subst ha4; subst hb4
    rfl
  · intro hA
    rw [hA]
    decide

/-- **Finite-Dimensional Commutator Trace Obstruction (`[A, B] ≠ I`)**:
    For ALL `A, B ∈ M_2(ComplexZ)`, `tr([A, B]) = 0`, whereas `tr(I) = 2 ≠ 0`, so `[A, B] ≠ I`. -/
theorem commutator_trace_obstruction (A B : Mat2C) :
    Mat2C.tr (Mat2C.comm A B) = ComplexZ.zero ∧ Mat2C.comm A B ≠ Mat2C.one := by
  have hTr0 : Mat2C.tr (Mat2C.comm A B) = ComplexZ.zero := by
    rcases A with ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩
    rcases B with ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩,⟨c4,d4⟩⟩
    simp only [Mat2C.tr, Mat2C.comm, Mat2C.sub, Mat2C.mul, ComplexZ.add, ComplexZ.sub, ComplexZ.mul, ComplexZ.zero, ComplexZ.mk.injEq]
    constructor <;> grind
  refine ⟨hTr0, ?_⟩
  intro hEq
  rw [hEq] at hTr0
  have hRe : (Mat2C.tr Mat2C.one).re = 0 := congrArg ComplexZ.re hTr0
  simp [Mat2C.tr, Mat2C.one, ComplexZ.add, ComplexZ.one] at hRe

structure Vec2C where
  u : ComplexZ
  w : ComplexZ
deriving DecidableEq, Repr

def Vec2C.normSq (v : Vec2C) : Int := v.u.normSq + v.w.normSq

def Mat2C.applyVec (A : Mat2C) (v : Vec2C) : Vec2C :=
  ⟨ ComplexZ.add (ComplexZ.mul A.a11 v.u) (ComplexZ.mul A.a12 v.w),
    ComplexZ.add (ComplexZ.mul A.a21 v.u) (ComplexZ.mul A.a22 v.w) ⟩

/-- **Orthogonal Projection Complement & Pythagorean Decomposition Theorem**:
    If `P ∈ M_2(ComplexZ)` is an orthogonal projection (`P* = P` and `P * P = P`), then `Q = I - P`
    satisfies `Q* = Q`, `Q * Q = Q`, `P * Q = 0`, AND for EVERY complex vector `v ∈ Vec2C`,
    `‖v‖² = ‖P v‖² + ‖(I - P) v‖²`. -/
theorem orthogonal_projection_pythagorean (P : Mat2C)
    (hSelfAdj : P.star = P) (hIdem : Mat2C.mul P P = P) (v : Vec2C) :
    let Q := Mat2C.sub Mat2C.one P
    Q.star = Q ∧ Mat2C.mul Q Q = Q ∧ Mat2C.mul P Q = Mat2C.zero ∧
    v.normSq = (P.applyVec v).normSq + (Q.applyVec v).normSq := by
  rcases P with ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩⟩
  rcases v with ⟨⟨x1,y1⟩,⟨x2,y2⟩⟩
  simp only [Mat2C.star, ComplexZ.conj, Mat2C.mk.injEq, ComplexZ.mk.injEq] at hSelfAdj
  simp only [Mat2C.mul, ComplexZ.add, ComplexZ.mul, Mat2C.mk.injEq, ComplexZ.mk.injEq] at hIdem
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Mat2C.star, Mat2C.sub, Mat2C.one, ComplexZ.conj, ComplexZ.sub, ComplexZ.one, ComplexZ.zero, Mat2C.mk.injEq, ComplexZ.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · simp only [Mat2C.mul, Mat2C.sub, Mat2C.one, ComplexZ.add, ComplexZ.sub, ComplexZ.mul, ComplexZ.one, ComplexZ.zero, Mat2C.mk.injEq, ComplexZ.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · simp only [Mat2C.mul, Mat2C.sub, Mat2C.one, Mat2C.zero, ComplexZ.add, ComplexZ.sub, ComplexZ.mul, ComplexZ.one, ComplexZ.zero, Mat2C.mk.injEq, ComplexZ.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · simp only [Vec2C.normSq, Mat2C.applyVec, Mat2C.sub, Mat2C.one, ComplexZ.normSq, ComplexZ.add, ComplexZ.sub, ComplexZ.mul, ComplexZ.one, ComplexZ.zero]
    grind

end DAS.MathToolkit.M15
