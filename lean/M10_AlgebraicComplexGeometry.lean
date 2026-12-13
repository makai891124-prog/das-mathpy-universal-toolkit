/-!
# M10_AlgebraicComplexGeometry.lean

Unconditional zero-import Lean 4.36.0 formalization of **Algebraic & Projective Geometry:
Grassmannian `Gr(2,4)` Plücker Quadric, Projective Homogeneous Invariance, Quadratic Discriminant
Root Obstruction over `ℚ`, and Zariski Closed-Set Algebra** (covering `mathpy` Discipline 02:
Algebraic and complex geometry — 36 families, 86 active + 3 withdrawn preprints).

1. `plucker_gr24_quadric_identity`: For ANY two vectors `u, v ∈ ℤ⁴`, their 6 exterior Plücker
   coordinates `p_{ij} = u_i v_j - u_j v_i` lie identically on the Klein quadric
   `p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12} = 0` in `ℙ⁵`, AND scaling ANY `p : Plucker6` by `c`
   scales `kleinQuadric` homogeneously by `c²` (preserving the projective vanishing locus!);
2. `homogeneous_quad_projective_invariance`: Any ternary quadratic form `Q(x, y, z)` on `ℤ³`
   obeys `Q(λx, λy, λz) = λ² Q(x, y, z)`, so its zero locus `V(Q)` is invariant under all nonzero
   projective rescalings `λ ≠ 0`;
3. `negative_discriminant_forbids_rational_root`: Completing the square `4a(ax² + bxy + cy²) = (2ax + by)² - (b² - 4ac)y²`
   unconditionally proves that whenever `b² - 4ac < 0`, NO rational root `x / y` (`y ≠ 0`) exists!
4. `zariski_closed_union_intersection`: Over any domain `X` and `ℤ`-valued coordinate functions,
   vanishing loci satisfy exact Zariski topology axioms `V(f) ∩ V(g) = V(f² + g²)` (over `ℤ`) and
   `V(f) ∪ V(g) = V(f · g)` (exact integral-domain union law)!

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M10

/-! ## 1. Grassmannian `Gr(2, 4)` Klein–Plücker Quadric in `ℙ⁵` -/

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq, Repr

structure Plucker6 where
  p01 : Int
  p02 : Int
  p03 : Int
  p12 : Int
  p13 : Int
  p23 : Int
deriving DecidableEq, Repr

def pluckerCoords (u v : Vec4) : Plucker6 :=
  ⟨ u.x0 * v.x1 - u.x1 * v.x0,
    u.x0 * v.x2 - u.x2 * v.x0,
    u.x0 * v.x3 - u.x3 * v.x0,
    u.x1 * v.x2 - u.x2 * v.x1,
    u.x1 * v.x3 - u.x3 * v.x1,
    u.x2 * v.x3 - u.x3 * v.x2 ⟩

def kleinQuadric (p : Plucker6) : Int :=
  p.p01 * p.p23 - p.p02 * p.p13 + p.p03 * p.p12

def Plucker6.scale (c : Int) (p : Plucker6) : Plucker6 :=
  ⟨c * p.p01, c * p.p02, c * p.p03, c * p.p12, c * p.p13, c * p.p23⟩

/-- **Exact Grassmannian `Gr(2, 4)` Plücker–Klein Quadric Identity & Projective Homogeneity**:
    Every decomposable 2-blade `u ∧ v` satisfies `p01 p23 - p02 p13 + p03 p12 = 0`, AND
    the Klein quadric is homogeneous of degree 2 on `ℙ⁵`. -/
theorem plucker_gr24_quadric_identity (u v : Vec4) (p : Plucker6) (c : Int) :
    kleinQuadric (pluckerCoords u v) = 0 ∧
    kleinQuadric (Plucker6.scale c p) = (c * c) * kleinQuadric p := by
  cases u; cases v; cases p
  refine ⟨?_, ?_⟩
  · simp only [kleinQuadric, pluckerCoords]; grind
  · simp only [kleinQuadric, Plucker6.scale]; grind

/-! ## 2. Projective Homogeneous Invariance of Ternary Quadrics in `ℙ²` -/

structure TernaryQuad where
  c_xx : Int
  c_yy : Int
  c_zz : Int
  c_xy : Int
  c_xz : Int
  c_yz : Int
deriving DecidableEq, Repr

def TernaryQuad.eval (Q : TernaryQuad) (x y z : Int) : Int :=
  Q.c_xx * x * x + Q.c_yy * y * y + Q.c_zz * z * z +
  Q.c_xy * x * y + Q.c_xz * x * z + Q.c_yz * y * z

/-- **Exact Projective Well-Definedness of Quadric Curves `V(Q) ⊂ ℙ²`**:
    `Q(λx, λy, λz) = λ² Q(x, y, z)`, hence for any nonzero scalar `λ ≠ 0`,
    `Q(λx, λy, λz) = 0 ↔ Q(x, y, z) = 0`. -/
theorem homogeneous_quad_projective_invariance (Q : TernaryQuad) (x y z lam : Int) (hLam : lam ≠ 0) :
    Q.eval (lam * x) (lam * y) (lam * z) = (lam * lam) * Q.eval x y z ∧
    (Q.eval (lam * x) (lam * y) (lam * z) = 0 ↔ Q.eval x y z = 0) := by
  have hHom : Q.eval (lam * x) (lam * y) (lam * z) = (lam * lam) * Q.eval x y z := by
    cases Q; simp only [TernaryQuad.eval]; grind
  refine ⟨hHom, ?_⟩
  rw [hHom]
  constructor
  · intro h0
    rcases Int.mul_eq_zero.mp h0 with hL | hQ
    · rcases Int.mul_eq_zero.mp hL with h | h <;> exact absurd h hLam
    · exact hQ
  · intro hQ; rw [hQ]; simp

/-! ## 3. Exact Quadratic Discriminant Obstruction Over `ℚ` (Cleared Denominators) -/

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -t := by omega
    have h2 : 0 ≤ (-t) * (-t) := Int.mul_nonneg hn hn
    have h3 : (-t) * (-t) = t * t := by grind
    omega

/-- **Discriminant Obstruction Over `ℚ`**:
    For any quadratic `a x² + b x y + c y² = 0` (homogenized rational root `x / y` with `y ≠ 0`),
    if discriminant `b² - 4ac < 0`, NO rational solution `(x, y)` with `y ≠ 0` exists! -/
theorem negative_discriminant_forbids_rational_root (a b c x y : Int)
    (hDisc : b * b - 4 * a * c < 0) (hy : y ≠ 0) :
    a * x * x + b * x * y + c * y * y ≠ 0 := by
  intro hZero
  have hId : 4 * a * (a * x * x + b * x * y + c * y * y) =
             (2 * a * x + b * y) * (2 * a * x + b * y) - (b * b - 4 * a * c) * (y * y) := by
    grind
  rw [hZero] at hId
  have hSq1 : 0 ≤ (2 * a * x + b * y) * (2 * a * x + b * y) := int_sq_nonneg _
  have hYSq : 0 < y * y := by
    have hnn := int_sq_nonneg y
    have hne : y * y ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hy h
    omega
  have hNeg : 0 < -(b * b - 4 * a * c) := by omega
  have hPosTerm : 0 < (-(b * b - 4 * a * c)) * (y * y) := Int.mul_pos hNeg hYSq
  have hSum : (2 * a * x + b * y) * (2 * a * x + b * y) - (b * b - 4 * a * c) * (y * y) =
              (2 * a * x + b * y) * (2 * a * x + b * y) + (-(b * b - 4 * a * c)) * (y * y) := by
    grind
  omega

/-! ## 4. Exact Zariski Closed-Set Algebra (`V(f·g) = V(f) ∪ V(g)` and `V(f²+g²) = V(f) ∩ V(g)`) -/

def V {X : Type} (f : X → Int) (x : X) : Prop := f x = 0

/-- **Zariski Vanishing-Locus Topology Laws**:
    Over `ℤ`-valued regular functions on any space `X`,
    1. `V(f · g) = V(f) ∪ V(g)` (exact finite union of closed sets via integral-domain zero-product law);
    2. `V(f² + g²) = V(f) ∩ V(g)` (exact real/integer sum-of-squares intersection encoding). -/
theorem zariski_closed_union_intersection {X : Type} (f g : X → Int) (x : X) :
    (V (fun t => f t * g t) x ↔ (V f x ∨ V g x)) ∧
    (V (fun t => f t * f t + g t * g t) x ↔ (V f x ∧ V g x)) := by
  constructor
  · unfold V
    exact Int.mul_eq_zero
  · unfold V
    constructor
    · intro hSum
      dsimp only at hSum
      have hf := int_sq_nonneg (f x)
      have hg := int_sq_nonneg (g x)
      have hf0 : f x * f x = 0 := by omega
      have hg0 : g x * g x = 0 := by omega
      constructor
      · rcases Int.mul_eq_zero.mp hf0 with h | h <;> exact h
      · rcases Int.mul_eq_zero.mp hg0 with h | h <;> exact h
    · rintro ⟨hf, hg⟩
      dsimp only
      rw [hf, hg]; simp

end DAS.MathToolkit.M10
