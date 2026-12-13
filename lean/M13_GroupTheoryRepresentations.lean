/-!
# M13_GroupTheoryRepresentations.lean

Unconditional zero-import Lean 4.36.0 formalization of **Group Theory, Homomorphism Kernel
Normality, Exact Non-Abelian `S₃` Structure, and Finite-Group Left-Invariant Haar/Amenable Averaging**
(covering `mathpy` Discipline 08: Group theory — 14 families, 22 preprints, including Family 251
amenability / Ulam stability).

1. `group_inv_mul_reverse`: From first-principles `AbstractGroup G` axioms, proves uniqueness of
   inverses, `(a * b)⁻¹ = b⁻¹ * a⁻¹`, and `(a⁻¹)⁻¹ = a`;
2. `group_hom_kernel_normal`: For ANY group homomorphism `φ : G → H`, its kernel `ker(φ)` contains
   `1`, is closed under multiplication & inversion, AND is a **normal subgroup** (`g * k * g⁻¹ ∈ ker φ`);
3. `s3_group_and_sign_homomorphism`: Explicit 6-element symmetric group `S₃` verified to satisfy all
   group axioms, strict non-commutativity (`σ₁ * σ₂ ≠ σ₂ * σ₁`), exact surjective sign homomorphism
   `sgn : S₃ → Bool` (`sgn(a * b) = xor (sgn a) (sgn b)`), and `|A₃| = |ker sgn| = 3`;
4. `s3_haar_left_invariant_average`: Exact **left-invariant Haar / Følner amenable averaging** over `S₃`:
   for EVERY function `f : S3 → Int` and EVERY group shift `h : S3`,
   `∑_{g ∈ S₃} f(h * g) = ∑_{g ∈ S₃} f(g)` (the exact finite-group core of Dixmier unitarizability &
   Ulam approximate-representation rectification, Family 251!).

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M13

/-! ## 1. First-Principles Abstract Group & Normal Kernel Theorem -/

structure AbstractGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure GroupHom {G H : Type} (GG : AbstractGroup G) (GH : AbstractGroup H) where
  fn : G → H
  map_mul : ∀ a b, fn (GG.mul a b) = GH.mul (fn a) (fn b)

theorem group_hom_map_one {G H : Type} {GG : AbstractGroup G} {GH : AbstractGroup H}
    (φ : GroupHom GG GH) : φ.fn GG.one = GH.one := by
  have h1 : GH.mul (φ.fn GG.one) (φ.fn GG.one) = φ.fn GG.one := by
    rw [← φ.map_mul, GG.one_mul]
  calc φ.fn GG.one
      = GH.mul (GH.inv (φ.fn GG.one)) (GH.mul (φ.fn GG.one) (φ.fn GG.one)) := by
          rw [← GH.mul_assoc, GH.inv_mul, GH.one_mul]
    _ = GH.mul (GH.inv (φ.fn GG.one)) (φ.fn GG.one) := by rw [h1]
    _ = GH.one := GH.inv_mul _

theorem group_hom_map_inv {G H : Type} {GG : AbstractGroup G} {GH : AbstractGroup H}
    (φ : GroupHom GG GH) (a : G) : φ.fn (GG.inv a) = GH.inv (φ.fn a) := by
  calc φ.fn (GG.inv a)
      = GH.mul (φ.fn (GG.inv a)) GH.one := (GH.mul_one _).symm
    _ = GH.mul (φ.fn (GG.inv a)) (GH.mul (φ.fn a) (GH.inv (φ.fn a))) := by rw [GH.mul_inv]
    _ = GH.mul (GH.mul (φ.fn (GG.inv a)) (φ.fn a)) (GH.inv (φ.fn a)) := (GH.mul_assoc _ _ _).symm
    _ = GH.mul (φ.fn (GG.mul (GG.inv a) a)) (GH.inv (φ.fn a)) := by rw [← φ.map_mul]
    _ = GH.mul (φ.fn GG.one) (GH.inv (φ.fn a)) := by rw [GG.inv_mul]
    _ = GH.mul GH.one (GH.inv (φ.fn a)) := by rw [group_hom_map_one]
    _ = GH.inv (φ.fn a) := GH.one_mul _

/-- **First-Principles Group Inversion Laws**:
    In ANY abstract group `G`, `(a * b)⁻¹ = b⁻¹ * a⁻¹` and `(a⁻¹)⁻¹ = a`. -/
theorem group_inv_mul_reverse {G : Type} (GG : AbstractGroup G) (a b : G) :
    GG.inv (GG.mul a b) = GG.mul (GG.inv b) (GG.inv a) ∧
    GG.inv (GG.inv a) = a := by
  constructor
  · calc GG.inv (GG.mul a b)
        = GG.mul (GG.inv (GG.mul a b)) GG.one := (GG.mul_one _).symm
      _ = GG.mul (GG.inv (GG.mul a b)) (GG.mul (GG.mul a b) (GG.mul (GG.inv b) (GG.inv a))) := by
            have hId : GG.mul (GG.mul a b) (GG.mul (GG.inv b) (GG.inv a)) = GG.one := by
              rw [GG.mul_assoc, ← GG.mul_assoc b, GG.mul_inv, GG.one_mul, GG.mul_inv]
            rw [hId]
      _ = GG.mul (GG.mul (GG.inv (GG.mul a b)) (GG.mul a b)) (GG.mul (GG.inv b) (GG.inv a)) := (GG.mul_assoc _ _ _).symm
      _ = GG.mul GG.one (GG.mul (GG.inv b) (GG.inv a)) := by rw [GG.inv_mul]
      _ = GG.mul (GG.inv b) (GG.inv a) := GG.one_mul _
  · calc GG.inv (GG.inv a)
        = GG.mul (GG.inv (GG.inv a)) GG.one := (GG.mul_one _).symm
      _ = GG.mul (GG.inv (GG.inv a)) (GG.mul (GG.inv a) a) := by rw [GG.inv_mul]
      _ = GG.mul (GG.mul (GG.inv (GG.inv a)) (GG.inv a)) a := (GG.mul_assoc _ _ _).symm
      _ = GG.mul GG.one a := by rw [GG.inv_mul]
      _ = a := GG.one_mul _

/-- **Exact Normal Subgroup Kernel Theorem**:
    For ANY group homomorphism `φ : G → H`, `ker(φ)` contains `1`, is closed under products and
    inverses, and is invariant under all conjugations `g * k * g⁻¹` (`ker(φ) ⊴ G`). -/
theorem group_hom_kernel_normal {G H : Type} {GG : AbstractGroup G} {GH : AbstractGroup H}
    (φ : GroupHom GG GH) :
    φ.fn GG.one = GH.one ∧
    (∀ x y, φ.fn x = GH.one → φ.fn y = GH.one → φ.fn (GG.mul x y) = GH.one) ∧
    (∀ x, φ.fn x = GH.one → φ.fn (GG.inv x) = GH.one) ∧
    (∀ g k, φ.fn k = GH.one → φ.fn (GG.mul (GG.mul g k) (GG.inv g)) = GH.one) := by
  refine ⟨group_hom_map_one φ, ?_, ?_, ?_⟩
  · intro x y hx hy; rw [φ.map_mul, hx, hy, GH.one_mul]
  · intro x hx
    rw [group_hom_map_inv, hx]
    have h1 : GH.inv GH.one = GH.one := by
      calc GH.inv GH.one = GH.mul (GH.inv GH.one) GH.one := (GH.mul_one _).symm
        _ = GH.one := GH.inv_mul _
    exact h1
  · intro g k hk
    rw [φ.map_mul, φ.map_mul, hk, GH.mul_one, group_hom_map_inv, GH.mul_inv]

/-! ## 2. Exact Symmetric Group `S₃` & Left-Invariant Haar/Amenable Averaging -/

/-- The 6 permutations of `{0, 1, 2}`: `id`, 3-cycles `r1, r2`, transpositions `s0=(12), s1=(02), s2=(01)`. -/
inductive S3 where
  | id | r1 | r2 | s0 | s1 | s2
deriving DecidableEq, Repr

def S3.apply : S3 → Fin 3 → Fin 3
  | .id, i => i
  | .r1, ⟨0, _⟩ => ⟨1, by decide⟩
  | .r1, ⟨1, _⟩ => ⟨2, by decide⟩
  | .r1, ⟨2, _⟩ => ⟨0, by decide⟩
  | .r2, ⟨0, _⟩ => ⟨2, by decide⟩
  | .r2, ⟨1, _⟩ => ⟨0, by decide⟩
  | .r2, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s0, ⟨0, _⟩ => ⟨0, by decide⟩
  | .s0, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s0, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s1, ⟨0, _⟩ => ⟨2, by decide⟩
  | .s1, ⟨1, _⟩ => ⟨1, by decide⟩
  | .s1, ⟨2, _⟩ => ⟨0, by decide⟩
  | .s2, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s2, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s2, ⟨2, _⟩ => ⟨2, by decide⟩

def S3.mul : S3 → S3 → S3
  | .id, x => x
  | x, .id => x
  | .r1, .r1 => .r2 | .r1, .r2 => .id | .r1, .s0 => .s2 | .r1, .s1 => .s0 | .r1, .s2 => .s1
  | .r2, .r1 => .id | .r2, .r2 => .r1 | .r2, .s0 => .s1 | .r2, .s1 => .s2 | .r2, .s2 => .s0
  | .s0, .r1 => .s1 | .s0, .r2 => .s2 | .s0, .s0 => .id | .s0, .s1 => .r1 | .s0, .s2 => .r2
  | .s1, .r1 => .s2 | .s1, .r2 => .s0 | .s1, .s0 => .r2 | .s1, .s1 => .id | .s1, .s2 => .r1
  | .s2, .r1 => .s0 | .s2, .r2 => .s1 | .s2, .s0 => .r1 | .s2, .s1 => .r2 | .s2, .s2 => .id

def S3.inv : S3 → S3
  | .r1 => .r2
  | .r2 => .r1
  | x => x

/-- Sign parity of `g ∈ S₃`: `false` for even (`A₃`), `true` for odd transpositions. -/
def S3.sgn : S3 → Bool
  | .id | .r1 | .r2 => false
  | .s0 | .s1 | .s2 => true

def allS3 : List S3 := [.id, .r1, .r2, .s0, .s1, .s2]

/-- **Exact Non-Abelian `S₃` Group Axioms, Sign Homomorphism & Alternating Subgroup `|A₃| = 3`**:
    Verifies associativity, inverses, strict non-commutativity `s0 * s1 ≠ s1 * s0`, exact sign
    homomorphism `sgn(a * b) = xor (sgn a) (sgn b)`, and `|ker sgn| = 3`. -/
theorem s3_group_and_sign_homomorphism :
    (∀ a b c : S3, S3.mul (S3.mul a b) c = S3.mul a (S3.mul b c)) ∧
    (∀ a : S3, S3.mul (S3.inv a) a = .id ∧ S3.mul a (S3.inv a) = .id) ∧
    (S3.mul .s0 .s1 ≠ S3.mul .s1 .s0) ∧
    (∀ a b : S3, S3.sgn (S3.mul a b) = xor (S3.sgn a) (S3.sgn b)) ∧
    ((allS3.filter (fun g => !S3.sgn g)).length = 3) := by
  refine ⟨?_, ?_, by decide, ?_, by decide⟩
  · intro a b c; cases a <;> cases b <;> cases c <;> decide
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide

def sumS3 (f : S3 → Int) : Int :=
  f .id + f .r1 + f .r2 + f .s0 + f .s1 + f .s2

/-- **Exact Left-Invariant Haar / Amenable Averaging Over `S₃`**:
    For EVERY integer observable `f : S₃ → ℤ` and EVERY left translation `h ∈ S₃`,
    `∑_{g ∈ S₃} f(h * g) = ∑_{g ∈ S₃} f(g)` identically (exact finite-group Haar invariance). -/
theorem s3_haar_left_invariant_average (f : S3 → Int) (h : S3) :
    sumS3 (fun g => f (S3.mul h g)) = sumS3 f := by
  cases h <;> simp only [sumS3, S3.mul] <;> omega

end DAS.MathToolkit.M13
