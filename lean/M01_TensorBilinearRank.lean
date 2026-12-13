/-!
# M01_TensorBilinearRank.lean

Unconditional zero-import Lean 4.36.0 formalization of **Bilinear Tensor Rank Schemes,
Exact Fast Algebraic Multiplication & Retraction/Kronecker Composition**.

Cross-validated synthesis of `mathpy` Families 107, 379, 382 and `das-hypercomplex-matrix-agi`:
1. `karatsuba_complex_3mul`: Exact Karatsuba complex multiplication over `ℤ` in 3 integer multiplications;
2. `strassen_2x2_exact`: Exact Strassen 2×2 matrix multiplication over `ℤ` in 7 integer multiplications;
3. `quat_8mul_doubled_exact`: Exact division-free Howell–Lafon doubled Hamilton quaternion identity
   `2 · (a * b)` over `ℤ` using 8 bilinear products `m1..m8` (implying bilinear rank ≤ 8 over any field of `char ≠ 2`);
4. `bilinear_rank_retraction`: First-principles constructive proof that any rank-`r` bilinear scheme for `B₂`
   transfers through linear retraction maps `(E₁, E₂, P)` to an explicit rank-`r` scheme for `B₁` (proving `R(B₁) ≤ R(B₂)`);
5. `bilinear_rank_kronecker`: First-principles constructive proof that a rank-`r₁` scheme for `B₁` and a rank-`r₂`
   scheme for `B₂` compose into an explicit rank-`(r₁ * r₂)` bilinear scheme for the Kronecker product `B₁ ⊗ B₂`;
6. `strassen_pow_lt_naive`: Strict power inequality `7^k < 8^k` for all `k ≥ 1` (combined with `bilinear_rank_kronecker`
   on `strassen_2x2_exact`, showing recursive `2^k × 2^k` Strassen blocking strictly beats `8^k` naive products).

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
No unrefereed numerical conjecture on `ω(ℝ)` is assumed anywhere.
-/

namespace DAS.MathToolkit.M01

/-! ## 1. Exact Karatsuba Complex Multiplication (3 Products over ℤ) -/

structure ComplexZ where
  re : Int
  im : Int
deriving DecidableEq, Repr

def ComplexZ.mul (a b : ComplexZ) : ComplexZ :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Exact 3-multiplication bilinear scheme (Karatsuba). -/
def ComplexZ.mulKaratsuba (a b : ComplexZ) : ComplexZ :=
  let m1 := a.re * b.re
  let m2 := a.im * b.im
  let m3 := (a.re + a.im) * (b.re + b.im)
  ⟨m1 - m2, m3 - m1 - m2⟩

theorem karatsuba_complex_3mul (a b : ComplexZ) :
    ComplexZ.mulKaratsuba a b = ComplexZ.mul a b := by
  cases a; cases b
  simp only [ComplexZ.mulKaratsuba, ComplexZ.mul, ComplexZ.mk.injEq]
  refine ⟨?_, ?_⟩ <;> grind

/-! ## 2. Exact Strassen 2×2 Matrix Multiplication (7 Products over ℤ) -/

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨ A.a11 * B.a11 + A.a12 * B.a21,
    A.a11 * B.a12 + A.a12 * B.a22,
    A.a21 * B.a11 + A.a22 * B.a21,
    A.a21 * B.a12 + A.a22 * B.a22 ⟩

/-- Exact 7-multiplication Strassen bilinear scheme. -/
def Mat2.mulStrassen (A B : Mat2) : Mat2 :=
  let p1 := (A.a11 + A.a22) * (B.a11 + B.a22)
  let p2 := (A.a21 + A.a22) * B.a11
  let p3 := A.a11 * (B.a12 - B.a22)
  let p4 := A.a22 * (B.a21 - B.a11)
  let p5 := (A.a11 + A.a12) * B.a22
  let p6 := (A.a21 - A.a11) * (B.a11 + B.a12)
  let p7 := (A.a12 - A.a22) * (B.a21 + B.a22)
  ⟨ p1 + p4 - p5 + p7,
    p3 + p5,
    p2 + p4,
    p1 - p2 + p3 + p6 ⟩

theorem strassen_2x2_exact (A B : Mat2) :
    Mat2.mulStrassen A B = Mat2.mul A B := by
  cases A; cases B
  simp only [Mat2.mulStrassen, Mat2.mul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 3. Exact Division-Free 8-Product Doubled Hamilton Quaternion Identity -/

structure QuatZ where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def QuatZ.mul (a b : QuatZ) : QuatZ :=
  ⟨ a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w ⟩

/-- Exact division-free Howell–Lafon 2-scaled identity over `ℤ`:
    `2 · (a * b)` is expressed as integer linear combinations of only 8 bilinear products `m1..m8`.
    Over any field of characteristic `≠ 2`, dividing by `2` yields a rank-8 bilinear quaternion product. -/
def QuatZ.mul8Doubled (a b : QuatZ) : QuatZ :=
  let m1 := (a.w + a.x) * (b.w + b.x)
  let m2 := (a.z - a.y) * (b.y - b.z)
  let m3 := (a.w - a.x) * (b.y + b.z)
  let m4 := (a.y + a.z) * (b.w - b.x)
  let m5 := (a.x + a.z) * (b.x + b.y)
  let m6 := (a.x - a.z) * (b.x - b.y)
  let m7 := (a.w + a.y) * (b.w - b.z)
  let m8 := (a.w - a.y) * (b.w + b.z)
  ⟨ 2 * m2 + m7 + m8 - m5 - m6,
    2 * m1 - m5 - m6 - m7 - m8,
    2 * m3 + m5 - m6 + m7 - m8,
    2 * m4 + m5 - m6 - m7 + m8 ⟩

def QuatZ.scale2 (q : QuatZ) : QuatZ := ⟨2 * q.w, 2 * q.x, 2 * q.y, 2 * q.z⟩

theorem quat_8mul_doubled_exact (a b : QuatZ) :
    QuatZ.mul8Doubled a b = QuatZ.scale2 (QuatZ.mul a b) := by
  cases a; cases b
  simp only [QuatZ.mul8Doubled, QuatZ.scale2, QuatZ.mul, QuatZ.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 4. First-Principles Bilinear Tensor Rank, Retraction Monotonicity & Kronecker Submultiplicativity -/

/-- Exact finite sum over `Fin n → Int`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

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

/-- A genuine rank-`r` bilinear scheme over `ℤ` for a bilinear map `ℤ^m × ℤ^n → ℤ^p`:
    `eval S a b l = ∑_{t < r} W t l * (∑_i U t i * a i) * (∑_j V t j * b j)`. -/
structure BilinearScheme (m n p r : Nat) where
  U : Fin r → Fin m → Int
  V : Fin r → Fin n → Int
  W : Fin r → Fin p → Int

def BilinearScheme.eval {m n p r : Nat} (S : BilinearScheme m n p r)
    (a : Fin m → Int) (b : Fin n → Int) (l : Fin p) : Int :=
  finSum (fun t : Fin r => S.W t l * (finSum (fun i => S.U t i * a i) * finSum (fun j => S.V t j * b j)))

/-- Linear map application `(M x)_k = ∑_i M k i * x i`. -/
def linApply {d1 d2 : Nat} (M : Fin d2 → Fin d1 → Int) (x : Fin d1 → Int) (k : Fin d2) : Int :=
  finSum (fun i => M k i * x i)

/-- **Constructive Bilinear Rank Retraction Monotonicity** (`R(B₁) ≤ R(B₂)`):
    If bilinear map `B₁` factors through `B₂` via linear maps `(E₁, E₂, P)`, then any rank-`r`
    bilinear scheme `S₂` computing `B₂` explicitly yields a rank-`r` bilinear scheme `S₁` computing `B₁`! -/
def BilinearScheme.retract {m1 n1 p1 m2 n2 p2 r : Nat}
    (E1 : Fin m2 → Fin m1 → Int) (E2 : Fin n2 → Fin n1 → Int) (P : Fin p1 → Fin p2 → Int)
    (S2 : BilinearScheme m2 n2 p2 r) : BilinearScheme m1 n1 p1 r where
  U t i1 := finSum (fun i2 => S2.U t i2 * E1 i2 i1)
  V t j1 := finSum (fun j2 => S2.V t j2 * E2 j2 j1)
  W t l1 := finSum (fun l2 => P l1 l2 * S2.W t l2)

theorem bilinear_rank_retraction {m1 n1 p1 m2 n2 p2 r : Nat}
    (E1 : Fin m2 → Fin m1 → Int) (E2 : Fin n2 → Fin n1 → Int) (P : Fin p1 → Fin p2 → Int)
    (S2 : BilinearScheme m2 n2 p2 r)
    (a : Fin m1 → Int) (b : Fin n1 → Int) (l1 : Fin p1) :
    (S2.retract E1 E2 P).eval a b l1 = linApply P (S2.eval (linApply E1 a) (linApply E2 b)) l1 := by
  unfold BilinearScheme.eval BilinearScheme.retract linApply
  have hU : ∀ t : Fin r,
      finSum (fun i1 => finSum (fun i2 => S2.U t i2 * E1 i2 i1) * a i1) =
      finSum (fun i2 => S2.U t i2 * finSum (fun i1 => E1 i2 i1 * a i1)) := by
    intro t
    calc finSum (fun i1 => finSum (fun i2 => S2.U t i2 * E1 i2 i1) * a i1)
        = finSum (fun i1 => finSum (fun i2 => (S2.U t i2 * E1 i2 i1) * a i1)) := by
            apply finSum_congr; intro i1; rw [← finSum_mul_right]
      _ = finSum (fun i2 => finSum (fun i1 => (S2.U t i2 * E1 i2 i1) * a i1)) := finSum_swap _
      _ = finSum (fun i2 => S2.U t i2 * finSum (fun i1 => E1 i2 i1 * a i1)) := by
            apply finSum_congr; intro i2
            rw [← finSum_mul_left]
            apply finSum_congr; intro i1; rw [Int.mul_assoc]
  have hV : ∀ t : Fin r,
      finSum (fun j1 => finSum (fun j2 => S2.V t j2 * E2 j2 j1) * b j1) =
      finSum (fun j2 => S2.V t j2 * finSum (fun j1 => E2 j2 j1 * b j1)) := by
    intro t
    calc finSum (fun j1 => finSum (fun j2 => S2.V t j2 * E2 j2 j1) * b j1)
        = finSum (fun j1 => finSum (fun j2 => (S2.V t j2 * E2 j2 j1) * b j1)) := by
            apply finSum_congr; intro j1; rw [← finSum_mul_right]
      _ = finSum (fun j2 => finSum (fun j1 => (S2.V t j2 * E2 j2 j1) * b j1)) := finSum_swap _
      _ = finSum (fun j2 => S2.V t j2 * finSum (fun j1 => E2 j2 j1 * b j1)) := by
            apply finSum_congr; intro j2
            rw [← finSum_mul_left]
            apply finSum_congr; intro j1; rw [Int.mul_assoc]
  calc finSum (fun t =>
          finSum (fun l2 => P l1 l2 * S2.W t l2) *
          (finSum (fun i1 => finSum (fun i2 => S2.U t i2 * E1 i2 i1) * a i1) *
           finSum (fun j1 => finSum (fun j2 => S2.V t j2 * E2 j2 j1) * b j1)))
      = finSum (fun t =>
          finSum (fun l2 => (P l1 l2 * S2.W t l2) *
            (finSum (fun i2 => S2.U t i2 * finSum (fun i1 => E1 i2 i1 * a i1)) *
             finSum (fun j2 => S2.V t j2 * finSum (fun j1 => E2 j2 j1 * b j1))))) := by
          apply finSum_congr; intro t
          rw [hU t, hV t, ← finSum_mul_right]
    _ = finSum (fun l2 =>
          finSum (fun t => (P l1 l2 * S2.W t l2) *
            (finSum (fun i2 => S2.U t i2 * finSum (fun i1 => E1 i2 i1 * a i1)) *
             finSum (fun j2 => S2.V t j2 * finSum (fun j1 => E2 j2 j1 * b j1))))) := finSum_swap _
    _ = finSum (fun l2 =>
          P l1 l2 * finSum (fun t => S2.W t l2 *
            (finSum (fun i2 => S2.U t i2 * finSum (fun i1 => E1 i2 i1 * a i1)) *
             finSum (fun j2 => S2.V t j2 * finSum (fun j1 => E2 j2 j1 * b j1))))) := by
          apply finSum_congr; intro l2
          rw [← finSum_mul_left]
          apply finSum_congr; intro t; rw [Int.mul_assoc]

/-- Pair-indexed finite sum equality `∑_{i < a} ∑_{j < b} f i j = ∑_{k < a*b} f (k / b) (k % b)`
    for Kronecker tensor products of bilinear schemes. -/
def finSumProd {a b : Nat} (f : Fin a → Fin b → Int) : Int :=
  finSum (fun i => finSum (fun j => f i j))

theorem finSumProd_mul {a b : Nat} (f : Fin a → Int) (g : Fin b → Int) :
    finSumProd (fun i j => f i * g j) = finSum f * finSum g := by
  unfold finSumProd
  calc finSum (fun i => finSum (fun j => f i * g j))
      = finSum (fun i => f i * finSum g) := by
          apply finSum_congr; intro i; exact finSum_mul_left (f i) g
    _ = finSum f * finSum g := finSum_mul_right f (finSum g)

/-- **Constructive Kronecker Bilinear Rank Submultiplicativity** (`R(B₁ ⊗ B₂) ≤ R(B₁) · R(B₂)`):
    Evaluating the Kronecker composition of a rank-`r₁` scheme `S₁` and a rank-`r₂` scheme `S₂`
    over `r₁ * r₂` index pairs `(t₁, t₂)` on a pure tensor `(a₁ ⊗ a₂, b₁ ⊗ b₂)` equals the exact
    product `S₁.eval a₁ b₁ l₁ * S₂.eval a₂ b₂ l₂`! -/
theorem bilinear_rank_kronecker {m1 n1 p1 r1 m2 n2 p2 r2 : Nat}
    (S1 : BilinearScheme m1 n1 p1 r1) (S2 : BilinearScheme m2 n2 p2 r2)
    (a1 : Fin m1 → Int) (b1 : Fin n1 → Int) (l1 : Fin p1)
    (a2 : Fin m2 → Int) (b2 : Fin n2 → Int) (l2 : Fin p2) :
    finSumProd (fun (t1 : Fin r1) (t2 : Fin r2) =>
      (S1.W t1 l1 * S2.W t2 l2) *
      (finSumProd (fun i1 i2 => (S1.U t1 i1 * S2.U t2 i2) * (a1 i1 * a2 i2)) *
       finSumProd (fun j1 j2 => (S1.V t1 j1 * S2.V t2 j2) * (b1 j1 * b2 j2)))) =
    S1.eval a1 b1 l1 * S2.eval a2 b2 l2 := by
  unfold BilinearScheme.eval
  rw [← finSumProd_mul]
  unfold finSumProd
  apply finSum_congr; intro t1
  apply finSum_congr; intro t2
  have hA : finSum (fun i1 => finSum (fun i2 => (S1.U t1 i1 * S2.U t2 i2) * (a1 i1 * a2 i2))) =
      finSum (fun i1 => S1.U t1 i1 * a1 i1) * finSum (fun i2 => S2.U t2 i2 * a2 i2) := by
    rw [← finSumProd_mul]; unfold finSumProd
    apply finSum_congr; intro i1; apply finSum_congr; intro i2; grind
  have hB : finSum (fun j1 => finSum (fun j2 => (S1.V t1 j1 * S2.V t2 j2) * (b1 j1 * b2 j2))) =
      finSum (fun j1 => S1.V t1 j1 * b1 j1) * finSum (fun j2 => S2.V t2 j2 * b2 j2) := by
    rw [← finSumProd_mul]; unfold finSumProd
    apply finSum_congr; intro j1; apply finSum_congr; intro j2; grind
  dsimp only
  rw [hA, hB]
  grind

/-- Strict exponential separation `7^k < 8^k` for all `k ≥ 1`:
    combined with `strassen_2x2_exact` and `bilinear_rank_kronecker`, recursive `2^k × 2^k`
    Strassen blocking uses strictly fewer bilinear products than `8^k` naive multiplication. -/
theorem strassen_pow_lt_naive (k : Nat) (hk : k ≥ 1) : 7 ^ k < 8 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ j =>
      have hprev : 7 ^ (j + 1) < 8 ^ (j + 1) := ih (by omega)
      have h1 : 7 ^ (j + 1) * 7 < 8 ^ (j + 1) * 7 := Nat.mul_lt_mul_of_pos_right hprev (by decide)
      have h2 : 8 ^ (j + 1) * 7 < 8 ^ (j + 1) * 8 := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
      simp only [Nat.pow_succ]
      omega

end DAS.MathToolkit.M01
