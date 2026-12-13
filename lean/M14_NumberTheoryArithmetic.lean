/-!
# M14_NumberTheoryArithmetic.lean

Unconditional zero-import Lean 4.36.0 formalization of **Foundational Number Theory:
Constructive Bézout's Identity, Euclid's Prime-Divisibility Lemma, Constructive Infinitude
of Primes, Pell Equation Brahmagupta–Fibonacci Generator, and Euler/Lagrange Four-Square
Norm Multiplicativity** (covering `mathpy` Discipline 11: Number theory — 34 families, 70 preprints).

1. `bezout_identity`: Constructive extended Euclidean algorithm proving
   `∀ a b : Nat, ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Int)`;
2. `euclid_prime_div_mul`: Derived directly from `bezout_identity`:
   `IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b`;
3. `euclid_infinitude_of_primes`: Constructive Euclid proof `∀ N : Nat, ∃ p > N, IsPrime p`
   via the smallest divisor `> 1` of `N! + 1`;
4. `pell_brahmagupta_generator`: Exact norm multiplicativity on `ℤ[√d]`,
   `(x² - d y²)(u² - d v²) = (x u + d y v)² - d (x v + y u)²`, proving closure of the Pell
   hyperbola `x² - d y² = 1` with fundamental witness `(3, 2)` for `d = 2`;
5. `lagrange_four_square_identity`: Exact 4-square norm multiplicativity unifying arithmetic
   quadratic forms with `M01` Hamilton quaternions.

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M14

/-! ## 1. Constructive Extended Euclidean Algorithm & Bézout's Identity -/

def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q : Int := (b / (a + 1) : Nat)
    let (u', v') := extGcd r (a + 1)
    (v' - q * u', u')
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcd_spec (a b : Nat) :
    let (u, v) := extGcd a b
    u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  match a with
  | 0 =>
    simp [extGcd]
  | a + 1 =>
    have hLt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.succ_pos a)
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    rcases hEq : extGcd (b % (a + 1)) (a + 1) with ⟨u', v'⟩
    rw [hEq] at ih
    dsimp only at ih
    have hStep : extGcd (a + 1) b = (v' - ((b / (a + 1) : Nat) : Int) * u', u') := by
      conv => lhs; unfold extGcd
      dsimp only
      rw [hEq]
    rw [hStep]
    dsimp only
    have hGcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    have hDivMod : ((b % (a + 1) : Nat) : Int) + ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) = (b : Int) := by
      have hNat : b % (a + 1) + (b / (a + 1)) * (a + 1) = b := by
        have := Nat.div_add_mod b (a + 1)
        rw [Nat.mul_comm] at this
        omega
      omega
    rw [hGcd, ← ih]
    grind
termination_by a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

/-- **Constructive Bézout's Identity**:
    For ALL `a, b : Nat`, there exist integers `u, v : Int` such that `u·a + v·b = gcd(a, b)`. -/
theorem bezout_identity (a b : Nat) :
    ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) :=
  ⟨(extGcd a b).1, (extGcd a b).2, extGcd_spec a b⟩

/-! ## 2. Primality, Euclid's Lemma & Constructive Infinitude of Primes -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- **Euclid's Prime-Divisibility Lemma**:
    If `p` is prime and `p ∣ a * b`, then `p ∣ a` or `p ∣ b` (derived from `bezout_identity`). -/
theorem euclid_prime_div_mul (p a b : Nat) (hp : IsPrime p) (hDiv : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgDiv : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgDiv with hG1 | hGp
  · right
    rcases bezout_identity p a with ⟨u, v, huv⟩
    rw [hG1] at huv
    have huv1 : u * (p : Int) + v * (a : Int) = 1 := huv
    rcases hDiv with ⟨k, hk⟩
    have hInt : (b : Int) = (p : Int) * (u * (b : Int) + v * (k : Int)) := by
      have hMul : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have hCast : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Nat.cast hk
        simpa [Int.natCast_mul] using hCast
      calc (b : Int) = 1 * (b : Int) := by omega
        _ = (u * (p : Int) + v * (a : Int)) * (b : Int) := by rw [← huv1]
        _ = (p : Int) * (u * (b : Int)) + v * ((a : Int) * (b : Int)) := by grind
        _ = (p : Int) * (u * (b : Int)) + v * ((p : Int) * (k : Int)) := by rw [hMul]
        _ = (p : Int) * (u * (b : Int) + v * (k : Int)) := by grind
    let qInt := u * (b : Int) + v * (k : Int)
    have hqNonneg : 0 ≤ qInt := by
      have hpPos : (0 : Int) < (p : Int) := by have := hp.1; omega
      have hbNonneg : (0 : Int) ≤ (b : Int) := Int.natCast_nonneg b
      by_cases hq : 0 ≤ qInt
      · exact hq
      · have hNeg : (p : Int) * qInt < 0 := by
          have : 0 < -qInt := by omega
          have hPos : 0 < (p : Int) * (-qInt) := Int.mul_pos hpPos this
          have hEq : (p : Int) * (-qInt) = -((p : Int) * qInt) := by grind
          omega
        change (b : Int) = (p : Int) * qInt at hInt
        omega
    refine ⟨qInt.toNat, ?_⟩
    have hNatCast : ((qInt.toNat : Nat) : Int) = qInt := Int.toNat_of_nonneg hqNonneg
    change (b : Int) = (p : Int) * qInt at hInt
    rw [← hNatCast] at hInt
    omega
  · left
    have h2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hGp] at h2
    exact h2

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [fact]
    by_cases hEq : k = m + 1
    · subst hEq; exact Nat.dvd_mul_right (m + 1) (fact m)
    · have hkm : k ≤ m := by omega
      rcases ih hkm with ⟨q, hq⟩
      exact ⟨(m + 1) * q, by rw [hq]; grind⟩

def findMinDiv (m d : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => m
  | f + 1 =>
    if d ≥ m then m
    else if d ∣ m then d
    else findMinDiv m (d + 1) f

theorem findMinDiv_spec (m d fuel : Nat) (hd : 2 ≤ d) (hFuel : m ≤ d + fuel)
    (hNoSmall : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ m)) (hm : 2 ≤ m) :
    let p := findMinDiv m d fuel
    p ≥ 2 ∧ p ∣ m ∧ ∀ k, 2 ≤ k → k < p → ¬ (k ∣ m) := by
  induction fuel generalizing d with
  | zero =>
    simp only [findMinDiv]
    refine ⟨hm, Nat.dvd_refl m, fun k hk1 hk2 => hNoSmall k hk1 (by omega)⟩
  | succ f ih =>
    simp only [findMinDiv]
    split
    · refine ⟨hm, Nat.dvd_refl m, fun k hk1 hk2 => hNoSmall k hk1 (by omega)⟩
    · split
      · next hNotGe hDiv =>
        exact ⟨hd, hDiv, hNoSmall⟩
      · next hNotGe hNotDiv =>
        apply ih (d + 1) (by omega) (by omega)
        intro k hk1 hk2
        by_cases hEq : k = d
        · subst hEq; exact hNotDiv
        · exact hNoSmall k hk1 (by omega)

theorem exists_prime_factor (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  have hSpec := findMinDiv_spec m 2 m (by decide) (by omega) (fun k hk1 hk2 => by omega) hm
  let p := findMinDiv m 2 m
  refine ⟨p, ⟨hSpec.1, ?_⟩, hSpec.2.1⟩
  intro d hdDiv
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdDiv with ⟨q, hq⟩
    simp at hq
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hdLe : d ≤ p := Nat.le_of_dvd (by omega) hdDiv
      by_cases hLt : d < p
      · exfalso
        exact hSpec.2.2 d (by omega) hLt (Nat.dvd_trans hdDiv hSpec.2.1)
      · omega

/-- **Constructive Infinitude of Primes (Euclid's Theorem)**:
    For EVERY natural number `N`, there exists a prime `p > N`. -/
theorem euclid_infinitude_of_primes (N : Nat) : ∃ p : Nat, p > N ∧ IsPrime p := by
  have hf := fact_pos N
  have hm : 2 ≤ fact N + 1 := by omega
  rcases exists_prime_factor (fact N + 1) hm with ⟨p, hpPrime, hpDiv⟩
  refine ⟨p, ?_, hpPrime⟩
  by_cases hGt : p > N
  · exact hGt
  · exfalso
    have hpLe : p ≤ N := by omega
    have hpGe1 : 1 ≤ p := by have := hpPrime.1; omega
    have hDivFact : p ∣ fact N := dvd_fact hpGe1 hpLe
    have hDivOne : p ∣ 1 := (Nat.dvd_add_right hDivFact).mp hpDiv
    have hpLe1 : p ≤ 1 := Nat.le_of_dvd (by decide) hDivOne
    have := hpPrime.1
    omega

/-! ## 3. Pell Equation Brahmagupta–Fibonacci Generator & Lagrange Four-Square Identity -/

/-- **Pell Equation Brahmagupta–Fibonacci Multiplicativity & Generator (`x² - d y² = 1`)**:
    Norm multiplicativity `(x² - d y²)(u² - d v²) = (xu + d yv)² - d (xv + yu)²` preserves the
    Pell hyperbola `x² - d y² = 1`, with fundamental solution `(3, 2)` for `d = 2`. -/
theorem pell_brahmagupta_generator (d x y u v : Int) :
    (x * x - d * y * y) * (u * u - d * v * v) =
      (x * u + d * y * v) * (x * u + d * y * v) - d * (x * v + y * u) * (x * v + y * u) ∧
    (3 * 3 - 2 * 2 * 2 = (1 : Int)) := by
  refine ⟨by grind, by decide⟩

/-- **Euler / Lagrange Four-Square Norm Multiplicativity**:
    The product of two sums of four integer squares is again a sum of four integer squares
    (algebraically identical to Hamilton quaternion norm multiplicativity `|a|² |b|² = |ab|²` in `M01`). -/
theorem lagrange_four_square_identity (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) =
      (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) +
      (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) +
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) +
      (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) := by
  grind

end DAS.MathToolkit.M14
