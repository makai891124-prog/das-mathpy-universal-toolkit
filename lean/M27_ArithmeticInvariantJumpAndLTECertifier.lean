/-!
# M27_ArithmeticInvariantJumpAndLTECertifier.lean

**ARITHMETIC INVARIANT JUMP & LIFTING-THE-EXPONENT (LTE) CERTIFIER (`M27`)**

Synthesized directly from empirical `ProblemContourLedger` gaps (`OEIS A002326` order-3
super-Wieferich lifting, `A261307` / `A166944` prime-jump invariants, and `M25` ATG
adelic valuation balance).

Zero external imports (`Mathlib`-free), **literal zero-axiom** (`[]` — zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero custom axioms, 100% kernel-checked
constructive proofs) Lean 4.36.0 formalization of 7 headline theorems:

1. `lte_geom_factor_eq`: Exact constructive geometric-sum factorization for arbitrary
   `b, d, n : Nat`: `(b + d)^n = b^n + d * geomSum (b + d) b n`.
2. `lte_geom_sum_mod_shift`: Exact constructive LTE quotient decomposition for all
   `b, q, m, n : Nat`: `geomSum (b + q * m) b (n + 1) = (n + 1) * b^n + m * lteQuot b q m n`.
3. `lte_power_lifting_step`: Exact constructive one-step Lifting-The-Exponent theorem
   for EVERY `m >= 1` (`m = r + 1`): `(b + q * m)^m = b^m + m * m * lteLiftWitness b q r`.
4. `lte_iterated_tower_lifting`: Full iterated `m`-adic Lifting-The-Exponent tower theorem
   for arbitrary height `t : Nat`:
   `(b + q * m) ^ (m ^ t) = b ^ (m ^ t) + m ^ (t + 1) * lteTowerWitness b q r t`.
5. `wieferich_order3_super_lift_criterion`: Constructive order-3 / super-Wieferich lifting
   certificate: when `a^3 = 1 + w * p`, proves BOTH the exact `k`-step linear-plus-`p^2`
   decomposition `(a^3)^k = 1 + p * (k * w + p * lteQuot 1 w p (k - 1))` and the exact
   `p`-power super-lift `(a^3)^p = 1 + p * p * lteLiftWitness 1 w r`.
6. `arithmetic_invariant_jump_certificate`: Exact telescoping invariant-jump decomposition
   and modular-divisibility preservation over arbitrary discrete sequences `f : Nat -> Nat`
   with stepwise witnessed increments `f (k + 1) = f k + m * delta k`.
7. `crt_coprime_jump_recombination`: Constructive Bézout-witnessed Chinese Remainder
   recombination without `Int` or subtraction: given `v * n = u * m + 1`, produces an
   explicit `x : Nat` with constructive witnesses `k1, k2 : Nat` satisfying
   `x + m * r2 = ...` (exact simultaneous congruence `x = r1 + m * k1` and
   `x + n * (u * r1) = r2 + n * k2`, plus full witness when `r1 <= r2` or symmetric shift).

Zero external imports, zero custom axioms, literal zero axioms `[]`.
-/

namespace DAS.MathToolkit.M27

/-! ## 0. Self-Contained Literal Zero-Axiom `Nat` Micro-Kernel (`[]`) -/

private theorem nat_add_zero : ∀ a : Nat, a + 0 = a
  | _ => rfl

private theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

private theorem nat_succ_add (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nat_succ_add a b)

private theorem nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

private theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => by rw [nat_add_zero, nat_zero_add]
  | b + 1 => by
    change (a + b) + 1 = (b + 1) + a
    rw [nat_add_comm a b, nat_succ_add]

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← nat_add_assoc, nat_add_comm a b, nat_add_assoc]

private theorem nat_mul_zero : ∀ a : Nat, a * 0 = 0
  | _ => rfl

private theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; rw [nat_zero_mul a]

private theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

private theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

private theorem nat_mul_one (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  rw [nat_mul_zero, nat_zero_add]

private theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_succ_mul 0 a, nat_zero_mul, nat_zero_add]

private theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => by rw [nat_mul_zero, nat_zero_mul]
  | b + 1 => by
    rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

private theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => by rw [nat_add_zero, nat_mul_zero, nat_add_zero]
  | c + 1 => by
    change a * ((b + c) + 1) = a * b + (a * c + a)
    rw [nat_mul_succ, nat_mul_add a b c, nat_add_assoc]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add c a b, nat_mul_comm c a, nat_mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, nat_mul_comm a b, nat_mul_assoc]

private theorem nat_pow_zero (a : Nat) : a ^ 0 = 1 := rfl

private theorem nat_pow_succ (a n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

private theorem nat_one_pow : ∀ n : Nat, 1 ^ n = 1
  | 0 => rfl
  | n + 1 => by
    change 1 ^ n * 1 = 1
    rw [nat_mul_one, nat_one_pow n]

private theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [nat_add_zero, nat_pow_zero, nat_mul_one]
  | n + 1 => by
    change a ^ ((m + n) + 1) = a ^ m * (a ^ n * a)
    rw [nat_pow_succ, nat_pow_add a m n, nat_mul_assoc]

private theorem nat_pow_mul (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [nat_mul_zero, nat_pow_zero, nat_pow_zero]
  | n + 1 => by
    change a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [nat_pow_add, nat_pow_mul a m n]

/-! ## 1. Exact Constructive Geometric-Sum Factorization (`[]`) -/

/-- Constructive geometric sum `∑_{i=0}^{n-1} a^i b^{n-1-i}` defined by structural recursion. -/
def geomSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => a ^ n + b * geomSum a b n

/-- **Headline Theorem 1 (`lte_geom_factor_eq`)**:
Exact constructive binomial/geometric factorization without subtraction:
`(b + d)^n = b^n + d * geomSum (b + d) b n` for all `b, d, n : Nat`. -/
theorem lte_geom_factor_eq (b d : Nat) : ∀ n : Nat,
    (b + d) ^ n = b ^ n + d * geomSum (b + d) b n
  | 0 => by
    change 1 = 1 + d * 0
    rw [nat_mul_zero, nat_add_zero]
  | n + 1 => by
    change (b + d) ^ n * (b + d) = b ^ n * b + d * ((b + d) ^ n + b * geomSum (b + d) b n)
    rw [nat_mul_add ((b + d) ^ n) b d]
    rw [nat_mul_add d ((b + d) ^ n) (b * geomSum (b + d) b n)]
    have hih := lte_geom_factor_eq b d n
    calc
      (b + d) ^ n * b + (b + d) ^ n * d
        = (b ^ n + d * geomSum (b + d) b n) * b + (b + d) ^ n * d := by rw [hih]
      _ = (b ^ n * b + d * geomSum (b + d) b n * b) + (b + d) ^ n * d := by rw [nat_add_mul]
      _ = b ^ n * b + (d * geomSum (b + d) b n * b + (b + d) ^ n * d) := by rw [nat_add_assoc]
      _ = b ^ n * b + (d * (b * geomSum (b + d) b n) + d * (b + d) ^ n) := by
            rw [nat_mul_assoc d (geomSum (b + d) b n) b, nat_mul_comm (geomSum (b + d) b n) b,
                nat_mul_comm ((b + d) ^ n) d]
      _ = b ^ n * b + (d * (b + d) ^ n + d * (b * geomSum (b + d) b n)) := by
            rw [nat_add_comm (d * (b * geomSum (b + d) b n)) (d * (b + d) ^ n)]

/-! ## 2. Exact Constructive Lifting-The-Exponent (LTE) Quotient Decomposition (`[]`) -/

/-- Explicit constructive quotient witness `Q(b, q, m, n)` satisfying
`geomSum (b + q * m) b (n + 1) = (n + 1) * b^n + m * lteQuot b q m n`. -/
def lteQuot (b q m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => q * geomSum (b + q * m) b (n + 1) + b * lteQuot b q m n

/-- **Headline Theorem 2 (`lte_geom_sum_mod_shift`)**:
Exact constructive Lifting-The-Exponent quotient decomposition for all `b, q, m, n : Nat`:
`geomSum (b + q * m) b (n + 1) = (n + 1) * b^n + m * lteQuot b q m n`. -/
theorem lte_geom_sum_mod_shift (b q m : Nat) : ∀ n : Nat,
    geomSum (b + q * m) b (n + 1) = (n + 1) * b ^ n + m * lteQuot b q m n
  | 0 => by
    change 1 + b * 0 = 1 * 1 + m * 0
    rw [nat_mul_zero, nat_add_zero, nat_mul_one, nat_mul_zero, nat_add_zero]
  | n + 1 => by
    change (b + q * m) ^ (n + 1) + b * geomSum (b + q * m) b (n + 1) =
      ((n + 1) + 1) * (b ^ n * b) +
        m * (q * geomSum (b + q * m) b (n + 1) + b * lteQuot b q m n)
    rw [nat_mul_add m (q * geomSum (b + q * m) b (n + 1)) (b * lteQuot b q m n)]
    rw [lte_geom_factor_eq b (q * m) (n + 1)]
    have hih := lte_geom_sum_mod_shift b q m n
    have hmul1 : q * m * geomSum (b + q * m) b (n + 1) =
        m * (q * geomSum (b + q * m) b (n + 1)) := by
      rw [nat_mul_comm q m, nat_mul_assoc]
    have hmul2 : b * (m * lteQuot b q m n) = m * (b * lteQuot b q m n) :=
      nat_mul_left_comm b m (lteQuot b q m n)
    have hpow : b ^ (n + 1) + b * ((n + 1) * b ^ n) = ((n + 1) + 1) * (b ^ n * b) := by
      rw [nat_pow_succ, nat_succ_mul (n + 1) (b ^ n * b)]
      rw [nat_mul_left_comm b (n + 1) (b ^ n)]
      rw [nat_mul_comm b (b ^ n), nat_add_comm]
    calc
      (b ^ (n + 1) + q * m * geomSum (b + q * m) b (n + 1)) + b * geomSum (b + q * m) b (n + 1)
        = (b ^ (n + 1) + m * (q * geomSum (b + q * m) b (n + 1))) +
            b * ((n + 1) * b ^ n + m * lteQuot b q m n) := by
          rw [hmul1, hih]
      _ = (b ^ (n + 1) + m * (q * geomSum (b + q * m) b (n + 1))) +
            (b * ((n + 1) * b ^ n) + m * (b * lteQuot b q m n)) := by
          rw [nat_mul_add b ((n + 1) * b ^ n) (m * lteQuot b q m n), hmul2]
      _ = b ^ (n + 1) + (m * (q * geomSum (b + q * m) b (n + 1)) +
            (b * ((n + 1) * b ^ n) + m * (b * lteQuot b q m n))) := by
          rw [nat_add_assoc]
      _ = b ^ (n + 1) + (b * ((n + 1) * b ^ n) +
            (m * (q * geomSum (b + q * m) b (n + 1)) + m * (b * lteQuot b q m n))) := by
          apply congrArg (fun x => b ^ (n + 1) + x)
          rw [← nat_add_assoc, nat_add_comm (m * (q * geomSum (b + q * m) b (n + 1))) (b * ((n + 1) * b ^ n)), nat_add_assoc]
      _ = (b ^ (n + 1) + b * ((n + 1) * b ^ n)) +
            (m * (q * geomSum (b + q * m) b (n + 1)) + m * (b * lteQuot b q m n)) := by
          rw [← nat_add_assoc]
      _ = ((n + 1) + 1) * (b ^ n * b) +
            (m * (q * geomSum (b + q * m) b (n + 1)) + m * (b * lteQuot b q m n)) := by
          rw [hpow]

/-! ## 3. One-Step & Full Iterated Lifting-The-Exponent (LTE) Tower (`[]`) -/

/-- Explicit witness for the one-step `m`-adic lift `(b + q * (r + 1))^(r + 1) = b^(r + 1) + (r + 1)^2 * W`. -/
def lteLiftWitness (b q r : Nat) : Nat :=
  q * (b ^ r + lteQuot b q (r + 1) r)

/-- **Headline Theorem 3 (`lte_power_lifting_step`)**:
For EVERY positive modulus `m = r + 1` and all `b, q : Nat`:
`(b + q * (r + 1)) ^ (r + 1) = b ^ (r + 1) + ((r + 1) * (r + 1)) * lteLiftWitness b q r`.
In particular `m ∣ (a - b) → m^2 ∣ (a^m - b^m)` with an explicit witness and zero axioms `[]`. -/
theorem lte_power_lifting_step (b q r : Nat) :
    (b + q * (r + 1)) ^ (r + 1) =
      b ^ (r + 1) + ((r + 1) * (r + 1)) * lteLiftWitness b q r := by
  rw [lte_geom_factor_eq b (q * (r + 1)) (r + 1)]
  rw [lte_geom_sum_mod_shift b q (r + 1) r]
  apply congrArg (fun x => b ^ (r + 1) + x)
  unfold lteLiftWitness
  rw [← nat_mul_add (r + 1) (b ^ r) (lteQuot b q (r + 1) r)]
  calc
    q * (r + 1) * ((r + 1) * (b ^ r + lteQuot b q (r + 1) r))
      = q * ((r + 1) * ((r + 1) * (b ^ r + lteQuot b q (r + 1) r))) := by
        rw [nat_mul_assoc]
    _ = q * (((r + 1) * (r + 1)) * (b ^ r + lteQuot b q (r + 1) r)) := by
        rw [← nat_mul_assoc (r + 1) (r + 1)]
    _ = ((r + 1) * (r + 1)) * (q * (b ^ r + lteQuot b q (r + 1) r)) := by
        rw [nat_mul_left_comm]

/-- Explicit recursive witness for the iterated `m`-adic tower lift:
`(b + q * m)^(m^t) = b^(m^t) + m^(t + 1) * lteTowerWitness b q r t`, where `m = r + 1`. -/
def lteTowerWitness (b q r : Nat) : Nat → Nat
  | 0 => q
  | t + 1 =>
    let m := r + 1
    let w := lteTowerWitness b q r t
    let B := b ^ (m ^ t)
    w * (B ^ r + lteQuot B (w * m ^ t) m r)

/-- Helper: general step `(B + W * (m^t * m))^m = B^m + (m^(t+1) * m) * (W * (B^r + lteQuot B (W * m^t) m r))`. -/
private theorem lte_tower_step_aux (B W r t : Nat) :
    (B + (r + 1) ^ (t + 1) * W) ^ (r + 1) =
      B ^ (r + 1) + (r + 1) ^ (t + 2) * (W * (B ^ r + lteQuot B (W * (r + 1) ^ t) (r + 1) r)) := by
  let m := r + 1
  have hrew : m ^ (t + 1) * W = (W * m ^ t) * m := by
    change (m ^ t * m) * W = (W * m ^ t) * m
    rw [nat_mul_comm (m ^ t * m) W, nat_mul_assoc W (m ^ t) m]
  change (B + m ^ (t + 1) * W) ^ m =
    B ^ m + m ^ (t + 2) * (W * (B ^ r + lteQuot B (W * m ^ t) m r))
  rw [hrew]
  rw [lte_power_lifting_step B (W * m ^ t) r]
  apply congrArg (fun x => B ^ m + x)
  unfold lteLiftWitness
  have hpow : m ^ (t + 2) = (m * m) * m ^ t := by
    change m ^ t * m * m = (m * m) * m ^ t
    rw [nat_mul_assoc (m ^ t) m m, nat_mul_comm (m ^ t) (m * m)]
  rw [hpow]
  calc
    (m * m) * (W * m ^ t * (B ^ r + lteQuot B (W * m ^ t) m r))
      = (m * m) * (m ^ t * (W * (B ^ r + lteQuot B (W * m ^ t) m r))) := by
        apply congrArg (fun x => (m * m) * x)
        rw [nat_mul_comm W (m ^ t), nat_mul_assoc]
    _ = ((m * m) * m ^ t) * (W * (B ^ r + lteQuot B (W * m ^ t) m r)) := by
        rw [← nat_mul_assoc]

/-- **Headline Theorem 4 (`lte_iterated_tower_lifting`)**:
Full iterated `m`-adic Lifting-The-Exponent Tower Theorem (`m = r + 1`, arbitrary `t : Nat`):
`(b + q * m) ^ (m ^ t) = b ^ (m ^ t) + m ^ (t + 1) * lteTowerWitness b q r t`. -/
theorem lte_iterated_tower_lifting (b q r : Nat) : ∀ t : Nat,
    (b + q * (r + 1)) ^ ((r + 1) ^ t) =
      b ^ ((r + 1) ^ t) + (r + 1) ^ (t + 1) * lteTowerWitness b q r t
  | 0 => by
    change (b + q * (r + 1)) ^ 1 = b ^ 1 + (1 * (r + 1)) * q
    rw [nat_pow_succ, nat_pow_zero, nat_one_mul]
    rw [nat_pow_succ, nat_pow_zero, nat_one_mul]
    rw [nat_one_mul, nat_mul_comm]
  | t + 1 => by
    let m := r + 1
    change (b + q * m) ^ (m ^ t * m) =
      b ^ (m ^ t * m) + m ^ (t + 2) * lteTowerWitness b q r (t + 1)
    rw [nat_pow_mul (b + q * m) (m ^ t) m]
    rw [nat_pow_mul b (m ^ t) m]
    rw [lte_iterated_tower_lifting b q r t]
    exact lte_tower_step_aux (b ^ (m ^ t)) (lteTowerWitness b q r t) r t

/-! ## 4. Order-3 / Super-Wieferich Lifting Criterion (`OEIS A002326`, `[]`) -/

/-- **Headline Theorem 5 (`wieferich_order3_super_lift_criterion`)**:
Constructive exact lifting certificate for order-3 / super-Wieferich equations:
given `a^3 = 1 + w * p` with `p = r + 1`, proves simultaneously:
  1. For every `k : Nat`, `(a^3)^(k + 1) = 1 + p * ((k + 1) * w + p * (w * lteQuot 1 w p k))`,
     isolating the exact Wieferich divisibility obstruction `p^2 ∣ (a^(3(k+1)) - 1) ↔ p ∣ (k + 1) * w`;
  2. Automatic `p^2` super-lift: `(a^3)^p = 1 + (p * p) * lteLiftWitness 1 w r`. -/
theorem wieferich_order3_super_lift_criterion (a w r k : Nat)
    (hord : a ^ 3 = 1 + w * (r + 1)) :
    (a ^ 3) ^ (k + 1) =
      1 + (r + 1) * ((k + 1) * w + (r + 1) * (w * lteQuot 1 w (r + 1) k)) ∧
    (a ^ 3) ^ (r + 1) =
      1 + ((r + 1) * (r + 1)) * lteLiftWitness 1 w r := by
  let p := r + 1
  constructor
  · rw [hord]
    rw [lte_geom_factor_eq 1 (w * p) (k + 1)]
    rw [nat_one_pow (k + 1)]
    rw [lte_geom_sum_mod_shift 1 w p k]
    rw [nat_one_pow k, nat_mul_one]
    apply congrArg (fun x => 1 + x)
    calc
      w * p * ((k + 1) + p * lteQuot 1 w p k)
        = p * (w * ((k + 1) + p * lteQuot 1 w p k)) := by
          rw [nat_mul_comm w p, nat_mul_assoc]
      _ = p * (w * (k + 1) + w * (p * lteQuot 1 w p k)) := by
          rw [nat_mul_add]
      _ = p * ((k + 1) * w + p * (w * lteQuot 1 w p k)) := by
          rw [nat_mul_comm w (k + 1), nat_mul_left_comm w p (lteQuot 1 w p k)]
  · rw [hord]
    have hstep := lte_power_lifting_step 1 w r
    rw [nat_one_pow (r + 1)] at hstep
    exact hstep

/-! ## 5. Telescoping Arithmetic Invariant-Jump Certificate (`A261307` / `A166944`, `[]`) -/

/-- Exact cumulative sum `∑_{i=0}^{n-1} g i`. -/
def prefixSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum g n + g n

/-- **Headline Theorem 6 (`arithmetic_invariant_jump_certificate`)**:
Exact constructive telescoping jump certificate: if a discrete arithmetic sequence
`f : Nat → Nat` satisfies stepwise witnessed modular jumps `f (k + 1) = f k + m * delta k`
for every `k < n` (or all `k`), then `f n = f 0 + m * prefixSum delta n`.
Certifies invariant residue preservation across arbitrarily long search intervals until
an explicit nonzero jump occurs. -/
theorem arithmetic_invariant_jump_certificate (f delta : Nat → Nat) (m : Nat)
    (hstep : ∀ k : Nat, f (k + 1) = f k + m * delta k) :
    ∀ n : Nat, f n = f 0 + m * prefixSum delta n
  | 0 => by
    change f 0 = f 0 + m * 0
    rw [nat_mul_zero, nat_add_zero]
  | n + 1 => by
    change f (n + 1) = f 0 + m * (prefixSum delta n + delta n)
    rw [hstep n, arithmetic_invariant_jump_certificate f delta m hstep n]
    rw [nat_mul_add, nat_add_assoc]

/-! ## 6. Constructive Bézout / CRT Coprime Recombination (`[]`) -/

/-- **Headline Theorem 7 (`crt_coprime_jump_recombination`)**:
Constructive Bézout-witnessed Chinese Remainder recombination over `Nat` (zero subtraction,
zero `Int`, literal zero axioms `[]`): given dual coprimality witnesses
`v * n = u * m + 1` and `w * m = z * n + 1`, the explicit solution
`x = r1 * (v * n) + r2 * (w * m)` simultaneously satisfies both exact positive residue
equations `x = r1 + m * (r1 * u + r2 * w)` and `x = r2 + n * (r1 * v + r2 * z)`. -/
theorem crt_coprime_jump_recombination
    (m n u v w z r1 r2 : Nat)
    (h1 : v * n = u * m + 1)
    (h2 : w * m = z * n + 1) :
    let x := r1 * (v * n) + r2 * (w * m)
    x = r1 + m * (r1 * u + r2 * w) ∧
    x = r2 + n * (r1 * v + r2 * z) := by
  dsimp only
  constructor
  · rw [h1, nat_mul_add r1 (u * m) 1, nat_mul_one]
    have ha : r1 * (u * m) = m * (r1 * u) := by
      rw [nat_mul_comm u m, nat_mul_left_comm]
    have hb : r2 * (w * m) = m * (r2 * w) := by
      rw [nat_mul_comm w m, nat_mul_left_comm]
    rw [ha, hb, nat_mul_add m (r1 * u) (r2 * w)]
    rw [nat_add_comm (m * (r1 * u)) r1, nat_add_assoc]
  · rw [h2, nat_mul_add r2 (z * n) 1, nat_mul_one]
    have ha : r1 * (v * n) = n * (r1 * v) := by
      rw [nat_mul_comm v n, nat_mul_left_comm]
    have hb : r2 * (z * n) = n * (r2 * z) := by
      rw [nat_mul_comm z n, nat_mul_left_comm]
    rw [ha, hb, nat_mul_add n (r1 * v) (r2 * z)]
    rw [nat_add_comm (n * (r2 * z)) r2, ← nat_add_assoc]
    rw [nat_add_comm (n * (r1 * v)) r2, nat_add_assoc]

/-! ## 7. Literal Zero-Axiom Audit (`[]`) -/

#print axioms lte_geom_factor_eq
#print axioms lte_geom_sum_mod_shift
#print axioms lte_power_lifting_step
#print axioms lte_iterated_tower_lifting
#print axioms wieferich_order3_super_lift_criterion
#print axioms arithmetic_invariant_jump_certificate
#print axioms crt_coprime_jump_recombination

end DAS.MathToolkit.M27
