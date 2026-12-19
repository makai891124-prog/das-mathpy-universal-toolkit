/-!
# M25_ATG_AdelicTensorCore.lean

**ARITHMETIC TENSOR GEOMETRY CORE (`ATG-Core`)**

Zero-import, **literal zero-axiom** (`[]` — zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero custom axioms, 100% kernel-checked constructive proofs)
Lean 4.36.0 formalization unifying the algebraic and arithmetic engines across
`das-mobius-forcing-confinement`, `M01`, `M07`, `M21`, `M22`, and `Lx3`:

1. **Projective `0 ↔ ∞` Möbius Duality & Multi-Site Adelic Valuation Conservation**:
   - `dual0Inf_involution`: Exact involution `dual(dual(s)) = s` on single and multi-site
     adelic factor entries, exact numerator/denominator swap, and exact valuation negation
     `v_p(1/q) = -v_p(q)`;
   - `adelic_product_balance_preserved`: Cleared-denominator exact Ostrowski/adelic
     product-formula conservation `|q|_∞ · ∏_p |q|_p = 1` across arbitrary multi-site
     factor lists, preserved under tensor/list multiplication `L₁ ++ L₂` and `0 ↔ ∞`
     duality, together with exact valuation additivity `v_p(q₁ · q₂) = v_p(q₁) + v_p(q₂)`;
   - `adelic_tensor_rank_submultiplicative`: Constructive multi-site Kronecker bilinear
     scheme composition proving `eval(S₁ ⊗ S₂) = eval(S₁) · eval(S₂)` using `r₁ · r₂`
     products plus multi-site product-rank multiplicativity & monotonicity `∏ r_i ≤ ∏ b_i`;

2. **Characteristic-`p` Normal-Form Algebra & Frobenius Linearity (`M21` / `WeakFReg` / `Lx3`)**:
   - `atg_char2_frobenius_additive`: Exact char-2 Frobenius linearity `(x + y)² = x² + y²`
     both on the finite residue ring `Fin 2` and on arbitrary-degree polynomial coefficient
     normal forms `Nat → Fin 2`;
   - `atg_char2_square_norm_cancel`: Exact char-2 self-cancellation `x + x = 0`,
     cross-term cancellation `ab + ba = 0`, vanishing of all odd-degree coefficients
     of `P²` (`(P²)_{2m+1} = 0`), and exact even-degree Frobenius projection `(P²)_{2m} = P_m`;
   - `atg_char3_frobenius_additive`: Exact char-3 Frobenius linearity `(x + y)³ = x³ + y³`
     both on the finite residue ring `Fin 3` and on arbitrary-degree polynomial coefficient
     normal forms `Nat → Fin 3`;

3. **Fraction-Free Bareiss Determinant & Companion-Matrix Norm Multiplicativity (`M22`)**:
   - `bareiss_det2_mul_exact`: Exact `2 × 2` integer determinant multiplicativity
     `det(A · B) = det(A) · det(B)` together with the exact `3 × 3` one-step Bareiss /
     Sylvester fraction-free pivot-divisibility identity (proving zero remainder);
   - `bareiss_companion_norm_invariant`: Exact quadratic companion-matrix representation
     `M_α = a₀ I + a₁ C_f` for `f(x) = x² + c₁ x + c₀`, proving ring homomorphism
     `M_α · M_β = M_{α ·_f β}`, exact field norm `det(M_α) = a₀² - c₁ a₀ a₁ + c₀ a₁²`,
     multiplicativity `det(M_{α ·_f β}) = det(M_α) · det(M_β)`, Cayley–Hamilton
     `C_f² + c₁ C_f + c₀ I = 0`, and basis-change invariance `P · Q = I → det(P · M_α · Q) = det(M_α)`.

Zero external imports, zero custom axioms, literal zero axioms `[]`.
-/

namespace DAS.MathToolkit.M25

/-! ## 0. Self-Contained Zero-Axiom `Nat` & `Int` Micro-Kernel (`[]`) -/

private theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := by rw [nat_mul_assoc a b c]
      _ = a * (b * c + b) := (Nat.mul_add a (b * c) b).symm
      _ = a * (b * (c + 1)) := rfl

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; rw [nat_zero_mul a]

private theorem nat_one_mul : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_one_mul a)

private theorem nat_mul_one : ∀ a : Nat, a * 1 = a
  | 0 => rfl
  | a + 1 => by rw [Nat.mul_comm (a + 1) 1, nat_one_mul]

private theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by change a ^ m = a ^ m * 1; rw [nat_mul_one]
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [nat_pow_add a m n, nat_mul_assoc]

private theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by change (0 - n).pred = 0; rw [nat_zero_sub n]; rfl

private theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by change ((a + 1) - (b + 1)).pred = (a - b).pred; rw [nat_succ_sub_succ a b]

private theorem nat_sub_self : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => by rw [nat_succ_sub_succ n n, nat_sub_self n]

private theorem nat_add_sub_cancel_left : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by rw [Nat.succ_add, nat_succ_sub_succ, nat_add_sub_cancel_left a b]

private theorem nat_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm a b, nat_add_sub_cancel_left]

private theorem nat_le_zero_eq {n : Nat} (h : n ≤ 0) : n = 0 :=
  @Nat.le.rec n (fun m _ => m = 0 → n = 0) (fun h0 => h0)
    (fun {_} _ _ hk1 => Nat.noConfusion hk1) 0 h rfl

private theorem nat_not_lt_zero (k : Nat) (h : k < 0) : False :=
  Nat.noConfusion (nat_le_zero_eq h)

private theorem nat_lt_irrefl : ∀ n : Nat, ¬ (n < n)
  | 0, h => nat_not_lt_zero 0 h
  | n + 1, h => nat_lt_irrefl n (Nat.pred_le_pred h)

private theorem nat_le_add_right (n : Nat) : ∀ t : Nat, n ≤ n + t
  | 0 => Nat.le_refl n
  | t + 1 => Nat.le_trans (nat_le_add_right n t) (Nat.le_succ (n + t))

private theorem nat_lt_add_succ (n t : Nat) : n < n + (t + 1) := by
  change n + 1 ≤ (n + t) + 1
  exact Nat.succ_le_succ (nat_le_add_right n t)

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (nat_not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.pred_le_pred h))

private theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => nat_zero_sub _
  | _ + 1, 0, h => False.elim (nat_not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b]
    exact nat_sub_eq_zero_of_le (Nat.pred_le_pred h)

private theorem nat_sub_sub_cancel {k i : Nat} (hi : i ≤ k) : k - (k - i) = i :=
  calc k - (k - i)
    _ = ((k - i) + i) - (k - i) := congrArg (· - (k - i)) (nat_sub_add_cancel hi).symm
    _ = i := nat_add_sub_cancel_left (k - i) i

private theorem nat_le_of_lt_succ {a b : Nat} (h : a < b + 1) : a ≤ b :=
  Nat.pred_le_pred h

private theorem nat_dichotomy_add : ∀ b a : Nat, (∃ t, a = b + t) ∨ (∃ t, b = a + (t + 1))
  | 0, a => Or.inl ⟨a, (Nat.zero_add a).symm⟩
  | b + 1, 0 => Or.inr ⟨b, (Nat.zero_add (b + 1)).symm⟩
  | b + 1, a + 1 =>
    match nat_dichotomy_add b a with
    | Or.inl ⟨t, ht⟩ => Or.inl ⟨t, by rw [ht, Nat.succ_add]⟩
    | Or.inr ⟨t, ht⟩ => Or.inr ⟨t, by rw [ht, Nat.succ_add]⟩

private theorem nat_succ_sub_of_le {n i : Nat} (hi : i ≤ n) : (n + 1) - i = (n - i) + 1 := by
  rcases nat_dichotomy_add i n with ⟨t, rfl⟩ | ⟨t, ht⟩
  · rw [Nat.add_assoc i t 1, nat_add_sub_cancel_left i (t + 1), nat_add_sub_cancel_left i t]
  · rw [ht] at hi
    exact False.elim (nat_lt_irrefl n (Nat.le_trans (nat_lt_add_succ n t) hi))

private theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  rcases nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inr (nat_le_add_right b t)
  · exact Or.inl (nat_le_add_right a (t + 1))

private theorem nat_add2_interchange (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private theorem nat_mul2_interchange (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc a b (c * d), ← nat_mul_assoc b c d, Nat.mul_comm b c,
      nat_mul_assoc c b d, ← nat_mul_assoc a c (b * d)]

-- Zero-axiom Int commutative ring via Int.subNatNat
private def intPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

private def intNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

private theorem subNatNat_zero_right (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  unfold Int.subNatNat; rw [nat_zero_sub n]; rfl

private theorem subNatNat_zero_left (n : Nat) : Int.subNatNat 0 (n + 1) = Int.negSucc n := rfl

private theorem int_eq_subNatNat : ∀ z : Int, z = Int.subNatNat (intPos z) (intNeg z)
  | .ofNat n => (subNatNat_zero_right n).symm
  | .negSucc _ => rfl

private theorem subNatNat_succ_succ (a b : Nat) :
    Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
  unfold Int.subNatNat; rw [nat_succ_sub_succ b a, nat_succ_sub_succ a b]

private theorem subNatNat_add_right : ∀ a b c : Nat,
    Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change Int.subNatNat ((a + c) + 1) ((b + c) + 1) = Int.subNatNat a b
    rw [subNatNat_succ_succ, subNatNat_add_right a b c]

private theorem subNatNat_add_left (c a b : Nat) :
    Int.subNatNat (c + a) (c + b) = Int.subNatNat a b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact subNatNat_add_right a b c

private theorem subNatNat_pos (b u : Nat) : Int.subNatNat (b + u) b = Int.ofNat u := by
  have h := subNatNat_add_left b u 0
  rw [Nat.add_zero] at h
  rw [h, subNatNat_zero_right]

private theorem subNatNat_neg (a u : Nat) : Int.subNatNat a (a + (u + 1)) = Int.negSucc u := by
  have h := subNatNat_add_left a 0 (u + 1)
  rw [Nat.add_zero] at h
  rw [h, subNatNat_zero_left]

private theorem subNatNat_self (a : Nat) : Int.subNatNat a a = 0 := by
  have h := subNatNat_add_right 0 0 a
  rw [Nat.zero_add] at h
  exact h

private theorem subNatNat_eq_of_cross {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  calc Int.subNatNat a b
    _ = Int.subNatNat (a + d) (b + d) := (subNatNat_add_right a b d).symm
    _ = Int.subNatNat (c + b) (d + b) := by rw [h, Nat.add_comm b d]
    _ = Int.subNatNat c d := subNatNat_add_right c d b

private theorem int_negOfNat_eq_subNatNat : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n
  | 0 => rfl
  | _ + 1 => rfl

private theorem int_add_subNatNat (a b c d : Nat) :
    (Int.subNatNat a b) + (Int.subNatNat c d) = Int.subNatNat (a + c) (b + d) := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.ofNat (u + v) = Int.subNatNat ((b + u) + (d + v)) (b + d)
      rw [← subNatNat_zero_right (u + v)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero, nat_add2_interchange b u d v, Nat.add_comm (b + d) (u + v)]
    · rw [subNatNat_neg c v]
      change Int.subNatNat u (v + 1) = Int.subNatNat ((b + u) + c) (b + (c + (v + 1)))
      apply subNatNat_eq_of_cross
      rw [← Nat.add_assoc b c (v + 1), Nat.add_comm u ((b + c) + (v + 1)),
          Nat.add_assoc (b + c) (v + 1) u, Nat.add_comm (v + 1) u,
          ← Nat.add_assoc (b + c) u (v + 1), Nat.add_assoc b c u,
          Nat.add_comm c u, ← Nat.add_assoc b u c]
  · rw [subNatNat_neg a u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.subNatNat v (u + 1) = Int.subNatNat (a + (d + v)) ((a + (u + 1)) + d)
      apply subNatNat_eq_of_cross
      rw [Nat.add_comm (a + (u + 1)) d, ← Nat.add_assoc d a (u + 1), Nat.add_comm d a,
          Nat.add_comm v ((a + d) + (u + 1)), Nat.add_assoc (a + d) (u + 1) v,
          Nat.add_comm (u + 1) v, ← Nat.add_assoc (a + d) v (u + 1), Nat.add_assoc a d v]
    · rw [subNatNat_neg c v]
      change Int.negSucc ((u + v) + 1) = Int.subNatNat (a + c) ((a + (u + 1)) + (c + (v + 1)))
      rw [← subNatNat_zero_left ((u + v) + 1)]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add, nat_add2_interchange a (u + 1) c (v + 1)]
      have h1 : (u + 1) + (v + 1) = ((u + v) + 1) + 1 := by
        change ((u + 1) + v) + 1 = ((u + v) + 1) + 1
        rw [Nat.add_assoc u 1 v, Nat.add_comm 1 v, ← Nat.add_assoc u v 1]
      rw [h1]

private theorem int_neg_subNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    change Int.negOfNat u = Int.subNatNat b (b + u)
    rw [int_negOfNat_eq_subNatNat]
    have h := subNatNat_add_left b 0 u
    rw [Nat.add_zero] at h
    exact h.symm
  · rw [subNatNat_neg a u]
    change Int.ofNat (u + 1) = Int.subNatNat (a + (u + 1)) a
    rw [subNatNat_pos a (u + 1)]

private theorem int_mul_subNatNat (a b c d : Nat) :
    (Int.subNatNat a b) * (Int.subNatNat c d) = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.ofNat (u * v) = Int.subNatNat ((b + u) * (d + v) + b * d) ((b + u) * d + b * (d + v))
      rw [← subNatNat_zero_right (u * v)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_comm (u * v), Nat.add_assoc (b * d + u * d),
          Nat.add_comm (b * d) (b * v), Nat.add_assoc (b * v) (b * d) (u * v),
          Nat.add_comm (b * d) (u * v), ← Nat.add_assoc (b * v) (u * v) (b * d),
          ← Nat.add_assoc (b * d + u * d)]
    · rw [subNatNat_neg c v]
      let w := v + 1
      change Int.negOfNat (u * w) = Int.subNatNat ((b + u) * c + b * (c + w)) ((b + u) * (c + w) + b * c)
      rw [int_negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_assoc (b * c + u * c), Nat.add_assoc (b * w) (u * w) (b * c),
          Nat.add_comm (u * w) (b * c), ← Nat.add_assoc (b * w) (b * c) (u * w),
          Nat.add_comm (b * w) (b * c), ← Nat.add_assoc (b * c + u * c)]
  · rw [subNatNat_neg a u]
    let z := u + 1
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.negOfNat (z * v) = Int.subNatNat (a * (d + v) + (a + z) * d) (a * d + (a + z) * (d + v))
      rw [int_negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      simp only [nat_add_mul, Nat.mul_add]
      rw [← Nat.add_assoc (a * d + z * d) (a * v) (z * v),
          ← Nat.add_assoc (a * d) ((a * d + z * d) + a * v) (z * v),
          Nat.add_comm (a * d + z * d) (a * v),
          ← Nat.add_assoc (a * d) (a * v) (a * d + z * d)]
    · rw [subNatNat_neg c v]
      let w := v + 1
      change Int.ofNat (z * w) = Int.subNatNat (a * c + (a + z) * (c + w)) (a * (c + w) + (a + z) * c)
      rw [← subNatNat_zero_right (z * w)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_comm (a * c + a * w) (a * c + z * c),
          ← Nat.add_assoc (a * c + z * c) (a * c) (a * w),
          Nat.add_comm (a * c + z * c) (a * c),
          Nat.add_assoc (a * c) (a * c + z * c) (a * w),
          Nat.add_comm (z * w),
          Nat.add_assoc (a * c) ((a * c + z * c) + a * w) (z * w),
          Nat.add_assoc (a * c + z * c) (a * w) (z * w)]

private theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat, int_add_subNatNat,
      Nat.add_comm (intPos x), Nat.add_comm (intNeg x)]

private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_add_subNatNat, int_add_subNatNat, int_add_subNatNat,
      Nat.add_assoc, Nat.add_assoc]

private theorem int_zero_add (x : Int) : 0 + x = x := by
  change Int.subNatNat 0 0 + x = x
  rw [int_eq_subNatNat x, int_add_subNatNat, Nat.zero_add, Nat.zero_add, ← int_eq_subNatNat x]

private theorem int_add_zero (x : Int) : x + 0 = x := by
  rw [int_add_comm, int_zero_add]

private theorem int_add_left_neg (x : Int) : (-x) + x = 0 := by
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_add_subNatNat,
      Nat.add_comm (intNeg x), subNatNat_self]

private theorem int_add_right_neg (x : Int) : x + (-x) = 0 := by
  rw [int_add_comm, int_add_left_neg]

private theorem int_neg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat,
      int_neg_subNatNat, int_neg_subNatNat, int_neg_subNatNat, int_add_subNatNat]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_neg_subNatNat, ← int_eq_subNatNat x]

private theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_mul_subNatNat, int_mul_subNatNat,
      Nat.mul_comm (intPos x), Nat.mul_comm (intNeg x),
      Nat.mul_comm (intPos x), Nat.mul_comm (intNeg x),
      Nat.add_comm (intPos y * intNeg x)]

private theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat]
  apply subNatNat_eq_of_cross
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have hL :
      (intPos x * (intPos y * intPos z) + intNeg x * (intNeg y * intPos z)) +
      (intPos x * (intNeg y * intNeg z) + intNeg x * (intPos y * intNeg z)) =
      (intPos x * (intPos y * intPos z) + intPos x * (intNeg y * intNeg z)) +
      (intNeg x * (intPos y * intNeg z) + intNeg x * (intNeg y * intPos z)) := by
    rw [nat_add2_interchange, Nat.add_comm (intNeg x * (intNeg y * intPos z))]
  have hR :
      (intPos x * (intPos y * intNeg z) + intNeg x * (intNeg y * intNeg z)) +
      (intPos x * (intNeg y * intPos z) + intNeg x * (intPos y * intPos z)) =
      (intPos x * (intPos y * intNeg z) + intPos x * (intNeg y * intPos z)) +
      (intNeg x * (intPos y * intPos z) + intNeg x * (intNeg y * intNeg z)) := by
    rw [nat_add2_interchange, Nat.add_comm (intNeg x * (intNeg y * intNeg z))]
  rw [hL, hR]

private theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  change Int.subNatNat 0 0 * x = 0
  rw [int_eq_subNatNat x, int_mul_subNatNat, nat_zero_mul, nat_zero_mul]
  rfl

private theorem int_mul_zero (x : Int) : x * 0 = 0 := by
  rw [int_mul_comm, int_zero_mul]

private theorem int_one_mul (x : Int) : 1 * x = x := by
  change Int.subNatNat 1 0 * x = x
  rw [int_eq_subNatNat x, int_mul_subNatNat, nat_one_mul, nat_one_mul,
      nat_zero_mul, nat_zero_mul, Nat.add_zero, Nat.add_zero, ← int_eq_subNatNat x]

private theorem int_mul_one (x : Int) : x * 1 = x := by
  rw [int_mul_comm, int_one_mul]

private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat,
      int_add_subNatNat]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_add2_interchange (intPos x * intPos y) (intPos x * intPos z)
                           (intNeg x * intNeg y) (intNeg x * intNeg z),
      nat_add2_interchange (intPos x * intNeg y) (intPos x * intNeg z)
                           (intNeg x * intPos y) (intNeg x * intPos z)]

private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm (x + y) z, int_mul_add, int_mul_comm z x, int_mul_comm z y]

private theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_neg_subNatNat,
      int_mul_subNatNat, int_mul_subNatNat, int_neg_subNatNat,
      Nat.add_comm (intNeg x * intPos y), Nat.add_comm (intNeg x * intNeg y)]

private theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg]; rfl

private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul]; rfl

private theorem int_add2_interchange (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc a b (c + d), ← int_add_assoc b c d, int_add_comm b c,
      int_add_assoc c b d, ← int_add_assoc a c (b + d)]

private theorem int_mul2_interchange (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc a b (c * d), ← int_mul_assoc b c d, int_mul_comm b c,
      int_mul_assoc c b d, ← int_mul_assoc a c (b * d)]

private theorem int_ofNat_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl

/-! ## 1. Projective `0 ↔ ∞` Duality & Multi-Site Adelic Valuation Conservation -/

/-- A single prime-site factor entry `(prime, numExp, denExp)` representing `p^{numExp} / p^{denExp}`
    with signed `p`-adic valuation `v_p = numExp - denExp`. -/
structure AdelicSite where
  prime : Nat
  numExp : Nat
  denExp : Nat
deriving DecidableEq, Repr

/-- Exact projective `0 ↔ ∞` Möbius involution `q ↦ 1/q` swapping numerator and denominator exponents. -/
def AdelicSite.dual0Inf (s : AdelicSite) : AdelicSite :=
  ⟨s.prime, s.denExp, s.numExp⟩

/-- Signed `p`-adic valuation `v_p(s) = numExp - denExp : Int`. -/
def AdelicSite.valuation (s : AdelicSite) : Int :=
  (s.numExp : Int) - (s.denExp : Int)

/-- Same-site adelic multiplication adding numerator and denominator exponents. -/
def AdelicSite.mul (s1 s2 : AdelicSite) : AdelicSite :=
  ⟨s1.prime, s1.numExp + s2.numExp, s1.denExp + s2.denExp⟩

/-- Multi-site `0 ↔ ∞` duality acting pointwise on a finite adelic vector. -/
def dual0InfList : List AdelicSite → List AdelicSite
  | [] => []
  | s :: ss => s.dual0Inf :: dual0InfList ss

def prodNum : List AdelicSite → Nat
  | [] => 1
  | s :: ss => (s.prime ^ s.numExp) * prodNum ss

def prodDen : List AdelicSite → Nat
  | [] => 1
  | s :: ss => (s.prime ^ s.denExp) * prodDen ss

/-- Numerator of the finite-place product `∏_p |q|_p`: `∏ p^{max(denExp - numExp, 0)}`. -/
def finitePlaceNum : List AdelicSite → Nat
  | [] => 1
  | s :: ss => (s.prime ^ (s.denExp - s.numExp)) * finitePlaceNum ss

/-- Denominator of the finite-place product `∏_p |q|_p`: `∏ p^{max(numExp - denExp, 0)}`. -/
def finitePlaceDen : List AdelicSite → Nat
  | [] => 1
  | s :: ss => (s.prime ^ (s.numExp - s.denExp)) * finitePlaceDen ss

private theorem dual0InfList_invol : ∀ L : List AdelicSite, dual0InfList (dual0InfList L) = L
  | [] => rfl
  | s :: ss => by
    dsimp only [dual0InfList, AdelicSite.dual0Inf]
    rw [dual0InfList_invol ss]

private theorem prodNum_dual0InfList : ∀ L : List AdelicSite, prodNum (dual0InfList L) = prodDen L
  | [] => rfl
  | s :: ss => by
    dsimp only [dual0InfList, prodNum, prodDen, AdelicSite.dual0Inf]
    rw [prodNum_dual0InfList ss]

private theorem prodDen_dual0InfList : ∀ L : List AdelicSite, prodDen (dual0InfList L) = prodNum L
  | [] => rfl
  | s :: ss => by
    dsimp only [dual0InfList, prodNum, prodDen, AdelicSite.dual0Inf]
    rw [prodDen_dual0InfList ss]

/-- **HEADLINE THEOREM 1 (`dual0Inf_involution`)**:
    Projective `0 ↔ ∞` Möbius duality is an exact involution on every single site and every
    multi-site adelic vector, swaps total numerator and denominator, and exactly negates
    the signed `p`-adic valuation `v_p(1/q) = -v_p(q)`. -/
theorem dual0Inf_involution (s : AdelicSite) (L : List AdelicSite) :
    s.dual0Inf.dual0Inf = s ∧
    dual0InfList (dual0InfList L) = L ∧
    prodNum (dual0InfList L) = prodDen L ∧
    prodDen (dual0InfList L) = prodNum L ∧
    s.dual0Inf.valuation = -s.valuation := by
  refine ⟨rfl, dual0InfList_invol L, prodNum_dual0InfList L, prodDen_dual0InfList L, ?_⟩
  dsimp only [AdelicSite.dual0Inf, AdelicSite.valuation]
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm]

private theorem single_site_balance (p a b : Nat) :
    (p ^ a) * (p ^ (b - a)) = (p ^ b) * (p ^ (a - b)) := by
  rw [← nat_pow_add, ← nat_pow_add]
  apply congrArg (p ^ ·)
  rcases nat_le_total a b with hab | hba
  · rw [nat_sub_eq_zero_of_le hab, Nat.add_zero, Nat.add_comm a (b - a), nat_sub_add_cancel hab]
  · rw [nat_sub_eq_zero_of_le hba, Nat.add_zero, Nat.add_comm b (a - b), nat_sub_add_cancel hba]

private theorem adelic_list_balance : ∀ L : List AdelicSite,
    prodNum L * finitePlaceNum L = prodDen L * finitePlaceDen L
  | [] => rfl
  | s :: ss => by
    dsimp only [prodNum, prodDen, finitePlaceNum, finitePlaceDen]
    rw [nat_mul2_interchange, single_site_balance s.prime s.numExp s.denExp,
        adelic_list_balance ss, ← nat_mul2_interchange]

private theorem prodNum_append : ∀ L1 L2 : List AdelicSite,
    prodNum (L1 ++ L2) = prodNum L1 * prodNum L2
  | [], L2 => (nat_one_mul (prodNum L2)).symm
  | s :: ss, L2 => by
    change (s.prime ^ s.numExp) * prodNum (ss ++ L2) = ((s.prime ^ s.numExp) * prodNum ss) * prodNum L2
    rw [prodNum_append ss L2, nat_mul_assoc]

private theorem prodDen_append : ∀ L1 L2 : List AdelicSite,
    prodDen (L1 ++ L2) = prodDen L1 * prodDen L2
  | [], L2 => (nat_one_mul (prodDen L2)).symm
  | s :: ss, L2 => by
    change (s.prime ^ s.denExp) * prodDen (ss ++ L2) = ((s.prime ^ s.denExp) * prodDen ss) * prodDen L2
    rw [prodDen_append ss L2, nat_mul_assoc]

/-- **HEADLINE THEOREM 2 (`adelic_product_balance_preserved`)**:
    Multi-site adelic valuation balance `|q|_∞ · ∏_p |q|_p = 1` holds unconditionally for every
    factor list `L₁`, is preserved under tensor/list multiplication `L₁ ++ L₂` and under `0 ↔ ∞`
    duality, multiplicatively factors `prodNum` and `prodDen`, and adds valuations at shared sites. -/
theorem adelic_product_balance_preserved (L1 L2 : List AdelicSite) (s1 s2 : AdelicSite) :
    prodNum L1 * finitePlaceNum L1 = prodDen L1 * finitePlaceDen L1 ∧
    prodNum (L1 ++ L2) * finitePlaceNum (L1 ++ L2) = prodDen (L1 ++ L2) * finitePlaceDen (L1 ++ L2) ∧
    prodNum (dual0InfList L1) * finitePlaceNum (dual0InfList L1) =
      prodDen (dual0InfList L1) * finitePlaceDen (dual0InfList L1) ∧
    prodNum (L1 ++ L2) = prodNum L1 * prodNum L2 ∧
    prodDen (L1 ++ L2) = prodDen L1 * prodDen L2 ∧
    (AdelicSite.mul s1 s2).valuation = s1.valuation + s2.valuation := by
  refine ⟨adelic_list_balance L1, adelic_list_balance (L1 ++ L2),
          adelic_list_balance (dual0InfList L1),
          prodNum_append L1 L2, prodDen_append L1 L2, ?_⟩
  dsimp only [AdelicSite.mul, AdelicSite.valuation]
  rw [int_ofNat_add, int_ofNat_add, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_neg_add, int_add2_interchange]

/-! ### Multi-Site Kronecker Bilinear Tensor Rank Submultiplicativity -/

def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

private theorem finSumInt_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => exact (int_mul_zero c).symm
  | succ _ ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc), int_mul_add]

private theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction n with
  | zero => exact (int_zero_mul c).symm
  | succ _ ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc), int_add_mul]

/-- Pair-indexed finite sum `∑_{i < a} ∑_{j < b} f i j` over `ℤ`. -/
def finSumProdInt {a b : Nat} (f : Fin a → Fin b → Int) : Int :=
  finSumInt (fun i => finSumInt (fun j => f i j))

private theorem finSumProdInt_mul {a b : Nat} (f : Fin a → Int) (g : Fin b → Int) :
    finSumProdInt (fun i j => f i * g j) = finSumInt f * finSumInt g := by
  dsimp only [finSumProdInt]
  calc finSumInt (fun i => finSumInt (fun j => f i * g j))
      = finSumInt (fun i => f i * finSumInt g) :=
          finSumInt_congr _ _ (fun i => finSumInt_mul_left (f i) g)
    _ = finSumInt f * finSumInt g := finSumInt_mul_right f (finSumInt g)

/-- A rank-`r` bilinear tensor scheme over `ℤ` for a map `ℤ^m × ℤ^n → ℤ^p`. -/
structure AdelicBilinearScheme (m n p r : Nat) where
  U : Fin r → Fin m → Int
  V : Fin r → Fin n → Int
  W : Fin r → Fin p → Int

def AdelicBilinearScheme.eval {m n p r : Nat} (S : AdelicBilinearScheme m n p r)
    (a : Fin m → Int) (b : Fin n → Int) (l : Fin p) : Int :=
  finSumInt (fun t : Fin r =>
    S.W t l * (finSumInt (fun i => S.U t i * a i) * finSumInt (fun j => S.V t j * b j)))

def natListProd : List Nat → Nat
  | [] => 1
  | r :: rs => r * natListProd rs

/-- **HEADLINE THEOREM 3 (`adelic_tensor_rank_submultiplicative`)**:
    1. Exact Kronecker submultiplicativity `R(B₁ ⊗ B₂) ≤ r₁ · r₂`: composing a rank-`r₁` scheme
       `S₁` and a rank-`r₂` scheme `S₂` over `r₁ · r₂` product pairs `(t₁, t₂)` exactly computes
       `S₁.eval a₁ b₁ l₁ * S₂.eval a₂ b₂ l₂`;
    2. Multi-site product-rank factorization `natListProd (rs1 ++ rs2) = natListProd rs1 * natListProd rs2`;
    3. Multi-site upper-bound monotonicity: if every site rank obeys `r_i ≤ b_i`, then `∏ r_i ≤ ∏ b_i`. -/
theorem adelic_tensor_rank_submultiplicative {m1 n1 p1 r1 m2 n2 p2 r2 : Nat}
    (S1 : AdelicBilinearScheme m1 n1 p1 r1) (S2 : AdelicBilinearScheme m2 n2 p2 r2)
    (a1 : Fin m1 → Int) (b1 : Fin n1 → Int) (l1 : Fin p1)
    (a2 : Fin m2 → Int) (b2 : Fin n2 → Int) (l2 : Fin p2)
    (rs1 rs2 : List Nat) (pairs : List (Nat × Nat))
    (hle : ∀ p, p ∈ pairs → p.1 ≤ p.2) :
    finSumProdInt (fun (t1 : Fin r1) (t2 : Fin r2) =>
      (S1.W t1 l1 * S2.W t2 l2) *
      (finSumProdInt (fun i1 i2 => (S1.U t1 i1 * S2.U t2 i2) * (a1 i1 * a2 i2)) *
       finSumProdInt (fun j1 j2 => (S1.V t1 j1 * S2.V t2 j2) * (b1 j1 * b2 j2)))) =
    S1.eval a1 b1 l1 * S2.eval a2 b2 l2 ∧
    natListProd (rs1 ++ rs2) = natListProd rs1 * natListProd rs2 ∧
    natListProd (pairs.map Prod.fst) ≤ natListProd (pairs.map Prod.snd) := by
  have hKron :
      finSumProdInt (fun (t1 : Fin r1) (t2 : Fin r2) =>
        (S1.W t1 l1 * S2.W t2 l2) *
        (finSumProdInt (fun i1 i2 => (S1.U t1 i1 * S2.U t2 i2) * (a1 i1 * a2 i2)) *
         finSumProdInt (fun j1 j2 => (S1.V t1 j1 * S2.V t2 j2) * (b1 j1 * b2 j2)))) =
      S1.eval a1 b1 l1 * S2.eval a2 b2 l2 := by
    dsimp only [AdelicBilinearScheme.eval]
    rw [← finSumProdInt_mul]
    dsimp only [finSumProdInt]
    apply finSumInt_congr; intro t1
    apply finSumInt_congr; intro t2
    have hA : finSumInt (fun i1 => finSumInt (fun i2 => (S1.U t1 i1 * S2.U t2 i2) * (a1 i1 * a2 i2))) =
        finSumInt (fun i1 => S1.U t1 i1 * a1 i1) * finSumInt (fun i2 => S2.U t2 i2 * a2 i2) := by
      rw [← finSumProdInt_mul]
      dsimp only [finSumProdInt]
      apply finSumInt_congr; intro i1
      apply finSumInt_congr; intro i2
      exact int_mul2_interchange (S1.U t1 i1) (S2.U t2 i2) (a1 i1) (a2 i2)
    have hB : finSumInt (fun j1 => finSumInt (fun j2 => (S1.V t1 j1 * S2.V t2 j2) * (b1 j1 * b2 j2))) =
        finSumInt (fun j1 => S1.V t1 j1 * b1 j1) * finSumInt (fun j2 => S2.V t2 j2 * b2 j2) := by
      rw [← finSumProdInt_mul]
      dsimp only [finSumProdInt]
      apply finSumInt_congr; intro j1
      apply finSumInt_congr; intro j2
      exact int_mul2_interchange (S1.V t1 j1) (S2.V t2 j2) (b1 j1) (b2 j2)
    rw [hA, hB,
        int_mul2_interchange (finSumInt (fun i1 => S1.U t1 i1 * a1 i1))
                             (finSumInt (fun i2 => S2.U t2 i2 * a2 i2))
                             (finSumInt (fun j1 => S1.V t1 j1 * b1 j1))
                             (finSumInt (fun j2 => S2.V t2 j2 * b2 j2)),
        int_mul2_interchange]
  have hProd : ∀ xs ys : List Nat, natListProd (xs ++ ys) = natListProd xs * natListProd ys := by
    intro xs ys
    induction xs with
    | nil => exact (nat_one_mul (natListProd ys)).symm
    | cons x xt ih =>
      change x * natListProd (xt ++ ys) = (x * natListProd xt) * natListProd ys
      rw [ih, nat_mul_assoc]
  have hMono : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≤ p.2) →
      natListProd (ps.map Prod.fst) ≤ natListProd (ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => intro _; exact Nat.le_refl 1
    | cons p pt ih =>
      intro hp
      dsimp only [List.map, natListProd]
      exact Nat.mul_le_mul (hp p (.head _)) (ih (fun q hq => hp q (.tail _ hq)))
  exact ⟨hKron, hProd rs1 rs2, hMono pairs hle⟩

/-! ## 2. Characteristic-`p` Normal-Form Algebra & Frobenius Linearity (`Fin 2` / `Fin 3` & Polynomials) -/

/-! ### 2a. Characteristic-2 Residue Ring `Fin 2` and Polynomial Normal Forms `Nat → Fin 2` -/

def f2Zero : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def f2One  : Fin 2 := ⟨1, Nat.succ_le_succ (Nat.zero_lt_succ 0)⟩

/-- Exact addition on `Fin 2` via single-argument nested matching (zero `propext`). -/
def f2Add (a b : Fin 2) : Fin 2 :=
  match a.val with
  | 0 => b
  | _ =>
    match b.val with
    | 0 => f2One
    | _ => f2Zero

/-- Exact multiplication on `Fin 2`. -/
def f2Mul (a b : Fin 2) : Fin 2 :=
  match a.val with
  | 0 => f2Zero
  | _ => b

def f2Sq (a : Fin 2) : Fin 2 := f2Mul a a

private theorem fin2_cases (P : Fin 2 → Prop) (h0 : P f2Zero) (h1 : P f2One) :
    ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, h⟩ => False.elim (nat_not_lt_zero n (Nat.pred_le_pred (Nat.pred_le_pred h)))

private theorem f2Add_zero_left (a : Fin 2) : f2Add f2Zero a = a := rfl

private theorem f2Add_zero_right (a : Fin 2) : f2Add a f2Zero = a :=
  fin2_cases (fun x => f2Add x f2Zero = x) rfl rfl a

private theorem f2Add_comm (a b : Fin 2) : f2Add a b = f2Add b a :=
  fin2_cases (fun x => f2Add x b = f2Add b x)
    (fin2_cases (fun y => f2Add f2Zero y = f2Add y f2Zero) rfl rfl b)
    (fin2_cases (fun y => f2Add f2One y = f2Add y f2One) rfl rfl b) a

private theorem f2Add_assoc (a b c : Fin 2) : f2Add (f2Add a b) c = f2Add a (f2Add b c) :=
  fin2_cases (fun x => f2Add (f2Add x b) c = f2Add x (f2Add b c))
    (fin2_cases (fun y => f2Add (f2Add f2Zero y) c = f2Add f2Zero (f2Add y c))
      (fin2_cases (fun z => f2Add (f2Add f2Zero f2Zero) z = f2Add f2Zero (f2Add f2Zero z)) rfl rfl c)
      (fin2_cases (fun z => f2Add (f2Add f2Zero f2One) z = f2Add f2Zero (f2Add f2One z)) rfl rfl c) b)
    (fin2_cases (fun y => f2Add (f2Add f2One y) c = f2Add f2One (f2Add y c))
      (fin2_cases (fun z => f2Add (f2Add f2One f2Zero) z = f2Add f2One (f2Add f2Zero z)) rfl rfl c)
      (fin2_cases (fun z => f2Add (f2Add f2One f2One) z = f2Add f2One (f2Add f2One z)) rfl rfl c) b) a

private theorem f2Add_self (a : Fin 2) : f2Add a a = f2Zero :=
  fin2_cases (fun x => f2Add x x = f2Zero) rfl rfl a

private theorem f2Mul_comm (a b : Fin 2) : f2Mul a b = f2Mul b a :=
  fin2_cases (fun x => f2Mul x b = f2Mul b x)
    (fin2_cases (fun y => f2Mul f2Zero y = f2Mul y f2Zero) rfl rfl b)
    (fin2_cases (fun y => f2Mul f2One y = f2Mul y f2One) rfl rfl b) a

private theorem f2Mul_add (a b c : Fin 2) : f2Mul a (f2Add b c) = f2Add (f2Mul a b) (f2Mul a c) :=
  fin2_cases (fun x => f2Mul x (f2Add b c) = f2Add (f2Mul x b) (f2Mul x c))
    (fin2_cases (fun y => f2Mul f2Zero (f2Add y c) = f2Add (f2Mul f2Zero y) (f2Mul f2Zero c))
      (fin2_cases (fun z => f2Mul f2Zero (f2Add f2Zero z) = f2Add (f2Mul f2Zero f2Zero) (f2Mul f2Zero z)) rfl rfl c)
      (fin2_cases (fun z => f2Mul f2Zero (f2Add f2One z) = f2Add (f2Mul f2Zero f2One) (f2Mul f2Zero z)) rfl rfl c) b)
    (fin2_cases (fun y => f2Mul f2One (f2Add y c) = f2Add (f2Mul f2One y) (f2Mul f2One c))
      (fin2_cases (fun z => f2Mul f2One (f2Add f2Zero z) = f2Add (f2Mul f2One f2Zero) (f2Mul f2One z)) rfl rfl c)
      (fin2_cases (fun z => f2Mul f2One (f2Add f2One z) = f2Add (f2Mul f2One f2One) (f2Mul f2One z)) rfl rfl c) b) a

private theorem f2Add_mul (a b c : Fin 2) : f2Mul (f2Add a b) c = f2Add (f2Mul a c) (f2Mul b c) := by
  rw [f2Mul_comm (f2Add a b) c, f2Mul_add, f2Mul_comm c a, f2Mul_comm c b]

private theorem f2Sq_eq_self (a : Fin 2) : f2Mul a a = a :=
  fin2_cases (fun x => f2Mul x x = x) rfl rfl a

/-- Finite sum `∑_{i < n} f i` in `Fin 2`. -/
def f2Sum : Nat → (Nat → Fin 2) → Fin 2
  | 0, _ => f2Zero
  | n + 1, f => f2Add (f2Sum n f) (f n)

private theorem f2Sum_congr (n : Nat) (f g : Nat → Fin 2) (h : ∀ i, i < n → f i = g i) :
    f2Sum n f = f2Sum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [f2Sum]
    rw [ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ k))), h k (Nat.le_refl (k + 1))]

private theorem f2Sum_add (n : Nat) (f g : Nat → Fin 2) :
    f2Sum n (fun i => f2Add (f i) (g i)) = f2Add (f2Sum n f) (f2Sum n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [f2Sum]
    rw [ih, f2Add_assoc, ← f2Add_assoc (f2Sum k g), f2Add_comm (f2Sum k g) (f k),
        f2Add_assoc (f k), ← f2Add_assoc]

private theorem f2Sum_shift_first (n : Nat) (f : Nat → Fin 2) :
    f2Sum (n + 1) f = f2Add (f 0) (f2Sum n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    change f2Add f2Zero (f 0) = f2Add (f 0) f2Zero
    rw [f2Add_zero_left, f2Add_zero_right]
  | succ k ih =>
    change f2Add (f2Sum (k + 1) f) (f (k + 1)) = f2Add (f 0) (f2Add (f2Sum k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, f2Add_assoc]

private theorem f2Sum_rev : ∀ (n : Nat) (f : Nat → Fin 2),
    f2Sum (n + 1) (fun i => f (n - i)) = f2Sum (n + 1) f
  | 0, _ => rfl
  | n + 1, f => by
    have hL : f2Sum (n + 2) (fun i => f ((n + 1) - i)) =
        f2Add (f2Sum (n + 1) (fun i => f ((n + 1) - i))) (f 0) := by
      change f2Add (f2Sum (n + 1) (fun i => f ((n + 1) - i))) (f ((n + 1) - (n + 1))) = _
      rw [nat_sub_self (n + 1)]
    have hEq : f2Sum (n + 1) (fun i => f ((n + 1) - i)) =
        f2Sum (n + 1) (fun i => f ((n - i) + 1)) := by
      apply f2Sum_congr
      intro i hi
      rw [nat_succ_sub_of_le (nat_le_of_lt_succ hi)]
    rw [hL, hEq, f2Sum_rev n (fun j => f (j + 1)), f2Add_comm, ← f2Sum_shift_first (n + 1) f]

/-- Polynomial addition and convolution product in normal-form coefficient representation `Nat → Fin 2`. -/
def poly2Add (P Q : Nat → Fin 2) (k : Nat) : Fin 2 := f2Add (P k) (Q k)

def poly2Conv (P Q : Nat → Fin 2) (k : Nat) : Fin 2 :=
  f2Sum (k + 1) (fun i => f2Mul (P i) (Q (k - i)))

private theorem poly2Conv_comm (P Q : Nat → Fin 2) (k : Nat) :
    poly2Conv P Q k = poly2Conv Q P k := by
  dsimp only [poly2Conv]
  rw [← f2Sum_rev k (fun i => f2Mul (Q i) (P (k - i)))]
  apply f2Sum_congr
  intro i hi
  rw [nat_sub_sub_cancel (nat_le_of_lt_succ hi), f2Mul_comm]

private theorem poly2Conv_add_left (P Q R : Nat → Fin 2) (k : Nat) :
    poly2Conv (poly2Add P Q) R k = f2Add (poly2Conv P R k) (poly2Conv Q R k) := by
  dsimp only [poly2Conv, poly2Add]
  rw [← f2Sum_add]
  apply f2Sum_congr
  intro i _
  exact f2Add_mul (P i) (Q i) (R (k - i))

private theorem poly2Conv_add_right (P Q R : Nat → Fin 2) (k : Nat) :
    poly2Conv P (poly2Add Q R) k = f2Add (poly2Conv P Q k) (poly2Conv P R k) := by
  rw [poly2Conv_comm P (poly2Add Q R), poly2Conv_add_left,
      poly2Conv_comm Q P, poly2Conv_comm R P]

/-- **HEADLINE THEOREM 4 (`atg_char2_frobenius_additive`)**:
    Exact characteristic-2 Frobenius linearity `(x + y)² = x² + y²` simultaneously on:
    1. The finite residue ring `Fin 2` (with Frobenius identity `x² = x`);
    2. Arbitrary-degree normal-form polynomials `P, Q : Nat → Fin 2` in `𝔽₂[x]` at EVERY degree `k`. -/
theorem atg_char2_frobenius_additive (a b : Fin 2) (P Q : Nat → Fin 2) (k : Nat) :
    f2Sq (f2Add a b) = f2Add (f2Sq a) (f2Sq b) ∧
    f2Sq a = a ∧
    poly2Conv (poly2Add P Q) (poly2Add P Q) k = f2Add (poly2Conv P P k) (poly2Conv Q Q k) := by
  have hScalar : f2Sq (f2Add a b) = f2Add (f2Sq a) (f2Sq b) := by
    dsimp only [f2Sq]
    rw [f2Sq_eq_self, f2Sq_eq_self, f2Sq_eq_self]
  have hPoly : poly2Conv (poly2Add P Q) (poly2Add P Q) k =
      f2Add (poly2Conv P P k) (poly2Conv Q Q k) := by
    rw [poly2Conv_add_left, poly2Conv_add_right, poly2Conv_add_right, poly2Conv_comm Q P k]
    rw [f2Add_assoc (poly2Conv P P k) (poly2Conv P Q k),
        ← f2Add_assoc (poly2Conv P Q k) (poly2Conv P Q k),
        f2Add_self (poly2Conv P Q k), f2Add_zero_left]
  exact ⟨hScalar, f2Sq_eq_self a, hPoly⟩

/-- Symmetric palindrome sum cancellation in `Fin 2` (odd length `2m + 2`). -/
private theorem f2Sum_sym_odd : ∀ (m : Nat) (f : Nat → Fin 2),
    (∀ i, i ≤ 2 * m + 1 → f ((2 * m + 1) - i) = f i) →
    f2Sum (2 * m + 2) f = f2Zero
  | 0, f, hsym => by
    change f2Add (f2Add f2Zero (f 0)) (f 1) = f2Zero
    rw [f2Add_zero_left]
    have h01 : f 1 = f 0 := hsym 0 (Nat.zero_le 1)
    rw [h01, f2Add_self]
  | m + 1, f, hsym => by
    have hstep : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := rfl
    rw [hstep]
    change f2Add (f2Sum (2 * m + 3) f) (f (2 * m + 3)) = f2Zero
    rw [f2Sum_shift_first (2 * m + 2) f]
    have hInner : f2Sum (2 * m + 2) (fun i => f (i + 1)) = f2Zero := by
      apply f2Sum_sym_odd m (fun i => f (i + 1))
      intro i hi
      have h1 : (2 * (m + 1) + 1) - (i + 1) = (2 * m + 1) - i + 1 := by
        have h2m : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := rfl
        rw [h2m, nat_succ_sub_succ (2 * m + 2) i, nat_succ_sub_of_le hi]
      have hle : i + 1 ≤ 2 * (m + 1) + 1 := by
        have h2m : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := rfl
        rw [h2m]
        exact Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ _)
      have hs := hsym (i + 1) hle
      rw [h1] at hs
      exact hs
    rw [hInner, f2Add_zero_right]
    have hEnd : f (2 * m + 3) = f 0 := hsym 0 (Nat.zero_le _)
    rw [hEnd, f2Add_self]

/-- Symmetric palindrome sum projection in `Fin 2` (even midpoint `2m + 1`). -/
private theorem f2Sum_sym_even : ∀ (m : Nat) (f : Nat → Fin 2),
    (∀ i, i ≤ 2 * m → f (2 * m - i) = f i) →
    f2Sum (2 * m + 1) f = f m
  | 0, f, _ => by
    change f2Add f2Zero (f 0) = f 0
    exact f2Add_zero_left (f 0)
  | m + 1, f, hsym => by
    have hstep : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := rfl
    rw [hstep]
    change f2Add (f2Sum (2 * m + 2) f) (f (2 * m + 2)) = f (m + 1)
    rw [f2Sum_shift_first (2 * m + 1) f]
    have hInner : f2Sum (2 * m + 1) (fun i => f (i + 1)) = f (m + 1) := by
      apply f2Sum_sym_even m (fun i => f (i + 1))
      intro i hi
      have h1 : 2 * (m + 1) - (i + 1) = (2 * m - i) + 1 := by
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := rfl
        rw [h2m, nat_succ_sub_succ (2 * m + 1) i, nat_succ_sub_of_le hi]
      have hle : i + 1 ≤ 2 * (m + 1) := by
        have h2m : 2 * (m + 1) = 2 * m + 2 := rfl
        rw [h2m]
        exact Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ _)
      have hs := hsym (i + 1) hle
      rw [h1] at hs
      exact hs
    rw [hInner]
    have hEnd : f (2 * m + 2) = f 0 := hsym 0 (Nat.zero_le _)
    rw [hEnd, f2Add_comm (f 0) (f (m + 1)), f2Add_assoc, f2Add_self, f2Add_zero_right]

/-- **HEADLINE THEOREM 5 (`atg_char2_square_norm_cancel`)**:
    In characteristic 2, every element self-cancels (`a + a = 0`), every symmetric cross-term
    cancels (`ab + ba = 0`), every polynomial square `P²` in `𝔽₂[x]` has ZERO odd-degree
    coefficients `(P²)_{2m+1} = 0`, and its even-degree coefficients project directly onto
    the Frobenius normal form `(P²)_{2m} = P_m`! -/
theorem atg_char2_square_norm_cancel (a b : Fin 2) (P : Nat → Fin 2) (m : Nat) :
    f2Add a a = f2Zero ∧
    f2Add (f2Mul a b) (f2Mul b a) = f2Zero ∧
    poly2Conv P P (2 * m + 1) = f2Zero ∧
    poly2Conv P P (2 * m) = P m := by
  refine ⟨f2Add_self a, ?_, ?_, ?_⟩
  · rw [f2Mul_comm b a, f2Add_self]
  · dsimp only [poly2Conv]
    apply f2Sum_sym_odd m (fun i => f2Mul (P i) (P ((2 * m + 1) - i)))
    intro i hi
    rw [nat_sub_sub_cancel hi, f2Mul_comm]
  · dsimp only [poly2Conv]
    have hEq : f2Sum (2 * m + 1) (fun i => f2Mul (P i) (P (2 * m - i))) =
        f2Mul (P m) (P (2 * m - m)) := by
      apply f2Sum_sym_even m (fun i => f2Mul (P i) (P (2 * m - i)))
      intro i hi
      rw [nat_sub_sub_cancel hi, f2Mul_comm]
    have h2mm : 2 * m - m = m := by
      have h2m : 2 * m = m + m := by
        change (1 + 1) * m = m + m
        rw [nat_add_mul, nat_one_mul]
      rw [h2m, nat_add_sub_cancel_right m m]
    rw [hEq, h2mm, f2Sq_eq_self]

/-! ### 2b. Characteristic-3 Residue Ring `Fin 3` and Polynomial Normal Forms `Nat → Fin 3` -/

def f3Zero : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def f3One  : Fin 3 := ⟨1, Nat.succ_le_succ (Nat.zero_lt_succ 1)⟩
def f3Two  : Fin 3 := ⟨2, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_lt_succ 0))⟩

/-- Exact addition on `Fin 3` via single-argument nested matching (zero `propext`). -/
def f3Add (a b : Fin 3) : Fin 3 :=
  match a.val with
  | 0 => b
  | 1 =>
    match b.val with
    | 0 => f3One
    | 1 => f3Two
    | _ => f3Zero
  | _ =>
    match b.val with
    | 0 => f3Two
    | 1 => f3Zero
    | _ => f3One

/-- Exact multiplication on `Fin 3`. -/
def f3Mul (a b : Fin 3) : Fin 3 :=
  match a.val with
  | 0 => f3Zero
  | 1 => b
  | _ =>
    match b.val with
    | 0 => f3Zero
    | 1 => f3Two
    | _ => f3One

def f3Cube (a : Fin 3) : Fin 3 := f3Mul (f3Mul a a) a

private theorem fin3_cases (P : Fin 3 → Prop) (h0 : P f3Zero) (h1 : P f3One) (h2 : P f3Two) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ =>
    False.elim (nat_not_lt_zero n (Nat.pred_le_pred (Nat.pred_le_pred (Nat.pred_le_pred h))))

private theorem f3Add_zero_left (a : Fin 3) : f3Add f3Zero a = a := rfl

private theorem f3Add_zero_right (a : Fin 3) : f3Add a f3Zero = a :=
  fin3_cases (fun x => f3Add x f3Zero = x) rfl rfl rfl a

private theorem f3Add_comm (a b : Fin 3) : f3Add a b = f3Add b a :=
  fin3_cases (fun x => f3Add x b = f3Add b x)
    (fin3_cases (fun y => f3Add f3Zero y = f3Add y f3Zero) rfl rfl rfl b)
    (fin3_cases (fun y => f3Add f3One y = f3Add y f3One) rfl rfl rfl b)
    (fin3_cases (fun y => f3Add f3Two y = f3Add y f3Two) rfl rfl rfl b) a

private theorem f3Add_assoc (a b c : Fin 3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) :=
  fin3_cases (fun x => f3Add (f3Add x b) c = f3Add x (f3Add b c))
    (fin3_cases (fun y => f3Add (f3Add f3Zero y) c = f3Add f3Zero (f3Add y c))
      (fin3_cases (fun z => f3Add (f3Add f3Zero f3Zero) z = f3Add f3Zero (f3Add f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Add (f3Add f3Zero f3One) z = f3Add f3Zero (f3Add f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Add (f3Add f3Zero f3Two) z = f3Add f3Zero (f3Add f3Two z)) rfl rfl rfl c) b)
    (fin3_cases (fun y => f3Add (f3Add f3One y) c = f3Add f3One (f3Add y c))
      (fin3_cases (fun z => f3Add (f3Add f3One f3Zero) z = f3Add f3One (f3Add f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Add (f3Add f3One f3One) z = f3Add f3One (f3Add f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Add (f3Add f3One f3Two) z = f3Add f3One (f3Add f3Two z)) rfl rfl rfl c) b)
    (fin3_cases (fun y => f3Add (f3Add f3Two y) c = f3Add f3Two (f3Add y c))
      (fin3_cases (fun z => f3Add (f3Add f3Two f3Zero) z = f3Add f3Two (f3Add f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Add (f3Add f3Two f3One) z = f3Add f3Two (f3Add f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Add (f3Add f3Two f3Two) z = f3Add f3Two (f3Add f3Two z)) rfl rfl rfl c) b) a

private theorem f3Add_triple (a : Fin 3) : f3Add (f3Add a a) a = f3Zero :=
  fin3_cases (fun x => f3Add (f3Add x x) x = f3Zero) rfl rfl rfl a

private theorem f3Mul_comm (a b : Fin 3) : f3Mul a b = f3Mul b a :=
  fin3_cases (fun x => f3Mul x b = f3Mul b x)
    (fin3_cases (fun y => f3Mul f3Zero y = f3Mul y f3Zero) rfl rfl rfl b)
    (fin3_cases (fun y => f3Mul f3One y = f3Mul y f3One) rfl rfl rfl b)
    (fin3_cases (fun y => f3Mul f3Two y = f3Mul y f3Two) rfl rfl rfl b) a

private theorem f3Mul_assoc (a b c : Fin 3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) :=
  fin3_cases (fun x => f3Mul (f3Mul x b) c = f3Mul x (f3Mul b c))
    (fin3_cases (fun y => f3Mul (f3Mul f3Zero y) c = f3Mul f3Zero (f3Mul y c))
      (fin3_cases (fun z => f3Mul (f3Mul f3Zero f3Zero) z = f3Mul f3Zero (f3Mul f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul (f3Mul f3Zero f3One) z = f3Mul f3Zero (f3Mul f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul (f3Mul f3Zero f3Two) z = f3Mul f3Zero (f3Mul f3Two z)) rfl rfl rfl c) b)
    (fin3_cases (fun y => f3Mul (f3Mul f3One y) c = f3Mul f3One (f3Mul y c))
      (fin3_cases (fun z => f3Mul (f3Mul f3One f3Zero) z = f3Mul f3One (f3Mul f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul (f3Mul f3One f3One) z = f3Mul f3One (f3Mul f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul (f3Mul f3One f3Two) z = f3Mul f3One (f3Mul f3Two z)) rfl rfl rfl c) b)
    (fin3_cases (fun y => f3Mul (f3Mul f3Two y) c = f3Mul f3Two (f3Mul y c))
      (fin3_cases (fun z => f3Mul (f3Mul f3Two f3Zero) z = f3Mul f3Two (f3Mul f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul (f3Mul f3Two f3One) z = f3Mul f3Two (f3Mul f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul (f3Mul f3Two f3Two) z = f3Mul f3Two (f3Mul f3Two z)) rfl rfl rfl c) b) a

private theorem f3Mul_add (a b c : Fin 3) : f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) :=
  fin3_cases (fun x => f3Mul x (f3Add b c) = f3Add (f3Mul x b) (f3Mul x c))
    (fin3_cases (fun y => f3Mul f3Zero (f3Add y c) = f3Add (f3Mul f3Zero y) (f3Mul f3Zero c))
      (fin3_cases (fun z => f3Mul f3Zero (f3Add f3Zero z) = f3Add (f3Mul f3Zero f3Zero) (f3Mul f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul f3Zero (f3Add f3One z) = f3Add (f3Mul f3Zero f3One) (f3Mul f3Zero z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul f3Zero (f3Add f3Two z) = f3Add (f3Mul f3Zero f3Two) (f3Mul f3Zero z)) rfl rfl rfl c) b)
    (fin3_cases (fun y => f3Mul f3One (f3Add y c) = f3Add (f3Mul f3One y) (f3Mul f3One c))
      (fin3_cases (fun z => f3Mul f3One (f3Add f3Zero z) = f3Add (f3Mul f3One f3Zero) (f3Mul f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul f3One (f3Add f3One z) = f3Add (f3Mul f3One f3One) (f3Mul f3One z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul f3One (f3Add f3Two z) = f3Add (f3Mul f3One f3Two) (f3Mul f3One z)) rfl rfl rfl c) b)
    (fin3_cases (fun y => f3Mul f3Two (f3Add y c) = f3Add (f3Mul f3Two y) (f3Mul f3Two c))
      (fin3_cases (fun z => f3Mul f3Two (f3Add f3Zero z) = f3Add (f3Mul f3Two f3Zero) (f3Mul f3Two z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul f3Two (f3Add f3One z) = f3Add (f3Mul f3Two f3One) (f3Mul f3Two z)) rfl rfl rfl c)
      (fin3_cases (fun z => f3Mul f3Two (f3Add f3Two z) = f3Add (f3Mul f3Two f3Two) (f3Mul f3Two z)) rfl rfl rfl c) b) a

private theorem f3Add_mul (a b c : Fin 3) : f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by
  rw [f3Mul_comm (f3Add a b) c, f3Mul_add, f3Mul_comm c a, f3Mul_comm c b]

private theorem f3Cube_eq_self (a : Fin 3) : f3Cube a = a :=
  fin3_cases (fun x => f3Cube x = x) rfl rfl rfl a

private theorem f3Add2_interchange (a b c d : Fin 3) :
    f3Add (f3Add a b) (f3Add c d) = f3Add (f3Add a c) (f3Add b d) := by
  rw [f3Add_assoc a b (f3Add c d), ← f3Add_assoc b c d, f3Add_comm b c,
      f3Add_assoc c b d, ← f3Add_assoc a c (f3Add b d)]

/-- Finite sum `∑_{i < n} f i` in `Fin 3`. -/
def f3Sum : Nat → (Nat → Fin 3) → Fin 3
  | 0, _ => f3Zero
  | n + 1, f => f3Add (f3Sum n f) (f n)

private theorem f3Sum_congr (n : Nat) (f g : Nat → Fin 3) (h : ∀ i, i < n → f i = g i) :
    f3Sum n f = f3Sum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [f3Sum]
    rw [ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ k))), h k (Nat.le_refl (k + 1))]

private theorem f3Sum_add (n : Nat) (f g : Nat → Fin 3) :
    f3Sum n (fun i => f3Add (f i) (g i)) = f3Add (f3Sum n f) (f3Sum n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [f3Sum]
    rw [ih, f3Add2_interchange]

private theorem f3Sum_shift_first (n : Nat) (f : Nat → Fin 3) :
    f3Sum (n + 1) f = f3Add (f 0) (f3Sum n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    change f3Add f3Zero (f 0) = f3Add (f 0) f3Zero
    rw [f3Add_zero_left, f3Add_zero_right]
  | succ k ih =>
    change f3Add (f3Sum (k + 1) f) (f (k + 1)) = f3Add (f 0) (f3Add (f3Sum k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, f3Add_assoc]

private theorem f3Sum_rev : ∀ (n : Nat) (f : Nat → Fin 3),
    f3Sum (n + 1) (fun i => f (n - i)) = f3Sum (n + 1) f
  | 0, _ => rfl
  | n + 1, f => by
    have hL : f3Sum (n + 2) (fun i => f ((n + 1) - i)) =
        f3Add (f3Sum (n + 1) (fun i => f ((n + 1) - i))) (f 0) := by
      change f3Add (f3Sum (n + 1) (fun i => f ((n + 1) - i))) (f ((n + 1) - (n + 1))) = _
      rw [nat_sub_self (n + 1)]
    have hEq : f3Sum (n + 1) (fun i => f ((n + 1) - i)) =
        f3Sum (n + 1) (fun i => f ((n - i) + 1)) := by
      apply f3Sum_congr
      intro i hi
      rw [nat_succ_sub_of_le (nat_le_of_lt_succ hi)]
    rw [hL, hEq, f3Sum_rev n (fun j => f (j + 1)), f3Add_comm, ← f3Sum_shift_first (n + 1) f]

private theorem f3Sum_mul_right (n : Nat) (f : Nat → Fin 3) (c : Fin 3) :
    f3Sum n (fun i => f3Mul (f i) c) = f3Mul (f3Sum n f) c := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [f3Sum]
    rw [ih, f3Add_mul]

private theorem f3Sum_mul_left (n : Nat) (c : Fin 3) (f : Nat → Fin 3) :
    f3Sum n (fun i => f3Mul c (f i)) = f3Mul c (f3Sum n f) := by
  induction n with
  | zero =>
    change f3Zero = f3Mul c f3Zero
    rw [f3Mul_comm c f3Zero]; rfl
  | succ k ih =>
    dsimp only [f3Sum]
    rw [ih, f3Mul_add]

/-- Polynomial addition, convolution, and cube in normal-form representation `Nat → Fin 3`. -/
def poly3Add (P Q : Nat → Fin 3) (k : Nat) : Fin 3 := f3Add (P k) (Q k)

def poly3Conv (P Q : Nat → Fin 3) (k : Nat) : Fin 3 :=
  f3Sum (k + 1) (fun i => f3Mul (P i) (Q (k - i)))

def poly3Cube (P : Nat → Fin 3) (k : Nat) : Fin 3 :=
  poly3Conv (poly3Conv P P) P k

private theorem poly3Conv_comm (P Q : Nat → Fin 3) (k : Nat) :
    poly3Conv P Q k = poly3Conv Q P k := by
  dsimp only [poly3Conv]
  rw [← f3Sum_rev k (fun i => f3Mul (Q i) (P (k - i)))]
  apply f3Sum_congr
  intro i hi
  rw [nat_sub_sub_cancel (nat_le_of_lt_succ hi), f3Mul_comm]

private theorem poly3Conv_congr_left (P1 P2 Q : Nat → Fin 3) (k : Nat)
    (h : ∀ j, j ≤ k → P1 j = P2 j) :
    poly3Conv P1 Q k = poly3Conv P2 Q k := by
  dsimp only [poly3Conv]
  apply f3Sum_congr
  intro i hi
  rw [h i (Nat.pred_le_pred hi)]

private theorem poly3Conv_congr_right (P Q1 Q2 : Nat → Fin 3) (k : Nat)
    (h : ∀ j, j ≤ k → Q1 j = Q2 j) :
    poly3Conv P Q1 k = poly3Conv P Q2 k := by
  rw [poly3Conv_comm P Q1 k, poly3Conv_comm P Q2 k]
  exact poly3Conv_congr_left Q1 Q2 P k h

private theorem poly3Conv_add_left (P Q R : Nat → Fin 3) (k : Nat) :
    poly3Conv (poly3Add P Q) R k = f3Add (poly3Conv P R k) (poly3Conv Q R k) := by
  dsimp only [poly3Conv, poly3Add]
  rw [← f3Sum_add]
  apply f3Sum_congr
  intro i _
  exact f3Add_mul (P i) (Q i) (R (k - i))

private theorem poly3Conv_add_right (P Q R : Nat → Fin 3) (k : Nat) :
    poly3Conv P (poly3Add Q R) k = f3Add (poly3Conv P Q k) (poly3Conv P R k) := by
  rw [poly3Conv_comm P (poly3Add Q R), poly3Conv_add_left,
      poly3Conv_comm Q P, poly3Conv_comm R P]

/-- Triangular double-sum swap over `Fin 3` proving exact associativity of polynomial convolution. -/
private theorem f3Sum_tri_swap (F : Nat → Nat → Fin 3) :
    ∀ k : Nat,
      f3Sum (k + 1) (fun j => f3Sum (j + 1) (fun i => F i (j - i))) =
      f3Sum (k + 1) (fun i => f3Sum ((k - i) + 1) (fun t => F i t))
  | 0 => rfl
  | k + 1 => by
    change f3Add (f3Sum (k + 1) (fun j => f3Sum (j + 1) (fun i => F i (j - i))))
                 (f3Sum (k + 2) (fun i => F i ((k + 1) - i))) =
           f3Add (f3Sum (k + 1) (fun i => f3Sum (((k + 1) - i) + 1) (fun t => F i t)))
                 (f3Sum (((k + 1) - (k + 1)) + 1) (fun t => F (k + 1) t))
    rw [f3Sum_tri_swap F k]
    have hR : f3Sum (k + 1) (fun i => f3Sum (((k + 1) - i) + 1) (fun t => F i t)) =
        f3Add (f3Sum (k + 1) (fun i => f3Sum ((k - i) + 1) (fun t => F i t)))
              (f3Sum (k + 1) (fun i => F i ((k + 1) - i))) := by
      rw [← f3Sum_add]
      apply f3Sum_congr
      intro i hi
      rw [nat_succ_sub_of_le (nat_le_of_lt_succ hi)]
      rfl
    have hLast : f3Sum (k + 2) (fun i => F i ((k + 1) - i)) =
        f3Add (f3Sum (k + 1) (fun i => F i ((k + 1) - i))) (F (k + 1) 0) := by
      change f3Add (f3Sum (k + 1) (fun i => F i ((k + 1) - i))) (F (k + 1) ((k + 1) - (k + 1))) = _
      rw [nat_sub_self (k + 1)]
    have hEnd : f3Sum (((k + 1) - (k + 1)) + 1) (fun t => F (k + 1) t) = F (k + 1) 0 := by
      rw [nat_sub_self (k + 1)]
      change f3Add f3Zero (F (k + 1) 0) = F (k + 1) 0
      exact f3Add_zero_left _
    rw [hR, hLast, hEnd, f3Add_assoc]

private theorem nat_sub_add_eq_sub_sub (k i : Nat) : ∀ t : Nat, k - (i + t) = (k - i) - t
  | 0 => rfl
  | m + 1 => by
    change (k - (i + m)).pred = ((k - i) - m).pred
    rw [nat_sub_add_eq_sub_sub k i m]

private theorem poly3Conv_assoc (P Q R : Nat → Fin 3) (k : Nat) :
    poly3Conv (poly3Conv P Q) R k = poly3Conv P (poly3Conv Q R) k := by
  dsimp only [poly3Conv]
  have h1 : f3Sum (k + 1) (fun j => f3Mul (f3Sum (j + 1) (fun i => f3Mul (P i) (Q (j - i)))) (R (k - j))) =
      f3Sum (k + 1) (fun j => f3Sum (j + 1) (fun i => f3Mul (f3Mul (P i) (Q (j - i))) (R (k - j)))) := by
    apply f3Sum_congr
    intro j _
    exact (f3Sum_mul_right (j + 1) (fun i => f3Mul (P i) (Q (j - i))) (R (k - j))).symm
  rw [h1]
  have h2 : f3Sum (k + 1) (fun j => f3Sum (j + 1) (fun i => f3Mul (f3Mul (P i) (Q (j - i))) (R (k - j)))) =
      f3Sum (k + 1) (fun j => f3Sum (j + 1) (fun i => f3Mul (P i) (f3Mul (Q (j - i)) (R (k - (i + (j - i))))))) := by
    apply f3Sum_congr
    intro j _
    apply f3Sum_congr
    intro i hi
    have hij : i + (j - i) = j := by rw [Nat.add_comm i (j - i), nat_sub_add_cancel (nat_le_of_lt_succ hi)]
    rw [hij, f3Mul_assoc]
  rw [h2, f3Sum_tri_swap (fun i t => f3Mul (P i) (f3Mul (Q t) (R (k - (i + t))))) k]
  apply f3Sum_congr
  intro i _
  rw [f3Sum_mul_left]
  apply congrArg (f3Mul (P i))
  apply f3Sum_congr
  intro t _
  rw [nat_sub_add_eq_sub_sub k i t]

/-- **HEADLINE THEOREM 6 (`atg_char3_frobenius_additive`)**:
    Exact characteristic-3 Frobenius linearity `(x + y)³ = x³ + y³` simultaneously on:
    1. The finite residue ring `Fin 3` (with `x³ = x` and `x + x + x = 0`);
    2. Arbitrary-degree normal-form polynomials `P, Q : Nat → Fin 3` in `𝔽₃[x]` at EVERY degree `k`. -/
theorem atg_char3_frobenius_additive (a b : Fin 3) (P Q : Nat → Fin 3) (k : Nat) :
    f3Cube (f3Add a b) = f3Add (f3Cube a) (f3Cube b) ∧
    f3Cube a = a ∧
    f3Add (f3Add a a) a = f3Zero ∧
    poly3Cube (poly3Add P Q) k = f3Add (poly3Cube P k) (poly3Cube Q k) := by
  have hScalar : f3Cube (f3Add a b) = f3Add (f3Cube a) (f3Cube b) := by
    rw [f3Cube_eq_self, f3Cube_eq_self, f3Cube_eq_self]
  have hPoly : poly3Cube (poly3Add P Q) k = f3Add (poly3Cube P k) (poly3Cube Q k) := by
    dsimp only [poly3Cube]
    have hSq : ∀ j, j ≤ k →
        poly3Conv (poly3Add P Q) (poly3Add P Q) j =
        poly3Add (poly3Add (poly3Conv P P) (poly3Conv P Q))
                 (poly3Add (poly3Conv Q P) (poly3Conv Q Q)) j := by
      intro j _
      dsimp only [poly3Add]
      rw [poly3Conv_add_left, poly3Conv_add_right, poly3Conv_add_right]
    rw [poly3Conv_congr_left _ _ (poly3Add P Q) k hSq]
    rw [poly3Conv_add_left, poly3Conv_add_left, poly3Conv_add_left]
    rw [poly3Conv_add_right, poly3Conv_add_right, poly3Conv_add_right, poly3Conv_add_right]
    have hPQP : poly3Conv (poly3Conv P Q) P k = poly3Conv (poly3Conv P P) Q k := by
      rw [poly3Conv_assoc,
          poly3Conv_congr_right P (poly3Conv Q P) (poly3Conv P Q) k (fun j _ => poly3Conv_comm Q P j),
          ← poly3Conv_assoc]
    have hQPP : poly3Conv (poly3Conv Q P) P k = poly3Conv (poly3Conv P P) Q k := by
      rw [poly3Conv_congr_left (poly3Conv Q P) (poly3Conv P Q) P k (fun j _ => poly3Conv_comm Q P j)]
      exact hPQP
    have hPQQ : poly3Conv (poly3Conv P Q) Q k = poly3Conv (poly3Conv Q Q) P k := by
      rw [poly3Conv_assoc, poly3Conv_comm P (poly3Conv Q Q) k]
    have hQPQ : poly3Conv (poly3Conv Q P) Q k = poly3Conv (poly3Conv Q Q) P k := by
      rw [poly3Conv_congr_left (poly3Conv Q P) (poly3Conv P Q) Q k (fun j _ => poly3Conv_comm Q P j)]
      exact hPQQ
    rw [hPQP, hQPP, hPQQ, hQPQ]
    let A := poly3Conv (poly3Conv P P) P k
    let B := poly3Conv (poly3Conv P P) Q k
    let C := poly3Conv (poly3Conv Q Q) P k
    let D := poly3Conv (poly3Conv Q Q) Q k
    change f3Add (f3Add (f3Add A B) (f3Add B C)) (f3Add (f3Add B C) (f3Add C D)) = f3Add A D
    have hStep1 : f3Add (f3Add A B) (f3Add B C) = f3Add A (f3Add (f3Add B B) C) := by
      rw [f3Add_assoc A B (f3Add B C), ← f3Add_assoc B B C]
    have hStep2 : f3Add (f3Add B C) (f3Add C D) = f3Add B (f3Add (f3Add C C) D) := by
      rw [f3Add_assoc B C (f3Add C D), ← f3Add_assoc C C D]
    rw [hStep1, hStep2, f3Add_assoc A (f3Add (f3Add B B) C),
        f3Add2_interchange (f3Add B B) C B (f3Add (f3Add C C) D),
        f3Add_triple B, f3Add_zero_left,
        ← f3Add_assoc C (f3Add C C) D, f3Add_comm C (f3Add C C),
        f3Add_triple C, f3Add_zero_left]
  exact ⟨hScalar, f3Cube_eq_self a, f3Add_triple a, hPoly⟩

/-! ## 3. Fraction-Free Bareiss Determinant & Companion-Matrix Norm Multiplicativity (`M22`) -/

/-- Exact `2 × 2` integer matrix. -/
structure Mat2Z where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq, Repr

def Mat2Z.zero : Mat2Z := ⟨0, 0, 0, 0⟩
def Mat2Z.one  : Mat2Z := ⟨1, 0, 0, 1⟩

def Mat2Z.add (A B : Mat2Z) : Mat2Z :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

def Mat2Z.smul (c : Int) (A : Mat2Z) : Mat2Z :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

def Mat2Z.mul (A B : Mat2Z) : Mat2Z :=
  ⟨ A.a11 * B.a11 + A.a12 * B.a21,
    A.a11 * B.a12 + A.a12 * B.a22,
    A.a21 * B.a11 + A.a22 * B.a21,
    A.a21 * B.a12 + A.a22 * B.a22 ⟩

def Mat2Z.det (A : Mat2Z) : Int := A.a11 * A.a22 - A.a12 * A.a21
def Mat2Z.tr  (A : Mat2Z) : Int := A.a11 + A.a22

private theorem mat2z_eq {A B : Mat2Z}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A with
  | mk a11 a12 a21 a22 =>
    cases B with
    | mk b11 b12 b21 b22 =>
      dsimp only at h11 h12 h21 h22
      rw [h11, h12, h21, h22]

/-- Exact `3 × 3` integer matrix for certifying the one-step Bareiss exact-divisibility identity. -/
structure Mat3Z where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
deriving DecidableEq, Repr

def Mat3Z.det (M : Mat3Z) : Int :=
  M.a11 * (M.a22 * M.a33 - M.a23 * M.a32) -
  M.a12 * (M.a21 * M.a33 - M.a23 * M.a31) +
  M.a13 * (M.a21 * M.a32 - M.a22 * M.a31)

/-- Fraction-free Bareiss `2 × 2` pivot-reduced minor determinant of a `3 × 3` matrix. -/
def Mat3Z.bareissPivotDet (M : Mat3Z) : Int :=
  (M.a11 * M.a22 - M.a12 * M.a21) * (M.a11 * M.a33 - M.a13 * M.a31) -
  (M.a11 * M.a23 - M.a13 * M.a21) * (M.a11 * M.a32 - M.a12 * M.a31)

private theorem int_expand_prod_add (a b c d : Int) :
    (a + b) * (c + d) = (a * c + a * d) + (b * c + b * d) := by
  rw [int_add_mul, int_mul_add, int_mul_add]

private theorem int_sub_cancel_common (x y z : Int) : (x + y) - (x + z) = y - z := by
  rw [int_sub_eq_add_neg, int_neg_add, int_add2_interchange x y (-x) (-z),
      int_add_right_neg x, int_zero_add]
  rfl

private theorem int_det2_mul_core (a b c d e f g h : Int) :
    (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) =
    (a * d - b * c) * (e * h - f * g) := by
  have h1 : (a * e + b * g) * (c * f + d * h) =
      ((a * e) * (c * f) + (b * g) * (d * h)) +
      ((a * e) * (d * h) + (b * g) * (c * f)) := by
    rw [int_expand_prod_add, int_add2_interchange,
        int_add_comm ((a * e) * (d * h)) ((b * g) * (d * h)),
        ← int_add2_interchange, int_add_comm ((b * g) * (c * f))]
  have h2 : (a * f + b * h) * (c * e + d * g) =
      ((a * e) * (c * f) + (b * g) * (d * h)) +
      ((a * f) * (d * g) + (b * h) * (c * e)) := by
    rw [int_expand_prod_add]
    have hc1 : (a * f) * (c * e) = (a * e) * (c * f) := by
      rw [int_mul2_interchange a f c e, int_mul_comm f e, ← int_mul2_interchange a e c f]
    have hc2 : (b * h) * (d * g) = (b * g) * (d * h) := by
      rw [int_mul2_interchange b h d g, int_mul_comm h g, ← int_mul2_interchange b g d h]
    rw [hc1, hc2, int_add2_interchange,
        int_add_comm ((a * f) * (d * g)) ((b * g) * (d * h)),
        ← int_add2_interchange, int_add_comm ((b * h) * (c * e))]
  rw [h1, h2, int_sub_cancel_common]
  have hR : (a * d - b * c) * (e * h - f * g) =
      ((a * e) * (d * h) + (b * g) * (c * f)) -
      ((a * f) * (d * g) + (b * h) * (c * e)) := by
    rw [int_sub_mul, int_mul_sub, int_mul_sub]
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_neg_neg,
        int_add_comm (-(b * c * (e * h))) (b * c * (f * g)),
        int_add2_interchange (a * d * (e * h)) (-(a * d * (f * g))) (b * c * (f * g)) (-(b * c * (e * h)))]
    have m1 : (a * d) * (e * h) = (a * e) * (d * h) := int_mul2_interchange a d e h
    have m2 : (b * c) * (f * g) = (b * g) * (c * f) := by
      rw [int_mul_comm f g]; exact int_mul2_interchange b c g f
    have m3 : (a * d) * (f * g) = (a * f) * (d * g) := int_mul2_interchange a d f g
    have m4 : (b * c) * (e * h) = (b * h) * (c * e) := by
      rw [int_mul_comm e h]; exact int_mul2_interchange b c h e
    rw [m1, m2, m3, m4, int_sub_eq_add_neg, int_neg_add]
  exact hR.symm

private theorem int_bareiss3_core (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    (a11 * a22 - a12 * a21) * (a11 * a33 - a13 * a31) -
    (a11 * a23 - a13 * a21) * (a11 * a32 - a12 * a31) =
    a11 * (a11 * (a22 * a33 - a23 * a32) -
           a12 * (a21 * a33 - a23 * a31) +
           a13 * (a21 * a32 - a22 * a31)) := by
  have hP1 : (a11 * a22 - a12 * a21) * (a11 * a33 - a13 * a31) =
      (a11 * a11 * (a22 * a33) + (a12 * a21) * (a13 * a31)) +
      (-(a11 * (a13 * (a22 * a31))) + -(a11 * (a12 * (a21 * a33)))) := by
    rw [int_sub_mul, int_mul_sub, int_mul_sub,
        int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_neg_neg]
    have t1 : (a11 * a22) * (a11 * a33) = a11 * a11 * (a22 * a33) :=
      int_mul2_interchange a11 a22 a11 a33
    have t2 : (a11 * a22) * (a13 * a31) = a11 * (a13 * (a22 * a31)) := by
      rw [int_mul_assoc a11 a22 (a13 * a31), ← int_mul_assoc a22 a13 a31,
          int_mul_comm a22 a13, int_mul_assoc a13 a22 a31]
    have t3 : (a12 * a21) * (a11 * a33) = a11 * (a12 * (a21 * a33)) := by
      rw [int_mul_comm (a12 * a21) (a11 * a33), int_mul_assoc a11 a33 (a12 * a21),
          int_mul_comm a33 (a12 * a21), int_mul_assoc a12 a21 a33]
    rw [t1, t2, t3,
        int_add_comm (-(a11 * (a12 * (a21 * a33)))) (a12 * a21 * (a13 * a31)),
        int_add2_interchange]
  have hP2 : (a11 * a23 - a13 * a21) * (a11 * a32 - a12 * a31) =
      (a11 * a11 * (a23 * a32) + (a12 * a21) * (a13 * a31)) +
      (-(a11 * (a12 * (a23 * a31))) + -(a11 * (a13 * (a21 * a32)))) := by
    rw [int_sub_mul, int_mul_sub, int_mul_sub,
        int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_neg_neg]
    have t1 : (a11 * a23) * (a11 * a32) = a11 * a11 * (a23 * a32) :=
      int_mul2_interchange a11 a23 a11 a32
    have t2 : (a11 * a23) * (a12 * a31) = a11 * (a12 * (a23 * a31)) := by
      rw [int_mul_assoc a11 a23 (a12 * a31), ← int_mul_assoc a23 a12 a31,
          int_mul_comm a23 a12, int_mul_assoc a12 a23 a31]
    have t3 : (a13 * a21) * (a11 * a32) = a11 * (a13 * (a21 * a32)) := by
      rw [int_mul_comm (a13 * a21) (a11 * a32), int_mul_assoc a11 a32 (a13 * a21),
          int_mul_comm a32 (a13 * a21), int_mul_assoc a13 a21 a32]
    have t4 : (a13 * a21) * (a12 * a31) = (a12 * a21) * (a13 * a31) := by
      rw [int_mul2_interchange a13 a21 a12 a31, int_mul_comm a13 a12,
          ← int_mul2_interchange a12 a21 a13 a31]
    rw [t1, t2, t3, t4,
        int_add_comm (-(a11 * (a13 * (a21 * a32)))) (a12 * a21 * (a13 * a31)),
        int_add2_interchange]
  rw [hP1, hP2]
  rw [int_sub_eq_add_neg, int_neg_add, int_neg_add, int_neg_add, int_neg_neg, int_neg_neg]
  rw [int_add2_interchange]
  have hC : (a11 * a11 * (a22 * a33) + (a12 * a21) * (a13 * a31)) +
            (-(a11 * a11 * (a23 * a32)) + -((a12 * a21) * (a13 * a31))) =
            a11 * (a11 * (a22 * a33 - a23 * a32)) := by
    rw [int_add2_interchange, int_add_right_neg, int_add_zero,
        int_mul_assoc a11 a11 (a22 * a33), int_mul_assoc a11 a11 (a23 * a32),
        ← int_mul_neg, ← int_mul_add, ← int_mul_neg, ← int_mul_add]
    rfl
  have hRest : (-(a11 * (a13 * (a22 * a31))) + -(a11 * (a12 * (a21 * a33)))) +
               (a11 * (a12 * (a23 * a31)) + a11 * (a13 * (a21 * a32))) =
               a11 * (-(a12 * (a21 * a33 - a23 * a31)) + a13 * (a21 * a32 - a22 * a31)) := by
    rw [int_add2_interchange, int_add_comm (-(a11 * (a13 * (a22 * a31)))) (a11 * (a12 * (a23 * a31))),
        int_add_comm (-(a11 * (a12 * (a21 * a33)))) (a11 * (a13 * (a21 * a32))),
        int_add2_interchange, int_add_comm (-(a11 * (a13 * (a22 * a31)))) (-(a11 * (a12 * (a21 * a33)))),
        int_add2_interchange]
    have h12 : a11 * (a12 * (a23 * a31)) + -(a11 * (a12 * (a21 * a33))) =
        a11 * -(a12 * (a21 * a33 - a23 * a31)) := by
      rw [int_mul_sub, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
          int_mul_add, int_mul_neg, int_add_comm]
    have h13 : a11 * (a13 * (a21 * a32)) + -(a11 * (a13 * (a22 * a31))) =
        a11 * (a13 * (a21 * a32 - a22 * a31)) := by
      rw [int_mul_sub, int_sub_eq_add_neg, int_mul_add, int_mul_neg]
    rw [h12, h13, ← int_mul_add]
  rw [hC, hRest, ← int_mul_add, ← int_add_assoc]
  rfl

private theorem mat2z_det_mul (A B : Mat2Z) :
    Mat2Z.det (Mat2Z.mul A B) = Mat2Z.det A * Mat2Z.det B := by
  cases A with
  | mk a11 a12 a21 a22 =>
    cases B with
    | mk b11 b12 b21 b22 =>
      exact int_det2_mul_core a11 a12 a21 a22 b11 b12 b21 b22

/-- **HEADLINE THEOREM 7 (`bareiss_det2_mul_exact`)**:
    1. Exact `2 × 2` integer determinant multiplicativity `det(A · B) = det(A) · det(B)` (zero float drift);
    2. Exact `3 × 3` one-step Bareiss / Sylvester fraction-free pivot-divisibility identity:
       `bareissPivotDet(M) = M.a11 * det(M)` (certifying exact zero-remainder division by pivot). -/
theorem bareiss_det2_mul_exact (A B : Mat2Z) (M : Mat3Z) :
    Mat2Z.det (Mat2Z.mul A B) = Mat2Z.det A * Mat2Z.det B ∧
    M.bareissPivotDet = M.a11 * M.det := by
  refine ⟨mat2z_det_mul A B, ?_⟩
  cases M with
  | mk m11 m12 m13 m21 m22 m23 m31 m32 m33 =>
    exact int_bareiss3_core m11 m12 m13 m21 m22 m23 m31 m32 m33

/-- Companion matrix `C_f` of the monic quadratic `f(x) = x² + c1*x + c0`. -/
def companionMat2 (c0 c1 : Int) : Mat2Z := ⟨0, -c0, 1, -c1⟩

/-- Multiplication-by-`α = a0 + a1·θ` companion representation `M_α = a0·I + a1·C_f`
    in the quadratic order `ℤ[x]/(x² + c1·x + c0)`. -/
def companionMulMat2 (c0 c1 a0 a1 : Int) : Mat2Z :=
  Mat2Z.add (Mat2Z.smul a0 Mat2Z.one) (Mat2Z.smul a1 (companionMat2 c0 c1))

/-- Exact quadratic-quotient ring multiplication `(a0 + a1 θ)(b0 + b1 θ) mod (θ² + c1 θ + c0)`. -/
def quadMul0 (c0 a0 a1 b0 b1 : Int) : Int := a0 * b0 - c0 * (a1 * b1)
def quadMul1 (c1 a0 a1 b0 b1 : Int) : Int := a0 * b1 + a1 * b0 - c1 * (a1 * b1)

/-- **HEADLINE THEOREM 8 (`bareiss_companion_norm_invariant`)**:
    For EVERY monic quadratic `f(x) = x² + c1·x + c0 ∈ ℤ[x]`, EVERY `α = a0 + a1·θ`,
    `β = b0 + b1·θ`, and EVERY invertible change-of-basis pair `P · Q = I`:
    1. Exact ring homomorphism `M_α · M_β = M_{α ·_f β}`;
    2. Exact closed-form algebraic field norm `det(M_α) = a0² - c1·a0·a1 + c0·a1²`;
    3. Exact norm multiplicativity `det(M_{α ·_f β}) = det(M_α) · det(M_β)`;
    4. Exact Cayley–Hamilton annihilation `C_f² + c1·C_f + c0·I = 0`;
    5. Exact basis-change invariance `P · Q = I → det(P · M_α · Q) = det(M_α)`. -/
theorem bareiss_companion_norm_invariant (c0 c1 a0 a1 b0 b1 : Int) (P Q : Mat2Z) :
    Mat2Z.mul (companionMulMat2 c0 c1 a0 a1) (companionMulMat2 c0 c1 b0 b1) =
      companionMulMat2 c0 c1 (quadMul0 c0 a0 a1 b0 b1) (quadMul1 c1 a0 a1 b0 b1) ∧
    Mat2Z.det (companionMulMat2 c0 c1 a0 a1) =
      a0 * a0 - c1 * (a0 * a1) + c0 * (a1 * a1) ∧
    Mat2Z.det (companionMulMat2 c0 c1 (quadMul0 c0 a0 a1 b0 b1) (quadMul1 c1 a0 a1 b0 b1)) =
      Mat2Z.det (companionMulMat2 c0 c1 a0 a1) * Mat2Z.det (companionMulMat2 c0 c1 b0 b1) ∧
    Mat2Z.add (Mat2Z.add (Mat2Z.mul (companionMat2 c0 c1) (companionMat2 c0 c1))
                         (Mat2Z.smul c1 (companionMat2 c0 c1)))
              (Mat2Z.smul c0 Mat2Z.one) = Mat2Z.zero ∧
    (Mat2Z.mul P Q = Mat2Z.one →
      Mat2Z.det (Mat2Z.mul (Mat2Z.mul P (companionMulMat2 c0 c1 a0 a1)) Q) =
      Mat2Z.det (companionMulMat2 c0 c1 a0 a1)) := by
  have hSimp : ∀ x0 x1 : Int,
      companionMulMat2 c0 c1 x0 x1 = ⟨x0, -(x1 * c0), x1, x0 - x1 * c1⟩ := by
    intro x0 x1
    dsimp only [companionMulMat2, companionMat2, Mat2Z.add, Mat2Z.smul, Mat2Z.one]
    apply mat2z_eq
    · dsimp only; rw [int_mul_one, int_mul_zero, int_add_zero]
    · dsimp only; rw [int_mul_zero, int_zero_add, int_mul_neg]
    · dsimp only; rw [int_mul_zero, int_zero_add, int_mul_one]
    · dsimp only; rw [int_mul_one, int_mul_neg]; rfl
  have hHom : Mat2Z.mul (companionMulMat2 c0 c1 a0 a1) (companionMulMat2 c0 c1 b0 b1) =
      companionMulMat2 c0 c1 (quadMul0 c0 a0 a1 b0 b1) (quadMul1 c1 a0 a1 b0 b1) := by
    rw [hSimp a0 a1, hSimp b0 b1, hSimp]
    dsimp only [Mat2Z.mul, quadMul0, quadMul1]
    apply mat2z_eq
    · dsimp only
      rw [int_neg_mul, int_sub_eq_add_neg, int_mul_assoc a1 c0 b1,
          int_mul_comm c0 b1, ← int_mul_assoc a1 b1 c0, int_mul_comm (a1 * b1) c0]
    · dsimp only
      rw [int_mul_neg, int_neg_mul, int_mul_sub, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
          int_sub_mul, int_add_mul, int_sub_eq_add_neg, int_neg_add, int_neg_add, int_neg_neg]
      have t1 : a0 * (b1 * c0) = a0 * b1 * c0 := (int_mul_assoc a0 b1 c0).symm
      have t2 : a1 * c0 * b0 = a1 * b0 * c0 := by
        rw [int_mul_assoc a1 c0 b0, int_mul_comm c0 b0, ← int_mul_assoc a1 b0 c0]
      have t3 : a1 * c0 * (b1 * c1) = c1 * (a1 * b1) * c0 := by
        rw [int_mul2_interchange a1 c0 b1 c1, int_mul_comm c0 c1,
            ← int_mul_assoc (a1 * b1) c1 c0, int_mul_comm (a1 * b1) c1]
      rw [t1, t2, t3, int_add_assoc]
    · dsimp only
      rw [int_sub_mul, int_sub_eq_add_neg, int_sub_eq_add_neg,
          int_add_comm (a1 * b0), int_add_assoc, int_add_comm (-(a1 * c1 * b1)) (a1 * b0),
          ← int_add_assoc, int_mul_assoc a1 c1 b1, int_mul_comm c1 b1,
          ← int_mul_assoc a1 b1 c1, int_mul_comm (a1 * b1) c1]
    · dsimp only
      rw [int_mul_neg, int_sub_mul, int_mul_sub, int_mul_sub,
          int_sub_mul, int_add_mul,
          int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
          int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
          int_neg_add, int_neg_add, int_neg_add, int_neg_neg, int_neg_neg]
      have s1 : a1 * (b1 * c0) = c0 * (a1 * b1) := by
        rw [← int_mul_assoc, int_mul_comm (a1 * b1) c0]
      have s2 : a0 * (b1 * c1) = a0 * b1 * c1 := (int_mul_assoc a0 b1 c1).symm
      have s3 : a1 * c1 * b0 = a1 * b0 * c1 := by
        rw [int_mul_assoc a1 c1 b0, int_mul_comm c1 b0, ← int_mul_assoc a1 b0 c1]
      have s4 : a1 * c1 * (b1 * c1) = c1 * (a1 * b1) * c1 := by
        rw [int_mul2_interchange a1 c1 b1 c1, ← int_mul_assoc (a1 * b1) c1 c1,
            int_mul_comm (a1 * b1) c1]
      rw [s1, s2, s3, s4]
      let X := a0 * b0
      let Y := -(c0 * (a1 * b1))
      let U := -(a0 * b1 * c1)
      let V := -(a1 * b0 * c1)
      let W := c1 * (a1 * b1) * c1
      change Y + ((X + U) + (V + W)) = (X + Y) + ((U + V) + W)
      rw [int_add_assoc X U (V + W), ← int_add_assoc U V W,
          int_add_comm Y (X + ((U + V) + W)), int_add_assoc X ((U + V) + W) Y,
          int_add_comm ((U + V) + W) Y, ← int_add_assoc X Y ((U + V) + W)]
  have hDet : Mat2Z.det (companionMulMat2 c0 c1 a0 a1) =
      a0 * a0 - c1 * (a0 * a1) + c0 * (a1 * a1) := by
    rw [hSimp a0 a1]
    dsimp only [Mat2Z.det]
    rw [int_mul_sub, int_neg_mul, int_sub_eq_add_neg, int_neg_neg,
        ← int_mul_assoc a0 a1 c1, int_mul_comm (a0 * a1) c1,
        int_mul_assoc a1 c0 a1, int_mul_comm c0 a1, ← int_mul_assoc a1 a1 c0,
        int_mul_comm (a1 * a1) c0]
  have hDetMul :
      Mat2Z.det (companionMulMat2 c0 c1 (quadMul0 c0 a0 a1 b0 b1) (quadMul1 c1 a0 a1 b0 b1)) =
      Mat2Z.det (companionMulMat2 c0 c1 a0 a1) * Mat2Z.det (companionMulMat2 c0 c1 b0 b1) := by
    rw [← hHom]
    exact mat2z_det_mul _ _
  have hCH : Mat2Z.add (Mat2Z.add (Mat2Z.mul (companionMat2 c0 c1) (companionMat2 c0 c1))
                                  (Mat2Z.smul c1 (companionMat2 c0 c1)))
                       (Mat2Z.smul c0 Mat2Z.one) = Mat2Z.zero := by
    dsimp only [companionMat2, Mat2Z.add, Mat2Z.mul, Mat2Z.smul, Mat2Z.one, Mat2Z.zero]
    apply mat2z_eq
    · dsimp only
      rw [int_zero_mul, int_mul_zero, int_mul_one, int_mul_one,
          int_zero_add, int_add_zero, int_add_left_neg]
    · dsimp only
      rw [int_zero_mul, int_mul_zero, int_zero_add, int_add_zero,
          int_mul_neg, int_neg_mul, int_neg_neg, int_mul_neg, int_mul_comm c1 c0, int_add_right_neg]
    · dsimp only
      rw [int_mul_zero, int_mul_one, int_mul_one, int_zero_add, int_mul_zero, int_add_zero,
          int_add_left_neg]
    · dsimp only
      rw [int_one_mul, int_mul_one, int_mul_neg, int_neg_mul, int_neg_neg, int_mul_neg,
          int_add_assoc (-c0) (c1 * c1) (-(c1 * c1)), int_add_right_neg, int_add_zero,
          int_add_left_neg]
  have hSim : Mat2Z.mul P Q = Mat2Z.one →
      Mat2Z.det (Mat2Z.mul (Mat2Z.mul P (companionMulMat2 c0 c1 a0 a1)) Q) =
      Mat2Z.det (companionMulMat2 c0 c1 a0 a1) := by
    intro hPQ
    have hD1 := mat2z_det_mul (Mat2Z.mul P (companionMulMat2 c0 c1 a0 a1)) Q
    have hD2 := mat2z_det_mul P (companionMulMat2 c0 c1 a0 a1)
    have hDPQ := mat2z_det_mul P Q
    rw [hPQ] at hDPQ
    have hOne : Mat2Z.det Mat2Z.one = 1 := rfl
    rw [hOne] at hDPQ
    rw [hD1, hD2, int_mul_assoc, int_mul_comm (Mat2Z.det (companionMulMat2 c0 c1 a0 a1)) (Mat2Z.det Q),
        ← int_mul_assoc, ← hDPQ, int_one_mul]
  exact ⟨hHom, hDet, hDetMul, hCH, hSim⟩

end DAS.MathToolkit.M25
