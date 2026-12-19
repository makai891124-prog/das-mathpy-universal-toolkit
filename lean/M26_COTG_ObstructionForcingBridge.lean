/-!
# M26_COTG_ObstructionForcingBridge.lean

**COHOMOLOGICAL OBSTRUCTION & FORCING BRIDGE (`COTG-Core`)**

Zero-import, **literal zero-axiom** (`[]` — zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero custom axioms, 100% kernel-checked constructive proofs)
Lean 4.36.0 formalization unifying `finite-simple-group-obstruction-forcing`,
`das-unified-ql-agi` (TCOP), and `das-mobius-forcing-confinement`:

1. **Universal Local-Chart → Cohomology Flux → Global Impossibility Functor**:
   - `cotg_local_overlap_obstruction_forbids_lift`: Abstract contravariant presheaf/chart
     obstruction theorem over any context site (`δ(s_i, s_j) ≠ 0 → ¬ ∃ global lift`);
   - `cotg_z2_holonomy_gauge_invariant` & `cotg_twisted_holonomy_no_section`: Exact `ℤ₂`
     cyclic torsor gauge invariance of first Stiefel–Whitney holonomy `w₁ = t₀₁·t₁₂·t₂₀`,
     exact descent equivalence `HasGlobalSection ↔ w₁ = +1`, and unconditional impossibility
     of any global section when `w₁ = -1`;
   - `cotg_schur_commutator_flux_gauge_invariant`: For ANY group `G`, ANY abelian coefficient
     group `A`, ANY normalized 2-cocycles `α, β ∈ Z²(G, A)`, and ANY commuting pair `gh = hg`,
     coboundary twisting strictly preserves the commuting-pair Schur flux
     `ω_α(g, h) = α(g, h) · α(h, g)⁻¹`, so non-trivial flux unconditionally forbids coboundaries;

2. **Bidirectional Spectral Forcing Chisel & Lorentzian vs CAT(0) Geometry**:
   - `cotg_forcing_chisel_sandwich`: Constructive exact-`Nat` bidirectional forcing pinch for
     arbitrary projective character-degree multisets `ds = [d₁, ..., d_r]` with local obstruction
     floor `d_i ≥ m` and Plancherel budget `G = ∑ d_i²`:
     * Class-count ceiling `r · m² ≤ G`;
     * Local floor `L₁ = G · m² ≤ S₄`;
     * Exact Cauchy–Schwarz hierarchy `L₁ ≤ L₂ ≤ S₄` (`r · (G · m²) ≤ G² ≤ r · S₄`);
     * Exact simplex extreme-point upper jaw `S₄ ≤ (G - (r - 1) m²)² + (r - 1) m⁴`;
     * Exact Hölder `p = 3` pinch `G³ ≤ r · S₃²` and zero-1D-leakage under `m ≥ 2, m ∣ d_i`;
   - `cotg_mk_lorentzian_inertia_obstruction`: Exact proof over the infinite rank-2 modular
     diamond lattice family `M_k` (`k + 2` points, zero-sum test vector `c = (-k, -k, 2, ..., 2)`)
     that the Schoenberg quadratic form evaluates identically to `Q(M_k) = 4k(k - 2) > 0` for
     ALL `k ≥ 3`, while EVERY `ℤ^n` point configuration obeys `Q ≤ 0`, unconditionally ruling
     out any scaled Euclidean embedding of `(M_k, √d)` into `ℤ^n` (hence `ℚ^n`);

3. **Combinatorial LP-Dual / Farkas Forcing Certificate**:
   - `cotg_farkas_two_domination_lower_bound`: Pure zero-axiom `Nat` proof that on ANY finite
     symmetric graph `(Fin n, adj)`, if nonnegative dual packing weights `y : Fin n → Nat`
     obey `∀ u, 2 · y u + ∑_{w ~ u} y w ≤ C`, then EVERY 2-dominating set `D` satisfies
     `2 · ∑_v y v ≤ C · |D|` (turning LP duality into a linear-time kernel forcing certificate
     with zero exponential search!).

Zero external imports, zero custom axioms, literal zero axioms `[]`.
-/

namespace DAS.MathToolkit.M26

/-! ## 0. Self-Contained Zero-Axiom `Nat`, `Int`, `List` & `Decidable` Micro-Kernel (`[]`) -/

private theorem ite_pos_clean {α : Type u} {P : Prop} [d : Decidable P] (h : P) (a b : α) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_neg_clean {α : Type u} {P : Prop} [d : Decidable P] (h : ¬ P) (a b : α) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem fin_eq {n : Nat} {i j : Fin n} (h : i.val = j.val) : i = j := by
  cases i with
  | mk _ _ =>
    cases j with
    | mk _ _ =>
      dsimp only at h
      cases h
      rfl

private theorem list_length_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_length_map f xs)

private theorem list_mem_map_out {α β : Type} (f : α → β) {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], h => nomatch h
  | x :: _, .head _ => ⟨x, .head _, rfl⟩
  | _ :: _, .tail _ h =>
    match list_mem_map_out f h with
    | ⟨w, hw, heq⟩ => ⟨w, .tail _ hw, heq⟩

private theorem list_mem_map_in {α β : Type} (f : α → β) {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (list_mem_map_in f h)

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

private theorem nat_two_mul (k : Nat) : 2 * k = k + k := by
  change (1 + 1) * k = k + k
  rw [nat_add_mul, nat_one_mul]

private theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by change a ^ m = a ^ m * 1; rw [nat_mul_one]
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [nat_pow_add a m n, nat_mul_assoc]

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem nat_sq_eq (a : Nat) : a ^ 2 = a * a := by
  change (1 * a) * a = a * a; rw [nat_one_mul]

private theorem nat_cube_eq (a : Nat) : a ^ 3 = a * a * a := by
  change ((1 * a) * a) * a = a * a * a; rw [nat_one_mul]

private theorem nat_pow4_eq (a : Nat) : a ^ 4 = a ^ 2 * a ^ 2 := by
  rw [← nat_pow_add a 2 2]

private theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by change (0 - n).pred = 0; rw [nat_zero_sub n]; rfl

private theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by change ((a + 1) - (b + 1)).pred = (a - b).pred; rw [nat_succ_sub_succ a b]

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

private theorem nat_le_add_right (n : Nat) : ∀ t : Nat, n ≤ n + t
  | 0 => Nat.le_refl n
  | t + 1 => Nat.le_trans (nat_le_add_right n t) (Nat.le_succ (n + t))

private theorem nat_le_add_left (n m : Nat) : n ≤ m + n := by
  rw [Nat.add_comm m n]; exact nat_le_add_right n m

private theorem nat_add_le_add_left {b c : Nat} (h : b ≤ c) : ∀ a : Nat, a + b ≤ a + c
  | 0 => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | a + 1 => by rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_le_succ (nat_add_le_add_left h a)

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (nat_not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.pred_le_pred h))

private theorem nat_le_of_dvd {m d : Nat} (hd : 0 < d) (h : m ∣ d) : m ≤ d := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero => rw [hk] at hd; exact False.elim (nat_not_lt_zero 0 hd)
  | succ k' =>
    have h1 : m ≤ m * k' + m := nat_le_add_left m (m * k')
    have h2 : m * (k' + 1) = m * k' + m := rfl
    rw [hk, h2]; exact h1

private theorem nat_dichotomy_add : ∀ b a : Nat, (∃ t, a = b + t) ∨ (∃ t, b = a + (t + 1))
  | 0, a => Or.inl ⟨a, (Nat.zero_add a).symm⟩
  | b + 1, 0 => Or.inr ⟨b, (Nat.zero_add (b + 1)).symm⟩
  | b + 1, a + 1 =>
    match nat_dichotomy_add b a with
    | Or.inl ⟨t, ht⟩ => Or.inl ⟨t, by rw [ht, Nat.succ_add]⟩
    | Or.inr ⟨t, ht⟩ => Or.inr ⟨t, by rw [ht, Nat.succ_add]⟩

private theorem nat_add2_interchange (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private theorem nat_mul2_interchange (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc a b (c * d), ← nat_mul_assoc b c d, Nat.mul_comm b c,
      nat_mul_assoc c b d, ← nat_mul_assoc a c (b * d)]

private theorem nat_add_sq (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  rw [nat_sq_eq (a + b), nat_sq_eq a, nat_sq_eq b, nat_add_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm b a, nat_two_mul a, nat_add_mul, Nat.add_assoc (a * a) (a * b) (a * b + b * b),
      ← Nat.add_assoc (a * b) (a * b) (b * b), ← Nat.add_assoc (a * a) (a * b + a * b) (b * b)]

private theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hR : (b + t) ^ 2 + b ^ 2 = 2 * (b + t) * b + t ^ 2 := by
      have h2b : 2 * b * b = b ^ 2 + b ^ 2 := by
        rw [nat_two_mul b, nat_add_mul b b b, ← nat_sq_eq b]
      rw [nat_add_sq b t, Nat.mul_add 2 b t, nat_add_mul (2 * b) (2 * t) b, h2b,
          nat_mul_assoc 2 t b, Nat.mul_comm t b, ← nat_mul_assoc 2 b t]
      rw [Nat.add_assoc (b ^ 2 + 2 * b * t) (t ^ 2) (b ^ 2),
          Nat.add_comm (t ^ 2) (b ^ 2),
          ← Nat.add_assoc (b ^ 2 + 2 * b * t) (b ^ 2) (t ^ 2),
          Nat.add_assoc (b ^ 2) (2 * b * t) (b ^ 2),
          Nat.add_comm (2 * b * t) (b ^ 2),
          ← Nat.add_assoc (b ^ 2) (b ^ 2) (2 * b * t)]
    rw [hR]
    exact nat_le_add_right _ _
  · let u := t + 1
    have hR : a ^ 2 + (a + u) ^ 2 = 2 * a * (a + u) + u ^ 2 := by
      rw [nat_add_sq a u, Nat.mul_add (2 * a) a u,
          ← Nat.add_assoc (a ^ 2) (a ^ 2 + 2 * a * u) (u ^ 2),
          ← Nat.add_assoc (a ^ 2) (a ^ 2) (2 * a * u)]
      have h2a : 2 * a * a = a ^ 2 + a ^ 2 := by
        rw [nat_two_mul a, nat_add_mul a a a, ← nat_sq_eq a]
      rw [h2a]
    rw [hR]
    exact nat_le_add_right _ _

-- Zero-axiom Int commutative ring & order via Int.subNatNat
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

private theorem int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl

private theorem int_le_refl (x : Int) : x ≤ x := by
  change Int.NonNeg (x - x)
  rw [int_sub_eq_add_neg, int_add_right_neg]
  exact Int.NonNeg.mk 0

private theorem int_nonneg_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) := by
  cases ha with
  | mk na =>
    cases hb with
    | mk nb => exact Int.NonNeg.mk (na + nb)

private theorem int_nonneg_mul {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a * b) := by
  cases ha with
  | mk na =>
    cases hb with
    | mk nb => exact Int.NonNeg.mk (na * nb)

private theorem int_nonneg_sq : ∀ x : Int, Int.NonNeg (x * x)
  | .ofNat n => Int.NonNeg.mk (n * n)
  | .negSucc n => Int.NonNeg.mk ((n + 1) * (n + 1))

private theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change Int.NonNeg ((b + d) - (a + c))
  have hEq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_neg_add, int_add2_interchange b d (-a) (-c)]; rfl
  rw [hEq]
  exact int_nonneg_add hab hcd

private theorem int_nonneg_of_pos {a : Int} (h : a > 0) : Int.NonNeg a := by
  have h1 : Int.NonNeg (a - (0 + 1)) := h
  have h2 : Int.NonNeg 1 := Int.NonNeg.mk 1
  have h3 := int_nonneg_add h1 h2
  have hEq : (a - (0 + 1)) + 1 = a := by
    rw [int_zero_add, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]
  rw [hEq] at h3
  exact h3

private theorem int_not_pos_and_nonpos {a : Int} (hpos : a > 0) (hle : a ≤ 0) : False := by
  have h1 : Int.NonNeg (a - (0 + 1)) := hpos
  have h2 : Int.NonNeg (0 - a) := hle
  have hsum := int_nonneg_add h1 h2
  have hEq : (a - (0 + 1)) + (0 - a) = (-1 : Int) := by
    rw [int_zero_add, int_sub_eq_add_neg, int_sub_eq_add_neg, int_zero_add,
        int_add_comm a (-1), int_add_assoc (-1) a (-a), int_add_right_neg, int_add_zero]
  rw [hEq] at hsum
  cases hsum

private theorem int_exists_ofNat_of_nonneg : ∀ {z : Int}, Int.NonNeg z → ∃ n : Nat, z = Int.ofNat n
  | .ofNat n, _ => ⟨n, rfl⟩
  | .negSucc _, h => by cases h

private theorem int_mul_pos {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 := by
  rcases int_exists_ofNat_of_nonneg ha with ⟨na, hna⟩
  rcases int_exists_ofNat_of_nonneg hb with ⟨nb, hnb⟩
  have haEq : a = Int.ofNat (na + 1) := by
    have h1 := congrArg (· + 1) hna
    rw [int_zero_add, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero] at h1
    exact h1
  have hbEq : b = Int.ofNat (nb + 1) := by
    have h1 := congrArg (· + 1) hnb
    rw [int_zero_add, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero] at h1
    exact h1
  change Int.NonNeg (a * b - (0 + 1))
  rw [haEq, hbEq]
  change Int.NonNeg (Int.ofNat ((na + 1) * (nb + 1)) - 1)
  have hmul : (na + 1) * (nb + 1) = (na * nb + na + nb) + 1 := by
    rw [nat_add_mul, Nat.mul_add, nat_one_mul, nat_mul_one, ← Nat.add_assoc (na * nb + na) nb 1]
  rw [hmul]
  change Int.NonNeg ((((na * nb + na + nb : Nat) : Int) + 1) - 1)
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]
  exact Int.NonNeg.mk (na * nb + na + nb)

/-! ## 1. Universal Local-Chart → Cohomology Flux → Global Impossibility Functor -/

/-! ### 1a. Abstract Context Sites, Contravariant Presheaves & Gluing Obstruction -/

/-- A base site (preorder category) of local observation, measurement, or algebraic contexts. -/
structure ContextSite where
  Ctx : Type
  le : Ctx → Ctx → Prop
  le_refl : ∀ u, le u u
  le_trans : ∀ {u v w}, le u v → le v w → le u w

/-- A contravariant presheaf of local sections over a context site. -/
structure Presheaf (S : ContextSite) where
  Sec : S.Ctx → Type
  res : ∀ {u v : S.Ctx}, S.le v u → Sec u → Sec v
  res_id : ∀ {u : S.Ctx} (s : Sec u), res (S.le_refl u) s = s
  res_comp : ∀ {u v w : S.Ctx} (hvw : S.le w v) (huv : S.le v u) (s : Sec u),
    res hvw (res huv s) = res (S.le_trans hvw huv) s

/-- An indexed local-chart cover of a global context `top` with explicit pairwise overlaps. -/
structure ContextCover (S : ContextSite) where
  top : S.Ctx
  Idx : Type
  chart : Idx → S.Ctx
  chart_le_top : ∀ i, S.le (chart i) top
  overlap : Idx → Idx → S.Ctx
  overlap_le_left : ∀ i j, S.le (overlap i j) (chart i)
  overlap_le_right : ∀ i j, S.le (overlap i j) (chart j)

def IsGlobalLift {S : ContextSite} (P : Presheaf S) (cov : ContextCover S)
    (s : ∀ i : cov.Idx, P.Sec (cov.chart i)) (g : P.Sec cov.top) : Prop :=
  ∀ i : cov.Idx, P.res (cov.chart_le_top i) g = s i

/-- **HEADLINE THEOREM 1 (`cotg_local_overlap_obstruction_forbids_lift`)**:
    Universal contravariant presheaf gluing obstruction: if ANY single chart overlap `(i, j)`
    exhibits a restriction mismatch `res(s_i) ≠ res(s_j)`, then NO globally compatible section
    `g` over `cov.top` can exist! -/
theorem cotg_local_overlap_obstruction_forbids_lift
    {S : ContextSite} (P : Presheaf S) (cov : ContextCover S)
    (s : ∀ i : cov.Idx, P.Sec (cov.chart i))
    (i j : cov.Idx)
    (hobs : P.res (cov.overlap_le_left i j) (s i) ≠ P.res (cov.overlap_le_right i j) (s j)) :
    ¬ ∃ g : P.Sec cov.top, IsGlobalLift P cov s g := by
  intro ⟨g, hg⟩
  have hEq : P.res (cov.overlap_le_left i j) (s i) = P.res (cov.overlap_le_right i j) (s j) := by
    rw [← hg i, ← hg j, P.res_comp, P.res_comp]
  exact hobs hEq

/-! ### 1b. Exact `ℤ₂`-Torsor Holonomy Gauge Invariance & Forced Non-Existence (`w₁ = -1`) -/

/-- Sign unit predicate: `x ∈ {-1, +1}`. -/
def IsSign (x : Int) : Prop := x = 1 ∨ x = -1

private theorem isSign_mul {a b : Int} (ha : IsSign a) (hb : IsSign b) : IsSign (a * b) := by
  cases ha with
  | inl ha1 =>
    cases hb with
    | inl hb1 => rw [ha1, hb1]; exact Or.inl rfl
    | inr hb2 => rw [ha1, hb2]; exact Or.inr rfl
  | inr ha2 =>
    cases hb with
    | inl hb1 => rw [ha2, hb1]; exact Or.inr rfl
    | inr hb2 => rw [ha2, hb2]; exact Or.inl rfl

private theorem one_ne_neg_one : (1 : Int) ≠ (-1 : Int) := fun h => Int.noConfusion h

/-- A 3-chart cyclic `ℤ₂`-torsor with transition cocycles `t01, t12, t20 ∈ {±1}`. -/
structure CyclicZ2Torsor3 where
  t01 : Int
  t12 : Int
  t20 : Int
  h01 : IsSign t01
  h12 : IsSign t12
  h20 : IsSign t20

/-- First Stiefel–Whitney holonomy class `w₁ = t01 · t12 · t20 ∈ {±1}`. -/
def CyclicZ2Torsor3.holonomy (T : CyclicZ2Torsor3) : Int :=
  T.t01 * T.t12 * T.t20

def CyclicZ2Torsor3.HasGlobalSection (T : CyclicZ2Torsor3) : Prop :=
  ∃ s0 s1 s2 : Int,
    IsSign s0 ∧ IsSign s1 ∧ IsSign s2 ∧
    s1 = T.t01 * s0 ∧ s2 = T.t12 * s1 ∧ s0 = T.t20 * s2

def CyclicZ2Torsor3.gaugeTransform (T : CyclicZ2Torsor3)
    (g0 g1 g2 : Int) (hg0 : IsSign g0) (hg1 : IsSign g1) (hg2 : IsSign g2) : CyclicZ2Torsor3 where
  t01 := g1 * T.t01 * g0
  t12 := g2 * T.t12 * g1
  t20 := g0 * T.t20 * g2
  h01 := isSign_mul (isSign_mul hg1 T.h01) hg0
  h12 := isSign_mul (isSign_mul hg2 T.h12) hg1
  h20 := isSign_mul (isSign_mul hg0 T.h20) hg2

/-- **HEADLINE THEOREM 2 (`cotg_z2_holonomy_gauge_invariant`)**:
    First Stiefel–Whitney holonomy `w₁ = t01 · t12 · t20` is strictly invariant under EVERY
    local sign gauge transformation `(g0, g1, g2) ∈ {±1}³`. -/
theorem cotg_z2_holonomy_gauge_invariant (T : CyclicZ2Torsor3)
    (g0 g1 g2 : Int) (hg0 : IsSign g0) (hg1 : IsSign g1) (hg2 : IsSign g2) :
    (T.gaugeTransform g0 g1 g2 hg0 hg1 hg2).holonomy = T.holonomy := by
  dsimp only [CyclicZ2Torsor3.holonomy, CyclicZ2Torsor3.gaugeTransform]
  have hsq : ∀ g : Int, IsSign g → g * g = 1 := fun g hg => by
    cases hg with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
  calc ((g1 * T.t01 * g0) * (g2 * T.t12 * g1)) * (g0 * T.t20 * g2)
    _ = ((g1 * g1) * (g0 * g0) * (g2 * g2)) * (T.t01 * T.t12 * T.t20) := by
        -- Pure abelian-monoid rearrangement of the 9 factors
        have hA : (g1 * T.t01 * g0) * (g2 * T.t12 * g1) =
            ((g1 * g1) * (g0 * g2)) * (T.t01 * T.t12) := by
          rw [int_mul_assoc g1 T.t01 g0, int_mul_comm T.t01 g0, ← int_mul_assoc g1 g0 T.t01,
              int_mul_assoc g2 T.t12 g1, int_mul_comm T.t12 g1, ← int_mul_assoc g2 g1 T.t12,
              int_mul2_interchange (g1 * g0) T.t01 (g2 * g1) T.t12,
              int_mul_comm g2 g1, int_mul2_interchange g1 g0 g1 g2]
        have hB : g0 * T.t20 * g2 = (g0 * g2) * T.t20 := by
          rw [int_mul_assoc g0 T.t20 g2, int_mul_comm T.t20 g2, ← int_mul_assoc g0 g2 T.t20]
        rw [hA, hB, int_mul2_interchange ((g1 * g1) * (g0 * g2)) (T.t01 * T.t12) (g0 * g2) T.t20,
            int_mul_assoc (g1 * g1) (g0 * g2) (g0 * g2),
            int_mul2_interchange g0 g2 g0 g2, ← int_mul_assoc (g1 * g1) (g0 * g0) (g2 * g2)]
    _ = (1 * 1 * 1) * (T.t01 * T.t12 * T.t20) := by
        rw [hsq g1 hg1, hsq g0 hg0, hsq g2 hg2]
    _ = T.t01 * T.t12 * T.t20 := int_one_mul _

/-- **HEADLINE THEOREM 3 (`cotg_twisted_holonomy_no_section`)**:
    1. Exact descent equivalence: a cyclic `ℤ₂`-torsor admits a global section IF AND ONLY IF `w₁ = +1`;
    2. Whenever the torsor is topologically twisted (`w₁ = -1`), NO global section can exist! -/
theorem cotg_twisted_holonomy_no_section (T : CyclicZ2Torsor3) :
    (T.HasGlobalSection ↔ T.holonomy = 1) ∧
    (T.holonomy = -1 → ¬ T.HasGlobalSection) := by
  have hIff : T.HasGlobalSection ↔ T.holonomy = 1 := by
    cases T with
    | mk t01 t12 t20 h01 h12 h20 =>
      constructor
      · rintro ⟨s0, s1, s2, hs0, hs1, hs2, h1, h2, h3⟩
        dsimp only [CyclicZ2Torsor3.holonomy] at *
        have hLoop : s0 = (t01 * t12 * t20) * s0 := by
          rw [h1] at h2
          rw [h2] at h3
          calc s0
            _ = t20 * (t12 * (t01 * s0)) := h3
            _ = (t01 * t12 * t20) * s0 := by
                rw [← int_mul_assoc t20 t12 (t01 * s0), ← int_mul_assoc (t20 * t12) t01 s0,
                    int_mul_comm t20 t12, int_mul_comm (t12 * t20) t01, ← int_mul_assoc t01 t12 t20]
        cases hs0 with
        | inl hs =>
          rw [hs, int_mul_one] at hLoop
          exact hLoop.symm
        | inr hs =>
          rw [hs, int_mul_neg, int_mul_one] at hLoop
          have hNeg := congrArg (fun z => -z) hLoop
          rw [int_neg_neg, int_neg_neg] at hNeg
          exact hNeg.symm
      · intro hhol
        dsimp only [CyclicZ2Torsor3.holonomy] at hhol
        refine ⟨1, t01, t12 * t01, Or.inl rfl, h01, isSign_mul h12 h01, ?_, rfl, ?_⟩
        · exact (int_mul_one t01).symm
        · dsimp only
          have hRear : t20 * (t12 * t01) = t01 * t12 * t20 := by
            rw [int_mul_comm t20 (t12 * t01), int_mul_comm t12 t01]
          rw [hRear, hhol]
  refine ⟨hIff, fun hTwisted hSec => ?_⟩
  have hOne : T.holonomy = 1 := hIff.1 hSec
  rw [hTwisted] at hOne
  exact one_ne_neg_one hOne.symm

/-! ### 1c. Exact `H²(G, A)` Schur Commutator Flux Gauge Invariance -/

structure GroupStruct (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

structure AbelianGroup (A : Type) extends GroupStruct A where
  mul_comm : ∀ a b : A, mul a b = mul b a

private theorem grp_mul_left_cancel {G : Type} (gG : GroupStruct G) {a b c : G}
    (h : gG.mul a b = gG.mul a c) : b = c := by
  have h1 := congrArg (gG.mul (gG.inv a)) h
  rw [← gG.mul_assoc, ← gG.mul_assoc, gG.mul_left_inv, gG.one_mul, gG.one_mul] at h1
  exact h1

private theorem grp_inv_mul_rev {G : Type} (gG : GroupStruct G) (a b : G) :
    gG.inv (gG.mul a b) = gG.mul (gG.inv b) (gG.inv a) := by
  apply grp_mul_left_cancel gG (a := gG.mul a b)
  rw [gG.mul_right_inv, gG.mul_assoc, ← gG.mul_assoc b (gG.inv b), gG.mul_right_inv,
      gG.one_mul, gG.mul_right_inv]

private theorem ab_inv_mul {A : Type} (gA : AbelianGroup A) (a b : A) :
    gA.inv (gA.mul a b) = gA.mul (gA.inv a) (gA.inv b) := by
  rw [grp_inv_mul_rev gA.toGroupStruct, gA.mul_comm]

private theorem ab_cancel_common_left {A : Type} (gA : AbelianGroup A) (x y z : A) :
    gA.mul (gA.mul x y) (gA.inv (gA.mul x z)) = gA.mul y (gA.inv z) := by
  rw [ab_inv_mul gA, gA.mul_assoc x y, gA.mul_comm y (gA.mul (gA.inv x) (gA.inv z)),
      ← gA.mul_assoc x, ← gA.mul_assoc x (gA.inv x), gA.mul_right_inv,
      gA.one_mul, gA.mul_comm]

/-- A normalized 2-cocycle `α : G × G → A` with trivial `G`-action on abelian `A`. -/
structure TwoCocycle {G A : Type} (gG : GroupStruct G) (gA : AbelianGroup A) where
  val : G → G → A
  cocycle_law : ∀ g h k : G,
    gA.mul (val g h) (val (gG.mul g h) k) = gA.mul (val g (gG.mul h k)) (val h k)
  norm_left : ∀ g : G, val gG.one g = gA.one
  norm_right : ∀ g : G, val g gG.one = gA.one

def coboundaryFn {G A : Type} (gG : GroupStruct G) (gA : AbelianGroup A) (lam : G → A) (g h : G) : A :=
  gA.mul (gA.mul (lam g) (lam h)) (gA.inv (lam (gG.mul g h)))

def Cohomologous {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (alpha beta : TwoCocycle gG gA) : Prop :=
  ∃ lam : G → A, lam gG.one = gA.one ∧
    ∀ g h : G, beta.val g h = gA.mul (alpha.val g h) (coboundaryFn gG gA lam g h)

def IsCoboundary {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (alpha : TwoCocycle gG gA) : Prop :=
  ∃ lam : G → A, lam gG.one = gA.one ∧
    ∀ g h : G, alpha.val g h = coboundaryFn gG gA lam g h

/-- Antisymmetric Schur commuting-pair flux `ω_α(g, h) = α(g, h) · α(h, g)⁻¹`. -/
def commFlux {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (alpha : TwoCocycle gG gA) (g h : G) : A :=
  gA.mul (alpha.val g h) (gA.inv (alpha.val h g))

/-- **HEADLINE THEOREM 4 (`cotg_schur_commutator_flux_gauge_invariant`)**:
    1. Coboundary twisting strictly preserves the commuting-pair Schur flux `ω_α(g, h)`
       for EVERY commuting pair `g · h = h · g` in ANY group `G` and ANY abelian `A`;
    2. Consequently, any single commuting pair with `ω_α(g, h) ≠ 1` unconditionally proves
       `¬ IsCoboundary alpha` (`[α] ≠ 1 ∈ H²(G, A)`). -/
theorem cotg_schur_commutator_flux_gauge_invariant {G A : Type}
    {gG : GroupStruct G} {gA : AbelianGroup A}
    (alpha beta : TwoCocycle gG gA) {g h : G} (hcomm : gG.mul g h = gG.mul h g) :
    (Cohomologous alpha beta → commFlux beta g h = commFlux alpha g h) ∧
    (commFlux alpha g h ≠ gA.one → ¬ IsCoboundary alpha) := by
  have hSym : ∀ lam : G → A, coboundaryFn gG gA lam g h = coboundaryFn gG gA lam h g := by
    intro lam
    dsimp only [coboundaryFn]
    rw [hcomm, gA.mul_comm (lam g) (lam h)]
  constructor
  · rintro ⟨lam, _, hval⟩
    dsimp only [commFlux]
    rw [hval g h, hval h g, hSym lam, gA.mul_comm (alpha.val g h), gA.mul_comm (alpha.val h g)]
    exact ab_cancel_common_left gA (coboundaryFn gG gA lam h g) (alpha.val g h) (alpha.val h g)
  · intro hne ⟨lam, _, hval⟩
    apply hne
    dsimp only [commFlux]
    rw [hval g h, hval h g, hSym lam, gA.mul_right_inv]

/-! ## 2. Bidirectional Spectral Forcing Chisel & Lorentzian vs CAT(0) Geometry -/

/-! ### 2a. Constructive Exact-`Nat` Bidirectional Forcing Chisel (`L₁ ≤ L₂ ≤ S₄ ≤ U₄` & Hölder `p = 3`) -/

def sumPow (ds : List Nat) (k : Nat) : Nat :=
  match ds with
  | [] => 0
  | d :: rest => d ^ k + sumPow rest k

def sumList : List Nat → Nat
  | [] => 0
  | d :: rest => d + sumList rest

def sumSq (ds : List Nat) : Nat := sumPow ds 2

def sumProd {α : Type} (xs : List α) (f g : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x * g x + sumProd rest f g

private theorem cauchy_cross_step {α : Type} (xs : List α) (f g : α → Nat) (a b : Nat) :
    2 * (a * b) * sumProd xs f g ≤
    a ^ 2 * sumProd xs g g + b ^ 2 * sumProd xs f f := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    dsimp only [sumProd]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hstep : 2 * (a * b) * (f x * g x) ≤ a ^ 2 * (g x * g x) + b ^ 2 * (f x * f x) := by
      have h2 := nat_two_mul_le_sq_add_sq (a * g x) (b * f x)
      have hL : 2 * (a * g x) * (b * f x) = 2 * (a * b) * (f x * g x) := by
        rw [nat_mul_assoc 2 (a * g x) (b * f x),
            nat_mul2_interchange a (g x) b (f x), Nat.mul_comm (g x) (f x),
            ← nat_mul_assoc 2 (a * b) (f x * g x)]
      have hR : (a * g x) ^ 2 + (b * f x) ^ 2 = a ^ 2 * (g x * g x) + b ^ 2 * (f x * f x) := by
        rw [nat_sq_eq (a * g x), nat_sq_eq (b * f x), nat_sq_eq a, nat_sq_eq b,
            nat_mul2_interchange a (g x) a (g x), nat_mul2_interchange b (f x) b (f x)]
      rw [hL, hR] at h2
      exact h2
    have hsum := nat_add_le_add hstep ih
    rw [nat_add2_interchange] at hsum
    exact hsum

private theorem discrete_cauchy_schwarz {α : Type} (xs : List α) (f g : α → Nat) :
    (sumProd xs f g) ^ 2 ≤ sumProd xs f f * sumProd xs g g := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    dsimp only [sumProd]
    have hcross := cauchy_cross_step rest f g (f x) (g x)
    have hL : (f x * g x + sumProd rest f g) ^ 2 =
        (f x * f x) * (g x * g x) + (2 * (f x * g x) * sumProd rest f g) + (sumProd rest f g) ^ 2 := by
      rw [nat_add_sq (f x * g x) (sumProd rest f g), nat_sq_eq (f x * g x),
          nat_mul2_interchange (f x) (g x) (f x) (g x)]
    have hR : (f x * f x + sumProd rest f f) * (g x * g x + sumProd rest g g) =
        (f x * f x) * (g x * g x) +
        ((f x) ^ 2 * sumProd rest g g + (g x) ^ 2 * sumProd rest f f) +
        sumProd rest f f * sumProd rest g g := by
      rw [nat_add_mul, Nat.mul_add, Nat.mul_add, nat_sq_eq (f x), nat_sq_eq (g x),
          Nat.mul_comm (sumProd rest f f) (g x * g x),
          Nat.add_assoc ((f x * f x) * (g x * g x)),
          ← Nat.add_assoc ((f x * f x) * sumProd rest g g) ((g x * g x) * sumProd rest f f),
          ← Nat.add_assoc ((f x * f x) * (g x * g x))]
    rw [hL, hR]
    exact nat_add_le_add (nat_add_le_add (Nat.le_refl _) hcross) ih

private theorem sumProd_one_one {α : Type} (xs : List α) :
    sumProd xs (fun _ => 1) (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ us ih => dsimp only [sumProd, List.length]; rw [ih, Nat.add_comm 1 us.length]

private theorem sumProd_id_one (xs : List Nat) : sumProd xs (fun t => t) (fun _ => 1) = sumList xs := by
  induction xs with
  | nil => rfl
  | cons u us ih => dsimp only [sumProd, sumList]; rw [nat_mul_one, ih]

private theorem sumProd_id_id (xs : List Nat) : sumProd xs (fun t => t) (fun t => t) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    dsimp only [sumProd, sumSq, sumPow]
    rw [← nat_sq_eq u]; exact congrArg (u ^ 2 + ·) ih

private theorem sumProd_sq_one (xs : List Nat) : sumProd xs (fun d => d ^ 2) (fun _ => 1) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons u us ih => dsimp only [sumProd, sumSq, sumPow]; rw [nat_mul_one]; exact congrArg (u ^ 2 + ·) ih

private theorem sumProd_sq_sq (xs : List Nat) : sumProd xs (fun d => d ^ 2) (fun d => d ^ 2) = sumPow xs 4 := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    dsimp only [sumProd, sumPow]
    rw [← nat_pow4_eq u, ih]

private theorem class_count_ceiling (ds : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    ds.length * m ^ 2 ≤ sumSq ds := by
  induction ds with
  | nil => change 0 * m ^ 2 ≤ 0; rw [nat_zero_mul]; exact Nat.le_refl 0
  | cons d rest ih =>
    dsimp only [List.length, sumSq, sumPow]
    rw [nat_add_mul, nat_one_mul, Nat.add_comm (rest.length * m ^ 2) (m ^ 2)]
    exact nat_add_le_add (nat_pow_le_pow_left (hfloor d (.head _)) 2)
                         (ih (fun x hx => hfloor x (.tail _ hx)))

private theorem forcing_lower_local_floor_p4 (ds : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    sumSq ds * m ^ 2 ≤ sumPow ds 4 := by
  induction ds with
  | nil => change 0 * m ^ 2 ≤ 0; rw [nat_zero_mul]; exact Nat.le_refl 0
  | cons d rest ih =>
    dsimp only [sumSq, sumPow]
    rw [nat_add_mul, nat_pow4_eq d]
    exact nat_add_le_add
      (Nat.mul_le_mul_left (d ^ 2) (nat_pow_le_pow_left (hfloor d (.head _)) 2))
      (ih (fun x hx => hfloor x (.tail _ hx)))

private theorem forcing_lower_class_compression_p4 (ds : List Nat) :
    (sumSq ds) ^ 2 ≤ ds.length * sumPow ds 4 := by
  have h := discrete_cauchy_schwarz ds (fun d => d ^ 2) (fun _ => 1)
  rw [sumProd_sq_one, sumProd_sq_sq, sumProd_one_one, Nat.mul_comm] at h
  exact h

private theorem sumSq_le_sq_sumList (xs : List Nat) : sumSq xs ≤ (sumList xs) ^ 2 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    dsimp only [sumSq, sumPow, sumList]
    rw [nat_add_sq x (sumList rest), Nat.add_assoc (x ^ 2) (2 * x * sumList rest) ((sumList rest) ^ 2),
        Nat.add_comm (2 * x * sumList rest) ((sumList rest) ^ 2),
        ← Nat.add_assoc (x ^ 2) ((sumList rest) ^ 2) (2 * x * sumList rest)]
    exact Nat.le_trans (nat_add_le_add (Nat.le_refl _) ih) (nat_le_add_right _ _)

private theorem excess_sumList_eq (ls : List Nat) (m : Nat) (hl : ∀ d, d ∈ ls → d ≥ m) :
    sumList (ls.map (fun d => d ^ 2 - m ^ 2)) + ls.length * m ^ 2 = sumSq ls := by
  induction ls with
  | nil => change 0 + 0 * m ^ 2 = 0; rw [nat_zero_mul]
  | cons u us ih =>
    dsimp only [List.map, sumList, List.length, sumSq, sumPow]
    rw [nat_add_mul, nat_one_mul, Nat.add_comm (us.length * m ^ 2) (m ^ 2),
        nat_add2_interchange, nat_sub_add_cancel (nat_pow_le_pow_left (hl u (.head _)) 2),
        ih (fun z hz => hl z (.tail _ hz))]
    rfl

private theorem excess_sumPow4_eq (ls : List Nat) (m : Nat) (hl : ∀ d, d ∈ ls → d ≥ m) :
    sumPow ls 4 =
      sumSq (ls.map (fun d => d ^ 2 - m ^ 2)) +
      2 * m ^ 2 * sumList (ls.map (fun d => d ^ 2 - m ^ 2)) +
      ls.length * m ^ 4 := by
  induction ls with
  | nil => change 0 = 0 + 2 * m ^ 2 * 0 + 0 * m ^ 4; rw [nat_zero_mul]; rfl
  | cons u us ih =>
    dsimp only [List.map, sumList, List.length, sumSq, sumPow]
    rw [Nat.mul_add, nat_add_mul, nat_one_mul]
    have hu : m ^ 2 ≤ u ^ 2 := nat_pow_le_pow_left (hl u (.head _)) 2
    have hterm : u ^ 4 = (u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2) + m ^ 4 := by
      calc u ^ 4
        _ = (u ^ 2) ^ 2 := by rw [nat_sq_eq (u ^ 2), nat_pow4_eq u]
        _ = ((u ^ 2 - m ^ 2) + m ^ 2) ^ 2 := congrArg (· ^ 2) (nat_sub_add_cancel hu).symm
        _ = (u ^ 2 - m ^ 2) ^ 2 + 2 * (u ^ 2 - m ^ 2) * m ^ 2 + (m ^ 2) ^ 2 := nat_add_sq _ _
        _ = (u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2) + m ^ 4 := by
            rw [nat_mul_assoc 2 (u ^ 2 - m ^ 2) (m ^ 2), Nat.mul_comm (u ^ 2 - m ^ 2) (m ^ 2),
                ← nat_mul_assoc 2 (m ^ 2) (u ^ 2 - m ^ 2), nat_sq_eq (m ^ 2), ← nat_pow4_eq m]
    rw [hterm, ih (fun z hz => hl z (.tail _ hz))]
    dsimp only [sumSq]
    rw [nat_add2_interchange ((u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2)) (m ^ 4)
                             (sumPow (us.map (fun d => d ^ 2 - m ^ 2)) 2 + 2 * m ^ 2 * sumList (us.map (fun d => d ^ 2 - m ^ 2)))
                             (us.length * m ^ 4),
        nat_add2_interchange ((u ^ 2 - m ^ 2) ^ 2) (2 * m ^ 2 * (u ^ 2 - m ^ 2))
                             (sumPow (us.map (fun d => d ^ 2 - m ^ 2)) 2) (2 * m ^ 2 * sumList (us.map (fun d => d ^ 2 - m ^ 2))),
        Nat.add_comm (m ^ 4) (us.length * m ^ 4)]

private theorem forcing_upper_simplex_p4 (d0 : Nat) (rest : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ d0 :: rest → d ≥ m) :
    sumPow (d0 :: rest) 4 ≤
      (sumSq (d0 :: rest) - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4 := by
  let ds := d0 :: rest
  let xs : List Nat := ds.map (fun d => d ^ 2 - m ^ 2)
  have h1 : sumList xs + ds.length * m ^ 2 = sumSq ds := excess_sumList_eq ds m hfloor
  have h2 : sumPow ds 4 = sumSq xs + 2 * m ^ 2 * sumList xs + ds.length * m ^ 4 :=
    excess_sumPow4_eq ds m hfloor
  have hsq_le : sumSq xs ≤ (sumList xs) ^ 2 := sumSq_le_sq_sumList xs
  have hsub_eq : sumSq ds - rest.length * m ^ 2 = sumList xs + m ^ 2 := by
    have hsum : sumSq ds = (sumList xs + m ^ 2) + rest.length * m ^ 2 := by
      rw [← h1]
      change sumList xs + (rest.length + 1) * m ^ 2 = (sumList xs + m ^ 2) + rest.length * m ^ 2
      rw [nat_add_mul, nat_one_mul, Nat.add_comm (rest.length * m ^ 2) (m ^ 2), ← Nat.add_assoc]
    rw [hsum, nat_add_sub_cancel_right]
  have hrhs : (sumList xs + m ^ 2) ^ 2 + rest.length * m ^ 4 =
      (sumList xs) ^ 2 + 2 * m ^ 2 * sumList xs + ds.length * m ^ 4 := by
    change (sumList xs + m ^ 2) ^ 2 + rest.length * m ^ 4 =
           (sumList xs) ^ 2 + 2 * m ^ 2 * sumList xs + (rest.length + 1) * m ^ 4
    rw [nat_add_sq (sumList xs) (m ^ 2), nat_add_mul, nat_one_mul,
        nat_mul_assoc 2 (sumList xs) (m ^ 2), Nat.mul_comm (sumList xs) (m ^ 2),
        ← nat_mul_assoc 2 (m ^ 2) (sumList xs),
        nat_sq_eq (m ^ 2), ← nat_pow4_eq m,
        Nat.add_assoc ((sumList xs) ^ 2 + 2 * m ^ 2 * sumList xs) (m ^ 4) (rest.length * m ^ 4),
        Nat.add_comm (m ^ 4) (rest.length * m ^ 4)]
  change sumPow ds 4 ≤ (sumSq ds - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4
  rw [hsub_eq, hrhs, h2]
  exact nat_add_le_add (nat_add_le_add hsq_le (Nat.le_refl _)) (Nat.le_refl _)

private theorem holder23_cross (d : Nat) (rest : List Nat) :
    2 * d ^ 2 * sumSq rest ≤ d * sumPow rest 3 + d ^ 3 * sumList rest := by
  induction rest with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    dsimp only [sumSq, sumPow, sumList]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hpair : 2 * d ^ 2 * x ^ 2 ≤ d * x ^ 3 + d ^ 3 * x := by
      have h2 := Nat.mul_le_mul_left (d * x) (nat_two_mul_le_sq_add_sq d x)
      have hL : d * x * (2 * d * x) = 2 * d ^ 2 * x ^ 2 := by
        rw [nat_mul_assoc 2 d x, Nat.mul_comm (d * x) (2 * (d * x)),
            nat_mul_assoc 2 (d * x) (d * x), nat_mul2_interchange d x d x,
            ← nat_sq_eq d, ← nat_sq_eq x, ← nat_mul_assoc 2 (d ^ 2) (x ^ 2)]
      have hR : d * x * (d ^ 2 + x ^ 2) = d * x ^ 3 + d ^ 3 * x := by
        rw [Nat.mul_add, nat_sq_eq d, nat_sq_eq x, nat_cube_eq d, nat_cube_eq x,
            Nat.add_comm (d * x * (d * d)) (d * x * (x * x))]
        have h1 : d * x * (x * x) = d * (x * x * x) := by
          rw [nat_mul_assoc d x (x * x), nat_mul_assoc x x x]
        have h2' : d * x * (d * d) = d * d * d * x := by
          rw [Nat.mul_comm (d * x) (d * d), ← nat_mul_assoc (d * d) d x]
        rw [h1, h2']
      rw [hL, hR] at h2
      exact h2
    have hsum := nat_add_le_add hpair ih
    rw [nat_add2_interchange] at hsum
    exact hsum

private theorem forcing_lower_holder_p3 (ds : List Nat) :
    (sumSq ds) ^ 3 ≤ ds.length * (sumPow ds 3) ^ 2 := by
  have h23 : (sumSq ds) ^ 2 ≤ sumList ds * sumPow ds 3 := by
    induction ds with
    | nil => exact Nat.zero_le _
    | cons d rest ih =>
      dsimp only [sumSq, sumPow, sumList]
      have hcross := holder23_cross d rest
      have hL : (d ^ 2 + sumPow rest 2) ^ 2 =
          d * d ^ 3 + 2 * d ^ 2 * sumPow rest 2 + (sumPow rest 2) ^ 2 := by
        have hd4 : d ^ 4 = d * d ^ 3 := by
          rw [nat_pow_add d 1 3]
          change (1 * d) * d ^ 3 = d * d ^ 3
          rw [nat_one_mul]
        rw [nat_add_sq (d ^ 2) (sumPow rest 2), nat_sq_eq (d ^ 2), ← nat_pow4_eq d, hd4]
      have hR : (d + sumList rest) * (d ^ 3 + sumPow rest 3) =
          d * d ^ 3 + (d * sumPow rest 3 + d ^ 3 * sumList rest) + sumList rest * sumPow rest 3 := by
        rw [nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumList rest) (d ^ 3),
            Nat.add_assoc (d * d ^ 3) (d * sumPow rest 3),
            ← Nat.add_assoc (d * sumPow rest 3) (d ^ 3 * sumList rest),
            ← Nat.add_assoc (d * d ^ 3)]
      rw [hL, hR]
      exact nat_add_le_add (nat_add_le_add (Nat.le_refl _) hcross) ih
  have h12 : (sumList ds) ^ 2 ≤ ds.length * sumSq ds := by
    have h := discrete_cauchy_schwarz ds (fun t => t) (fun _ => 1)
    rw [sumProd_id_one, sumProd_id_id, sumProd_one_one, Nat.mul_comm] at h
    exact h
  cases hG : sumSq ds with
  | zero => exact Nat.zero_le _
  | succ g =>
    have hpos : g + 1 > 0 := Nat.succ_pos g
    have h4 : (sumSq ds) ^ 4 ≤ ds.length * (sumPow ds 3) ^ 2 * sumSq ds := by
      calc (sumSq ds) ^ 4
        _ = ((sumSq ds) ^ 2) ^ 2 := by rw [nat_sq_eq ((sumSq ds) ^ 2), nat_pow4_eq (sumSq ds)]
        _ ≤ (sumList ds * sumPow ds 3) ^ 2 := nat_pow_le_pow_left h23 2
        _ = (sumList ds) ^ 2 * (sumPow ds 3) ^ 2 := by
            rw [nat_sq_eq (sumList ds * sumPow ds 3), nat_sq_eq (sumList ds),
                nat_sq_eq (sumPow ds 3), nat_mul2_interchange]
        _ ≤ (ds.length * sumSq ds) * (sumPow ds 3) ^ 2 := Nat.mul_le_mul_right _ h12
        _ = ds.length * (sumPow ds 3) ^ 2 * sumSq ds := by
            rw [nat_mul_assoc ds.length (sumSq ds), Nat.mul_comm (sumSq ds) ((sumPow ds 3) ^ 2),
                ← nat_mul_assoc ds.length ((sumPow ds 3) ^ 2)]
    have hpow4 : (sumSq ds) ^ 4 = (sumSq ds) ^ 3 * sumSq ds := rfl
    rw [hpow4, hG] at h4
    exact Nat.le_of_mul_le_mul_right h4 hpos

/-- **HEADLINE THEOREM 5 (`cotg_forcing_chisel_sandwich`)**:
    Complete Bidirectional Spectral Forcing Chisel over ANY nonempty projective character-degree
    multiset `ds = d0 :: rest` with local obstruction floor `∀ d ∈ ds, d ≥ m`:
    1. Class-count ceiling: `r · m² ≤ G`;
    2. Local floor (`L₁ ≤ S₄`): `G · m² ≤ S₄`;
    3. Exact Cauchy–Schwarz hierarchy (`L₁ ≤ L₂ ≤ S₄`): `r · (G · m²) ≤ G² ∧ G² ≤ r · S₄`;
    4. Exact simplex extreme-point upper jaw (`S₄ ≤ U₄`): `S₄ ≤ (G - (r - 1) m²)² + (r - 1) m⁴`;
    5. Exact Hölder `p = 3` pinch: `G³ ≤ r · S₃²`;
    6. Zero 1D classical leakage: if `m ≥ 2` and `∀ d ∈ ds, m ∣ d`, then `1 ∉ ds`. -/
theorem cotg_forcing_chisel_sandwich (d0 : Nat) (rest : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ d0 :: rest → d ≥ m) :
    let ds := d0 :: rest
    ds.length * m ^ 2 ≤ sumSq ds ∧
    sumSq ds * m ^ 2 ≤ sumPow ds 4 ∧
    ds.length * (sumSq ds * m ^ 2) ≤ (sumSq ds) ^ 2 ∧
    (sumSq ds) ^ 2 ≤ ds.length * sumPow ds 4 ∧
    sumPow ds 4 ≤ (sumSq ds - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4 ∧
    (sumSq ds) ^ 3 ≤ ds.length * (sumPow ds 3) ^ 2 ∧
    (m ≥ 2 → (∀ d, d ∈ ds → m ∣ d) → 1 ∉ ds) := by
  let ds := d0 :: rest
  have hCeil : ds.length * m ^ 2 ≤ sumSq ds := class_count_ceiling ds m hfloor
  have hL1L2 : ds.length * (sumSq ds * m ^ 2) ≤ (sumSq ds) ^ 2 := by
    have hmul := Nat.mul_le_mul_left (sumSq ds) hCeil
    have hL : sumSq ds * (ds.length * m ^ 2) = ds.length * (sumSq ds * m ^ 2) := by
      rw [← nat_mul_assoc, Nat.mul_comm (sumSq ds) ds.length, nat_mul_assoc]
    have hR : sumSq ds * sumSq ds = (sumSq ds) ^ 2 := (nat_sq_eq (sumSq ds)).symm
    rw [hL, hR] at hmul
    exact hmul
  have hNo1D : m ≥ 2 → (∀ d, d ∈ ds → m ∣ d) → 1 ∉ ds := by
    intro hm hdiv h1
    have hle : m ≤ 1 := nat_le_of_dvd (Nat.succ_pos 0) (hdiv 1 h1)
    exact nat_not_lt_zero 0 (Nat.pred_le_pred (Nat.le_trans hm hle))
  exact ⟨hCeil, forcing_lower_local_floor_p4 ds m hfloor, hL1L2,
         forcing_lower_class_compression_p4 ds, forcing_upper_simplex_p4 d0 rest m hfloor,
         forcing_lower_holder_p3 ds, hNo1D⟩

/-! ### 2b. Infinite-Family `M_k` Lorentzian Schoenberg Obstruction `Q(M_k) = 4k(k - 2) > 0` -/

/-- Elements of the rank-2 modular diamond lattice `M_k` with `k` atoms (`k + 2` points total). -/
inductive MkElem (k : Nat) where
  | bot : MkElem k
  | atom : Fin k → MkElem k
  | top : MkElem k

/-- Exact Birkhoff lattice metric `d(x, y) = v(x ∨ y) - v(x ∧ y)` on `M_k`. -/
def mkDist {k : Nat} (x y : MkElem k) : Int :=
  match x with
  | .bot =>
    match y with
    | .bot => 0
    | .atom _ => 1
    | .top => 2
  | .top =>
    match y with
    | .bot => 2
    | .atom _ => 1
    | .top => 0
  | .atom i =>
    match y with
    | .bot => 1
    | .top => 1
    | .atom j => if i = j then 0 else 2

/-- Canonical zero-sum Schoenberg test weights `c(bot) = c(top) = -k`, `c(atom i) = 2`. -/
def mkWeight (k : Nat) : MkElem k → Int
  | .bot => -(k : Int)
  | .top => -(k : Int)
  | .atom _ => 2

def mkAllAtoms : (k : Nat) → List (Fin k)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (mkAllAtoms n).map Fin.succ

def mkAllElems (k : Nat) : List (MkElem k) :=
  .bot :: .top :: (mkAllAtoms k).map MkElem.atom

def sumIntList {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumIntList rest f

/-- Finite-list Schoenberg quadratic form `Q(c, D) = ∑_{x,y} c(x) c(y) D(x, y)`. -/
def schoenbergForm {α : Type} (xs : List α) (c : α → Int) (D : α → α → Int) : Int :=
  sumIntList xs (fun x => sumIntList xs (fun y => c x * c y * D x y))

def intDistSq (xs ys : List Int) : Int :=
  match xs with
  | [] => 0
  | a :: as =>
    match ys with
    | [] => 0
    | b :: bs => (a - b) * (a - b) + intDistSq as bs

private theorem mkAllAtoms_length : ∀ k : Nat, (mkAllAtoms k).length = k
  | 0 => rfl
  | n + 1 => by
    dsimp only [mkAllAtoms, List.length]
    rw [list_length_map, mkAllAtoms_length n]

private theorem mem_mkAllAtoms : ∀ {k : Nat} (i : Fin k), i ∈ mkAllAtoms k
  | 0, ⟨iv, hlt⟩ => False.elim (nat_not_lt_zero iv hlt)
  | n + 1, ⟨0, hlt⟩ => by
    have heq : (⟨0, hlt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := fin_eq rfl
    rw [heq]; exact .head _
  | n + 1, ⟨jv + 1, hlt⟩ => by
    let j : Fin n := ⟨jv, Nat.pred_le_pred hlt⟩
    have hj_in : Fin.succ j ∈ (mkAllAtoms n).map Fin.succ :=
      list_mem_map_in Fin.succ (mem_mkAllAtoms j)
    have heq : (⟨jv + 1, hlt⟩ : Fin (n + 1)) = Fin.succ j := fin_eq rfl
    rw [heq]; exact .tail _ hj_in

private inductive DistinctList {α : Type} : List α → Prop
  | nil : DistinctList []
  | cons (x : α) (xs : List α) :
      (∀ y, y ∈ xs → x ≠ y) → DistinctList xs → DistinctList (x :: xs)

private theorem distinct_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, DistinctList xs → DistinctList (xs.map f)
  | _, .nil => .nil
  | _, .cons x rest hnot hrest =>
    .cons (f x) (rest.map f)
      (fun y hy hfx => by
        rcases list_mem_map_out f hy with ⟨w, hw, rfl⟩
        exact hnot w hw (hinj x w hfx))
      (distinct_map_inj hinj hrest)

private theorem mkAllAtoms_distinct : ∀ k : Nat, DistinctList (mkAllAtoms k)
  | 0 => .nil
  | n + 1 => by
    dsimp only [mkAllAtoms]
    exact .cons ⟨0, Nat.zero_lt_succ n⟩ ((mkAllAtoms n).map Fin.succ)
      (fun y hy h0 => by
        rcases list_mem_map_out Fin.succ hy with ⟨j, _, rfl⟩
        exact Nat.noConfusion (congrArg Fin.val h0))
      (distinct_map_inj (fun _ _ h => fin_eq (Nat.succ.inj (congrArg Fin.val h)))
                        (mkAllAtoms_distinct n))

private theorem sumIntList_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumIntList (xs.map g) f = sumIntList xs (fun a => f (g a)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.map, sumIntList]; rw [ih]

private theorem sumIntList_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) :
    sumIntList xs f = sumIntList xs g := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [sumIntList]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem sumIntList_const {α : Type} (xs : List α) (c : Int) :
    sumIntList xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => exact (int_zero_mul c).symm
  | cons _ rest ih =>
    dsimp only [sumIntList, List.length]
    rw [ih, int_ofNat_add, int_add_mul]
    change c + (rest.length : Int) * c = (rest.length : Int) * c + 1 * c
    rw [int_one_mul, int_add_comm]

private theorem sumIntList_mul_left {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    sumIntList xs (fun x => a * f x) = a * sumIntList xs f := by
  induction xs with
  | nil => exact (int_mul_zero a).symm
  | cons _ _ ih => dsimp only [sumIntList]; rw [ih, int_mul_add]

private theorem sumIntList_add {α : Type} (xs : List α) (f g : α → Int) :
    sumIntList xs (fun x => f x + g x) = sumIntList xs f + sumIntList xs g := by
  induction xs with
  | nil => exact (int_add_zero 0).symm
  | cons _ _ ih => dsimp only [sumIntList]; rw [ih, int_add2_interchange]

private theorem sumIntList_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumIntList xs (fun x => f x - g x) = sumIntList xs f - sumIntList xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [sumIntList]
    rw [ih, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_add2_interchange]

private theorem sumIntList_indicator_none {α : Type} [DecidableEq α]
    (xs : List α) (a : α) (hnone : ∀ y, y ∈ xs → a ≠ y) (c : Int) :
    sumIntList xs (fun y => if a = y then 0 else c) = (xs.length : Int) * c := by
  induction xs with
  | nil => exact (int_zero_mul c).symm
  | cons u ut ih =>
    dsimp only [sumIntList, List.length]
    rw [ite_neg_clean (hnone u (.head _)), ih (fun y hy => hnone y (.tail _ hy)),
        int_ofNat_add, int_add_mul]
    change c + (ut.length : Int) * c = (ut.length : Int) * c + 1 * c
    rw [int_one_mul, int_add_comm]

private theorem sumIntList_indicator_distinct {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, DistinctList xs → ∀ (a : α), a ∈ xs → ∀ (c : Int),
      sumIntList xs (fun x => if a = x then 0 else c) = ((xs.length : Int) - 1) * c
  | _, .nil, _, ha, _ => nomatch ha
  | _, .cons x rest hnot hrest, a, ha, c => by
    dsimp only [sumIntList, List.length]
    cases ha with
    | head _ =>
      rw [ite_pos_clean rfl, sumIntList_indicator_none rest x hnot c, int_zero_add,
          int_ofNat_add]
      change (rest.length : Int) * c = (((rest.length : Int) + 1) - 1) * c
      rw [int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]
    | tail _ ha_rest =>
      have hax : a ≠ x := fun hEq => hnot a ha_rest hEq.symm
      rw [ite_neg_clean hax, sumIntList_indicator_distinct hrest a ha_rest c, int_ofNat_add]
      change c + ((rest.length : Int) - 1) * c = (((rest.length : Int) + 1) - 1) * c
      rw [int_sub_eq_add_neg ((rest.length : Int) + 1) 1, int_add_assoc (rest.length : Int) 1 (-1),
          int_add_right_neg, int_add_zero, int_sub_mul, int_one_mul, int_add_comm c,
          int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem schoenberg_list_1d_nonpos {α : Type} (xs : List α) (c p : α → Int)
    (hzero : sumIntList xs c = 0) :
    schoenbergForm xs c (fun x y => (p x - p y) * (p x - p y)) ≤ 0 := by
  have hexp : ∀ x y : α,
      c x * c y * ((p x - p y) * (p x - p y)) =
      (c x * (p x * p x)) * c y - (2 * (c x * p x)) * (c y * p y) + c x * (c y * (p y * p y)) := by
    intro x y
    have hsq : (p x - p y) * (p x - p y) = (p x * p x - 2 * (p x * p y)) + p y * p y := by
      rw [int_sub_mul, int_mul_sub, int_mul_sub, int_mul_comm (p y) (p x),
          int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
          int_neg_add, int_neg_neg, int_add_assoc (p x * p x), ← int_add_assoc (-(p x * p y)) (-(p x * p y))]
      have h2 : -(p x * p y) + -(p x * p y) = -(2 * (p x * p y)) := by
        rw [← int_neg_add]
        have htwo : (2 : Int) * (p x * p y) = p x * p y + p x * p y := by
          change (1 + 1 : Int) * (p x * p y) = _
          rw [int_add_mul, int_one_mul]
        rw [htwo]
      rw [h2, ← int_add_assoc (p x * p x)]
      rfl
    rw [hsq, int_mul_add, int_mul_sub]
    have t1 : c x * c y * (p x * p x) = (c x * (p x * p x)) * c y := by
      rw [int_mul_assoc (c x) (c y) (p x * p x), int_mul_comm (c y) (p x * p x), ← int_mul_assoc]
    have t2 : c x * c y * (2 * (p x * p y)) = (2 * (c x * p x)) * (c y * p y) := by
      rw [int_mul_comm (c x * c y) (2 * (p x * p y)), int_mul_assoc 2 (p x * p y) (c x * c y),
          int_mul2_interchange (p x) (p y) (c x) (c y), int_mul_comm (p x) (c x),
          int_mul_comm (p y) (c y), ← int_mul_assoc 2 (c x * p x) (c y * p y)]
    have t3 : c x * c y * (p y * p y) = c x * (c y * (p y * p y)) := int_mul_assoc _ _ _
    rw [t1, t2, t3]
  have hinner : ∀ x : α,
      sumIntList xs (fun y => c x * c y * ((p x - p y) * (p x - p y))) =
      (-2 * (c x * p x)) * sumIntList xs (fun y => c y * p y) +
      c x * sumIntList xs (fun y => c y * (p y * p y)) := by
    intro x
    rw [sumIntList_congr xs _ _ (fun y _ => hexp x y), sumIntList_add, sumIntList_sub,
        sumIntList_mul_left, hzero, int_mul_zero, sumIntList_mul_left, sumIntList_mul_left,
        int_sub_eq_add_neg, int_zero_add, ← int_neg_mul, ← int_neg_mul]
  dsimp only [schoenbergForm]
  rw [sumIntList_congr xs _ _ (fun x _ => hinner x), sumIntList_add]
  let S1 := sumIntList xs (fun y => c y * p y)
  let S2 := sumIntList xs (fun y => c y * (p y * p y))
  have h1 : sumIntList xs (fun x => (-2 * (c x * p x)) * S1) = -2 * (S1 * S1) := by
    have hrew : ∀ x : α, (-2 * (c x * p x)) * S1 = (-2 * S1) * (c x * p x) := by
      intro x
      rw [int_mul_assoc (-2) (c x * p x) S1, int_mul_comm (c x * p x) S1, ← int_mul_assoc]
    rw [sumIntList_congr xs _ _ (fun x _ => hrew x), sumIntList_mul_left, int_mul_assoc]
  have h2 : sumIntList xs (fun x => c x * S2) = 0 := by
    rw [sumIntList_congr xs _ (fun x => S2 * c x) (fun x _ => int_mul_comm (c x) S2),
        sumIntList_mul_left, hzero, int_mul_zero]
  rw [h1, h2, int_add_zero, int_neg_mul]
  change Int.NonNeg (0 - -(2 * (S1 * S1)))
  rw [int_sub_eq_add_neg, int_zero_add, int_neg_neg]
  exact int_nonneg_mul (Int.NonNeg.mk 2) (int_nonneg_sq S1)

private def listHeadInt : List Int → Int
  | [] => 0
  | a :: _ => a

private theorem schoenberg_list_Zn_nonpos {α : Type} (n : Nat) (xs : List α)
    (c : α → Int) (P : α → List Int)
    (hlen : ∀ x, (P x).length = n) (hzero : sumIntList xs c = 0) :
    schoenbergForm xs c (fun x y => intDistSq (P x) (P y)) ≤ 0 := by
  induction n generalizing P with
  | zero =>
    have hnil : ∀ x, P x = [] := fun x => by
      cases hpx : P x with
      | nil => rfl
      | cons _ _ => have hx := hlen x; rw [hpx] at hx; exact Nat.noConfusion hx
    dsimp only [schoenbergForm]
    rw [sumIntList_congr xs _ (fun _ => 0) (fun x _ => by
      rw [sumIntList_congr xs _ (fun _ => 0) (fun y _ => by
        rw [hnil x, hnil y]; exact int_mul_zero _), sumIntList_const, int_mul_zero]),
        sumIntList_const, int_mul_zero]
    exact int_le_refl 0
  | succ m ih =>
    let headF : α → Int := fun x => listHeadInt (P x)
    let tailF : α → List Int := fun x => (P x).tail
    have htail_len : ∀ x, (tailF x).length = m := by
      intro x
      have hx := hlen x
      cases hpx : P x with
      | nil => rw [hpx] at hx; exact Nat.noConfusion hx
      | cons _ _ =>
        rw [hpx] at hx
        dsimp only [tailF]; rw [hpx]; exact Nat.succ.inj hx
    have hsplit : ∀ x y, intDistSq (P x) (P y) =
        (headF x - headF y) * (headF x - headF y) + intDistSq (tailF x) (tailF y) := by
      intro x y
      have hx := hlen x; have hy := hlen y
      cases hpx : P x with
      | nil => rw [hpx] at hx; exact Nat.noConfusion hx
      | cons _ _ =>
        cases hpy : P y with
        | nil => rw [hpy] at hy; exact Nat.noConfusion hy
        | cons _ _ => dsimp only [headF, tailF]; rw [hpx, hpy]; rfl
    have hform_split :
        schoenbergForm xs c (fun x y => intDistSq (P x) (P y)) =
        schoenbergForm xs c (fun x y => (headF x - headF y) * (headF x - headF y)) +
        schoenbergForm xs c (fun x y => intDistSq (tailF x) (tailF y)) := by
      dsimp only [schoenbergForm]
      rw [← sumIntList_add]
      apply sumIntList_congr; intro x _
      rw [← sumIntList_add]
      apply sumIntList_congr; intro y _
      rw [hsplit x y, int_mul_add]
    rw [hform_split]
    have hsum := int_add_le_add (schoenberg_list_1d_nonpos xs c headF hzero) (ih tailF htail_len)
    rw [int_add_zero] at hsum
    exact hsum

/-- **HEADLINE THEOREM 6 (`cotg_mk_lorentzian_inertia_obstruction`)**:
    For EVERY rank-2 modular diamond lattice `M_k` (`k` atoms):
    1. Zero-sum witness: `∑_{x ∈ M_k} c(x) = 0`;
    2. Exact Lorentzian quadratic form identity: `Q(M_k) = 4 · k · (k - 2)`;
    3. Strict positivity for all `k ≥ 3`: `Q(M_k) > 0`;
    4. Unconditional non-embeddability: for ALL `k ≥ 3`, ALL dimensions `n`, and ALL positive
       scales `scale > 0`, NO scaled isometric embedding `P : M_k → ℤ^n` with
       `‖P(x) - P(y)‖² = scale · d_{M_k}(x, y)` can exist! -/
theorem cotg_mk_lorentzian_inertia_obstruction (k : Nat) :
    sumIntList (mkAllElems k) (mkWeight k) = 0 ∧
    schoenbergForm (mkAllElems k) (mkWeight k) mkDist = 4 * (k : Int) * ((k : Int) - 2) ∧
    (k ≥ 3 → schoenbergForm (mkAllElems k) (mkWeight k) mkDist > 0) ∧
    (k ≥ 3 → ∀ (n : Nat) (scale : Int), scale > 0 →
      ∀ (P : MkElem k → List Int), (∀ x, (P x).length = n) →
      (∀ x y, intDistSq (P x) (P y) = scale * mkDist x y) → False) := by
  have hzero : sumIntList (mkAllElems k) (mkWeight k) = 0 := by
    dsimp only [mkAllElems, sumIntList, mkWeight]
    rw [sumIntList_map]
    dsimp only [mkWeight]
    rw [sumIntList_const, mkAllAtoms_length]
    have h2k : (k : Int) * 2 = (k : Int) + (k : Int) := by
      change (k : Int) * (1 + 1) = _
      rw [int_mul_add, int_mul_one]
    rw [h2k, ← int_add_assoc (-(k : Int)) (-(k : Int)), ← int_neg_add, int_add_left_neg]
  have hFormula : schoenbergForm (mkAllElems k) (mkWeight k) mkDist = 4 * (k : Int) * ((k : Int) - 2) := by
    dsimp only [schoenbergForm, mkAllElems]
    have hRowCancel : (-(k : Int) * -(k : Int) * 2) + (k : Int) * (-(k : Int) * 2 * 1) = 0 := by
      rw [int_neg_mul, int_mul_neg, int_neg_neg, int_mul_one, int_neg_mul,
          int_mul_neg, int_mul_assoc (k : Int) (k : Int) 2, int_add_right_neg]
    have hbot :
        sumIntList (.bot :: .top :: (mkAllAtoms k).map MkElem.atom)
          (fun y => mkWeight k .bot * mkWeight k y * mkDist .bot y) = 0 := by
      dsimp only [sumIntList]
      rw [sumIntList_map]
      change (-(k : Int) * -(k : Int) * 0) + ((-(k : Int) * -(k : Int) * 2) +
             sumIntList (mkAllAtoms k) (fun _ => -(k : Int) * 2 * 1)) = 0
      rw [int_mul_zero, int_zero_add, sumIntList_const, mkAllAtoms_length, hRowCancel]
    have htop :
        sumIntList (.bot :: .top :: (mkAllAtoms k).map MkElem.atom)
          (fun y => mkWeight k .top * mkWeight k y * mkDist .top y) = 0 := by
      dsimp only [sumIntList]
      rw [sumIntList_map]
      change (-(k : Int) * -(k : Int) * 2) + ((-(k : Int) * -(k : Int) * 0) +
             sumIntList (mkAllAtoms k) (fun _ => -(k : Int) * 2 * 1)) = 0
      rw [int_mul_zero, int_zero_add, sumIntList_const, mkAllAtoms_length, hRowCancel]
    have hatom : ∀ i : Fin k,
        sumIntList (.bot :: .top :: (mkAllAtoms k).map MkElem.atom)
          (fun y => mkWeight k (.atom i) * mkWeight k y * mkDist (.atom i) y) =
        4 * ((k : Int) - 2) := by
      intro i
      dsimp only [sumIntList]
      rw [sumIntList_map]
      have hSub : sumIntList (mkAllAtoms k)
          (fun j => mkWeight k (.atom i) * mkWeight k (.atom j) * mkDist (.atom i) (.atom j)) =
          sumIntList (mkAllAtoms k) (fun j => if i = j then 0 else (8 : Int)) := by
        apply sumIntList_congr
        intro j _
        dsimp only [mkWeight, mkDist]
        cases (inferInstance : Decidable (i = j)) with
        | isTrue h => rw [ite_pos_clean h, ite_pos_clean h]; rfl
        | isFalse h => rw [ite_neg_clean h, ite_neg_clean h]; rfl
      rw [hSub, sumIntList_indicator_distinct (mkAllAtoms_distinct k) i (mem_mkAllAtoms i) 8,
          mkAllAtoms_length]
      change (2 * -(k : Int) * 1) + ((2 * -(k : Int) * 1) + ((k : Int) - 1) * 8) = 4 * ((k : Int) - 2)
      rw [int_mul_one, int_mul_neg, int_sub_mul, int_one_mul, int_mul_comm (k : Int) 8]
      have h4k : -(2 * (k : Int)) + -(2 * (k : Int)) = -(4 * (k : Int)) := by
        rw [← int_neg_add, ← int_add_mul]; rfl
      have h8k : (8 : Int) * (k : Int) = 4 * (k : Int) + 4 * (k : Int) := by
        rw [← int_add_mul]; rfl
      rw [← int_add_assoc, h4k, h8k, int_sub_eq_add_neg,
          ← int_add_assoc (-(4 * (k : Int))) (4 * (k : Int) + 4 * (k : Int)) (-8),
          ← int_add_assoc (-(4 * (k : Int))) (4 * (k : Int)) (4 * (k : Int)),
          int_add_left_neg, int_zero_add, int_mul_sub]
      rfl
    change
      sumIntList (.bot :: .top :: (mkAllAtoms k).map MkElem.atom)
        (fun y => mkWeight k .bot * mkWeight k y * mkDist .bot y) +
      (sumIntList (.bot :: .top :: (mkAllAtoms k).map MkElem.atom)
        (fun y => mkWeight k .top * mkWeight k y * mkDist .top y) +
       sumIntList ((mkAllAtoms k).map MkElem.atom)
        (fun x => sumIntList (.bot :: .top :: (mkAllAtoms k).map MkElem.atom)
          (fun y => mkWeight k x * mkWeight k y * mkDist x y))) =
      4 * (k : Int) * ((k : Int) - 2)
    rw [hbot, htop, int_zero_add, int_zero_add, sumIntList_map,
        sumIntList_congr (mkAllAtoms k) _ (fun _ => 4 * ((k : Int) - 2)) (fun i _ => hatom i),
        sumIntList_const, mkAllAtoms_length, ← int_mul_assoc, int_mul_comm (k : Int) 4]
  have hPos : k ≥ 3 → schoenbergForm (mkAllElems k) (mkWeight k) mkDist > 0 := by
    intro hk
    rw [hFormula]
    have hDecomp : ∃ m : Nat, k = m + 3 := by
      rcases nat_dichotomy_add 3 k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t, by rw [ht, Nat.add_comm]⟩
      · rw [ht] at hk
        have hlt : k < k + (t + 1) := by
          change k + 1 ≤ (k + t) + 1
          exact Nat.succ_le_succ (nat_le_add_right k t)
        let rec contra : ∀ u : Nat, u < u → False
          | 0, h => nat_not_lt_zero 0 h
          | u + 1, h => contra u (Nat.pred_le_pred h)
        exact False.elim (contra k (Nat.le_trans hlt hk))
    rcases hDecomp with ⟨m, rfl⟩
    have h1 : (4 : Int) * ((m + 3 : Nat) : Int) > 0 := by
      have h4 : (4 : Int) > 0 := Int.NonNeg.mk 3
      have hm3 : ((m + 3 : Nat) : Int) > 0 := by
        change Int.NonNeg (((m + 3 : Nat) : Int) - (0 + 1))
        have hEq : ((m + 3 : Nat) : Int) - (0 + 1) = Int.ofNat (m + 2) := by
          have hSplit : m + 3 = (m + 2) + 1 := rfl
          rw [hSplit, int_zero_add, int_ofNat_add (m + 2) 1]
          change ((m + 2 : Nat) : Int) + 1 - 1 = Int.ofNat (m + 2)
          rw [int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]
          rfl
        rw [hEq]
        exact Int.NonNeg.mk (m + 2)
      exact int_mul_pos h4 hm3
    have h2 : ((m + 3 : Nat) : Int) - 2 > 0 := by
      change Int.NonNeg ((((m + 3 : Nat) : Int) - 2) - (0 + 1))
      have hEq : (((m + 3 : Nat) : Int) - 2) - (0 + 1) = Int.ofNat m := by
        rw [int_zero_add, int_ofNat_add m 3]
        change ((m : Int) + 3 - 2) - 1 = Int.ofNat m
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg,
            int_add_assoc (m : Int) 3 (-2), int_add_assoc (m : Int) (3 + -2) (-1)]
        exact int_add_zero (m : Int)
      rw [hEq]
      exact Int.NonNeg.mk m
    exact int_mul_pos h1 h2
  refine ⟨hzero, hFormula, hPos, fun hk n scale hscale P hlen hiso => ?_⟩
  have hneg := schoenberg_list_Zn_nonpos n (mkAllElems k) (mkWeight k) P hlen hzero
  have hscaled :
      schoenbergForm (mkAllElems k) (mkWeight k) (fun x y => intDistSq (P x) (P y)) =
      scale * schoenbergForm (mkAllElems k) (mkWeight k) mkDist := by
    dsimp only [schoenbergForm]
    rw [← sumIntList_mul_left]
    apply sumIntList_congr; intro x _
    rw [← sumIntList_mul_left]
    apply sumIntList_congr; intro y _
    rw [hiso x y, ← int_mul_assoc, int_mul_comm (mkWeight k x * mkWeight k y) scale, int_mul_assoc]
  rw [hscaled] at hneg
  exact int_not_pos_and_nonpos (int_mul_pos hscale (hPos hk)) hneg

/-! ## 3. Combinatorial LP-Dual / Farkas 2-Domination Lower-Bound Certificate -/

/-- Exact finite sum over `Fin n → Nat` (literal zero axioms `[]`). -/
def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finSumNat (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

private theorem finSumNat_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    dsimp only [finSumNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private theorem finSumNat_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ _ ih =>
    dsimp only [finSumNat]
    exact nat_add_le_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc))
                         (h _)

private theorem finSumNat_zero {n : Nat} : finSumNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => dsimp only [finSumNat]; rw [ih]

private theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    dsimp only [finSumNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), nat_add2_interchange]

private theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat (fun i => c * f i) = c * finSumNat f := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    dsimp only [finSumNat]
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

private theorem finSumNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSumNat (fun i => f i * c) = finSumNat f * c := by
  induction n with
  | zero => exact (nat_zero_mul c).symm
  | succ _ ih =>
    dsimp only [finSumNat]
    rw [ih (fun i => f i.castSucc), nat_add_mul]

private theorem finSumNat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSumNat (fun i => finSumNat (fun j => f i j)) =
    finSumNat (fun j => finSumNat (fun i => f i j)) := by
  induction m with
  | zero => dsimp only [finSumNat]; exact finSumNat_zero.symm
  | succ _ ih =>
    dsimp only [finSumNat]
    rw [ih (fun i j => f i.castSucc j), ← finSumNat_add]

/-- Boolean indicator `1` if `b = true`, else `0`. -/
def boolInd (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

/-- Cardinality `|D|` of a vertex subset `inD : Fin n → Bool`. -/
def subsetCard {n : Nat} (inD : Fin n → Bool) : Nat :=
  finSumNat (fun u => boolInd (inD u))

/-- Standard graph-theoretic 2-domination predicate:
    every vertex `v ∉ D` has at least 2 neighbors in `D`. -/
def IsTwoDominatingSet {n : Nat} (adj : Fin n → Fin n → Bool) (inD : Fin n → Bool) : Prop :=
  ∀ v : Fin n, inD v = false →
    2 ≤ finSumNat (fun u => if adj v u then boolInd (inD u) else 0)

/-- Dual packing load at vertex `u`: `2 · y_u + ∑_{w ~ u} y_w`. -/
def twoDomDualLoad {n : Nat} (adj : Fin n → Fin n → Bool) (y : Fin n → Nat) (u : Fin n) : Nat :=
  2 * y u + finSumNat (fun w => if adj u w then y w else 0)

/-- **HEADLINE THEOREM 7 (`cotg_farkas_two_domination_lower_bound`)**:
    Combinatorial LP-Dual / Farkas Forcing Certificate for Graph 2-Domination:
    On ANY finite symmetric graph `(Fin n, adj)` (`adj u v = adj v u`), if nonnegative integer
    dual weights `y : Fin n → Nat` satisfy the packing cap
        `∀ u, 2 · y u + ∑_{w ~ u} y w ≤ C`,
    then EVERY 2-dominating set `D` unconditionally obeys
        `2 · ∑_v y v ≤ C · |D|`! -/
theorem cotg_farkas_two_domination_lower_bound {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (hSym : ∀ u v : Fin n, adj u v = adj v u)
    (y : Fin n → Nat) (C : Nat)
    (hDual : ∀ u : Fin n, twoDomDualLoad adj y u ≤ C)
    (inD : Fin n → Bool)
    (hDom : IsTwoDominatingSet adj inD) :
    2 * finSumNat y ≤ C * subsetCard inD := by
  -- Step 1: Uniform primal covering inequality 2 <= 2 * x_v + sum_{u ~ v} x_u for ALL v
  have hPrimal : ∀ v : Fin n,
      2 ≤ 2 * boolInd (inD v) + finSumNat (fun u => if adj v u then boolInd (inD u) else 0) := by
    intro v
    cases hdv : inD v with
    | true =>
      change 2 ≤ 2 * 1 + finSumNat (fun u => if adj v u then boolInd (inD u) else 0)
      exact nat_le_add_right 2 _
    | false =>
      change 2 ≤ 2 * 0 + finSumNat (fun u => if adj v u then boolInd (inD u) else 0)
      rw [Nat.zero_add]
      exact hDom v hdv
  -- Step 2: Multiply by y_v and sum over v
  have hStep1 :
      2 * finSumNat y ≤
      finSumNat (fun v => y v * (2 * boolInd (inD v) +
        finSumNat (fun u => if adj v u then boolInd (inD u) else 0))) := by
    rw [← finSumNat_mul_left 2 y]
    apply finSumNat_le
    intro v
    rw [Nat.mul_comm 2 (y v)]
    exact Nat.mul_le_mul_left (y v) (hPrimal v)
  -- Step 3: Exact adjoint / double-sum swap using symmetry adj v u = adj u v
  have hSwap :
      finSumNat (fun v => y v * (2 * boolInd (inD v) +
        finSumNat (fun u => if adj v u then boolInd (inD u) else 0))) =
      finSumNat (fun u => twoDomDualLoad adj y u * boolInd (inD u)) := by
    have hDist :
        finSumNat (fun v => y v * (2 * boolInd (inD v) +
          finSumNat (fun u => if adj v u then boolInd (inD u) else 0))) =
        finSumNat (fun v => (2 * y v) * boolInd (inD v)) +
        finSumNat (fun v => finSumNat (fun u => y v * (if adj v u then boolInd (inD u) else 0))) := by
      have h1 := finSumNat_congr
        (fun v => y v * (2 * boolInd (inD v) + finSumNat (fun u => if adj v u then boolInd (inD u) else 0)))
        (fun v => (2 * y v) * boolInd (inD v) + finSumNat (fun u => y v * (if adj v u then boolInd (inD u) else 0)))
        (fun v => by
          rw [Nat.mul_add, ← finSumNat_mul_left (y v),
              ← nat_mul_assoc (y v) 2 (boolInd (inD v)), Nat.mul_comm (y v) 2])
      rw [h1, finSumNat_add]
    have hDouble :
        finSumNat (fun v => finSumNat (fun u => y v * (if adj v u then boolInd (inD u) else 0))) =
        finSumNat (fun u => finSumNat (fun v => if adj u v then y v else 0) * boolInd (inD u)) := by
      rw [finSumNat_swap]
      apply finSumNat_congr
      intro u
      rw [← finSumNat_mul_right]
      apply finSumNat_congr
      intro v
      rw [hSym v u]
      cases adj u v with
      | true => rfl
      | false =>
        change y v * 0 = 0 * boolInd (inD u)
        rw [nat_zero_mul]; rfl
    rw [hDist, hDouble, ← finSumNat_add]
    apply finSumNat_congr
    intro u
    dsimp only [twoDomDualLoad]
    rw [nat_add_mul]
  -- Step 4: Bound each vertex load by C
  have hStep2 :
      finSumNat (fun u => twoDomDualLoad adj y u * boolInd (inD u)) ≤
      C * subsetCard inD := by
    dsimp only [subsetCard]
    rw [← finSumNat_mul_left C]
    apply finSumNat_le
    intro u
    exact Nat.mul_le_mul_right (boolInd (inD u)) (hDual u)
  rw [hSwap] at hStep1
  exact Nat.le_trans hStep1 hStep2

end DAS.MathToolkit.M26
