/-!
# M38_PowerSweepDynamicProxyCryptoQuantumAndMathpyQ41To50Core.lean

Cycle 11 / Phase 20 (`v0.16.0`) — **100% zero external imports (`Mathlib`-free)**, zero `Quot`,
zero `Int.*`, zero `sorry` / `admit` / `native_decide` / `unsafe` / `partial` / custom axioms.
All user-written declarations in this module print literal `[]` under `#print axioms`
(auto-generated `*.injEq` lemmas are excluded and never used). 12 headline theorems
(every `mathpy`, cryptographic, and quantum item is an honest *finite / algebraic core*,
NOT the full open conjecture or asymptotic security theorem):

1. `three_split_disjoint_and_paired_sign_mono` — universal 3-way split disjointness
   (`[1..10]`, `[11..20]`, `[21..70]`) and paired-difference sum monotonicity;
2. `consumer_zero_eviction_peak_drop` — chunk liveness-release drop when remaining
   external consumers hit `0`, vs pinning retention when positive, plus decrement drop;
3. `mathpy_383_diophantine_mod4_mod8_obstruction_core` — `mathpy #41`: pure Euclidean
   proof `x² + y² ≠ 4k+3` and `x² + y² + z² ≠ 8k+7` with positive witnesses;
4. `mathpy_005_catalan_alternating_rational_bracket_core` — `mathpy #42`: alternating
   bracket step & exact cross-multiplied Catalan sums `G₁ < G₃ < G₅ < G₄ < G₂ < G₀`;
5. `mathpy_013_ostmann_finite_non_sumset_core` — `mathpy #46`: finite non-sumset
   obstruction proving `{2,3,5,7}` admits no 2+2 sumset decomposition + positive contrast;
6. `mathpy_021_jacobsthal_primorial_gap_core` — `mathpy #48`: pure Euclidean exact
   primorial bounds `g(2)=2`, `g(6)=4`, `g(30)=6` with sharp coprime-free witness runs;
7. `mathpy_024_totient_and_crypto_dh_rsa_core` — `mathpy #50` + constructive algebra:
   universal DH exponent commutativity, pure-`Nat` Bézout CRT RSA round-trip mod `55`
   (`e=3, d=27, ∀ m : Nat`), `φ(55)=40`, `#{m ≤ 30 : φ(m)=4}=4`, and `countTotient 60 14 = 0`;
8. `quantum_pauli_symplectic_clifford_invariance_core` — harvested from
   `hyperssm-massive-qsim`: arbitrary-`n` unsigned Pauli symplectic inner product
   preserved by `H`, `S` layers and 2-qubit `CNOT`, `CZ` involutions;
9. `quantum_iqp_z4_histogram_and_vertex_cover_sep_core` — harvested from
   `das-quantum-advantage`: `ℤ/4ℤ` histogram amplitude Parseval `= 16` across ALL `256`
   2-qubit phase tables and 9-vertex 3-hypergraph greedy (`3`) vs size-2 cover `[1, 2]`;
10. `fsg_abel_general_rational_bracket_soundness_and_64th_core` — parameterized `k`-th-power
    rational bracket soundness theorem + tight `1/64`-grid witnesses at `m=127` & `m=129`;
11. `vec_n_contractive_lyapunov_and_thorp_kround_core` — contractive inhomogeneous `VecN`
    envelope (`∏ d_i² ≤ 1` and scaled `k · norm_end ≤ s · norm_0`) + `k`-round Thorp length
    preservation and universal boundary-mask Burnside partitions (`allFalse n`, `allTrue n`);
12. `welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core` — universal 2D 4-vector Welch
    SOS identity `2·gramSumSq4 = (tr0+tr1)² + (tr0-tr1)² + 4·off²`, tight Pythagorean
    4-frame (`excess = 0`) vs unbalanced gap (`excess = 4804 > 0`).
-/

namespace DAS.MathToolkit.M38

/-! ### Section 0: Zero-`propext` Primitive Arithmetic & `ZInt` Helpers -/

def natLtB : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtB a b

def natLeB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeB a b

def natEqB : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqB a b

theorem natLeB_sound : ∀ a b : Nat, natLeB a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLeB_sound a b h)

theorem natLtB_sound : ∀ a b : Nat, natLtB a b = true → a < b
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLtB_sound a b h)

theorem natAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem natAddLeftCancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact natAddRightCancel h

theorem natAdd4Swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem natMulAssoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [natMulAssoc a b c, Nat.mul_add]

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem natMulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [natMulAssoc, Nat.mul_comm b c, ← natMulAssoc]

theorem natMulSwapMid (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← natMulAssoc, Nat.mul_comm a b, natMulAssoc]

theorem natLtOfAddEq {a b d : Nat} (h : a + (d + 1) = b) : a < b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) (Nat.le_of_eq h)

theorem natLeOfAddEq {a b d : Nat} (h : a + d = b) : a ≤ b :=
  Nat.le_trans (Nat.le_add_right a d) (Nat.le_of_eq h)

theorem natAddZeroLeft : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natAddZeroLeft n)

theorem natSubAddCancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => exact rfl
  | succ b ih =>
    cases a with
    | zero => exact nomatch h
    | succ a =>
      rw [Nat.succ_sub_succ a b]
      change (a - b) + b + 1 = a + 1
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem natAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact rfl
  | succ b ih =>
    change (a + b + 1) - (b + 1) = a
    rw [Nat.succ_sub_succ]
    exact ih

theorem natSubLe : ∀ a b : Nat, a - b ≤ a
  | a, 0 => Nat.le_refl a
  | 0, b + 1 => by
    change Nat.pred (0 - b) ≤ 0
    have h0 : ∀ n : Nat, 0 - n = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => change Nat.pred (0 - n) = 0; rw [ih]; rfl
    rw [h0 b]; exact Nat.le_refl 0
  | a + 1, b + 1 => by
    rw [Nat.succ_sub_succ]
    exact Nat.le_trans (natSubLe a b) (Nat.le_succ a)

theorem natAddLtAddRight {a b : Nat} (h : a < b) : ∀ c : Nat, a + c < b + c
  | 0 => h
  | c + 1 => Nat.succ_lt_succ (natAddLtAddRight h c)

theorem natAddLtAddLeft {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact natAddLtAddRight h c

theorem natMulZeroLeft : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => by
    change 0 * n + 0 = 0
    exact natMulZeroLeft n

theorem natMulOneLeft : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natMulOneLeft n)

theorem natMulOneRight (n : Nat) : n * 1 = n := by
  rw [Nat.mul_comm, natMulOneLeft]

theorem natMulLeMul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

theorem natMulLtMulRight {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  Nat.mul_lt_mul_of_pos_right h hc

theorem natMulLtMulLeft {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  Nat.mul_lt_mul_of_pos_left h hc

theorem natLtOfMulLtLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.le_trans (Nat.mul_le_mul_left c hge) (Nat.le_refl _)) (Nat.not_le_of_gt h)

theorem natLeOfMulLeLeft {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hlt => exact absurd (Nat.mul_lt_mul_of_pos_left hlt hc) (Nat.not_lt_of_ge h)
  | inr hge => exact hge

theorem natEuclidDecomp (m : Nat) (hm : 0 < m) : ∀ n : Nat, ∃ q r : Nat, r < m ∧ n = m * q + r
  | 0 => ⟨0, 0, hm, rfl⟩
  | n + 1 => by
    rcases natEuclidDecomp m hm n with ⟨q, r, hr, hn⟩
    cases Nat.lt_or_ge (r + 1) m with
    | inl hlt =>
      refine ⟨q, r + 1, hlt, ?_⟩
      rw [hn, Nat.add_assoc]
    | inr hge =>
      have heq : r + 1 = m := Nat.le_antisymm (Nat.succ_le_of_lt hr) hge
      refine ⟨q + 1, 0, hm, ?_⟩
      rw [hn, Nat.add_assoc, heq, Nat.mul_succ, Nat.add_zero]

private theorem exists_add_of_le : ∀ {k q : Nat}, k ≤ q → ∃ d, q = k + d
  | 0, q, _ => ⟨q, (natAddZeroLeft q).symm⟩
  | _ + 1, 0, h => nomatch h
  | k + 1, q + 1, h => by
    rcases exists_add_of_le (Nat.le_of_succ_le_succ h) with ⟨d, rfl⟩
    exact ⟨d, by rw [Nat.succ_add]⟩

theorem natNotMulEqOfRem {m b : Nat} (h : ∀ q : Nat, m * q ≠ b) (k : Nat) :
    ∀ q : Nat, m * q ≠ m * k + b := by
  intro q hq
  cases Nat.lt_or_ge q k with
  | inl hlt =>
    have hle : m * q ≤ m * k := Nat.mul_le_mul_left m (Nat.le_of_lt hlt)
    cases b with
    | zero => exact h 0 (by rw [Nat.mul_zero])
    | succ b' =>
      have hgt : m * k < m * k + (b' + 1) := Nat.lt_add_of_pos_right (Nat.zero_lt_succ b')
      exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hle hgt) (hq ▸ Nat.le_refl _)
  | inr hge =>
    rcases exists_add_of_le hge with ⟨d, rfl⟩
    rw [Nat.mul_add] at hq
    exact h d (natAddLeftCancel hq)

private theorem ndvdConst {m b : Nat} (h0 : 0 < b) (hb : b < m) : ∀ q : Nat, m * q ≠ b := by
  intro q hq
  cases q with
  | zero => rw [Nat.mul_zero] at hq; exact Nat.ne_of_lt h0 hq
  | succ q =>
    have : m ≤ m * (q + 1) := by rw [Nat.mul_succ]; exact Nat.le_add_left m (m * q)
    exact Nat.not_le_of_gt hb (hq ▸ this)

theorem congr2 {α β γ : Sort _} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (ha : a1 = a2) (hb : b1 = b2) : f a1 b1 = f a2 b2 := by
  cases ha; cases hb; rfl

def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | a, k + 1 => natPow a k * a

theorem natPowOne : ∀ k : Nat, natPow 1 k = 1
  | 0 => rfl
  | k + 1 => by
    change natPow 1 k * 1 = 1
    rw [natPowOne k]

theorem natPowAdd (a : Nat) : ∀ j k : Nat, natPow a (j + k) = natPow a j * natPow a k
  | j, 0 => (natMulOneRight (natPow a j)).symm
  | j, k + 1 => by
    change natPow a (j + k) * a = natPow a j * (natPow a k * a)
    rw [natPowAdd a j k, natMulAssoc]

theorem natPowMulExp (a : Nat) : ∀ j k : Nat, natPow (natPow a j) k = natPow a (j * k)
  | _, 0 => rfl
  | j, k + 1 => by
    change natPow (natPow a j) k * natPow a j = natPow a (j * k + j)
    rw [natPowMulExp a j k, natPowAdd a (j * k) j]

theorem natPowMulBase (a b : Nat) : ∀ k : Nat, natPow (a * b) k = natPow a k * natPow b k
  | 0 => rfl
  | k + 1 => by
    change natPow (a * b) k * (a * b) = (natPow a k * a) * (natPow b k * b)
    rw [natPowMulBase a b k, natMulAssoc (natPow a k) (natPow b k) (a * b),
        natMulSwapMid (natPow b k) a b, ← natMulAssoc (natPow a k) a (natPow b k * b)]

theorem natPowMonoBase {a b : Nat} (h : a ≤ b) : ∀ k : Nat, natPow a k ≤ natPow b k
  | 0 => Nat.le_refl 1
  | k + 1 => natMulLeMul (natPowMonoBase h k) h

theorem natPowStrictMonoBase {a b : Nat} (h : a < b) : ∀ k : Nat, 0 < k → natPow a k < natPow b k
  | 0, hk => nomatch hk
  | 1, _ => by
    change 1 * a < 1 * b
    rw [natMulOneLeft, natMulOneLeft]
    exact h
  | k + 2, _ => by
    have ih : natPow a (k + 1) < natPow b (k + 1) := natPowStrictMonoBase h (k + 1) (Nat.zero_lt_succ k)
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
    have h1 : natPow a (k + 1) * a ≤ natPow a (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
    have h2 : natPow a (k + 1) * b < natPow b (k + 1) * b := natMulLtMulRight ih hb
    exact Nat.lt_of_le_of_lt h1 h2

theorem natPowPos {a : Nat} (ha : 0 < a) : ∀ k : Nat, 0 < natPow a k
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => Nat.mul_pos (natPowPos ha k) ha

theorem pow2_eq (a : Nat) : natPow a 2 = a * a := by
  change 1 * a * a = a * a; rw [natMulOneLeft]

theorem pow4_eq (a : Nat) : natPow a 4 = natPow (natPow a 2) 2 := by
  rw [natPowMulExp]
theorem pow8_eq (a : Nat) : natPow a 8 = natPow (natPow a 4) 2 := by
  rw [natPowMulExp]
theorem pow16_eq (a : Nat) : natPow a 16 = natPow (natPow a 8) 2 := by
  rw [natPowMulExp]
theorem pow32_eq (a : Nat) : natPow a 32 = natPow (natPow a 16) 2 := by
  rw [natPowMulExp]
theorem pow64_eq (a : Nat) : natPow a 64 = natPow (natPow a 32) 2 := by
  rw [natPowMulExp]

def pow64 (a : Nat) : Nat :=
  let p2 := a * a
  let p4 := p2 * p2
  let p8 := p4 * p4
  let p16 := p8 * p8
  let p32 := p16 * p16
  p32 * p32

theorem pow64_correct (a : Nat) : pow64 a = natPow a 64 := by
  unfold pow64
  rw [pow64_eq, pow32_eq, pow16_eq, pow8_eq, pow4_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq]

def pow63 (a : Nat) : Nat :=
  let p2 := a * a
  let p4 := p2 * p2
  let p8 := p4 * p4
  let p16 := p8 * p8
  let p32 := p16 * p16
  p32 * p16 * p8 * p4 * p2 * a

def pow127 (a : Nat) : Nat :=
  let p2 := a * a
  let p4 := p2 * p2
  let p8 := p4 * p4
  let p16 := p8 * p8
  let p32 := p16 * p16
  let p64 := p32 * p32
  p64 * p32 * p16 * p8 * p4 * p2 * a

def pow129 (a : Nat) : Nat :=
  let p2 := a * a
  let p4 := p2 * p2
  let p8 := p4 * p4
  let p16 := p8 * p8
  let p32 := p16 * p16
  let p64 := p32 * p32
  p64 * p64 * a

theorem pow63_correct (a : Nat) : pow63 a = natPow a 63 := by
  unfold pow63
  have e : 63 = 32 + 16 + 8 + 4 + 2 + 1 := rfl
  rw [e, natPowAdd, natPowAdd, natPowAdd, natPowAdd, natPowAdd,
      pow32_eq, pow16_eq, pow8_eq, pow4_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq]
  change _ = _ * (1 * a); rw [natMulOneLeft]

theorem pow127_correct (a : Nat) : pow127 a = natPow a 127 := by
  unfold pow127
  have e : 127 = 64 + 32 + 16 + 8 + 4 + 2 + 1 := rfl
  rw [e, natPowAdd, natPowAdd, natPowAdd, natPowAdd, natPowAdd, natPowAdd,
      pow64_eq, pow32_eq, pow16_eq, pow8_eq, pow4_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq]
  change _ = _ * (1 * a); rw [natMulOneLeft]

theorem pow129_correct (a : Nat) : pow129 a = natPow a 129 := by
  unfold pow129
  have e : 129 = 64 + 64 + 1 := rfl
  rw [e, natPowAdd, natPowAdd,
      pow64_eq, pow32_eq, pow16_eq, pow8_eq, pow4_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq, pow2_eq]
  change _ = _ * (1 * a); rw [natMulOneLeft]

/-- Quotient-free Grothendieck integer `(p, n)` representing `p - n`. -/
structure ZInt where
  p : Nat
  n : Nat

def zZero : ZInt := ⟨0, 0⟩
def zOne : ZInt := ⟨1, 0⟩
def zNegOne : ZInt := ⟨0, 1⟩
def zOfNat (k : Nat) : ZInt := ⟨k, 0⟩
def zNeg (a : ZInt) : ZInt := ⟨a.n, a.p⟩
def zAdd (a b : ZInt) : ZInt := ⟨a.p + b.p, a.n + b.n⟩
def zSub (a b : ZInt) : ZInt := zAdd a (zNeg b)
def zMul (a b : ZInt) : ZInt := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def zEq (a b : ZInt) : Prop := a.p + b.n = b.p + a.n
def zNonneg (a : ZInt) : Prop := a.n ≤ a.p

def zEqB (a b : ZInt) : Bool := natEqB (a.p + b.n) (b.p + a.n)

theorem natEqB_sound : ∀ a b : Nat, natEqB a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (natEqB_sound a b h)

theorem zEqB_sound {a b : ZInt} (h : zEqB a b = true) : zEq a b := natEqB_sound _ _ h

theorem zEq_refl (a : ZInt) : zEq a a := rfl
theorem zEq_symm {a b : ZInt} (h : zEq a b) : zEq b a := h.symm
theorem zEq_trans {a b c : ZInt} (h1 : zEq a b) (h2 : zEq b c) : zEq a c := by
  unfold zEq at *
  have hs : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := congr2 (· + ·) h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [natAdd4Swap a.p b.n b.p c.n, Nat.add_comm b.n c.n, natAdd4Swap a.p b.p c.n b.n]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm (b.p + a.n) (c.p + b.n),
        natAdd4Swap c.p b.n b.p a.n, Nat.add_comm b.n a.n, natAdd4Swap c.p b.p a.n b.n]
  rw [hl, hr] at hs
  exact natAddRightCancel hs

theorem zAdd_comm (a b : ZInt) : zAdd a b = zAdd b a := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  unfold zAdd; simp only []
  exact congr2 ZInt.mk (Nat.add_comm ap bp) (Nat.add_comm an bn)

theorem zAdd_assoc (a b c : ZInt) : zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  unfold zAdd; simp only []
  exact congr2 ZInt.mk (Nat.add_assoc ap bp cp) (Nat.add_assoc an bn cn)

theorem zMul_comm (a b : ZInt) : zMul a b = zMul b a := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  unfold zMul; simp only []
  exact congr2 ZInt.mk
    (by rw [Nat.mul_comm ap bp, Nat.mul_comm an bn])
    (by rw [Nat.mul_comm ap bn, Nat.mul_comm an bp, Nat.add_comm])

theorem zMul_add_l (a b c : ZInt) : zMul (zAdd a b) c = zAdd (zMul a c) (zMul b c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  unfold zMul zAdd; simp only []
  exact congr2 ZInt.mk
    (by rw [natAddMul, natAddMul, natAdd4Swap])
    (by rw [natAddMul, natAddMul, natAdd4Swap])

theorem zMul_add_r (a b c : ZInt) : zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) := by
  rw [zMul_comm a (zAdd b c), zMul_add_l, zMul_comm b a, zMul_comm c a]

theorem zMul_neg_l (a b : ZInt) : zMul (zNeg a) b = zNeg (zMul a b) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  unfold zNeg zMul; simp only []
  exact congr2 ZInt.mk (Nat.add_comm _ _) (Nat.add_comm _ _)

theorem zMul_neg_r (a b : ZInt) : zMul a (zNeg b) = zNeg (zMul a b) := by
  rw [zMul_comm a (zNeg b), zMul_neg_l, zMul_comm b a]

theorem zMul_assoc (a b c : ZInt) : zMul (zMul a b) c = zMul a (zMul b c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  unfold zMul; simp only []
  rw [natAddMul, natAddMul, natAddMul, natAddMul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      natMulAssoc, natMulAssoc, natMulAssoc, natMulAssoc,
      natMulAssoc, natMulAssoc, natMulAssoc, natMulAssoc]
  exact congr2 ZInt.mk
    (by rw [natAdd4Swap (ap * (bp * cp)) (an * (bn * cp)) (ap * (bn * cn)) (an * (bp * cn)),
            Nat.add_comm (an * (bn * cp)) (an * (bp * cn)),
            natAdd4Swap (ap * (bp * cp)) (ap * (bn * cn)) (an * (bp * cn)) (an * (bn * cp))])
    (by rw [natAdd4Swap (ap * (bp * cn)) (an * (bn * cn)) (ap * (bn * cp)) (an * (bp * cp)),
            Nat.add_comm (an * (bn * cn)) (an * (bp * cp)),
            natAdd4Swap (ap * (bp * cn)) (ap * (bn * cp)) (an * (bp * cp)) (an * (bn * cn))])

theorem zEq_add {a b c d : ZInt} (h1 : zEq a b) (h2 : zEq c d) :
    zEq (zAdd a c) (zAdd b d) := by
  unfold zEq zAdd at *
  rw [natAdd4Swap a.p c.p b.n d.n, natAdd4Swap b.p d.p a.n c.n]
  exact congr2 (· + ·) h1 h2

theorem zEq_mul_left (c : ZInt) {a b : ZInt} (h : zEq a b) : zEq (zMul c a) (zMul c b) := by
  unfold zEq zMul at *
  have h1 := congrArg (c.p * ·) h
  have h2 := congrArg (c.n * ·) h.symm
  rw [Nat.mul_add, Nat.mul_add] at h1 h2
  have hs := congr2 (· + ·) h1 h2
  rw [natAdd4Swap (c.p * a.p) (c.p * b.n) (c.n * b.p) (c.n * a.n),
      natAdd4Swap (c.p * b.p) (c.p * a.n) (c.n * a.p) (c.n * b.n),
      Nat.add_comm (c.p * b.n) (c.n * a.n), Nat.add_comm (c.p * a.n) (c.n * b.n),
      natAdd4Swap (c.p * a.p) (c.n * b.p) (c.n * a.n) (c.p * b.n),
      natAdd4Swap (c.p * b.p) (c.n * a.p) (c.n * b.n) (c.p * a.n),
      Nat.add_comm (c.n * b.p) (c.p * b.n), Nat.add_comm (c.n * a.p) (c.p * a.n)] at hs
  exact hs

theorem zEq_mul_right (c : ZInt) {a b : ZInt} (h : zEq a b) : zEq (zMul a c) (zMul b c) := by
  rw [zMul_comm a c, zMul_comm b c]
  exact zEq_mul_left c h

theorem zEq_cancel_add_mid (a b c : ZInt) : zEq (zAdd (zAdd a (zNeg b)) (zAdd b c)) (zAdd a c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  unfold zEq zAdd zNeg; simp only []
  have lhs : (ap + bn + (bp + cp)) + (an + cn) = (ap + cp + (an + cn)) + (bp + bn) := by
    rw [natAdd4Swap ap bn bp cp, Nat.add_comm bn cp, natAdd4Swap ap bp cp bn,
        Nat.add_assoc (ap + cp) (bp + bn) (an + cn), Nat.add_comm (bp + bn) (an + cn),
        ← Nat.add_assoc (ap + cp) (an + cn) (bp + bn)]
  have rhs : (ap + cp) + (an + bp + (bn + cn)) = (ap + cp + (an + cn)) + (bp + bn) := by
    rw [natAdd4Swap an bp bn cn, Nat.add_comm bp cn, natAdd4Swap an bn cn bp,
        Nat.add_comm bn bp, ← Nat.add_assoc (ap + cp) (an + cn) (bp + bn)]
  rw [lhs, rhs]

theorem zNonneg_add {a b : ZInt} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zAdd a b) :=
  Nat.add_le_add ha hb

theorem zNonneg_mul {a b : ZInt} (ha : zNonneg a) (hb : zNonneg b) : zNonneg (zMul a b) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  unfold zNonneg zMul at *; simp only [] at *
  rcases exists_add_of_le ha with ⟨da, rfl⟩
  rcases exists_add_of_le hb with ⟨db, rfl⟩
  rw [Nat.mul_add, Nat.mul_add, natAddMul, natAddMul]
  -- lhs = an*bn + an*db + (da*bn + da*db) + an*bn
  -- rhs = an*bn + (an*bn + an*db) + (da*bn + da*db)? No:
  -- pos = (an+da)*(bn+db) + an*bn = (an*bn + an*db + da*bn + da*db) + an*bn
  -- neg = (an+da)*bn + an*(bn+db) = (an*bn + da*bn) + (an*bn + an*db)
  have hpack : ∀ p q r s : Nat, ((p + r) + (p + q)) + s = (p + r + (q + s)) + p := fun p q r s => by
    rw [Nat.add_comm p q, ← Nat.add_assoc (p + r) q p,
        Nat.add_assoc (p + r + q) p s, Nat.add_comm p s, ← Nat.add_assoc (p + r + q) s p,
        Nat.add_assoc (p + r) q s]
  exact Nat.le_trans (Nat.le_add_right _ (da * db)) (Nat.le_of_eq (hpack (an * bn) (an * db) (da * bn) (da * db)))

theorem zSq_nonneg (a : ZInt) : zNonneg (zMul a a) := by
  cases a with | mk ap an =>
  unfold zNonneg zMul; simp only []
  cases Nat.le_total an ap with
  | inl h =>
    rcases exists_add_of_le h with ⟨d, rfl⟩
    rw [Nat.mul_add, Nat.mul_add, natAddMul, natAddMul]
    have hp : ∀ p q r s : Nat, ((p + r) + (p + q)) + s = (p + r + (q + s)) + p := fun p q r s => by
      rw [Nat.add_comm p q, ← Nat.add_assoc (p + r) q p,
          Nat.add_assoc (p + r + q) p s, Nat.add_comm p s, ← Nat.add_assoc (p + r + q) s p,
          Nat.add_assoc (p + r) q s]
    exact Nat.le_trans (Nat.le_add_right _ (d * d)) (Nat.le_of_eq (hp (an * an) (an * d) (d * an) (d * d)))
  | inr h =>
    rcases exists_add_of_le h with ⟨d, rfl⟩
    rw [Nat.mul_add, Nat.mul_add, natAddMul, natAddMul]
    have hp : ∀ p q r s : Nat, ((p + q) + (p + r)) + s = p + (p + r + (q + s)) := fun p q r s => by
      rw [Nat.add_comm (p + q) (p + r), Nat.add_comm p q,
          ← Nat.add_assoc (p + r) q p, Nat.add_assoc (p + r + q) p s, Nat.add_comm p s,
          ← Nat.add_assoc (p + r + q) s p, Nat.add_assoc (p + r) q s, Nat.add_comm]
    exact Nat.le_trans (Nat.le_add_right _ (d * d)) (Nat.le_of_eq (hp (ap * ap) (ap * d) (d * ap) (d * d)))

theorem zNonneg_of_eq {a b : ZInt} (heq : zEq a b) (ha : zNonneg a) : zNonneg b := by
  unfold zEq zNonneg at *
  have h : b.n + a.p ≤ b.p + a.p := by
    calc b.n + a.p = a.p + b.n := Nat.add_comm _ _
      _ = b.p + a.n := heq
      _ ≤ b.p + a.p := Nat.add_le_add_left ha b.p
  cases Nat.lt_or_ge b.p b.n with
  | inl hlt => exact absurd (Nat.add_lt_add_right hlt a.p) (Nat.not_lt_of_ge h)
  | inr hge => exact hge

theorem zNonneg_sub_of_le {a b c : ZInt} (hab : zEq a b) (hcb : zNonneg (zSub c b)) :
    zNonneg (zSub c a) :=
  zNonneg_of_eq (zEq_add (zEq_refl c) (zEq_symm (by unfold zEq zNeg at *; rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]; exact hab.symm))) hcb

/-! ### Section 1: Three-Way Split Disjointness & Paired-Difference Sign Monotonicity -/

def pairedSumFst : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: ps => a + pairedSumFst ps

def pairedSumSnd : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: ps => b + pairedSumSnd ps

def allPairsLe : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: ps => a ≤ b ∧ allPairsLe ps

def anyPairLt : List (Nat × Nat) → Prop
  | [] => False
  | (a, b) :: ps => a < b ∨ anyPairLt ps

theorem pairedSum_mono : ∀ ps : List (Nat × Nat), allPairsLe ps →
    pairedSumFst ps ≤ pairedSumSnd ps
  | [], _ => Nat.le_refl 0
  | (_, _) :: ps, ⟨hab, hrest⟩ => Nat.add_le_add hab (pairedSum_mono ps hrest)

theorem pairedSum_strict : ∀ ps : List (Nat × Nat), allPairsLe ps → anyPairLt ps →
    pairedSumFst ps < pairedSumSnd ps
  | [], _, hlt => False.elim hlt
  | (_, _) :: ps, ⟨_, hrest⟩, Or.inl h => Nat.add_lt_add_of_lt_of_le h (pairedSum_mono ps hrest)
  | (_, _) :: ps, ⟨hab, hrest⟩, Or.inr h => Nat.add_lt_add_of_le_of_lt hab (pairedSum_strict ps hrest h)

theorem pairedSumFst_append : ∀ ps qs : List (Nat × Nat),
    pairedSumFst (ps ++ qs) = pairedSumFst ps + pairedSumFst qs
  | [], qs => (natAddZeroLeft (pairedSumFst qs)).symm
  | (a, _) :: ps, qs => by
    change a + pairedSumFst (ps ++ qs) = (a + pairedSumFst ps) + pairedSumFst qs
    rw [pairedSumFst_append ps qs, Nat.add_assoc]

theorem pairedSumSnd_append : ∀ ps qs : List (Nat × Nat),
    pairedSumSnd (ps ++ qs) = pairedSumSnd ps + pairedSumSnd qs
  | [], qs => (natAddZeroLeft (pairedSumSnd qs)).symm
  | (_, b) :: ps, qs => by
    change b + pairedSumSnd (ps ++ qs) = (b + pairedSumSnd ps) + pairedSumSnd qs
    rw [pairedSumSnd_append ps qs, Nat.add_assoc]

/-- Theorem 1 (Three-way disjoint splits & paired-difference sign monotonicity):
    Establishes strict disjointness of Phase 18 (`[1..10]`), Phase 19 (`[11..20]`), and
    Phase 20 (`[21..70]`) seed index intervals, plus exact sum-sign monotonicity for
    paired Nat sum monotonicity (and append preservation for bootstrap resamples).
    Scope: index-set disjointness and sum monotonicity; not a distributional theorem. -/
theorem three_split_disjoint_and_paired_sign_mono :
    (∀ a1 b1 a2 b2 a3 b3 x : Nat, b1 < a2 → a2 ≤ b2 → b2 < a3 →
      ¬((a1 ≤ x ∧ x ≤ b1) ∧ (a2 ≤ x ∧ x ≤ b2))
      ∧ ¬((a2 ≤ x ∧ x ≤ b2) ∧ (a3 ≤ x ∧ x ≤ b3))
      ∧ ¬((a1 ≤ x ∧ x ≤ b1) ∧ (a3 ≤ x ∧ x ≤ b3)))
    ∧ (∀ x : Nat, ¬((1 ≤ x ∧ x ≤ 10) ∧ (11 ≤ x ∧ x ≤ 20))
        ∧ ¬((11 ≤ x ∧ x ≤ 20) ∧ (21 ≤ x ∧ x ≤ 70))
        ∧ ¬((1 ≤ x ∧ x ≤ 10) ∧ (21 ≤ x ∧ x ≤ 70)))
    ∧ (10 + 10 + 50 = 70)
    ∧ (∀ ps : List (Nat × Nat), allPairsLe ps → pairedSumFst ps ≤ pairedSumSnd ps)
    ∧ (∀ ps : List (Nat × Nat), allPairsLe ps → anyPairLt ps → pairedSumFst ps < pairedSumSnd ps)
    ∧ (∀ ps qs : List (Nat × Nat),
        pairedSumFst (ps ++ qs) = pairedSumFst ps + pairedSumFst qs
        ∧ pairedSumSnd (ps ++ qs) = pairedSumSnd ps + pairedSumSnd qs) := by
  refine ⟨?_, ?_, rfl, pairedSum_mono, pairedSum_strict, fun ps qs => ⟨pairedSumFst_append ps qs, pairedSumSnd_append ps qs⟩⟩
  · intro a1 b1 a2 b2 a3 b3 x h12 ha2b2 h23
    have d12 : ¬((a1 ≤ x ∧ x ≤ b1) ∧ (a2 ≤ x ∧ x ≤ b2)) := fun ⟨⟨_, hxb⟩, ⟨hax, _⟩⟩ =>
      Nat.not_lt_of_ge (Nat.le_trans hax hxb) h12
    have d23 : ¬((a2 ≤ x ∧ x ≤ b2) ∧ (a3 ≤ x ∧ x ≤ b3)) := fun ⟨⟨_, hxb⟩, ⟨hax, _⟩⟩ =>
      Nat.not_lt_of_ge (Nat.le_trans hax hxb) h23
    have h13 : b1 < a3 := Nat.lt_trans (Nat.lt_of_lt_of_le h12 ha2b2) h23
    have d13 : ¬((a1 ≤ x ∧ x ≤ b1) ∧ (a3 ≤ x ∧ x ≤ b3)) := fun ⟨⟨_, hxb⟩, ⟨hax, _⟩⟩ =>
      Nat.not_lt_of_ge (Nat.le_trans hax hxb) h13
    exact ⟨d12, d23, d13⟩
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; exact Nat.not_lt_of_ge (Nat.le_trans h2 h1) (Nat.lt_succ_self 10)
    · intro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; exact Nat.not_lt_of_ge (Nat.le_trans h2 h1) (Nat.lt_succ_self 20)
    · intro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
      exact Nat.not_lt_of_ge (Nat.le_trans h2 h1) (natLtOfAddEq (d := 10) rfl)

/-! ### Section 2: Consumer-Zero Chunk Eviction Liveness Drop -/

def liveAfterStep (live chunkBytes remConsumers : Nat) : Nat :=
  match remConsumers with
  | 0 => live
  | _ + 1 => live + chunkBytes

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def decOne : List Nat → List Nat
  | [] => []
  | 0 :: xs => 0 :: decOne xs
  | (x + 1) :: xs => x :: xs

def hasPos : List Nat → Prop
  | [] => False
  | 0 :: xs => hasPos xs
  | (_ + 1) :: _ => True

theorem decOne_sum_lt : ∀ xs : List Nat, hasPos xs → sumNat (decOne xs) < sumNat xs
  | [], h => False.elim h
  | 0 :: xs, h => Nat.add_lt_add_left (decOne_sum_lt xs h) 0
  | (x + 1) :: xs, _ => by
    change x + sumNat xs < (x + 1) + sumNat xs
    rw [Nat.succ_add]
    exact Nat.lt_succ_self (x + sumNat xs)

/-- Theorem 2 (Consumer-zero chunk eviction drops peak resident bytes strictly):
    Closing a positive-byte chunk whose remaining external consumers hit `0` drops
    resident bytes from `live + s` to `live < live + s`, while keeping an active
    consumer (`remConsumers > 0`) retains `live + s`. Decrementing the first positive
    remaining consumer count strictly reduces total pending consumer demand.
    Scope: single-step liveness accounting model; not a full DAG global optimum bound. -/
theorem consumer_zero_eviction_peak_drop :
    (∀ live s : Nat, 0 < s → liveAfterStep live s 0 < live + s)
    ∧ (∀ live s r : Nat, liveAfterStep live s (r + 1) = live + s)
    ∧ (∀ live s hold r : Nat, live + s ≤ liveAfterStep live s (r + 1) + hold)
    ∧ (∀ cs : List Nat, hasPos cs → sumNat (decOne cs) < sumNat cs) := by
  refine ⟨?_, ?_, ?_, decOne_sum_lt⟩
  · intro live s hs
    change live < live + s
    exact Nat.lt_add_of_pos_right hs
  · intro _ _ _; rfl
  · intro live s hold _
    change live + s ≤ (live + s) + hold
    exact Nat.le_add_right (live + s) hold

/-! ### Section 3: `mathpy #41` (`383.md`) — Diophantine Mod-4 & Mod-8 Obstructions -/

private theorem sqMod4Rem (r : Nat) (hr : r < 4) : ∃ k, r * r = 4 * k ∨ r * r = 4 * k + 1 := by
  match r with
  | 0 => exact ⟨0, Or.inl rfl⟩
  | 1 => exact ⟨0, Or.inr rfl⟩
  | 2 => exact ⟨1, Or.inl rfl⟩
  | 3 => exact ⟨2, Or.inr rfl⟩
  | _ + 4 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 4 _) hr

private theorem sq_lin_expand (m q r : Nat) :
    (m * q + r) * (m * q + r) = m * (m * q * q + 2 * q * r) + r * r := by
  rw [Nat.mul_add, natAddMul, natAddMul]
  have h1 : m * q * (m * q) = m * (m * q * q) := by
    rw [natMulAssoc m q (m * q), natMulSwapMid q m q, ← natMulAssoc m q q]
  have h2 : m * q * r + r * (m * q) = m * (2 * q * r) := by
    rw [natMulAssoc m q r, natMulSwapMid r m q, Nat.mul_comm r q, ← Nat.mul_add]
    apply congrArg (m * ·)
    rw [natMulAssoc 2 q r]
    change q * r + q * r = (0 + 1 + 1) * (q * r)
    rw [natAddMul, natAddMul, natMulZeroLeft, natMulOneLeft, natAddZeroLeft]
  rw [h1, Nat.mul_add,
      Nat.add_assoc (m * (m * q * q)) (r * (m * q)) (m * q * r + r * r),
      ← Nat.add_assoc (r * (m * q)) (m * q * r) (r * r),
      Nat.add_comm (r * (m * q)) (m * q * r), h2, ← Nat.add_assoc]

private theorem sqMod4 (x : Nat) : ∃ k, x * x = 4 * k ∨ x * x = 4 * k + 1 := by
  rcases natEuclidDecomp 4 (Nat.zero_lt_succ 3) x with ⟨q, r, hr, rfl⟩
  rw [sq_lin_expand 4 q r]
  rcases sqMod4Rem r hr with ⟨k, h | h⟩
  · exact ⟨4 * q * q + 2 * q * r + k, Or.inl (by rw [h, ← Nat.mul_add])⟩
  · exact ⟨4 * q * q + 2 * q * r + k, Or.inr (by rw [h, ← Nat.add_assoc, ← Nat.mul_add])⟩

private theorem sqMod8Rem (r : Nat) (hr : r < 8) :
    ∃ k, r * r = 8 * k ∨ r * r = 8 * k + 1 ∨ r * r = 8 * k + 4 := by
  match r with
  | 0 => exact ⟨0, Or.inl rfl⟩
  | 1 => exact ⟨0, Or.inr (Or.inl rfl)⟩
  | 2 => exact ⟨0, Or.inr (Or.inr rfl)⟩
  | 3 => exact ⟨1, Or.inr (Or.inl rfl)⟩
  | 4 => exact ⟨2, Or.inl rfl⟩
  | 5 => exact ⟨3, Or.inr (Or.inl rfl)⟩
  | 6 => exact ⟨4, Or.inr (Or.inr rfl)⟩
  | 7 => exact ⟨6, Or.inr (Or.inl rfl)⟩
  | _ + 8 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 8 _) hr

private theorem sqMod8 (x : Nat) : ∃ k, x * x = 8 * k ∨ x * x = 8 * k + 1 ∨ x * x = 8 * k + 4 := by
  rcases natEuclidDecomp 8 (Nat.zero_lt_succ 7) x with ⟨q, r, hr, rfl⟩
  rw [sq_lin_expand 8 q r]
  rcases sqMod8Rem r hr with ⟨k, h | h | h⟩
  · exact ⟨8 * q * q + 2 * q * r + k, Or.inl (by rw [h, ← Nat.mul_add])⟩
  · exact ⟨8 * q * q + 2 * q * r + k, Or.inr (Or.inl (by rw [h, ← Nat.add_assoc, ← Nat.mul_add]))⟩
  · exact ⟨8 * q * q + 2 * q * r + k, Or.inr (Or.inr (by rw [h, ← Nat.add_assoc, ← Nat.mul_add]))⟩

/-- Theorem 3 (`mathpy #41` / `383.md` — Diophantine mod-4 and mod-8 local obstructions):
    Pure Euclidean proof (zero `Nat.mod` / `propext`) that NO natural numbers satisfy
    `x² + y² = 4k + 3` or `x² + y² + z² = 8k + 7`, with positive witness contrasts.
    Scope: local congruence obstructions only; full Legendre three-square theorem out of scope. -/
theorem mathpy_383_diophantine_mod4_mod8_obstruction_core :
    (∀ x y k : Nat, x * x + y * y ≠ 4 * k + 3)
    ∧ (∀ x y z k : Nat, x * x + y * y + z * z ≠ 8 * k + 7)
    ∧ (1 * 1 + 1 * 1 + 1 * 1 = 3 ∧ 2 * 2 + 1 * 1 + 1 * 1 = 6 ∧ 2 * 2 + 2 * 2 + 1 * 1 = 9) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · intro x y k hEq
    rcases sqMod4 x with ⟨a, ha | ha⟩ <;> rcases sqMod4 y with ⟨b, hb | hb⟩
    · rw [ha, hb, ← Nat.mul_add] at hEq
      exact natNotMulEqOfRem (ndvdConst (Nat.zero_lt_succ 2) (Nat.lt_succ_self 3)) k (a + b) hEq
    · rw [ha, hb, ← Nat.add_assoc, ← Nat.mul_add] at hEq
      have hsub : 4 * (a + b) = 4 * k + 2 := Nat.succ.inj hEq
      exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 1) (by exact natLtOfAddEq (d := 1) rfl)) k (a + b) hsub
    · rw [ha, hb, Nat.add_comm (4 * a + 1), ← Nat.add_assoc, ← Nat.mul_add] at hEq
      have hsub : 4 * (b + a) = 4 * k + 2 := Nat.succ.inj hEq
      exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 1) (by exact natLtOfAddEq (d := 1) rfl)) k (b + a) hsub
    · rw [ha, hb] at hEq
      have hrew : 4 * a + 1 + (4 * b + 1) = 4 * (a + b) + 2 := by
        rw [natAdd4Swap, ← Nat.mul_add]
      rw [hrew] at hEq
      have hsub : 4 * (a + b) = 4 * k + 1 := Nat.succ.inj (Nat.succ.inj hEq)
      exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 0) (by exact natLtOfAddEq (d := 2) rfl)) k (a + b) hsub
  · intro x y z k hEq
    have rem8_bad : ∀ r : Nat, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 12) →
        ∀ m : Nat, 8 * m + r ≠ 8 * k + 7 := by
      intro r hr m hm
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 6) (Nat.lt_succ_self 7)) k m hm
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 5) (natLtOfAddEq (d := 1) rfl)) k m (Nat.succ.inj hm)
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 4) (natLtOfAddEq (d := 2) rfl)) k m (Nat.succ.inj (Nat.succ.inj hm))
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 3) (natLtOfAddEq (d := 3) rfl)) k m (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hm)))
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 2) (natLtOfAddEq (d := 4) rfl)) k m (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hm))))
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 1) (natLtOfAddEq (d := 5) rfl)) k m (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hm)))))
      · exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 0) (natLtOfAddEq (d := 6) rfl)) k m (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hm))))))
      · have h1 : 8 * (m + 1) = 8 * k + 7 := by rw [Nat.mul_succ]; exact hm
        exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 6) (Nat.lt_succ_self 7)) k (m + 1) h1
      · have h1 : 8 * (m + 1) + 1 = 8 * k + 7 := by rw [Nat.mul_succ, Nat.add_assoc]; exact hm
        exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 5) (natLtOfAddEq (d := 1) rfl)) k (m + 1) (Nat.succ.inj h1)
      · have h1 : 8 * (m + 1) + 4 = 8 * k + 7 := by rw [Nat.mul_succ, Nat.add_assoc]; exact hm
        exact natNotMulEqOfRem (ndvdConst (by exact Nat.zero_lt_succ 2) (natLtOfAddEq (d := 4) rfl)) k (m + 1)
          (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h1))))
    have split3 : ∀ a b c ra rb rc : Nat,
        (8 * a + ra) + (8 * b + rb) + (8 * c + rc) = 8 * (a + b + c) + (ra + rb + rc) := fun a b c ra rb rc => by
      rw [natAdd4Swap (8 * a) ra (8 * b) rb, natAdd4Swap (8 * a + 8 * b) (ra + rb) (8 * c) rc,
          ← Nat.mul_add, ← Nat.mul_add]
    rcases sqMod8 x with ⟨a, hx|hx|hx⟩ <;> rcases sqMod8 y with ⟨b, hy|hy|hy⟩ <;> rcases sqMod8 z with ⟨c, hz|hz|hz⟩
    · rw [hx, hy, hz] at hEq; exact rem8_bad 0 (Or.inl rfl) (a+b+c) (by rw [← Nat.mul_add, ← Nat.mul_add] at hEq; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 1 (Or.inr (Or.inl rfl)) (a+b+c) (by have := split3 a b c 0 0 1; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (a+b+c) (by have := split3 a b c 0 0 4; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 1 (Or.inr (Or.inl rfl)) (a+b+c) (by have := split3 a b c 0 1 0; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 2 (Or.inr (Or.inr (Or.inl rfl))) (a+b+c) (by have := split3 a b c 0 1 1; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (a+b+c) (by have := split3 a b c 0 1 4; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (a+b+c) (by have := split3 a b c 0 4 0; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (a+b+c) (by have := split3 a b c 0 4 1; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (a+b+c) (by have := split3 a b c 0 4 4; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 1 (Or.inr (Or.inl rfl)) (a+b+c) (by have := split3 a b c 1 0 0; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 2 (Or.inr (Or.inr (Or.inl rfl))) (a+b+c) (by have := split3 a b c 1 0 1; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (a+b+c) (by have := split3 a b c 1 0 4; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 2 (Or.inr (Or.inr (Or.inl rfl))) (a+b+c) (by have := split3 a b c 1 1 0; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (a+b+c) (by rw [← split3 a b c 1 1 1]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (a+b+c) (by rw [← split3 a b c 1 1 4]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (a+b+c) (by have := split3 a b c 1 4 0; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (a+b+c) (by rw [← split3 a b c 1 4 1]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (a+b+c) (by rw [← split3 a b c 1 4 4]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (a+b+c) (by have := split3 a b c 4 0 0; rw [Nat.add_zero, Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (a+b+c) (by have := split3 a b c 4 0 1; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (a+b+c) (by have := split3 a b c 4 0 4; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (a+b+c) (by have := split3 a b c 4 1 0; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (a+b+c) (by rw [← split3 a b c 4 1 1]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (a+b+c) (by rw [← split3 a b c 4 1 4]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (a+b+c) (by have := split3 a b c 4 4 0; rw [Nat.add_zero] at this; rw [← this]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (a+b+c) (by rw [← split3 a b c 4 4 1]; exact hEq)
    · rw [hx, hy, hz] at hEq; exact rem8_bad 12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) (a+b+c) (by rw [← split3 a b c 4 4 4]; exact hEq)

/-! ### Section 4: `mathpy #42` (`005.md`) — Catalan Constant Alternating Partial-Sum Brackets -/

def ratLt (a b c d : Nat) : Prop := a * d < c * b

/-- Theorem 4 (`mathpy #42` / `005.md` — Catalan alternating rational partial-sum brackets):
    Proves the universal alternating-series nesting inequality over `Nat` for `d1 ≥ d2 ≥ d3`,
    and exact cross-multiplied ordering of Catalan partial sums `G_0..G_5`:
    `G_1 < G_3 < G_5 < G_4 < G_2 < G_0` and `912/1000 < G_5 < G_4 < 921/1000`.
    Scope: finite rational partial sums only; irrationality of Catalan's constant `G` is out of scope. -/
theorem mathpy_005_catalan_alternating_rational_bracket_core :
    (∀ s0 d1 d2 d3 : Nat, d1 ≤ s0 → d2 ≤ d1 → d3 ≤ d2 →
      s0 - d1 ≤ (s0 - d1) + d2 - d3 ∧ (s0 - d1) + d2 - d3 ≤ (s0 - d1) + d2 ∧ (s0 - d1) + d2 ≤ s0)
    ∧ (ratLt 8 9 10016 11025
        ∧ ratLt 10016 11025 10956424 12006225
        ∧ ratLt 912 1000 10956424 12006225
        ∧ ratLt 10956424 12006225 91369 99225
        ∧ ratLt 91369 99225 921 1000
        ∧ ratLt 91369 99225 209 225
        ∧ ratLt 209 225 1 1)
    ∧ (1 - 0 = 1
        ∧ 1 * 9 = 8 + 1
        ∧ 8 * 25 + 9 = 209
        ∧ 209 * 49 = 10016 + 225
        ∧ 10016 * 9 + 1225 = 91369
        ∧ 91369 * 121 = 10956424 + 99225) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro s0 d1 d2 d3 h1 h2 h3
    refine ⟨?_, natSubLe _ _, ?_⟩
    · have : d3 ≤ d2 := h3
      have hd : (d2 - d3) + d3 = d2 := natSubAddCancel h3
      have heq : (s0 - d1) + d2 - d3 = (s0 - d1) + (d2 - d3) := by
        calc (s0 - d1) + d2 - d3 = ((s0 - d1) + (d2 - d3) + d3) - d3 := by rw [Nat.add_assoc, hd]
          _ = (s0 - d1) + (d2 - d3) := natAddSubCancel _ d3
      rw [heq]; exact Nat.le_add_right _ _
    · exact Nat.le_trans (Nat.add_le_add_left h2 (s0 - d1)) (Nat.le_of_eq (natSubAddCancel h1))
  · exact ⟨
      natLtOfAddEq (d := 1943) rfl,
      natLtOfAddEq (d := 540224999) rfl,
      natLtOfAddEq (d := 6746799) rfl,
      natLtOfAddEq (d := 9845600624) rfl,
      natLtOfAddEq (d := 17224) rfl,
      natLtOfAddEq (d := 179999) rfl,
      natLtOfAddEq (d := 15) rfl⟩

/-! ### Section 5: `mathpy #46` (`013.md`) — Ostmann Finite Non-Sumset Core -/

def isPrime2357 (x : Nat) : Prop := x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7

private theorem prime_between_2_7 {x : Nat} (hp : isPrime2357 x) (hlo : 2 < x) (hhi : x < 7) :
    x = 3 ∨ x = 5 := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact absurd hlo (Nat.lt_irrefl 2)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hhi (Nat.lt_irrefl 7)

/-- Theorem 5 (`mathpy #46` / `013.md` — Ostmann finite non-sumset core):
    No 2-element sets `A = {a1 < a2}`, `B = {b1 < b2}` can satisfy `A + B ⊆ {2,3,5,7}`
    with `a1 + b1 = 2` and `a2 + b2 = 7` (the cross sums must lie in `{3,5}`, forcing
    sum ∈ `{6,8,10}`, contradicting `2 + 7 = 9`). Contrasted with `A={1,4}, B={1,2}`.
    Scope: finite set `{2,3,5,7}` irreducibility only; infinite Ostmann conjecture is open. -/
theorem mathpy_013_ostmann_finite_non_sumset_core :
    (∀ a1 a2 b1 b2 : Nat, a1 < a2 → b1 < b2 → a1 + b1 = 2 → a2 + b2 = 7 →
      ¬(isPrime2357 (a1 + b2) ∧ isPrime2357 (a2 + b1)))
    ∧ (1 + 1 = 2 ∧ 1 + 2 = 3 ∧ 4 + 1 = 5 ∧ 4 + 2 = 6) := by
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  intro a1 a2 b1 b2 ha hb hmin hmax ⟨hp1, hp2⟩
  have h1lo : 2 < a1 + b2 := by rw [← hmin]; exact natAddLtAddLeft hb a1
  have h1hi : a1 + b2 < 7 := by rw [← hmax]; exact natAddLtAddRight ha b2
  have h2lo : 2 < a2 + b1 := by rw [← hmin]; exact natAddLtAddRight ha b1
  have h2hi : a2 + b1 < 7 := by rw [← hmax]; exact natAddLtAddLeft hb a2
  have hsum : (a1 + b2) + (a2 + b1) = 9 := by
    calc (a1 + b2) + (a2 + b1) = (a1 + b1) + (a2 + b2) := by rw [natAdd4Swap, Nat.add_comm b2 b1, natAdd4Swap]
      _ = 2 + 7 := by rw [hmin, hmax]
      _ = 9 := rfl
  rcases prime_between_2_7 hp1 h1lo h1hi with h1 | h1 <;>
  rcases prime_between_2_7 hp2 h2lo h2hi with h2 | h2
  · rw [h1, h2] at hsum
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hsum))))))
  · rw [h1, h2] at hsum
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hsum))))))))
  · rw [h1, h2] at hsum
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hsum))))))))
  · rw [h1, h2] at hsum
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hsum)))))))))

/-! ### Section 6: `mathpy #48` (`021.md`) — Exact Primorial Jacobsthal Bounds `g(2), g(6), g(30)` -/

def ndvd (p n : Nat) : Prop := ∀ q : Nat, p * q ≠ n

private theorem ndvd_of_add_rem {p k b : Nat} (h0 : 0 < b) (hb : b < p) : ndvd p (p * k + b) :=
  natNotMulEqOfRem (ndvdConst h0 hb) k

private theorem ndvd_shift_mul {m p q c : Nat} (hm : ∃ s, m = p * s) (hc : ndvd p c) :
    ndvd p (m * q + c) := by
  rcases hm with ⟨s, rfl⟩
  rw [natMulAssoc]
  exact natNotMulEqOfRem hc (s * q)

private theorem coprime23_at (q c : Nat) (h2 : ndvd 2 c) (h3 : ndvd 3 c) :
    ndvd 2 (6 * q + c) ∧ ndvd 3 (6 * q + c) :=
  ⟨ndvd_shift_mul ⟨3, rfl⟩ h2, ndvd_shift_mul ⟨2, rfl⟩ h3⟩

private theorem coprime30_at (q c : Nat) (h2 : ndvd 2 c) (h3 : ndvd 3 c) (h5 : ndvd 5 c) :
    ndvd 2 (30 * q + c) ∧ ndvd 3 (30 * q + c) ∧ ndvd 5 (30 * q + c) :=
  ⟨ndvd_shift_mul ⟨15, rfl⟩ h2, ndvd_shift_mul ⟨10, rfl⟩ h3, ndvd_shift_mul ⟨6, rfl⟩ h5⟩

/-- Theorem 6 (`mathpy #48` / `021.md` — Exact primorial Jacobsthal bounds `g(2)=2, g(6)=4, g(30)=6`):
    Pure Euclidean proof that every window of `2`, `4`, or `6` consecutive integers contains
    an element coprime to `2`, `6`, or `30` respectively, paired with sharp coprime-free
    witness runs `{2}`, `{2,3,4}`, `{2,3,4,5,6}` of lengths `1, 3, 5`.
    Scope: exact values for `2, 6, 30` only; general quadratic Jacobsthal bound out of scope. -/
theorem mathpy_021_jacobsthal_primorial_gap_core :
    (∀ m : Nat, ndvd 2 m ∨ ndvd 2 (m + 1))
    ∧ (∀ m : Nat, (ndvd 2 m ∧ ndvd 3 m) ∨ (ndvd 2 (m+1) ∧ ndvd 3 (m+1))
        ∨ (ndvd 2 (m+2) ∧ ndvd 3 (m+2)) ∨ (ndvd 2 (m+3) ∧ ndvd 3 (m+3)))
    ∧ (∀ m : Nat,
        (ndvd 2 m ∧ ndvd 3 m ∧ ndvd 5 m)
        ∨ (ndvd 2 (m+1) ∧ ndvd 3 (m+1) ∧ ndvd 5 (m+1))
        ∨ (ndvd 2 (m+2) ∧ ndvd 3 (m+2) ∧ ndvd 5 (m+2))
        ∨ (ndvd 2 (m+3) ∧ ndvd 3 (m+3) ∧ ndvd 5 (m+3))
        ∨ (ndvd 2 (m+4) ∧ ndvd 3 (m+4) ∧ ndvd 5 (m+4))
        ∨ (ndvd 2 (m+5) ∧ ndvd 3 (m+5) ∧ ndvd 5 (m+5)))
    ∧ ((2 * 1 = 2)
        ∧ (2 * 1 = 2 ∧ 3 * 1 = 3 ∧ 2 * 2 = 4)
        ∧ (2 * 1 = 2 ∧ 3 * 1 = 3 ∧ 2 * 2 = 4 ∧ 5 * 1 = 5 ∧ 2 * 3 = 6)) := by
  have o2 : ∀ k, ndvd 2 (2 * k + 1) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 0) (Nat.lt_succ_self 1)
  have o3_1 : ∀ k, ndvd 3 (3 * k + 1) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 0) (natLtOfAddEq (d := 1) rfl)
  have o3_2 : ∀ k, ndvd 3 (3 * k + 2) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 1) (Nat.lt_succ_self 2)
  have o5_1 : ∀ k, ndvd 5 (5 * k + 1) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 0) (natLtOfAddEq (d := 3) rfl)
  have o5_2 : ∀ k, ndvd 5 (5 * k + 2) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 1) (natLtOfAddEq (d := 2) rfl)
  have o5_3 : ∀ k, ndvd 5 (5 * k + 3) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 2) (natLtOfAddEq (d := 1) rfl)
  have o5_4 : ∀ k, ndvd 5 (5 * k + 4) := fun k => ndvd_of_add_rem (Nat.zero_lt_succ 3) (Nat.lt_succ_self 4)
  have h1 : ndvd 2 1 ∧ ndvd 3 1 ∧ ndvd 5 1 := ⟨o2 0, o3_1 0, o5_1 0⟩
  have h7 : ndvd 2 7 ∧ ndvd 3 7 ∧ ndvd 5 7 := ⟨o2 3, o3_1 2, o5_2 1⟩
  have h11 : ndvd 2 11 ∧ ndvd 3 11 ∧ ndvd 5 11 := ⟨o2 5, o3_2 3, o5_1 2⟩
  have h13 : ndvd 2 13 ∧ ndvd 3 13 ∧ ndvd 5 13 := ⟨o2 6, o3_1 4, o5_3 2⟩
  have h17 : ndvd 2 17 ∧ ndvd 3 17 ∧ ndvd 5 17 := ⟨o2 8, o3_2 5, o5_2 3⟩
  have h19 : ndvd 2 19 ∧ ndvd 3 19 ∧ ndvd 5 19 := ⟨o2 9, o3_1 6, o5_4 3⟩
  have h23 : ndvd 2 23 ∧ ndvd 3 23 ∧ ndvd 5 23 := ⟨o2 11, o3_2 7, o5_3 4⟩
  have h29 : ndvd 2 29 ∧ ndvd 3 29 ∧ ndvd 5 29 := ⟨o2 14, o3_2 9, o5_4 5⟩
  have h31 : ndvd 2 31 ∧ ndvd 3 31 ∧ ndvd 5 31 := ⟨o2 15, o3_1 10, o5_1 6⟩
  refine ⟨?_, ?_, ?_, ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · intro m
    rcases natEuclidDecomp 2 (Nat.zero_lt_succ 1) m with ⟨q, r, hr, rfl⟩
    match r with
    | 0 => exact Or.inr (o2 q)
    | 1 => exact Or.inl (o2 q)
    | _ + 2 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 2 _) hr
  · intro m
    rcases natEuclidDecomp 6 (Nat.zero_lt_succ 5) m with ⟨q, r, hr, rfl⟩
    match r with
    | 0 => exact Or.inr (Or.inl (coprime23_at q 1 h1.1 h1.2.1))
    | 1 => exact Or.inl (coprime23_at q 1 h1.1 h1.2.1)
    | 2 => exact Or.inr (Or.inr (Or.inr (coprime23_at q 5 (o2 2) (o3_2 1))))
    | 3 => exact Or.inr (Or.inr (Or.inl (coprime23_at q 5 (o2 2) (o3_2 1))))
    | 4 => exact Or.inr (Or.inl (coprime23_at q 5 (o2 2) (o3_2 1)))
    | 5 => exact Or.inl (coprime23_at q 5 (o2 2) (o3_2 1))
    | _ + 6 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 6 _) hr
  · intro m
    rcases natEuclidDecomp 30 (Nat.zero_lt_succ 29) m with ⟨q, r, hr, rfl⟩
    match r with
    | 0 => exact Or.inr (Or.inl (coprime30_at q 1 h1.1 h1.2.1 h1.2.2))
    | 1 => exact Or.inl (coprime30_at q 1 h1.1 h1.2.1 h1.2.2)
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (coprime30_at q 7 h7.1 h7.2.1 h7.2.2)))))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 7 h7.1 h7.2.1 h7.2.2)))))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 7 h7.1 h7.2.1 h7.2.2))))
    | 5 => exact Or.inr (Or.inr (Or.inl (coprime30_at q 7 h7.1 h7.2.1 h7.2.2)))
    | 6 => exact Or.inr (Or.inl (coprime30_at q 7 h7.1 h7.2.1 h7.2.2))
    | 7 => exact Or.inl (coprime30_at q 7 h7.1 h7.2.1 h7.2.2)
    | 8 => exact Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 11 h11.1 h11.2.1 h11.2.2))))
    | 9 => exact Or.inr (Or.inr (Or.inl (coprime30_at q 11 h11.1 h11.2.1 h11.2.2)))
    | 10 => exact Or.inr (Or.inl (coprime30_at q 11 h11.1 h11.2.1 h11.2.2))
    | 11 => exact Or.inl (coprime30_at q 11 h11.1 h11.2.1 h11.2.2)
    | 12 => exact Or.inr (Or.inl (coprime30_at q 13 h13.1 h13.2.1 h13.2.2))
    | 13 => exact Or.inl (coprime30_at q 13 h13.1 h13.2.1 h13.2.2)
    | 14 => exact Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 17 h17.1 h17.2.1 h17.2.2))))
    | 15 => exact Or.inr (Or.inr (Or.inl (coprime30_at q 17 h17.1 h17.2.1 h17.2.2)))
    | 16 => exact Or.inr (Or.inl (coprime30_at q 17 h17.1 h17.2.1 h17.2.2))
    | 17 => exact Or.inl (coprime30_at q 17 h17.1 h17.2.1 h17.2.2)
    | 18 => exact Or.inr (Or.inl (coprime30_at q 19 h19.1 h19.2.1 h19.2.2))
    | 19 => exact Or.inl (coprime30_at q 19 h19.1 h19.2.1 h19.2.2)
    | 20 => exact Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 23 h23.1 h23.2.1 h23.2.2))))
    | 21 => exact Or.inr (Or.inr (Or.inl (coprime30_at q 23 h23.1 h23.2.1 h23.2.2)))
    | 22 => exact Or.inr (Or.inl (coprime30_at q 23 h23.1 h23.2.1 h23.2.2))
    | 23 => exact Or.inl (coprime30_at q 23 h23.1 h23.2.1 h23.2.2)
    | 24 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (coprime30_at q 29 h29.1 h29.2.1 h29.2.2)))))
    | 25 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 29 h29.1 h29.2.1 h29.2.2)))))
    | 26 => exact Or.inr (Or.inr (Or.inr (Or.inl (coprime30_at q 29 h29.1 h29.2.1 h29.2.2))))
    | 27 => exact Or.inr (Or.inr (Or.inl (coprime30_at q 29 h29.1 h29.2.1 h29.2.2)))
    | 28 => exact Or.inr (Or.inl (coprime30_at q 29 h29.1 h29.2.1 h29.2.2))
    | 29 => exact Or.inl (coprime30_at q 29 h29.1 h29.2.1 h29.2.2)
    | _ + 30 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 30 _) hr

/-! ### Section 7: `mathpy #50` (`024.md`) + Constructive DH Commutativity & RSA Mod `55` -/

def modEq (m a b : Nat) : Prop := ∃ q1 q2 : Nat, a + m * q1 = b + m * q2

theorem modEq_refl (m a : Nat) : modEq m a a := ⟨0, 0, rfl⟩
theorem modEq_symm {m a b : Nat} (h : modEq m a b) : modEq m b a :=
  let ⟨q1, q2, he⟩ := h; ⟨q2, q1, he.symm⟩

theorem modEq_trans {m a b c : Nat} (h1 : modEq m a b) (h2 : modEq m b c) : modEq m a c := by
  rcases h1 with ⟨q1, q2, e1⟩
  rcases h2 with ⟨r1, r2, e2⟩
  refine ⟨q1 + r1, q2 + r2, ?_⟩
  have hs : (a + m * q1) + (b + m * r1) = (b + m * q2) + (c + m * r2) := congr2 (· + ·) e1 e2
  rw [natAdd4Swap a (m * q1) b (m * r1), natAdd4Swap b (m * q2) c (m * r2),
      ← Nat.mul_add, ← Nat.mul_add, Nat.add_comm a b,
      Nat.add_assoc b a, Nat.add_assoc b c] at hs
  exact natAddLeftCancel hs

theorem modEq_add {m a b c d : Nat} (h1 : modEq m a b) (h2 : modEq m c d) :
    modEq m (a + c) (b + d) := by
  rcases h1 with ⟨q1, q2, e1⟩
  rcases h2 with ⟨r1, r2, e2⟩
  refine ⟨q1 + r1, q2 + r2, ?_⟩
  rw [Nat.mul_add, Nat.mul_add, natAdd4Swap a c, natAdd4Swap b d]
  exact congr2 (· + ·) e1 e2

theorem modEq_mul {m a b c d : Nat} (h1 : modEq m a b) (h2 : modEq m c d) :
    modEq m (a * c) (b * d) := by
  rcases h1 with ⟨q1, q2, e1⟩
  rcases h2 with ⟨r1, r2, e2⟩
  have hm1 : modEq m (a * c) (b * c) := by
    refine ⟨q1 * c, q2 * c, ?_⟩
    rw [← natMulAssoc m q1 c, ← natMulAssoc m q2 c, ← natAddMul, ← natAddMul]
    exact congrArg (· * c) e1
  have hm2 : modEq m (b * c) (b * d) := by
    refine ⟨b * r1, b * r2, ?_⟩
    rw [natMulSwapMid m b r1, natMulSwapMid m b r2, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg (b * ·) e2
  exact modEq_trans hm1 hm2

theorem modEq_pow {m a b : Nat} (h : modEq m a b) : ∀ k : Nat, modEq m (natPow a k) (natPow b k)
  | 0 => modEq_refl m 1
  | k + 1 => modEq_mul (modEq_pow h k) h

private theorem modEq_add_mul_right (m k r : Nat) : modEq m (m * k + r) r :=
  ⟨0, k, by rw [Nat.mul_zero, Nat.add_zero, Nat.add_comm r (m * k)]⟩

private theorem fermat5_rem (r : Nat) (hr : r < 5) : modEq 5 (natPow r 5) r := by
  match r with
  | 0 => exact ⟨0, 0, rfl⟩
  | 1 => exact ⟨0, 0, rfl⟩
  | 2 => exact ⟨0, 6, rfl⟩
  | 3 => exact ⟨0, 48, rfl⟩
  | 4 => exact ⟨0, 204, rfl⟩
  | _ + 5 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 5 _) hr

private theorem fermat11_rem (r : Nat) (hr : r < 11) : modEq 11 (natPow r 11) r := by
  match r with
  | 0 => exact ⟨0, 0, rfl⟩
  | 1 => exact ⟨0, 0, rfl⟩
  | 2 => exact ⟨0, 186, rfl⟩
  | 3 => exact ⟨0, 16104, rfl⟩
  | 4 => exact ⟨0, 381300, rfl⟩
  | 5 => exact ⟨0, 4438920, rfl⟩
  | 6 => exact ⟨0, 32981550, rfl⟩
  | 7 => exact ⟨0, 179756976, rfl⟩
  | 8 => exact ⟨0, 780903144, rfl⟩
  | 9 => exact ⟨0, 2852823600, rfl⟩
  | 10 => exact ⟨0, 9090909090, rfl⟩
  | _ + 11 => exact nomatch Nat.not_lt_of_ge (Nat.le_add_left 11 _) hr

private theorem fermat_step {p m s : Nat} (hstep : modEq p (natPow m (s + 1)) m) :
    ∀ k : Nat, modEq p (natPow m (1 + s * k)) m
  | 0 => by rw [Nat.mul_zero, Nat.add_zero]; change modEq p (1 * m) m; rw [natMulOneLeft]; exact modEq_refl p m
  | k + 1 => by
    have ih := fermat_step hstep k
    have he : 1 + s * (k + 1) = (1 + s * k) + s := by rw [Nat.mul_succ, Nat.add_assoc]
    rw [he]
    have hmul := modEq_mul ih (modEq_refl p (natPow m s))
    have hms : m * natPow m s = natPow m (s + 1) := by
      have : natPow m (1 + s) = natPow m (s + 1) := by rw [Nat.add_comm]
      rw [← this, natPowAdd]; change m * natPow m s = 1 * m * natPow m s; rw [natMulOneLeft]
    rw [hms] at hmul
    rw [natPowAdd]
    exact modEq_trans hmul hstep

private theorem crt_5_11 {a b : Nat} (h5 : modEq 5 a b) (h11 : modEq 11 a b) : modEq 55 a b := by
  rcases h5 with ⟨q1, q2, e5⟩
  rcases h11 with ⟨p1, p2, e11⟩
  refine ⟨q1 + 2 * p2, q2 + 2 * p1, ?_⟩
  have h1 := congrArg (11 * ·) e5
  have h2 := congrArg (10 * ·) e11.symm
  rw [Nat.mul_add, Nat.mul_add, ← natMulAssoc 11 5 q1, ← natMulAssoc 11 5 q2] at h1
  rw [Nat.mul_add, Nat.mul_add, ← natMulAssoc 10 11 p2, ← natMulAssoc 10 11 p1] at h2
  have hs := congr2 (· + ·) h1 h2
  have h11a : 11 * a = 10 * a + a := by rw [Nat.mul_comm 11 a, Nat.mul_succ, Nat.mul_comm a 10]
  have h11b : 11 * b = 10 * b + b := by rw [Nat.mul_comm 11 b, Nat.mul_succ, Nat.mul_comm b 10]
  have hp2 : 110 * p2 = 55 * (2 * p2) := by rw [← natMulAssoc]
  have hp1 : 110 * p1 = 55 * (2 * p1) := by rw [← natMulAssoc]
  rw [h11a, h11b, hp2, hp1,
      natAdd4Swap (10 * a + a) (55 * q1) (10 * b) (55 * (2 * p2)),
      natAdd4Swap (10 * b + b) (55 * q2) (10 * a) (55 * (2 * p1)),
      ← Nat.mul_add, ← Nat.mul_add] at hs
  rw [Nat.add_assoc (10 * a) a (10 * b), Nat.add_comm a (10 * b), ← Nat.add_assoc (10 * a) (10 * b) a,
      Nat.add_assoc (10 * b) b (10 * a), Nat.add_comm b (10 * a), ← Nat.add_assoc (10 * b) (10 * a) b,
      Nat.add_comm (10 * b) (10 * a),
      Nat.add_assoc (10 * a + 10 * b) a, Nat.add_assoc (10 * a + 10 * b) b] at hs
  exact natAddLeftCancel hs

def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | f + 1, a, b => gcdFuel f b (a % b)

def gcdNat (a b : Nat) : Nat := gcdFuel (a + b + 1) a b

def phiLoop : Nat → Nat → Nat
  | _, 0 => 0
  | n, k + 1 =>
    (match natEqB (gcdNat (k + 1) n) 1 with | true => 1 | false => 0) + phiLoop n k

def phiNat (n : Nat) : Nat := phiLoop n n

def countTotient : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, t =>
    (match natEqB (phiNat (m + 1)) t with | true => 1 | false => 0) + countTotient m t

/-- Theorem 7 (`mathpy #50` / `024.md` + constructive cryptography — DH, RSA mod `55` & totients):
    1. Universal Diffie-Hellman exponent commutativity `(g^a)^b = (g^b)^a = g^{a·b}`;
    2. Universal pure-`Nat` RSA round-trip over ALL `m : Nat` mod `55 = 5·11`, `e=3, d=27`
       (`modEq 55 ((m^3)^27) m`) via Fermat little theorem + 2-line Bézout CRT;
    3. Exact finite totient facts: `φ(55) = 40`, `#{m ∈ 1..30 : φ(m)=4} = 4`, and
       non-totient obstruction `#{m ∈ 1..60 : φ(m)=14} = 0`.
    Scope: algebraic identities & finite modulus `55` only; NOT factoring/DLP hardness or
    asymptotic totient counting. -/
theorem mathpy_024_totient_and_crypto_dh_rsa_core :
    (∀ g a b : Nat, natPow (natPow g a) b = natPow (natPow g b) a
      ∧ natPow (natPow g a) b = natPow g (a * b))
    ∧ (∀ m : Nat, modEq 55 (natPow (natPow m 3) 27) m)
    ∧ (phiNat 55 = 40 ∧ countTotient 30 4 = 4 ∧ countTotient 60 14 = 0) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · intro g a b
    exact ⟨by rw [natPowMulExp, natPowMulExp, Nat.mul_comm], natPowMulExp g a b⟩
  · intro m
    rw [natPowMulExp]
    have h5m : modEq 5 (natPow m 5) m := by
      rcases natEuclidDecomp 5 (Nat.zero_lt_succ 4) m with ⟨q, r, hr, rfl⟩
      have hmr : modEq 5 (5 * q + r) r := modEq_add_mul_right 5 q r
      exact modEq_trans (modEq_pow hmr 5) (modEq_trans (fermat5_rem r hr) (modEq_symm hmr))
    have h11m : modEq 11 (natPow m 11) m := by
      rcases natEuclidDecomp 11 (Nat.zero_lt_succ 10) m with ⟨q, r, hr, rfl⟩
      have hmr : modEq 11 (11 * q + r) r := modEq_add_mul_right 11 q r
      exact modEq_trans (modEq_pow hmr 11) (modEq_trans (fermat11_rem r hr) (modEq_symm hmr))
    have h5 : modEq 5 (natPow m 81) m := fermat_step h5m 20
    have h11 : modEq 11 (natPow m 81) m := fermat_step h11m 8
    exact crt_5_11 h5 h11

/-! ### Section 8: Quantum Pauli Symplectic Clifford Invariance (`hyperssm-massive-qsim`) -/

def xorB : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

def andB : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

def symp1 (p q : Bool × Bool) : Bool := xorB (andB p.1 q.2) (andB p.2 q.1)

def sympInner : List (Bool × Bool) → List (Bool × Bool) → Bool
  | [], _ => false
  | p :: ps, qs =>
    match qs with
    | [] => false
    | q :: qs' => xorB (symp1 p q) (sympInner ps qs')

def gateH (p : Bool × Bool) : Bool × Bool := (p.2, p.1)
def gateS (p : Bool × Bool) : Bool × Bool := (p.1, xorB p.2 p.1)

def applyH : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | p :: ps => gateH p :: applyH ps

def applyS : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | p :: ps => gateS p :: applyS ps

def gateCNOT (p q : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((p.1, xorB p.2 q.2), (xorB q.1 p.1, q.2))

def gateCZ (p q : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((p.1, xorB p.2 q.1), (q.1, xorB q.2 p.1))

theorem sympInner_comm : ∀ ps qs : List (Bool × Bool), sympInner ps qs = sympInner qs ps
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (px, pz) :: ps, (qx, qz) :: qs => by
    change xorB (symp1 (px, pz) (qx, qz)) (sympInner ps qs)
         = xorB (symp1 (qx, qz) (px, pz)) (sympInner qs ps)
    rw [sympInner_comm ps qs]
    cases px <;> cases pz <;> cases qx <;> cases qz <;> rfl

theorem sympInner_self : ∀ ps : List (Bool × Bool), sympInner ps ps = false
  | [] => rfl
  | (px, pz) :: ps => by
    change xorB (symp1 (px, pz) (px, pz)) (sympInner ps ps) = false
    rw [sympInner_self ps]
    cases px <;> cases pz <;> rfl

theorem applyH_invol : ∀ ps : List (Bool × Bool), applyH (applyH ps) = ps
  | [] => rfl
  | (_, _) :: ps => congrArg _ (applyH_invol ps)

theorem applyS_order2 : ∀ ps : List (Bool × Bool), applyS (applyS ps) = ps
  | [] => rfl
  | (px, pz) :: ps => by
    change gateS (gateS (px, pz)) :: applyS (applyS ps) = (px, pz) :: ps
    rw [applyS_order2 ps]
    cases px <;> cases pz <;> rfl

theorem sympInner_applyH : ∀ ps qs : List (Bool × Bool),
    sympInner (applyH ps) (applyH qs) = sympInner ps qs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (px, pz) :: ps, (qx, qz) :: qs => by
    change xorB (symp1 (gateH (px, pz)) (gateH (qx, qz))) (sympInner (applyH ps) (applyH qs))
         = xorB (symp1 (px, pz) (qx, qz)) (sympInner ps qs)
    rw [sympInner_applyH ps qs]
    cases px <;> cases pz <;> cases qx <;> cases qz <;> rfl

theorem sympInner_applyS : ∀ ps qs : List (Bool × Bool),
    sympInner (applyS ps) (applyS qs) = sympInner ps qs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (px, pz) :: ps, (qx, qz) :: qs => by
    change xorB (symp1 (gateS (px, pz)) (gateS (qx, qz))) (sympInner (applyS ps) (applyS qs))
         = xorB (symp1 (px, pz) (qx, qz)) (sympInner ps qs)
    rw [sympInner_applyS ps qs]
    cases px <;> cases pz <;> cases qx <;> cases qz <;> rfl

/-- Theorem 8 (Quantum Pauli symplectic Clifford invariance, from `hyperssm-massive-qsim`):
    For ALL arbitrary-`n`-qubit unsigned Pauli strings `(x_mask, z_mask)`:
    1. Symplectic inner product is symmetric and alternating (`⟨p,p⟩ = 0`);
    2. Layer-wise `H` and `S` are involutions on unsigned masks and preserve `⟨p,q⟩`;
    3. Two-qubit entangling `CNOT` and `CZ` are involutions and preserve 2-qubit `⟨p,q⟩`.
    Scope: unsigned Pauli-frame symplectic algebra (`±1, ±i` phases and non-Clifford `T` out of scope). -/
theorem quantum_pauli_symplectic_clifford_invariance_core :
    (∀ ps qs : List (Bool × Bool), sympInner ps qs = sympInner qs ps)
    ∧ (∀ ps : List (Bool × Bool), sympInner ps ps = false)
    ∧ (∀ ps : List (Bool × Bool), applyH (applyH ps) = ps ∧ applyS (applyS ps) = ps)
    ∧ (∀ ps qs : List (Bool × Bool),
        sympInner (applyH ps) (applyH qs) = sympInner ps qs
        ∧ sympInner (applyS ps) (applyS qs) = sympInner ps qs)
    ∧ (∀ p q : Bool × Bool,
        let r1 := gateCNOT p q
        let r2 := gateCZ p q
        gateCNOT r1.1 r1.2 = (p, q) ∧ gateCZ r2.1 r2.2 = (p, q))
    ∧ (∀ p1 q1 p2 q2 : Bool × Bool,
        let c1 := gateCNOT p1 q1; let c2 := gateCNOT p2 q2
        let z1 := gateCZ p1 q1;   let z2 := gateCZ p2 q2
        xorB (symp1 c1.1 c2.1) (symp1 c1.2 c2.2) = xorB (symp1 p1 p2) (symp1 q1 q2)
        ∧ xorB (symp1 z1.1 z2.1) (symp1 z1.2 z2.2) = xorB (symp1 p1 p2) (symp1 q1 q2)) := by
  refine ⟨sympInner_comm, sympInner_self, fun ps => ⟨applyH_invol ps, applyS_order2 ps⟩,
          fun ps qs => ⟨sympInner_applyH ps qs, sympInner_applyS ps qs⟩, ?_, ?_⟩
  · intro ⟨px, pz⟩ ⟨qx, qz⟩
    cases px <;> cases pz <;> cases qx <;> cases qz <;> exact ⟨rfl, rfl⟩
  · intro ⟨p1x, p1z⟩ ⟨q1x, q1z⟩ ⟨p2x, p2z⟩ ⟨q2x, q2z⟩
    cases p1x <;> cases p1z <;> cases q1x <;> cases q1z <;>
    cases p2x <;> cases p2z <;> cases q2x <;> cases q2z <;> exact ⟨rfl, rfl⟩

/-! ### Section 9: Quantum IQP `ℤ/4ℤ` Parseval & 9-Vertex Hypergraph (`das-quantum-advantage`) -/

inductive Fin4
  | f0 | f1 | f2 | f3

def fin4Flip : Fin4 → Fin4
  | .f0 => .f2 | .f1 => .f3 | .f2 => .f0 | .f3 => .f1

def addHist (v : ZInt × ZInt × ZInt × ZInt) : Fin4 → ZInt × ZInt × ZInt × ZInt
  | .f0 => (zAdd v.1 zOne, v.2.1, v.2.2.1, v.2.2.2)
  | .f1 => (v.1, zAdd v.2.1 zOne, v.2.2.1, v.2.2.2)
  | .f2 => (v.1, v.2.1, zAdd v.2.2.1 zOne, v.2.2.2)
  | .f3 => (v.1, v.2.1, v.2.2.1, zAdd v.2.2.2 zOne)

def histNormSq (p0 p1 p2 p3 : Fin4) : ZInt :=
  let h0 : ZInt × ZInt × ZInt × ZInt := (zZero, zZero, zZero, zZero)
  let h := addHist (addHist (addHist (addHist h0 p0) p1) p2) p3
  let re := zSub h.1 h.2.2.1
  let im := zSub h.2.1 h.2.2.2
  zAdd (zMul re re) (zMul im im)

def iqp2TotalNormSq (p0 p1 p2 p3 : Fin4) : ZInt :=
  let n00 := histNormSq p0 p1 p2 p3
  let n01 := histNormSq p0 (fin4Flip p1) p2 (fin4Flip p3)
  let n10 := histNormSq p0 p1 (fin4Flip p2) (fin4Flip p3)
  let n11 := histNormSq p0 (fin4Flip p1) (fin4Flip p2) p3
  zAdd (zAdd n00 n01) (zAdd n10 n11)

def iqp2ParsevalB (p0 p1 p2 p3 : Fin4) : Bool :=
  zEqB (iqp2TotalNormSq p0 p1 p2 p3) (zOfNat 16)

theorem iqp2_parseval_all_256 (p0 p1 p2 p3 : Fin4) : zEq (iqp2TotalNormSq p0 p1 p2 p3) (zOfNat 16) := by
  have hb : iqp2ParsevalB p0 p1 p2 p3 = true := by
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl
  exact zEqB_sound hb

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys =>
    match natEqB x y with
    | true => true
    | false => memNat x ys

def hitsEdge (cover : List Nat) (e : Nat × Nat × Nat) : Bool :=
  match memNat e.1 cover with
  | true => true
  | false =>
    match memNat e.2.1 cover with
    | true => true
    | false => memNat e.2.2 cover

def isHyperCover (cover : List Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: es =>
    match hitsEdge cover e with
    | true => isHyperCover cover es
    | false => false

def daEdges9 : List (Nat × Nat × Nat) :=
  [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (1, 5, 6), (2, 7, 8)]

/-- Theorem 9 (Quantum IQP `ℤ/4ℤ` Parseval conservation & 9-vertex hypergraph separation,
    harvested from `das-quantum-advantage`):
    1. Across ALL `4⁴ = 256` 2-qubit `ℤ/4ℤ` phase tables, unnormalized Hadamard-IQP squared
       amplitude sum `∑_z |∑_x (-1)^{⟨x,z⟩} i^{φ(x)}|² = 16` (`4²`);
    2. On the 9-vertex 3-hypergraph `daEdges9`, greedy cover `[0, 6, 8]` (size `3`) and size-2
       cover `[1, 2]` (size `2 < 3`) both hit every hyperedge.
    Scope: 2-qubit Parseval & finite 9-vertex separation only; general IQP hardness out of scope. -/
theorem quantum_iqp_z4_histogram_and_vertex_cover_sep_core :
    (∀ p0 p1 p2 p3 : Fin4, zEq (iqp2TotalNormSq p0 p1 p2 p3) (zOfNat 16))
    ∧ isHyperCover [0, 6, 8] daEdges9 = true
    ∧ isHyperCover [1, 2] daEdges9 = true
    ∧ ([1, 2].length < [0, 6, 8].length) :=
  ⟨iqp2_parseval_all_256, rfl, rfl, Nat.lt_succ_self 2⟩

/-! ### Section 10: Parameterized `FSG` Rational Bracket Soundness & `1/64`-Grid Witnesses -/

/-- Theorem 10 (`FSG` parameterized `k`-th-power rational bracket soundness & `1/64` witnesses):
    1. For ALL `k ≥ 1, d ≥ 1, l, u, c, a, b, x : Nat` with `x^k = b`:
       lower bracket `l^k ≤ d^k·b ∧ d^k·a < (c·l + d)^k → a < (c·x + 1)^k`, and
       upper bracket `d^k·b ≤ u^k ∧ (c·u + d)^k < d^k·a → (c·x + 1)^k < a`;
    2. Concrete `1/64`-grid tightest brackets beside `p = 2` (`m = 128`):
       `m = 127` (`(l=53, d=27)`) and `m = 129` (`(u=53, d=52)`), verified via `pow64`
       in kernel arithmetic (zero `native_decide`, zero `natLtB` recursion).
    Scope: algebraic soundness & two boundary `1/64` points only; full continuum out of scope. -/
theorem fsg_abel_general_rational_bracket_soundness_and_64th_core :
    (∀ k l d c a b x : Nat, 0 < k → 0 < d → natPow x k = b →
      natPow l k ≤ natPow d k * b → natPow d k * a < natPow (c * l + d) k →
      a < natPow (c * x + 1) k)
    ∧ (∀ k u d c a b x : Nat, 0 < k → 0 < d → natPow x k = b →
        natPow d k * b ≤ natPow u k → natPow (c * u + d) k < natPow d k * a →
        natPow (c * x + 1) k < a)
    ∧ (natPow 53 64 ≤ natPow 27 64 * natPow 2 63
        ∧ natPow 27 64 * natPow 3 127 < natPow (4 * 53 + 27) 64)
    ∧ (natPow 52 64 * natPow 2 1 ≤ natPow 53 64
        ∧ natPow (8 * 53 + 52) 64 < natPow 52 64 * natPow 3 129) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l d c a b x hk _ hx hl hsep
    have hl_le : l ≤ d * x := by
      cases Nat.lt_or_ge (d * x) l with
      | inl hlt =>
        have hpow : natPow (d * x) k < natPow l k := natPowStrictMonoBase hlt k hk
        rw [natPowMulBase d x k, hx] at hpow
        exact absurd hl (Nat.not_le_of_gt hpow)
      | inr hge => exact hge
    have hlin : c * l + d ≤ d * (c * x + 1) := by
      rw [Nat.mul_add, natMulOneRight, natMulSwapMid d c x]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c hl_le) d
    have hp : natPow (c * l + d) k ≤ natPow d k * natPow (c * x + 1) k := by
      rw [← natPowMulBase d (c * x + 1) k]
      exact natPowMonoBase hlin k
    exact natLtOfMulLtLeft (Nat.lt_of_lt_of_le hsep hp)
  · intro k u d c a b x hk _ hx hu hsep
    have hu_ge : d * x ≤ u := by
      cases Nat.lt_or_ge u (d * x) with
      | inl hlt =>
        have hpow : natPow u k < natPow (d * x) k := natPowStrictMonoBase hlt k hk
        rw [natPowMulBase d x k, hx] at hpow
        exact absurd hu (Nat.not_le_of_gt hpow)
      | inr hge => exact hge
    have hlin : d * (c * x + 1) ≤ c * u + d := by
      rw [Nat.mul_add, natMulOneRight, natMulSwapMid d c x]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c hu_ge) d
    have hp : natPow d k * natPow (c * x + 1) k ≤ natPow (c * u + d) k := by
      rw [← natPowMulBase d (c * x + 1) k]
      exact natPowMonoBase hlin k
    exact natLtOfMulLtLeft (Nat.lt_of_le_of_lt hp hsep)
  · refine ⟨?_, ?_⟩
    · rw [← pow64_correct 53, ← pow64_correct 27, ← pow63_correct 2]
      exact natLeOfAddEq (d := 147632334713805548718070825363698001101226745774050202136104962257750691130767639767214385053161279186489992447) rfl
    · rw [← pow64_correct 27, ← pow127_correct 3, ← pow64_correct (4 * 53 + 27)]
      exact natLtOfAddEq (d := 5889362476308999179494742256263760767988786717045129341847119716664491830872631064135956253633269829615124396398057698976367346202551624161537559346773) rfl
  · refine ⟨?_, ?_⟩
    · rw [← pow64_correct 52, ← pow64_correct 53]
      exact natLeOfAddEq (d := 92337418761983052964476595216574216891487194292664002751038441924507731595071278876997168822324236991110421249) rfl
    · rw [← pow64_correct 52, ← pow129_correct 3, ← pow64_correct (8 * 53 + 52)]
      exact natLtOfAddEq (d := 32434516959858624358467377948950243920533585964673044626057462977168180198588092120987683652853445538110254079248404471484193776158772839418027248334332547086987875581951) rfl

/-! ### Section 11: Contractive `VecN` Lyapunov Envelope & `k`-Round Thorp Boundary Masks -/

def vecScale (c : ZInt) : List ZInt → List ZInt
  | [] => []
  | x :: xs => zMul c x :: vecScale c xs

def vecSqNorm : List ZInt → ZInt
  | [] => zZero
  | x :: xs => zAdd (zMul x x) (vecSqNorm xs)

def iterScaleSeq : List ZInt → List ZInt → List ZInt
  | [], v => v
  | c :: cs, v => iterScaleSeq cs (vecScale c v)

def prodSq : List ZInt → ZInt
  | [] => zOne
  | c :: cs => zMul (zMul c c) (prodSq cs)

def listPairLeSq : List ZInt → List ZInt → Prop
  | [], ds => match ds with | [] => True | _ :: _ => False
  | c :: cs, ds =>
    match ds with
    | [] => False
    | d :: ds' => zNonneg (zSub (zMul d d) (zMul c c)) ∧ listPairLeSq cs ds'

theorem vecSqNorm_nonneg : ∀ v : List ZInt, zNonneg (vecSqNorm v)
  | [] => Nat.le_refl 0
  | x :: xs => zNonneg_add (zSq_nonneg x) (vecSqNorm_nonneg xs)

theorem vecSqNorm_scale (c : ZInt) : ∀ v : List ZInt,
    zEq (vecSqNorm (vecScale c v)) (zMul (zMul c c) (vecSqNorm v))
  | [] => by cases c; unfold vecSqNorm vecScale zMul zZero zEq; rw [Nat.mul_zero, Nat.mul_zero]
  | x :: xs => by
    change zEq (zAdd (zMul (zMul c x) (zMul c x)) (vecSqNorm (vecScale c xs)))
               (zMul (zMul c c) (zAdd (zMul x x) (vecSqNorm xs)))
    rw [zMul_add_r]
    have hhead : zMul (zMul c x) (zMul c x) = zMul (zMul c c) (zMul x x) := by
      rw [zMul_assoc, ← zMul_assoc x c x, zMul_comm x c, zMul_assoc c x x, ← zMul_assoc]
    rw [hhead]
    exact zEq_add (zEq_refl _) (vecSqNorm_scale c xs)

theorem vecSqNorm_iterScaleSeq : ∀ (cs v : List ZInt),
    zEq (vecSqNorm (iterScaleSeq cs v)) (zMul (prodSq cs) (vecSqNorm v))
  | [], v => by
    unfold iterScaleSeq prodSq zOne zMul zEq
    cases vecSqNorm v; simp only []
    rw [natMulOneLeft, natMulOneLeft, natMulZeroLeft, natMulZeroLeft, Nat.add_zero, Nat.add_zero]
  | c :: cs, v => by
    have ih := vecSqNorm_iterScaleSeq cs (vecScale c v)
    have hst := zEq_mul_left (prodSq cs) (vecSqNorm_scale c v)
    have hrhs : zMul (prodSq cs) (zMul (zMul c c) (vecSqNorm v))
              = zMul (zMul (zMul c c) (prodSq cs)) (vecSqNorm v) := by
      rw [← zMul_assoc, zMul_comm (prodSq cs) (zMul c c)]
    rw [hrhs] at hst
    exact zEq_trans ih hst

theorem prodSq_nonneg : ∀ cs : List ZInt, zNonneg (prodSq cs)
  | [] => Nat.zero_le 1
  | c :: cs => zNonneg_mul (zSq_nonneg c) (prodSq_nonneg cs)

theorem prodSq_le : ∀ (cs ds : List ZInt), listPairLeSq cs ds →
    zNonneg (zSub (prodSq ds) (prodSq cs)) := by
  intro cs
  induction cs with
  | nil =>
    intro ds h
    cases ds with
    | nil => exact Nat.le_refl 1
    | cons _ _ => exact False.elim h
  | cons c cs ih =>
    intro ds h
    cases ds with
    | nil => exact False.elim h
    | cons d ds' =>
      rcases h with ⟨hcd, hrest⟩
      have hsum := zNonneg_add (zNonneg_mul hcd (prodSq_nonneg cs))
                               (zNonneg_mul (zSq_nonneg d) (ih ds' hrest))
      have heq : zEq (zAdd (zMul (zSub (zMul d d) (zMul c c)) (prodSq cs))
                           (zMul (zMul d d) (zSub (prodSq ds') (prodSq cs))))
                     (zSub (zMul (zMul d d) (prodSq ds')) (zMul (zMul c c) (prodSq cs))) := by
        unfold zSub
        rw [zMul_add_l, zMul_add_r, zMul_neg_l, zMul_neg_r,
            zAdd_comm (zMul (zMul d d) (prodSq cs)) (zNeg (zMul (zMul c c) (prodSq cs))),
            zAdd_comm (zMul (zMul d d) (prodSq ds')) (zNeg (zMul (zMul d d) (prodSq cs)))]
        rw [zAdd_comm (zNeg (zMul (zMul c c) (prodSq cs))) (zMul (zMul d d) (prodSq cs))]
        let A := zNeg (zMul (zMul c c) (prodSq cs))
        let B := zMul (zMul d d) (prodSq cs)
        let C := zMul (zMul d d) (prodSq ds')
        change zEq (zAdd (zAdd B A) (zAdd (zNeg B) C)) (zAdd C A)
        have hre : zAdd (zAdd B A) (zAdd (zNeg B) C) = zAdd (zAdd A (zNeg B)) (zAdd B C) := by
          rw [zAdd_comm B A, zAdd_comm (zNeg B) C,
              zAdd_assoc A B, zAdd_comm B (zAdd C (zNeg B)),
              zAdd_comm C (zNeg B), ← zAdd_assoc A (zAdd (zNeg B) C) B,
              ← zAdd_assoc A (zNeg B) C, zAdd_assoc (zAdd A (zNeg B)) C B, zAdd_comm C B]
        rw [hre, zAdd_comm C A]
        exact zEq_cancel_add_mid A B C
      exact zNonneg_of_eq heq hsum

def allFalse : Nat → List Bool
  | 0 => []
  | n + 1 => false :: allFalse n

def allTrue : Nat → List Bool
  | 0 => []
  | n + 1 => true :: allTrue n

def fixedCount : List Bool → Nat
  | [] => 0
  | false :: cs => 2 + fixedCount cs
  | true :: cs => fixedCount cs

def swapCount : List Bool → Nat
  | [] => 0
  | false :: cs => swapCount cs
  | true :: cs => 1 + swapCount cs

def orbitCount (cs : List Bool) : Nat := fixedCount cs + swapCount cs

def thorpRound : List Bool → List Nat → List Nat
  | [], xs => xs
  | c :: cs, xs =>
    match xs with
    | [] => []
    | [x] => [x]
    | x :: y :: rest =>
      match c with
      | false => x :: y :: thorpRound cs rest
      | true => y :: x :: thorpRound cs rest

def applyThorpRounds : List (List Bool) → List Nat → List Nat
  | [], xs => xs
  | r :: rs, xs => applyThorpRounds rs (thorpRound r xs)

theorem thorpRound_len : ∀ (cs : List Bool) (xs : List Nat),
    (thorpRound cs xs).length = xs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, [_] => rfl
  | false :: cs, _ :: _ :: rest => congrArg (· + 2) (thorpRound_len cs rest)
  | true :: cs, _ :: _ :: rest => congrArg (· + 2) (thorpRound_len cs rest)

theorem applyThorpRounds_len : ∀ (rs : List (List Bool)) (xs : List Nat),
    (applyThorpRounds rs xs).length = xs.length
  | [], _ => rfl
  | r :: rs, xs => by
    change (applyThorpRounds rs (thorpRound r xs)).length = xs.length
    rw [applyThorpRounds_len rs (thorpRound r xs), thorpRound_len r xs]

theorem fixed_allFalse : ∀ n : Nat, fixedCount (allFalse n) = 2 * n
  | 0 => rfl
  | n + 1 => by
    change 2 + fixedCount (allFalse n) = 2 * (n + 1)
    rw [fixed_allFalse n, Nat.mul_succ, Nat.add_comm]

theorem swap_allFalse : ∀ n : Nat, swapCount (allFalse n) = 0
  | 0 => rfl
  | n + 1 => swap_allFalse n

theorem fixed_allTrue : ∀ n : Nat, fixedCount (allTrue n) = 0
  | 0 => rfl
  | n + 1 => fixed_allTrue n

theorem swap_allTrue : ∀ n : Nat, swapCount (allTrue n) = n
  | 0 => rfl
  | n + 1 => by
    change 1 + swapCount (allTrue n) = n + 1
    rw [swap_allTrue n, Nat.add_comm]

/-- Theorem 11 (Contractive `VecN` Lyapunov envelope & `k`-round Thorp boundary masks):
    1. If `c_i² ≤ d_i²` and `∏ d_i² ≤ 1`, then `‖iterScaleSeq cs v‖² ≤ ‖v‖²` (unit/zero integer scaling; fractional contraction via Conjunct 2);
    2. Scaled contraction: if `c_i² ≤ d_i²` and `k · ∏ d_i² ≤ s`, then `k · ‖iterScaleSeq cs v‖² ≤ s · ‖v‖²`;
    3. `k`-round adjacent-pair Thorp swap layer preserves deck length identically;
    4. Exact Burnside partitions on `allFalse n` (`fixed=2n, swaps=0, orbits=2n`) and
       `allTrue n` (`fixed=0, swaps=n, orbits=n`) for ALL `n : Nat`. -/
theorem vec_n_contractive_lyapunov_and_thorp_kround_core :
    (∀ cs ds v : List ZInt, listPairLeSq cs ds → zNonneg (zSub zOne (prodSq ds)) →
      zNonneg (zSub (vecSqNorm v) (vecSqNorm (iterScaleSeq cs v))))
    ∧ (∀ (k s : Nat) (cs ds v : List ZInt), listPairLeSq cs ds →
        zNonneg (zSub (zOfNat s) (zMul (zOfNat k) (prodSq ds))) →
        zNonneg (zSub (zMul (zOfNat s) (vecSqNorm v)) (zMul (zOfNat k) (vecSqNorm (iterScaleSeq cs v)))))
    ∧ (∀ rs : List (List Bool), ∀ xs : List Nat, (applyThorpRounds rs xs).length = xs.length)
    ∧ (∀ n : Nat,
        fixedCount (allFalse n) = 2 * n ∧ swapCount (allFalse n) = 0 ∧ orbitCount (allFalse n) = 2 * n
        ∧ fixedCount (allTrue n) = 0 ∧ swapCount (allTrue n) = n ∧ orbitCount (allTrue n) = n) := by
  refine ⟨?_, ?_, applyThorpRounds_len, ?_⟩
  · intro cs ds v hle hcon
    have hstep1 := prodSq_le cs ds hle
    have h1mc := zNonneg_of_eq (by
      unfold zSub
      rw [zAdd_comm (zAdd zOne (zNeg (prodSq ds))) (zAdd (prodSq ds) (zNeg (prodSq cs)))]
      rw [zAdd_comm (zAdd (prodSq ds) (zNeg (prodSq cs))) (zAdd zOne (zNeg (prodSq ds)))]
      exact zEq_cancel_add_mid zOne (prodSq ds) (zNeg (prodSq cs))) (zNonneg_add hcon hstep1)
    have hmul := zNonneg_mul h1mc (vecSqNorm_nonneg v)
    have hdist : zEq (zMul (zSub zOne (prodSq cs)) (vecSqNorm v))
                     (zSub (vecSqNorm v) (zMul (prodSq cs) (vecSqNorm v))) := by
      unfold zSub; rw [zMul_add_l, zMul_neg_l]
      have h1v : zMul zOne (vecSqNorm v) = vecSqNorm v := by
        cases h : vecSqNorm v; unfold zOne zMul; simp only []
        rw [natMulOneLeft, natMulOneLeft, natMulZeroLeft, natMulZeroLeft, Nat.add_zero, Nat.add_zero]
      rw [h1v]; exact zEq_refl _
    exact zNonneg_sub_of_le (vecSqNorm_iterScaleSeq cs v) (zNonneg_of_eq hdist hmul)
  · intro k s cs ds v hle hsc
    have hstep1 := zNonneg_mul (show zNonneg (zOfNat k) from Nat.zero_le k) (prodSq_le cs ds hle)
    have hsck : zNonneg (zSub (zOfNat s) (zMul (zOfNat k) (prodSq cs))) := by
      have he : zEq (zAdd (zSub (zOfNat s) (zMul (zOfNat k) (prodSq ds)))
                          (zMul (zOfNat k) (zSub (prodSq ds) (prodSq cs))))
                    (zSub (zOfNat s) (zMul (zOfNat k) (prodSq cs))) := by
        unfold zSub; rw [zMul_add_r, zMul_neg_r]
        have hc := zEq_cancel_add_mid (zOfNat s) (zMul (zOfNat k) (prodSq ds)) (zNeg (zMul (zOfNat k) (prodSq cs)))
        exact hc
      exact zNonneg_of_eq he (zNonneg_add hsc hstep1)
    have hmul := zNonneg_mul hsck (vecSqNorm_nonneg v)
    have hdist : zEq (zMul (zSub (zOfNat s) (zMul (zOfNat k) (prodSq cs))) (vecSqNorm v))
                     (zSub (zMul (zOfNat s) (vecSqNorm v)) (zMul (zOfNat k) (zMul (prodSq cs) (vecSqNorm v)))) := by
      unfold zSub; rw [zMul_add_l, zMul_neg_l, zMul_assoc]; exact zEq_refl _
    have hsub := zEq_mul_left (zOfNat k) (vecSqNorm_iterScaleSeq cs v)
    exact zNonneg_sub_of_le hsub (zNonneg_of_eq hdist hmul)
  · intro n
    refine ⟨fixed_allFalse n, swap_allFalse n, ?_, fixed_allTrue n, swap_allTrue n, ?_⟩
    · unfold orbitCount; rw [fixed_allFalse, swap_allFalse, Nat.add_zero]
    · unfold orbitCount; rw [fixed_allTrue, swap_allTrue, natAddZeroLeft]

/-! ### Section 12: Universal 2D Welch Frame SOS & Pythagorean 4-Frame -/

def dot2 (u v : ZInt × ZInt) : ZInt := zAdd (zMul u.1 v.1) (zMul u.2 v.2)
def zSq (a : ZInt) : ZInt := zMul a a

def gramSumSq4 (v0 v1 v2 v3 : ZInt × ZInt) : ZInt :=
  let r (u : ZInt × ZInt) := zAdd (zAdd (zSq (dot2 u v0)) (zSq (dot2 u v1)))
                                  (zAdd (zSq (dot2 u v2)) (zSq (dot2 u v3)))
  zAdd (zAdd (r v0) (r v1)) (zAdd (r v2) (r v3))

def frameTr0 (v0 v1 v2 v3 : ZInt × ZInt) : ZInt :=
  zAdd (zAdd (zSq v0.1) (zSq v1.1)) (zAdd (zSq v2.1) (zSq v3.1))

def frameTr1 (v0 v1 v2 v3 : ZInt × ZInt) : ZInt :=
  zAdd (zAdd (zSq v0.2) (zSq v1.2)) (zAdd (zSq v2.2) (zSq v3.2))

def frameOff (v0 v1 v2 v3 : ZInt × ZInt) : ZInt :=
  zAdd (zAdd (zMul v0.1 v0.2) (zMul v1.1 v1.2)) (zAdd (zMul v2.1 v2.2) (zMul v3.1 v3.2))

def frameExcess (v0 v1 v2 v3 : ZInt × ZInt) : ZInt :=
  let tr0 := frameTr0 v0 v1 v2 v3
  let tr1 := frameTr1 v0 v1 v2 v3
  let off := frameOff v0 v1 v2 v3
  zAdd (zSq (zSub tr0 tr1)) (zMul (zOfNat 4) (zSq off))

theorem zAdd_cancel_neg_self (a : ZInt) : zEq (zAdd a (zNeg a)) zZero := by
  cases a; unfold zAdd zNeg zZero zEq; simp only []; rw [Nat.add_zero, natAddZeroLeft, Nat.add_comm]

theorem zAdd_zero_r (a : ZInt) : zAdd a zZero = a := by
  cases a; unfold zAdd zZero; rw [Nat.add_zero, Nat.add_zero]

theorem zTwo_mul_eq_add (a : ZInt) : zEq (zMul (zOfNat 2) a) (zAdd a a) := by
  cases a with | mk ap an =>
  unfold zMul zOfNat zAdd zEq; simp only []
  have h2 : ∀ n : Nat, 2 * n = n + n := fun n => by
    change (0 + 1 + 1) * n = n + n
    rw [natAddMul, natAddMul, natMulZeroLeft, natMulOneLeft, natAddZeroLeft]
  rw [h2 ap, h2 an, natMulZeroLeft, natMulZeroLeft, Nat.add_zero, Nat.add_zero]

def tr0List : List (ZInt × ZInt) → ZInt
  | [] => zZero
  | u :: us => zAdd (zSq u.1) (tr0List us)

def tr1List : List (ZInt × ZInt) → ZInt
  | [] => zZero
  | u :: us => zAdd (zSq u.2) (tr1List us)

def offList : List (ZInt × ZInt) → ZInt
  | [] => zZero
  | u :: us => zAdd (zMul u.1 u.2) (offList us)

def gramRow (u : ZInt × ZInt) : List (ZInt × ZInt) → ZInt
  | [] => zZero
  | v :: vs => zAdd (zSq (dot2 u v)) (gramRow u vs)

def gramList (us vs : List (ZInt × ZInt)) : ZInt :=
  match us with
  | [] => zZero
  | u :: us' => zAdd (gramRow u vs) (gramList us' vs)

theorem zMul_zero_r (a : ZInt) : zMul a zZero = zZero := by
  cases a; unfold zMul zZero; rw [Nat.mul_zero, Nat.mul_zero]

theorem zDot2_sq_eq (u v : ZInt × ZInt) :
    zEq (zSq (dot2 u v))
        (zAdd (zAdd (zMul (zSq u.1) (zSq v.1)) (zMul (zSq u.2) (zSq v.2)))
              (zMul (zOfNat 2) (zMul (zMul u.1 u.2) (zMul v.1 v.2)))) := by
  unfold zSq dot2
  rw [zMul_add_l, zMul_add_r, zMul_add_r]
  have h1 : zMul (zMul u.1 v.1) (zMul u.1 v.1) = zMul (zMul u.1 u.1) (zMul v.1 v.1) := by
    rw [zMul_assoc, ← zMul_assoc v.1 u.1 v.1, zMul_comm v.1 u.1, zMul_assoc u.1 v.1 v.1, ← zMul_assoc]
  have h2 : zMul (zMul u.2 v.2) (zMul u.2 v.2) = zMul (zMul u.2 u.2) (zMul v.2 v.2) := by
    rw [zMul_assoc, ← zMul_assoc v.2 u.2 v.2, zMul_comm v.2 u.2, zMul_assoc u.2 v.2 v.2, ← zMul_assoc]
  have h3 : zMul (zMul u.1 v.1) (zMul u.2 v.2) = zMul (zMul u.1 u.2) (zMul v.1 v.2) := by
    rw [zMul_assoc, ← zMul_assoc v.1 u.2 v.2, zMul_comm v.1 u.2, zMul_assoc u.2 v.1 v.2, ← zMul_assoc]
  have h4 : zMul (zMul u.2 v.2) (zMul u.1 v.1) = zMul (zMul u.1 u.2) (zMul v.1 v.2) := by
    rw [zMul_comm, h3]
  rw [h1, h2, h3, h4]
  let A := zMul (zMul u.1 u.1) (zMul v.1 v.1)
  let B := zMul (zMul u.2 u.2) (zMul v.2 v.2)
  let C := zMul (zMul u.1 u.2) (zMul v.1 v.2)
  have hre : zAdd (zAdd A C) (zAdd C B) = zAdd (zAdd A B) (zAdd C C) := by
    rw [zAdd_assoc A C (zAdd C B), zAdd_comm C B, ← zAdd_assoc C B C, zAdd_comm C B,
        zAdd_assoc B C C, ← zAdd_assoc A B (zAdd C C)]
  rw [hre]
  exact zEq_add (zEq_refl _) (zEq_symm (zTwo_mul_eq_add C))

theorem gramRow_eq (u : ZInt × ZInt) : ∀ vs : List (ZInt × ZInt),
    zEq (gramRow u vs)
        (zAdd (zAdd (zMul (zSq u.1) (tr0List vs)) (zMul (zSq u.2) (tr1List vs)))
              (zMul (zOfNat 2) (zMul (zMul u.1 u.2) (offList vs))))
  | [] => by
    unfold gramRow tr0List tr1List offList
    rw [zMul_zero_r, zMul_zero_r, zMul_zero_r, zMul_zero_r, zAdd_zero_r, zAdd_zero_r]
    exact zEq_refl _
  | v :: vs => by
    unfold gramRow tr0List tr1List offList
    have ih := gramRow_eq u vs
    have hhd := zDot2_sq_eq u v
    have hcomb := zEq_add hhd ih
    have s4 : ∀ p q r s : ZInt, zAdd (zAdd p q) (zAdd r s) = zAdd (zAdd p r) (zAdd q s) := fun p q r s => by
      rw [zAdd_assoc p q (zAdd r s), ← zAdd_assoc q r s, zAdd_comm q r, zAdd_assoc r q s, ← zAdd_assoc p r (zAdd q s)]
    have s6 : ∀ a1 b1 c1 a2 b2 c2 : ZInt,
        zAdd (zAdd (zAdd a1 b1) c1) (zAdd (zAdd a2 b2) c2)
        = zAdd (zAdd (zAdd a1 a2) (zAdd b1 b2)) (zAdd c1 c2) := fun a1 b1 c1 a2 b2 c2 => by
      rw [s4 (zAdd a1 b1) c1 (zAdd a2 b2) c2, s4 a1 b1 a2 b2]
    rw [s6] at hcomb
    rw [zMul_add_r, zMul_add_r, zMul_add_r, zMul_add_r]
    exact hcomb

theorem gramList_eq : ∀ (us vs : List (ZInt × ZInt)),
    zEq (gramList us vs)
        (zAdd (zAdd (zMul (tr0List us) (tr0List vs)) (zMul (tr1List us) (tr1List vs)))
              (zMul (zOfNat 2) (zMul (offList us) (offList vs))))
  | [], vs => by
    unfold gramList tr0List tr1List offList
    rw [zMul_comm zZero, zMul_comm zZero, zMul_comm zZero, zMul_zero_r, zMul_zero_r, zMul_zero_r, zMul_zero_r, zAdd_zero_r, zAdd_zero_r]
    exact zEq_refl _
  | u :: us, vs => by
    change zEq (zAdd (gramRow u vs) (gramList us vs))
               (zAdd (zAdd (zMul (zAdd (zSq u.1) (tr0List us)) (tr0List vs))
                           (zMul (zAdd (zSq u.2) (tr1List us)) (tr1List vs)))
                     (zMul (zOfNat 2) (zMul (zAdd (zMul u.1 u.2) (offList us)) (offList vs))))
    have ih := gramList_eq us vs
    have hhd := gramRow_eq u vs
    have hcomb := zEq_add hhd ih
    have s4 : ∀ p q r s : ZInt, zAdd (zAdd p q) (zAdd r s) = zAdd (zAdd p r) (zAdd q s) := fun p q r s => by
      rw [zAdd_assoc p q (zAdd r s), ← zAdd_assoc q r s, zAdd_comm q r, zAdd_assoc r q s, ← zAdd_assoc p r (zAdd q s)]
    have s6 : ∀ a1 b1 c1 a2 b2 c2 : ZInt,
        zAdd (zAdd (zAdd a1 b1) c1) (zAdd (zAdd a2 b2) c2)
        = zAdd (zAdd (zAdd a1 a2) (zAdd b1 b2)) (zAdd c1 c2) := fun a1 b1 c1 a2 b2 c2 => by
      rw [s4 (zAdd a1 b1) c1 (zAdd a2 b2) c2, s4 a1 b1 a2 b2]
    rw [s6] at hcomb
    rw [zMul_add_l, zMul_add_l, zMul_add_l, zMul_add_r]
    exact hcomb

theorem zParallelogram (a b : ZInt) :
    zEq (zMul (zOfNat 2) (zAdd (zSq a) (zSq b)))
        (zAdd (zSq (zAdd a b)) (zSq (zSub a b))) := by
  have hL := zTwo_mul_eq_add (zAdd (zSq a) (zSq b))
  have hsqA : zSq (zAdd a b) = zAdd (zAdd (zSq a) (zSq b)) (zAdd (zMul a b) (zMul a b)) := by
    unfold zSq
    rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_comm b a]
    rw [zAdd_assoc (zMul a a) (zMul a b), zAdd_comm (zMul a b) (zMul b b),
        ← zAdd_assoc (zMul a b) (zMul b b), zAdd_comm (zMul a b) (zMul b b),
        zAdd_assoc (zMul b b), ← zAdd_assoc (zMul a a) (zMul b b)]
  have hsqB : zSq (zSub a b) = zAdd (zAdd (zSq a) (zSq b)) (zNeg (zAdd (zMul a b) (zMul a b))) := by
    unfold zSq zSub
    rw [zMul_add_l, zMul_add_r, zMul_add_r, zMul_neg_r, zMul_neg_l, zMul_neg_l, zMul_neg_r, zMul_comm b a]
    have hnn : zNeg (zNeg (zMul b b)) = zMul b b := by cases zMul b b; rfl
    rw [hnn]
    have hnegAdd : zAdd (zNeg (zMul a b)) (zNeg (zMul a b)) = zNeg (zAdd (zMul a b) (zMul a b)) := by
      cases zMul a b; rfl
    rw [zAdd_assoc (zMul a a) (zNeg (zMul a b)), zAdd_comm (zNeg (zMul a b)) (zMul b b),
        ← zAdd_assoc (zNeg (zMul a b)) (zMul b b), zAdd_comm (zNeg (zMul a b)) (zMul b b),
        zAdd_assoc (zMul b b), ← zAdd_assoc (zMul a a) (zMul b b), hnegAdd]
  rw [hsqA, hsqB]
  let S := zAdd (zSq a) (zSq b)
  let C := zAdd (zMul a b) (zMul a b)
  have s4 : ∀ p q r s : ZInt, zAdd (zAdd p q) (zAdd r s) = zAdd (zAdd p r) (zAdd q s) := fun p q r s => by
    rw [zAdd_assoc p q (zAdd r s), ← zAdd_assoc q r s, zAdd_comm q r, zAdd_assoc r q s, ← zAdd_assoc p r (zAdd q s)]
  rw [s4 S C S (zNeg C)]
  have hR : zEq (zAdd (zAdd S S) (zAdd C (zNeg C))) (zAdd S S) := by
    have := zEq_add (zEq_refl (zAdd S S)) (zAdd_cancel_neg_self C)
    rw [zAdd_zero_r] at this
    exact this
  exact zEq_trans hL (zEq_symm hR)

theorem welch_2d_sos_identity (v0 v1 v2 v3 : ZInt × ZInt) :
    zEq (zMul (zOfNat 2) (gramSumSq4 v0 v1 v2 v3))
        (zAdd (zSq (zAdd (frameTr0 v0 v1 v2 v3) (frameTr1 v0 v1 v2 v3)))
              (frameExcess v0 v1 v2 v3)) := by
  let vs := [v0, v1, v2, v3]
  have z4eq : ∀ a b c d : ZInt, zAdd a (zAdd b (zAdd c (zAdd d zZero))) = zAdd (zAdd a b) (zAdd c d) := fun a b c d => by
    rw [zAdd_zero_r, ← zAdd_assoc]
  have hG : zEq (gramSumSq4 v0 v1 v2 v3) (gramList vs vs) := by
    have hrow : ∀ u : ZInt × ZInt,
        zAdd (zAdd (zSq (dot2 u v0)) (zSq (dot2 u v1))) (zAdd (zSq (dot2 u v2)) (zSq (dot2 u v3)))
        = gramRow u vs := fun u => (z4eq _ _ _ _).symm
    change zEq (zAdd (zAdd (zAdd (zAdd (zSq (dot2 v0 v0)) (zSq (dot2 v0 v1))) (zAdd (zSq (dot2 v0 v2)) (zSq (dot2 v0 v3))))
                           (zAdd (zAdd (zSq (dot2 v1 v0)) (zSq (dot2 v1 v1))) (zAdd (zSq (dot2 v1 v2)) (zSq (dot2 v1 v3)))))
                     (zAdd (zAdd (zAdd (zSq (dot2 v2 v0)) (zSq (dot2 v2 v1))) (zAdd (zSq (dot2 v2 v2)) (zSq (dot2 v2 v3))))
                           (zAdd (zAdd (zSq (dot2 v3 v0)) (zSq (dot2 v3 v1))) (zAdd (zSq (dot2 v3 v2)) (zSq (dot2 v3 v3))))))
               (zAdd (gramRow v0 vs) (zAdd (gramRow v1 vs) (zAdd (gramRow v2 vs) (zAdd (gramRow v3 vs) zZero))))
    rw [hrow v0, hrow v1, hrow v2, hrow v3, z4eq]
    exact zEq_refl _
  have htr0 : tr0List vs = frameTr0 v0 v1 v2 v3 := z4eq _ _ _ _
  have htr1 : tr1List vs = frameTr1 v0 v1 v2 v3 := z4eq _ _ _ _
  have hoff : offList vs = frameOff v0 v1 v2 v3 := z4eq _ _ _ _
  have hgram : zEq (gramSumSq4 v0 v1 v2 v3)
                   (zAdd (zAdd (zSq (frameTr0 v0 v1 v2 v3)) (zSq (frameTr1 v0 v1 v2 v3)))
                         (zMul (zOfNat 2) (zSq (frameOff v0 v1 v2 v3)))) := by
    have hg := gramList_eq vs vs
    rw [htr0, htr1, hoff] at hg
    exact zEq_trans hG hg
  have hmul := zEq_mul_left (zOfNat 2) hgram
  rw [zMul_add_r] at hmul
  have hp := zParallelogram (frameTr0 v0 v1 v2 v3) (frameTr1 v0 v1 v2 v3)
  have h4 : zMul (zOfNat 2) (zMul (zOfNat 2) (zSq (frameOff v0 v1 v2 v3)))
          = zMul (zOfNat 4) (zSq (frameOff v0 v1 v2 v3)) := by
    rw [← zMul_assoc]; rfl
  rw [h4] at hmul
  unfold frameExcess
  rw [← zAdd_assoc]
  exact zEq_trans hmul (zEq_add hp (zEq_refl _))

def pythTight0 : ZInt × ZInt := (zOfNat 5, zZero)
def pythTight1 : ZInt × ZInt := (zZero, zOfNat 5)
def pythTight2 : ZInt × ZInt := (zOfNat 3, zOfNat 4)
def pythTight3 : ZInt × ZInt := (zNeg (zOfNat 4), zOfNat 3)

def unbal0 : ZInt × ZInt := (zOfNat 5, zZero)
def unbal1 : ZInt × ZInt := (zOfNat 5, zZero)
def unbal2 : ZInt × ZInt := (zOfNat 3, zOfNat 4)
def unbal3 : ZInt × ZInt := (zOfNat 4, zOfNat 3)

/-- Theorem 12 (Universal 2D Welch 4-frame SOS identity & Pythagorean tight frame vs gap):
    1. For ALL 4 vectors `v0..v3 ∈ ZInt²`, `2·gramSumSq4 = (tr0+tr1)² + (tr0-tr1)² + 4·off²`,
       implying Welch lower bound `2·gramSumSq4 ≥ (tr0+tr1)²`;
    2. Exact tight Pythagorean 4-frame `{(5,0),(0,5),(3,4),(-4,3)}` achieves `excess = 0`
       (`2·5000 = 10000 = 100²`);
    3. Unbalanced 4-frame `{(5,0),(5,0),(3,4),(4,3)}` exhibits strict gap `excess = 4804 > 0`. -/
theorem welch_2d_frame_sos_and_pythagorean_tight_vs_gap_core :
    (∀ v0 v1 v2 v3 : ZInt × ZInt,
      zEq (zMul (zOfNat 2) (gramSumSq4 v0 v1 v2 v3))
          (zAdd (zSq (zAdd (frameTr0 v0 v1 v2 v3) (frameTr1 v0 v1 v2 v3)))
                (frameExcess v0 v1 v2 v3))
      ∧ zNonneg (zSub (zMul (zOfNat 2) (gramSumSq4 v0 v1 v2 v3))
                      (zSq (zAdd (frameTr0 v0 v1 v2 v3) (frameTr1 v0 v1 v2 v3)))))
    ∧ zEq (frameExcess pythTight0 pythTight1 pythTight2 pythTight3) zZero
    ∧ zEq (zMul (zOfNat 2) (gramSumSq4 pythTight0 pythTight1 pythTight2 pythTight3)) (zOfNat 10000)
    ∧ zEq (frameExcess unbal0 unbal1 unbal2 unbal3) (zOfNat 4804)
    ∧ 0 < 4804 := by
  refine ⟨?_, rfl, rfl, rfl, Nat.zero_lt_succ 4803⟩
  intro v0 v1 v2 v3
  have hsos := welch_2d_sos_identity v0 v1 v2 v3
  refine ⟨hsos, ?_⟩
  have hex_nn : zNonneg (frameExcess v0 v1 v2 v3) :=
    zNonneg_add (zSq_nonneg _) (zNonneg_mul (Nat.zero_le 4) (zSq_nonneg _))
  have heq : zEq (frameExcess v0 v1 v2 v3)
                 (zSub (zMul (zOfNat 2) (gramSumSq4 v0 v1 v2 v3))
                       (zSq (zAdd (frameTr0 v0 v1 v2 v3) (frameTr1 v0 v1 v2 v3)))) := by
    let T := zSq (zAdd (frameTr0 v0 v1 v2 v3) (frameTr1 v0 v1 v2 v3))
    let E := frameExcess v0 v1 v2 v3
    have hs := zEq_add hsos (zEq_refl (zNeg T))
    unfold zSub
    refine zEq_trans ?_ (zEq_symm hs)
    rw [zAdd_comm T E]
    exact zEq_symm (by
      have := zEq_add (zEq_refl E) (zAdd_cancel_neg_self T)
      rw [zAdd_assoc]
      rw [zAdd_zero_r] at this; exact this)
  exact zNonneg_of_eq heq hex_nn

end DAS.MathToolkit.M38
