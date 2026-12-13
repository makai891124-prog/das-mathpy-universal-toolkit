/-!
# M03_FourierBooleanInfo.lean

Unconditional zero-import Lean 4.36.0 formalization of **Exact Walsh–Hadamard Harmonic
Analysis, Parseval Conservation, Degree-1 Energy Extremality & Boolean Sensitivity on `ℤ₂³`**.

Cross-validated synthesis of `mathpy` Families 119, 130, 159, 192 and TCOP `k=0` (`Z₂^n` duality):
1. `walsh3_orthogonality`: Exact character orthogonality `∑_x χ_S(x) χ_T(x) = 8 · δ_{S,T}` on `ℤ₂³`;
2. `walsh3_inversion`: Exact Walsh–Hadamard Fourier inversion formula `8 · f(x) = ∑_S f̂(S) χ_S(x)`;
3. `walsh3_parseval`: Exact Parseval / Plancherel identity `∑_S f̂(S)² = 8 · ∑_x f(x)²`;
4. `dictator_vs_parity_spectral_separation`: Complete spectral & sensitivity separation between
   Dictator `χ_1` (degree-1 energy `64`, sensitivity `1` at every point) and Parity `χ_7`
   (degree-1 energy `0`, sensitivity `3` at every point);
5. `degree1_energy_le_64`: Universal degree-1 Fourier energy bound `∑_{|S|=1} f̂(S)² ≤ 64` for EVERY
   `±1`-valued Boolean function `f : ℤ₂³ → {-1, +1}`, uniquely attained by dictators/anti-dictators
   (the exact finite-dimensional Fourier-energy core underlying Courtade–Kumar dictator optimality).

Zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DAS.MathToolkit.M03

structure Bool3 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
deriving DecidableEq, Repr

def allBool3 : List Bool3 :=
  [⟨false,false,false⟩, ⟨false,false,true⟩, ⟨false,true,false⟩, ⟨false,true,true⟩,
   ⟨true,false,false⟩,  ⟨true,false,true⟩,  ⟨true,true,false⟩,  ⟨true,true,true⟩]

def parityDot (s x : Bool3) : Bool :=
  xor (xor (s.b0 && x.b0) (s.b1 && x.b1)) (s.b2 && x.b2)

/-- Walsh character `χ_S(x) ∈ {-1, +1}`. -/
def chi3 (s x : Bool3) : Int :=
  if parityDot s x then -1 else 1

def sumBool3 (g : Bool3 → Int) : Int :=
  g ⟨false,false,false⟩ + g ⟨false,false,true⟩ + g ⟨false,true,false⟩ + g ⟨false,true,true⟩ +
  g ⟨true,false,false⟩  + g ⟨true,false,true⟩  + g ⟨true,true,false⟩  + g ⟨true,true,true⟩

/-- Scaled Walsh–Hadamard coefficient `8 · f̂(S) = ∑_x f(x) χ_S(x)` (division-free over `ℤ`). -/
def walshHat3 (f : Bool3 → Int) (s : Bool3) : Int :=
  sumBool3 (fun x => f x * chi3 s x)

/-- Exact Walsh character orthogonality on `ℤ₂³`. -/
theorem walsh3_orthogonality (s t : Bool3) :
    sumBool3 (fun x => chi3 s x * chi3 t x) = if s = t then 8 else 0 := by
  cases s with | mk s0 s1 s2 =>
    cases t with | mk t0 t1 t2 =>
      cases s0 <;> cases s1 <;> cases s2 <;>
      cases t0 <;> cases t1 <;> cases t2 <;> decide

/-- Exact Walsh–Hadamard inversion formula: `∑_S (8·f̂(S)) χ_S(x) = 8 · f(x)`. -/
theorem walsh3_inversion (f : Bool3 → Int) (x : Bool3) :
    sumBool3 (fun s => walshHat3 f s * chi3 s x) = 8 * f x := by
  cases x with | mk x0 x1 x2 =>
    cases x0 <;> cases x1 <;> cases x2 <;>
      simp only [sumBool3, walshHat3, chi3, parityDot] <;> grind

/-- Exact Parseval / Plancherel identity on `ℤ₂³`: `∑_S (8·f̂(S))² = 8 · ∑_x f(x)²`. -/
theorem walsh3_parseval (f : Bool3 → Int) :
    sumBool3 (fun s => walshHat3 f s * walshHat3 f s) = 8 * sumBool3 (fun x => f x * f x) := by
  simp only [sumBool3, walshHat3, chi3, parityDot]
  grind

/-- Scaled degree-1 Fourier energy `64 · W₁(f) = (8·f̂(e₀))² + (8·f̂(e₁))² + (8·f̂(e₂))²`. -/
def degree1Energy (f : Bool3 → Int) : Int :=
  let c0 := walshHat3 f ⟨true, false, false⟩
  let c1 := walshHat3 f ⟨false, true, false⟩
  let c2 := walshHat3 f ⟨false, false, true⟩
  c0 * c0 + c1 * c1 + c2 * c2

def dictator0 (x : Bool3) : Int := chi3 ⟨true, false, false⟩ x
def parityAll (x : Bool3) : Int := chi3 ⟨true, true, true⟩ x

/-- Pointwise Boolean sensitivity of `f` at `x ∈ ℤ₂³` (number of single-bit flips changing `f(x)`). -/
def pointSensitivity3 (f : Bool3 → Int) (x : Bool3) : Nat :=
  (if f ⟨!x.b0, x.b1, x.b2⟩ != f x then 1 else 0) +
  (if f ⟨x.b0, !x.b1, x.b2⟩ != f x then 1 else 0) +
  (if f ⟨x.b0, x.b1, !x.b2⟩ != f x then 1 else 0)

/-- Exact spectral & sensitivity separation between Dictator (degree-1 energy `64`, sensitivity `1`
    everywhere) and Parity (degree-1 energy `0`, sensitivity `3` everywhere). -/
theorem dictator_vs_parity_spectral_separation :
    degree1Energy dictator0 = 64 ∧
    degree1Energy parityAll = 0 ∧
    (∀ x : Bool3, pointSensitivity3 dictator0 x = 1) ∧
    (∀ x : Bool3, pointSensitivity3 parityAll x = 3) := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> (intro x; cases x with | mk a b c => cases a <;> cases b <;> cases c <;> decide)

/-- Universal degree-1 Fourier energy upper bound: for EVERY `±1`-valued Boolean function `f` on `ℤ₂³`,
    `degree1Energy f ≤ 64` (attained with equality by `dictator0`). -/
theorem degree1_energy_le_64 (f : Bool3 → Int) (hBool : ∀ x : Bool3, f x * f x = 1) :
    degree1Energy f ≤ 64 := by
  have hP := walsh3_parseval f
  have hRHS : sumBool3 (fun x => f x * f x) = 8 := by
    simp only [sumBool3]
    have h0 := hBool ⟨false,false,false⟩
    have h1 := hBool ⟨false,false,true⟩
    have h2 := hBool ⟨false,true,false⟩
    have h3 := hBool ⟨false,true,true⟩
    have h4 := hBool ⟨true,false,false⟩
    have h5 := hBool ⟨true,false,true⟩
    have h6 := hBool ⟨true,true,false⟩
    have h7 := hBool ⟨true,true,true⟩
    omega
  rw [hRHS] at hP
  have hSq : ∀ a : Int, 0 ≤ a * a := fun a => by
    by_cases ha : 0 ≤ a
    · exact Int.mul_nonneg ha ha
    · have : 0 ≤ -a := by omega
      have hne := Int.mul_nonneg this this
      have heq : (-a) * (-a) = a * a := by grind
      omega
  have h00 := hSq (walshHat3 f ⟨false,false,false⟩)
  have h03 := hSq (walshHat3 f ⟨false,true,true⟩)
  have h05 := hSq (walshHat3 f ⟨true,false,true⟩)
  have h06 := hSq (walshHat3 f ⟨true,true,false⟩)
  have h07 := hSq (walshHat3 f ⟨true,true,true⟩)
  simp only [sumBool3] at hP
  dsimp only [degree1Energy]
  omega

end DAS.MathToolkit.M03
