import PeriodicAcoustic.ScaledEntries
import PeriodicAcoustic.LowModeMass
import Mathlib.Data.Rat.BigOperators

/-! An executable rational certificate for real cosine coefficients. The
candidate inverse and its finite row and column sets are inputs to the test. -/

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

/-- Each real amplitude represents both Fourier signs, exactly as in TrigTensor. -/
structure RationalTensor where
  frequencies : Finset Index
  background : Fin 3 → Fin 3 → ℚ
  amplitude : Index → Fin 3 → Fin 3 → ℚ
  background_symm : ∀ i j, background i j = background j i
  amplitude_symm : ∀ g ∈ frequencies, ∀ i j, amplitude g i j = amplitude g j i

namespace RationalTensor

noncomputable def toTrig (A : RationalTensor) : TrigTensor where
  frequencies := A.frequencies
  background i j := A.background i j
  amplitude g i j := A.amplitude g i j
  background_symm i j := by rw [A.background_symm]
  amplitude_symm g hg i j := by rw [A.amplitude_symm g hg]

noncomputable def realPhase (q : Fin 3 → ℚ) : Phase := fun i => (q i : ℝ)

def coefficient (A : RationalTensor) (h : Index) (i j : Fin 3) : ℚ :=
  (if h = 0 then A.background i j else 0) +
    ∑ g ∈ A.frequencies, ((if g = h then A.amplitude g i j else 0) +
      (if -g = h then A.amplitude g i j else 0))

def normalizedEntry (A : RationalTensor) (q : Fin 3 → ℚ) (m n : Index) : ℚ :=
  ∑ i, ∑ j, ((m i : ℚ) + q i) * A.coefficient (m - n) i j * ((n j : ℚ) + q j)

/-- Zero trial entries need no evaluation of the corresponding matrix entry. -/
def residual (A : RationalTensor) (q : Fin 3 → ℚ) (s : ℚ) (F : Finset Index)
    (U : Index → Index → ℚ) (m n : Index) : ℚ :=
  (∑ j ∈ F, if U j n = 0 then 0 else
      (A.normalizedEntry q m j - (if m = j then s else 0)) * U j n) -
    (if m = n then 1 else 0)

def outgoing (A : RationalTensor) (n : Index) : Finset Index :=
  insert n ((A.frequencies.image (fun g => g + n)) ∪ (A.frequencies.image (fun g => -g + n)))

def rows (A : RationalTensor) (Y F : Finset Index) : Finset Index :=
  Y ∪ F.biUnion A.outgoing

/-- Enumerate the signed integer interval by translating the natural interval
from zero to 2K. This avoids real-order instances in executable code. -/
def coordRange (K : ℕ) : Finset ℤ :=
  (Finset.range (2 * K + 1)).image fun i : ℕ => (i : ℤ) - (K : ℤ)

private theorem coordRange_eq (K : ℕ) : coordRange K = Finset.Icc (-(K : ℤ)) K := by
  ext z
  simp only [coordRange, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(z + K).toNat, ?_, ?_⟩ <;> omega

/-- Executable copy of the physical finite cube. -/
def cube (K : ℕ) : Finset Index :=
  Fintype.piFinset fun _ => coordRange K

theorem cube_eq_modeCube (K : ℕ) : cube K = modeCube K := by
  simp only [cube, coordRange_eq, modeCube]

def frobenius (A : RationalTensor) (q : Fin 3 → ℚ) (s : ℚ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℚ) : ℚ :=
  ∑ n ∈ cube K, ∑ m ∈ T, (A.residual q s F U m n) ^ 2

/-- Check positivity, the Brillouin-zone restriction, outgoing-row coverage,
and the strict Frobenius inequality. The separate physical ellipticity bound
is needed when applying the soundness theorem. -/
def passes (A : RationalTensor) (q : Fin 3 → ℚ) (s a : ℚ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℚ) : Bool :=
  decide (0 < a ∧ (∀ j, |q j| ≤ 1 / 2) ∧ A.rows (cube K) F ⊆ T ∧
    s < a * ((K : ℚ) + 1 / 2) ^ 2 * (1 - A.frobenius q s K F T U))

theorem passes_iff (A : RationalTensor) (q : Fin 3 → ℚ) (s a : ℚ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℚ) :
    A.passes q s a K F T U = true ↔
      0 < a ∧ (∀ j, |q j| ≤ 1 / 2) ∧ A.rows (modeCube K) F ⊆ T ∧
        s < a * ((K : ℚ) + 1 / 2) ^ 2 * (1 - A.frobenius q s K F T U) := by
  simp [passes, cube_eq_modeCube]

theorem coefficient_cast (A : RationalTensor) (h : Index) (i j : Fin 3) :
    A.toTrig.coefficient h i j = (A.coefficient h i j : ℂ) := by
  simp only [TrigTensor.coefficient, coefficient, toTrig, Rat.cast_add, Rat.cast_sum,
    apply_ite, Rat.cast_zero, Complex.ofReal_ratCast, map_ratCast]

theorem normalizedEntry_cast (A : RationalTensor) (q : Fin 3 → ℚ) (m n : Index) :
    A.toTrig.normalizedEntry (realPhase q) m n = (A.normalizedEntry q m n : ℂ) := by
  simp [TrigTensor.normalizedEntry, normalizedMomentum, realPhase, normalizedEntry, coefficient_cast]

theorem residual_cast (A : RationalTensor) (q : Fin 3 → ℚ) (s : ℚ) (F : Finset Index)
    (U : Index → Index → ℚ) (m n : Index) :
    A.toTrig.residual (realPhase q) s F (fun j l => (U j l : ℂ)) m n =
      (A.residual q s F U m n : ℂ) := by
  have c_ite (p : Prop) [Decidable p] (x y : ℚ) :
      ((if p then x else y : ℚ) : ℂ) = if p then (x : ℂ) else (y : ℂ) := by split <;> rfl
  simp only [TrigTensor.residual, residual, normalizedEntry_cast, Rat.cast_sub, Rat.cast_sum,
    Rat.cast_mul, c_ite, Rat.cast_zero, Rat.cast_one, Complex.ofReal_ratCast]
  apply congrArg (fun z : ℂ => z - (if m = n then 1 else 0))
  apply Finset.sum_congr rfl
  intro j _
  by_cases hu : U j n = 0 <;> simp [hu]

theorem frobenius_cast (A : RationalTensor) (q : Fin 3 → ℚ) (s : ℚ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℚ) :
    (∑ n ∈ modeCube K, ∑ m ∈ T,
      ‖A.toTrig.residual (realPhase q) s F (fun j l => (U j l : ℂ)) m n‖ ^ 2) =
      (A.frobenius q s K F T U : ℝ) := by
  simp only [residual_cast, Complex.norm_ratCast, sq_abs, frobenius, Rat.cast_sum, Rat.cast_pow,
    cube_eq_modeCube]

end RationalTensor
end PeriodicAcoustic
