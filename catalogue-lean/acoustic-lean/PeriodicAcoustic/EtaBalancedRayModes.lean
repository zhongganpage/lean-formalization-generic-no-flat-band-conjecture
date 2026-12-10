import PeriodicAcoustic.EtaCorner
import PeriodicAcoustic.MatrixElement
import PeriodicAcoustic.WeakModeTests

/-! Exact plane-wave branches on the two balanced rays of the unmatched
tensor. The branch energies do not depend on the trace-free amplitude. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

private abbrev axialHarmonic : Index := Class49.g 1 0 0

private theorem axialHarmonic_mem : axialHarmonic ∈ Class49.frequencies := by decide +kernel

private def transverseAmplitude (η : ℝ) (g : Index) (i j : Fin 3) : ℂ :=
  if g = axialHarmonic ∧ i = j then
    if i = 0 then 0 else ((if i = 1 then η / 2 else -(η / 2)) : ℝ)
  else 0

/-- The literal tensor with a real, potentially irrational modulation amplitude. -/
def etaRealTensor (η : ℝ) : TrigTensor where
  frequencies := Class49.frequencies
  background := Class49.tensor.background
  amplitude g i j := Class49.tensor.amplitude g i j + transverseAmplitude η g i j
  background_symm := Class49.tensor.background_symm
  amplitude_symm g hg i j := by
    rw [Class49.tensor.amplitude_symm g hg i j]
    by_cases h : i = j
    · subst j
      rfl
    · simp [transverseAmplitude, h, Ne.symm h]

theorem etaRealTensor_field_eq (η : ℝ) : (etaRealTensor η).field = etaField η := by
  funext x i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simpa only [TrigTensor.field, etaRealTensor, transverseAmplitude, ite_self, add_zero,
        etaField, ite_true, Class49.tensor] using Class49.field_axial x
    · have hterm (g : Index) :
        (etaRealTensor η).amplitude g i i =
          if g = axialHarmonic then ((if i = 1 then η / 2 else -(η / 2)) : ℝ) else 0 := by
        by_cases hg : g = axialHarmonic <;>
          simp [etaRealTensor, Class49.tensor, transverseAmplitude, hi, hg]
      change Class49.tensor.background i i + (∑ g ∈ Class49.frequencies, 2 *
        ((etaRealTensor η).amplitude g i i * mFourier g x).re) = _
      rw [show (∑ g ∈ Class49.frequencies, 2 *
          ((etaRealTensor η).amplitude g i i * mFourier g x).re) =
          2 * (((if i = 1 then η / 2 else -(η / 2)) : ℝ) * (mFourier axialHarmonic x).re) by
        simp_rw [hterm]
        rw [Finset.sum_eq_single_of_mem axialHarmonic axialHarmonic_mem]
        · simp [Complex.mul_re]
        · intro g _ hg
          simp [hg]]
      by_cases h : i = 1 <;> simp [etaField, Class49.tensor, hi, h, Class49.cosine] <;> ring
  · have hnot : ¬ (i = 0 ∧ j = 0) := fun h0 => hij (h0.1.trans h0.2.symm)
    simp [TrigTensor.field, etaRealTensor, Class49.tensor, etaField, transverseAmplitude, hij, hnot]

private theorem eta_coeff_offDiagonal (η : ℝ) (g : Index) (i j : Fin 3) (h : i ≠ j) :
    (etaRealTensor η).coefficient g i j = 0 := by
  have hnot : ¬ (i = 0 ∧ j = 0) := fun h0 => h (h0.1.trans h0.2.symm)
  simp [TrigTensor.coefficient, etaRealTensor, Class49.tensor, transverseAmplitude, h, hnot]

private theorem eta_coeff_transverse (η : ℝ) (h : Index) (i : Fin 3) (hi : i ≠ 0) :
    (etaRealTensor η).coefficient h i i =
      (if h = 0 then 1 else 0) +
        (if axialHarmonic = h then ((if i = 1 then η / 2 else -(η / 2)) : ℝ) else 0) +
        (if -axialHarmonic = h then ((if i = 1 then η / 2 else -(η / 2)) : ℝ) else 0) := by
  simp only [TrigTensor.coefficient, etaRealTensor, Class49.tensor, hi, ite_true,
    false_and, ite_false, zero_add]
  rw [Finset.sum_eq_single_of_mem axialHarmonic axialHarmonic_mem]
  · simp only [transverseAmplitude, and_true, ite_eq_right hi, ↓reduceIte, apply_ite,
      Complex.conj_ofReal]
    split_ifs <;> simp <;> ring
  · intro g _ hg
    simp [transverseAmplitude, hg]

/-- `negative = true` selects the ray along `(0,1,-1)`. -/
def etaBalancedPhase (negative : Bool) (b : ℝ) : Phase :=
  ![0,b, if negative then -b else b]

def etaBalancedMode (negative : Bool) (n : ℤ) : Index :=
  Class49.g 0 n (if negative then -n else n)

def etaBalancedEnergy (b : ℝ) (n : ℤ) : ℝ := 2 * (2 * Real.pi * (n : ℝ) + b)^2

private theorem etaBalancedWeight (negative : Bool) (b : ℝ) (n : ℤ) :
    modeWeight (etaBalancedPhase negative b) (etaBalancedMode negative n) =
      etaBalancedEnergy b n := by
  cases negative <;>
    simp [modeWeight, momentum, etaBalancedPhase, etaBalancedMode, etaBalancedEnergy,
      Class49.g, Fin.sum_univ_three] <;> ring

private theorem etaBalanced_matrixElement (η b : ℝ) (negative : Bool) (n : ℤ) (m : Index) :
    let k := etaBalancedPhase negative b
    let r := etaBalancedMode negative n
    weakForm (etaField η) (modeVector k m) (modeVector k r) =
      weakForm identityField (modeVector k m) (modeVector k r) := by
  dsimp only
  set k := etaBalancedPhase negative b
  set r := etaBalancedMode negative n
  have hr0 : momentum k r 0 = 0 := by
    simp [k, r, momentum, etaBalancedPhase, etaBalancedMode, Class49.g]
  rw [← etaRealTensor_field_eq, weakForm_matrix_element, weakForm_mode_right,
    etaBalancedWeight]
  simp only [Fin.sum_univ_three, eta_coeff_offDiagonal η _ 0 1 (by decide),
    eta_coeff_offDiagonal η _ 0 2 (by decide), eta_coeff_offDiagonal η _ 1 2 (by decide),
    eta_coeff_offDiagonal η _ 2 1 (by decide), hr0, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_add, add_zero, eta_coeff_transverse η _ 1 (by decide), eta_coeff_transverse η _ 2 (by decide)]
  simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  have hinner : inner ℂ (modeVector k m).val (modeVector k r).val = if m = r then 1 else 0 := by
    exact (orthonormal_iff_ite.mp (mFourierBasis (d := Fin 3)).orthonormal) m r
  rw [hinner]
  by_cases h : m - r = 0
  · have hmr : m = r := sub_eq_zero.mp h
    subst m
    have hg0 : axialHarmonic ≠ (0 : Index) := by decide +kernel
    have hng0 : -axialHarmonic ≠ (0 : Index) := neg_ne_zero.mpr hg0
    simp only [sub_self, hng0, hg0, ite_false, ite_true, mul_one]
    cases negative <;> simp [k, r, momentum, etaBalancedPhase, etaBalancedMode, etaBalancedEnergy,
      Class49.g] <;> ring
  · have hmr : m ≠ r := sub_ne_zero.mp h
    simp only [h, hmr, ite_false, zero_add, mul_zero]
    have hrows (hs : axialHarmonic = m-r ∨ -axialHarmonic = m-r) : m 1 = r 1 ∧ m 2 = r 2 := by
      rcases hs with hs | hs
      · have h1 := congrFun hs 1
        have h2 := congrFun hs 2
        simp [axialHarmonic, Class49.g] at h1 h2
        omega
      · have h1 := congrFun hs 1
        have h2 := congrFun hs 2
        simp [axialHarmonic, Class49.g] at h1 h2
        omega
    by_cases hh : m 1 = r 1 ∧ m 2 = r 2
    · have hm1 : momentum k m 1 = momentum k r 1 := by simp [momentum, hh.1]
      have hm2 : momentum k m 2 = momentum k r 2 := by simp [momentum, hh.2]
      have hr2 : momentum k r 2 = if negative then -(momentum k r 1) else momentum k r 1 := by
        cases negative <;> simp [k, r, momentum, etaBalancedPhase, etaBalancedMode, Class49.g]
        ring
      rw [hm1, hm2, hr2]
      cases negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> push_cast <;> ring
    · have hp : axialHarmonic ≠ m-r := fun hp => hh (hrows (Or.inl hp))
      have hn : -axialHarmonic ≠ m-r := fun hn => hh (hrows (Or.inr hn))
      simp [hp, hn]

/-- Every exact plane wave on either balanced ray has the source energy. -/
theorem etaBalanced_weakEquation (η b : ℝ) (negative : Bool) (n : ℤ)
    (v : FormVector (etaBalancedPhase negative b)) :
    weakForm (etaField η) v (modeVector (etaBalancedPhase negative b) (etaBalancedMode negative n)) =
      (etaBalancedEnergy b n : ℂ) *
        inner ℂ v.val (modeVector (etaBalancedPhase negative b) (etaBalancedMode negative n)).val := by
  apply weak_equation_of_mode_tests (etaField_bounded η)
  intro m
  rw [etaBalanced_matrixElement η b negative n m, weakForm_mode_right, etaBalancedWeight]

/-- A source eigenstate exists on each ray branch for every real ray parameter. -/
theorem etaBalanced_present (η b : ℝ) (negative : Bool) (n : ℤ) :
    Present (etaField η) (etaBalancedPhase negative b) (etaBalancedEnergy b n) :=
  ⟨_, (mFourierBasis (d := Fin 3)).orthonormal.ne_zero _, etaBalanced_weakEquation η b negative n⟩

end PeriodicAcoustic.Inertia.R159
