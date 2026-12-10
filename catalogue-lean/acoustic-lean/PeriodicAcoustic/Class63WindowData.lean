import PeriodicAcoustic.Class56CutoffArithmetic
import PeriodicAcoustic.RationalComplexFourier

/-! Exact source data for the seven four-row complex Schur comparisons,
including the physical phase, normalization, and the closed window. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class63

attribute [local instance] circleHaarMeasureSpace

/-- The normalized panel and the literal finite directed comparison data. -/
structure WindowRow where
  lower : ℚ
  upper : ℚ
  β₁ : ℚ
  β₂ : ℚ
  core : ℚ
  next : ℚ
  liftSize : ℕ
  negativeCount : ℕ
  minusPivot : ℚ
  plusPivot : ℚ

def windowRow : Fin 7 → WindowRow :=
  ![⟨718/100,798/100,0,1/2,25,101/4,624,312,3876/10000,655/10000⟩,
    ⟨798/100,878/100,1/2,0,25,101/4,624,312,2854/10000,800/10000⟩,
    ⟨878/100,918/100,1/2,0,32,137/4,832,416,233/10000,447/100000⟩,
    ⟨918/100,998/100,1/2,1/2,32,65/2,768,384,6415/10000,679/100000⟩,
    ⟨998/100,1078/100,1/2,1/2,32,65/2,768,384,6423/10000,1667/100000⟩,
    ⟨1078/100,1158/100,0,0,32,34,808,404,6627/10000,320/10000⟩,
    ⟨1158/100,1238/100,0,0,32,34,808,404,5876/10000,400/10000⟩]

def WindowRow.transversePhase (r : WindowRow) : Fin 2 → ℝ :=
  ![(r.β₁ : ℝ),(r.β₂ : ℝ)]

/-- Phase divided by 2π, including the fixed axial imaginary part. -/
def WindowRow.gaussianPhase (r : WindowRow) : Fin 3 → GaussianRat :=
  ![⟨1/2,1/2⟩,⟨r.β₁,0⟩,⟨r.β₂,0⟩]

theorem WindowRow.gaussianPhase_physical (r : WindowRow) :
    rationalPhysicalComplexPhase r.gaussianPhase = Class56.comparisonPhase r.transversePhase := by
  funext j
  fin_cases j <;>
    simp [rationalPhysicalComplexPhase, WindowRow.gaussianPhase, WindowRow.transversePhase,
      GaussianRat.toComplex_eq, Class56.comparisonPhase] <;>
    apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] <;>
    ring

def WindowRow.midpoint (r : WindowRow) : ℚ := (r.lower+r.upper)/2
def WindowRow.radius (r : WindowRow) : ℚ := (r.upper-r.lower)/2
def WindowRow.exteriorInverseBound (r : WindowRow) : ℚ := (r.next-r.upper-15)⁻¹

theorem windowRow_numeric (i : Fin 7) :
    let r := windowRow i
    r.lower < r.upper ∧ r.upper+15 < r.next ∧ r.core < r.next ∧
      r.liftSize = 2*r.negativeCount ∧ 0 < r.minusPivot ∧ 0 < r.plusPivot := by
  have h : ∀ i : Fin 7,
      let r := windowRow i
      r.lower < r.upper ∧ r.upper+15 < r.next ∧ r.core < r.next ∧
        r.liftSize = 2*r.negativeCount ∧ 0 < r.minusPivot ∧ 0 < r.plusPivot := by
    decide +kernel
  exact h i

theorem windowRow_phase_bounds (i : Fin 7) :
    let r := windowRow i
    0 ≤ r.β₁ ∧ r.β₁ ≤ 1/2 ∧ 0 ≤ r.β₂ ∧ r.β₂ ≤ 1/2 ∧ r.next ≤ 137/4 := by
  have h : ∀ i : Fin 7,
      let r := windowRow i
      0 ≤ r.β₁ ∧ r.β₁ ≤ 1/2 ∧ 0 ≤ r.β₂ ∧ r.β₂ ≤ 1/2 ∧ r.next ≤ 137/4 := by
    decide +kernel
  exact h i

/-- Row orders for the core and the two exterior axial boundary pairs. -/
def coreAxialLabel : Fin 4 → ℤ := ![-2,-1,0,1]
def tailAxialLabel : Fin 4 → ℤ := ![-4,-3,2,3]
def tailWeight : Fin 4 → ℚ := ![39/20,67/50,67/50,39/20]
def tailSign : Fin 4 → ℚ := ![-1,-1,1,1]
def tailInverseWeightNumerator : Fin 4 → ℤ := ![20*67,50*39,50*39,20*67]

theorem tailInverseWeight_exact (j : Fin 4) :
    ((tailInverseWeightNumerator j : ℚ)/(67*39)) = (tailWeight j)⁻¹ := by
  fin_cases j <;> norm_num [tailInverseWeightNumerator,tailWeight]

theorem liftedPotentialDenominator : (2*800^2*67*39 : ℕ) = 3344640000 := by decide +kernel

theorem window_covered {e : ℝ} (hl : (718:ℝ)/100 ≤ e) (hu : e ≤ (1238:ℝ)/100) :
    ∃ i : Fin 7, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) := by
  by_cases h₀ : e ≤ (798:ℝ)/100
  · exact ⟨0,by simpa [windowRow] using And.intro hl h₀⟩
  by_cases h₁ : e ≤ (878:ℝ)/100
  · exact ⟨1,by simpa [windowRow] using And.intro (le_of_not_ge h₀) h₁⟩
  by_cases h₂ : e ≤ (918:ℝ)/100
  · exact ⟨2,by simpa [windowRow] using And.intro (le_of_not_ge h₁) h₂⟩
  by_cases h₃ : e ≤ (998:ℝ)/100
  · exact ⟨3,by simpa [windowRow] using And.intro (le_of_not_ge h₂) h₃⟩
  by_cases h₄ : e ≤ (1078:ℝ)/100
  · exact ⟨4,by simpa [windowRow] using And.intro (le_of_not_ge h₃) h₄⟩
  by_cases h₅ : e ≤ (1158:ℝ)/100
  · exact ⟨5,by simpa [windowRow] using And.intro (le_of_not_ge h₄) h₅⟩
  exact ⟨6,by simpa [windowRow] using And.intro (le_of_not_ge h₅) hu⟩

/-- Injective complex pencils on the seven literal closed panels exclude
every physical energy in the source's middle window. -/
theorem noFlatOn_middle_of_normalizedPencil_injective
    (h : ∀ (i : Fin 7) (e : ℝ),
      e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      Function.Injective (Class56.normalizedPencil e (windowRow i).transversePhase)) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E/Class56.physicalScale
  have h₁ : (718:ℝ)/100 ≤ e := (le_div_iff₀ Class56.physicalScale_pos).mpr (by
    simpa only [mul_comm] using hE.1)
  have h₂ : e ≤ (1238:ℝ)/100 := (div_le_iff₀ Class56.physicalScale_pos).mpr (by
    simpa only [mul_comm] using hE.2)
  obtain ⟨i,hi⟩ := window_covered h₁ h₂
  have hScale : Class56.physicalScale*e = E := by
    dsimp [e]
    rw [mul_comm,div_mul_cancel₀ _ Class56.physicalScale_pos.ne']
  rw [← hScale]
  exact Class56.not_flat_of_normalizedPencil_injective e _ (h i e hi)

end PeriodicAcoustic.Class63
