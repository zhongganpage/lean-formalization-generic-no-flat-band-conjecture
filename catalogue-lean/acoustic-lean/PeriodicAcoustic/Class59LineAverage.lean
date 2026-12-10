import PeriodicAcoustic.Class59Arithmetic

/-! The reflected-pair line comparisons of Class 59. The scalar arguments
are the pair norms. Transfer to an actual line average takes its block
estimate as a hypothesis. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class59

noncomputable section

def fourPairGap (z : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (gap (i.castLE (by decide)) : ℝ) * z i ^ 2

private theorem fourPairGap_eq (z : Fin 4 → ℝ) :
    fourPairGap z =
      (10/100) * z 0 ^ 2 + (56/100) * z 1 ^ 2 +
        (85/100) * z 2 ^ 2 + (119/100) * z 3 ^ 2 := by
  have h₃ : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  norm_num [fourPairGap, Fin.sum_univ_succ, gap, h₃]; ring

def verticalThird : ℚ := 439/100 - 119/100

def verticalFirst : ℚ := 445/100 - 56/100 - (245/100)^2/verticalThird

def verticalSecond : ℚ := 357/100 - 85/100

def verticalCost : ℚ :=
  (1118/1000)^2/verticalFirst + (147/100)^2/verticalSecond

theorem vertical_schur_certificate :
    0 < verticalThird ∧ 0 < verticalFirst ∧ 0 < verticalSecond ∧
      verticalCost < 1415/1000 ∧ (1415/1000 : ℚ) < 165/100 - 133/1000 - 10/100 := by
  decide +kernel

/-- Outer diagonal and edge charges after averaging along the vertical
line. The center-center first harmonic is already charged on pair zero. -/
def verticalPairForm (z : Fin 4 → ℝ) : ℝ :=
  (165/100 - 133/1000) * z 0 ^ 2 + (445/100) * z 1 ^ 2 +
    (357/100) * z 2 ^ 2 + (439/100) * z 3 ^ 2 -
    2 * (1118/1000) * z 0 * z 1 - 2 * (147/100) * z 0 * z 2 -
    2 * (245/100) * z 1 * z 3

theorem verticalPairForm_ge_gap (z : Fin 4 → ℝ) : fourPairGap z ≤ verticalPairForm z := by
  obtain ⟨h₃, h₁, h₂, hcost, hcenter⟩ := vertical_schur_certificate
  let d₀ : ℝ := 165/100 - 133/1000 - 10/100 - (verticalCost : ℝ)
  let d₁ : ℝ := verticalFirst
  let d₂ : ℝ := verticalSecond
  let d₃ : ℝ := verticalThird
  have hd₀ : 0 ≤ d₀ := by
    have hcast : (verticalCost : ℝ) ≤ ((165/100 - 133/1000 - 10/100 : ℚ) : ℝ) := by
      exact_mod_cast (hcost.trans hcenter).le
    push_cast at hcast
    exact sub_nonneg.mpr hcast
  have hd₁ : 0 ≤ d₁ := by
    change 0 ≤ (verticalFirst : ℝ)
    exact_mod_cast h₁.le
  have hd₂ : 0 ≤ d₂ := by
    change 0 ≤ (verticalSecond : ℝ)
    exact_mod_cast h₂.le
  have hd₃ : 0 ≤ d₃ := by
    change 0 ≤ (verticalThird : ℝ)
    exact_mod_cast h₃.le
  have hcomplete :
      verticalPairForm z - fourPairGap z =
        d₃ * (z 3 - (245/100)/d₃ * z 1) ^ 2 +
        d₁ * (z 1 - (1118/1000)/d₁ * z 0) ^ 2 +
        d₂ * (z 2 - (147/100)/d₂ * z 0) ^ 2 + d₀ * z 0 ^ 2 := by
    rw [fourPairGap_eq]
    norm_num [verticalPairForm, d₀, d₁, d₂, d₃,
      verticalCost, verticalFirst, verticalSecond, verticalThird]
    ring
  apply sub_nonneg.mp
  rw [hcomplete]
  exact add_nonneg
    (add_nonneg (add_nonneg (mul_nonneg hd₃ (sq_nonneg _)) (mul_nonneg hd₁ (sq_nonneg _)))
      (mul_nonneg hd₂ (sq_nonneg _))) (mul_nonneg hd₀ (sq_nonneg _))

/-- The horizontal estimate keeps the first outer output on pair one.
The parameter h denotes the nonnegative value of one minus the cosine. -/
def horizontalPairForm (h : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (105/100 + (6/10 - 159/1000) * h) * z 0 ^ 2 +
    (294/100 + (1/2) * h) * z 1 ^ 2 + (147/100) * z 2 ^ 2 +
    (245/100) * z 3 ^ 2 - 2 * (3/10) * h * z 0 * z 1

theorem horizontalPairForm_ge_gap {h : ℝ} (hh : 0 ≤ h) (z : Fin 4 → ℝ) :
    fourPairGap z ≤ horizontalPairForm h z := by
  have hcross : 0 ≤ h * (z 0 - z 1) ^ 2 := mul_nonneg hh (sq_nonneg _)
  have h₀ : 0 ≤ h * z 0 ^ 2 := mul_nonneg hh (sq_nonneg _)
  have h₁ : 0 ≤ h * z 1 ^ 2 := mul_nonneg hh (sq_nonneg _)
  rw [fourPairGap_eq, horizontalPairForm]
  nlinarith only [hcross, h₀, h₁, sq_nonneg (z 0), sq_nonneg (z 1),
    sq_nonneg (z 2), sq_nonneg (z 3)]

/-- The two oblique directions share this lower comparison. -/
def obliquePairForm (z : Fin 4 → ℝ) : ℝ :=
  (160/100 - 185/1000) * z 0 ^ 2 + (294/100) * z 1 ^ 2 +
    (147/100) * z 2 ^ 2 + (245/100) * z 3 ^ 2 -
    2 * (35/100) * z 0 * z 1

theorem obliquePairForm_ge_gap (z : Fin 4 → ℝ) : fourPairGap z ≤ obliquePairForm z := by
  rw [fourPairGap_eq, obliquePairForm]
  nlinarith only [sq_nonneg (z 0 - z 1), sq_nonneg (z 0), sq_nonneg (z 1),
    sq_nonneg (z 2), sq_nonneg (z 3)]

/-- Any energy with one of the source block-norm lower comparisons has
the common four-pair gap. -/
theorem lineAverage_ge_gap (z : Fin 4 → ℝ) {energy h : ℝ} (hh : 0 ≤ h)
    (hForm : verticalPairForm z ≤ energy ∨ horizontalPairForm h z ≤ energy ∨
      obliquePairForm z ≤ energy) :
    fourPairGap z ≤ energy := by
  rcases hForm with hv | hhForm | ho
  · exact (verticalPairForm_ge_gap z).trans hv
  · exact (horizontalPairForm_ge_gap hh z).trans hhForm
  · exact (obliquePairForm_ge_gap z).trans ho

end
end PeriodicAcoustic.Class59
