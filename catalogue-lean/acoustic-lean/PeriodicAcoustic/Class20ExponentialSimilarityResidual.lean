import PeriodicAcoustic.Class20SimilarityResidual
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The actual exponential stage transformation grows the relative
residual by at most the summed generator budget at scale h. -/

noncomputable section

namespace PeriodicAcoustic.Class20

theorem norm_banach_exp_le
    {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A] (S : A) :
    ‖NormedSpace.exp S‖ ≤ Real.exp ‖S‖ := by
  let e (j : ℕ) := ((j.factorial : ℂ)⁻¹) • S^j
  have hE : HasSum e (NormedSpace.exp S) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S
  have hAbs : Summable (fun j => ‖e j‖) := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) S
  have hReal : HasSum (fun j : ℕ => ‖S‖^j/(j.factorial : ℝ)) (Real.exp ‖S‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖S‖
  calc
    _ = ‖∑' j, e j‖ := by rw [hE.tsum_eq]
    _ ≤ ∑' j, ‖e j‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' j : ℕ, ‖S‖^j/(j.factorial : ℝ) := by
      apply hAbs.tsum_le_tsum _ hReal.summable
      intro j
      simp only [e,norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv]
      rw [mul_comm (‖S‖^j)]
      exact mul_le_mul_of_nonneg_left (norm_pow_le S j) (by positivity)
    _ = _ := hReal.tsum_eq

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

theorem relativeResidual_le_of_exponential_similarity
    (A A' S T R : H →L[ℂ] H) (h ε : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hT : ‖T‖ ≤ 1/2) (hR : ‖R‖ ≤ ε)
    (v : H) (hv : v ≠ 0)
    (hTransfer : let E : H →L[ℂ] H := NormedSpace.exp (-((h : ℂ)⁻¹ • S))
      A' ((1+T) (E v)) = E (A v)+R ((1+T) (E v))) :
    let E : H →L[ℂ] H := NormedSpace.exp (-((h : ℂ)⁻¹ • S))
    let v' := (1+T) (E v)
    v' ≠ 0 ∧ ‖A' v'‖/‖v'‖ ≤ Real.exp ((2*(‖S‖+‖T‖))/h)*(‖A v‖/‖v‖)+ε := by
  intro E v'
  let X : H →L[ℂ] H := (h : ℂ)⁻¹ • S
  let F : H →L[ℂ] H := NormedSpace.exp X
  have hX : ‖X‖ = ‖S‖/h := by
    simp only [X,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_eq_mul_inv]
    ring
  have hE : ‖E‖ ≤ Real.exp (‖S‖/h) := by
    change ‖NormedSpace.exp (-X)‖ ≤ _
    simpa only [norm_neg,hX] using norm_banach_exp_le (-X)
  have hF : ‖F‖ ≤ Real.exp (‖S‖/h) := by
    simpa only [F,hX] using norm_banach_exp_le X
  have hInv : F.comp E = ContinuousLinearMap.id ℂ H := by
    let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
    change NormedSpace.exp X*NormedSpace.exp (-X) = 1
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right,add_neg_cancel,NormedSpace.exp_zero]
  obtain ⟨hv',hBound⟩ := relativeResidual_le_of_similarity_rightFactor A A' E F T R
    (‖S‖/h) ε hE hF hInv hT hR v hv hTransfer
  have hT' : ‖T‖ ≤ ‖T‖/h := (le_div_iff₀ hh).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh₁ (norm_nonneg T))
  have hScale : 2*(‖S‖/h+‖T‖) ≤ (2*(‖S‖+‖T‖))/h := by
    calc
      _ ≤ 2*(‖S‖/h+‖T‖/h) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hT') zero_le_two
      _ = _ := by ring
  refine ⟨hv',hBound.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hScale)
    (div_nonneg (norm_nonneg _) (norm_nonneg _))) le_rfl

end PeriodicAcoustic.Class20
