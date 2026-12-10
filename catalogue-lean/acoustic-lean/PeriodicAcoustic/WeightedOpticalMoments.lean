import PeriodicAcoustic.OpticalMomentSeparation
import Mathlib.MeasureTheory.Measure.Module

/-! The two separating levels persist under the positive, finite optical weight. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Remark098

theorem weighted_optical_moment_products_separate {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0)
    (A : X → ℝ) {M : ℝ} (hA : ∀ x, 0 ≤ A x ∧ A x ≤ M) (hM : 0 ≤ M)
    (hAm : Measurable A) (hnon : ∀ c : ℝ, ¬A =ᵐ[μ] fun _ => c) :
    ∃ t : ℝ, 1 < t ∧ axialMomentProduct μ A t < axialMomentProduct μ A 1 ∧
      transverseMomentProduct μ A 1 < transverseMomentProduct μ A t := by
  let c := μ Set.univ
  have hct : c ≠ ⊤ := measure_ne_top μ _
  let ν := c⁻¹ • μ
  have hν : μ = c • ν := by
    dsimp only [ν]
    rw [smul_smul, ENNReal.mul_inv_cancel hμ hct, one_smul]
  have : IsProbabilityMeasure ν := ⟨by
    change (c⁻¹ • μ) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ hct⟩
  have hnonν (k : ℝ) : ¬A =ᵐ[ν] fun _ => k := by
    intro hk
    apply hnon k
    simpa only [ν,Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr hct)] using hk
  obtain ⟨t,ht,ha,hb⟩ := optical_moment_products_separate ν A hA hM hAm hnonν
  have hscale (f : X → ℝ) : (∫ x, f x ∂μ) = c.toReal*(∫ x, f x ∂ν) := by
    conv_lhs => rw [hν,integral_smul_measure,smul_eq_mul]
  have ha' (s : ℝ) : axialMomentProduct μ A s = c.toReal^2*axialMomentProduct ν A s := by
    unfold axialMomentProduct
    rw [hscale (opticalProbeRoot A s),hscale (fun x => (opticalProbeRoot A s x)⁻¹)]
    ring
  have hb' (s : ℝ) : transverseMomentProduct μ A s = c.toReal^2*transverseMomentProduct ν A s := by
    unfold transverseMomentProduct
    rw [hscale (opticalProbeRoot A s),hscale (fun x => A x/opticalProbeRoot A s x)]
    ring
  have hc : 0 < c.toReal^2 := sq_pos_of_pos (ENNReal.toReal_pos hμ hct)
  exact ⟨t,ht,by rw [ha' t,ha' 1]; exact mul_lt_mul_of_pos_left ha hc,
    by rw [hb' 1,hb' t]; exact mul_lt_mul_of_pos_left hb hc⟩


end PeriodicAcoustic.Remark098
