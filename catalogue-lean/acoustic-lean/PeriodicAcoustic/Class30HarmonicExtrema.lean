import PeriodicAcoustic.Class30ContrastCriterion
import Mathlib.Analysis.Complex.Basic

/-! Exact minimum and maximum over a single unit-circle harmonic. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class30

def harmonicValue (μ : ℝ) (c z : ℂ) : ℝ := μ+2*(c*z).re

theorem harmonicValue_mem_Icc (μ : ℝ) (c z : ℂ) (hz : ‖z‖ = 1) :
    harmonicValue μ c z ∈ Set.Icc (μ-2*‖c‖) (μ+2*‖c‖) := by
  have h := Complex.abs_re_le_norm (c*z)
  rw [norm_mul,hz,mul_one,abs_le] at h
  unfold harmonicValue
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem exists_harmonicValue_extrema (μ : ℝ) (c : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      harmonicValue μ c z = μ+2*‖c‖ ∧ harmonicValue μ c (-z) = μ-2*‖c‖ := by
  by_cases hc : c = 0
  · subst c
    exact ⟨1,norm_one,by simp [harmonicValue],by simp [harmonicValue]⟩
  let z := conj c/(‖c‖ : ℂ)
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hnc : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg c)]
    exact div_self hn
  have hm : c*z = (‖c‖ : ℂ) := by
    dsimp only [z]
    rw [← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    field_simp [hnc]
  refine ⟨z,hz,?_,?_⟩
  · simp [harmonicValue,hm]
  · simp [harmonicValue,hm,sub_eq_add_neg]

theorem harmonicValue_factorContrast (μ a κ r : ℝ) (hκ : 0 < κ)
    (hμ : μ = κ*(1+r^2)) (ha : a = κ*r) :
    (μ+2*a)/(μ-2*a) = firstHarmonicContrast r := by
  have hplus : μ+2*a = κ*(1+r)^2 := by rw [hμ,ha]; ring
  have hminus : μ-2*a = κ*(1-r)^2 := by rw [hμ,ha]; ring
  rw [hplus,hminus,firstHarmonicContrast,div_pow,mul_div_mul_left _ _ hκ.ne']

end PeriodicAcoustic.Class30
