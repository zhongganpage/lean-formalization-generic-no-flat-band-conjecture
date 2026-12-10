import PeriodicAcoustic.Class65FiniteSignedIntegrals
import PeriodicAcoustic.Class62PhysicalSignedLower

/-! Strict positivity of the unchanged outer signed form when the
tracked Class 65 rows vanish. The common outer comparison is reused
from Class 62, where the same-sign coefficients are identical. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class37 Class59 Class62

attribute [local instance] circleHaarMeasureSpace

private theorem rowAmplitude_ae_zero {f : CellL2} {n : ℤ} (h : axialL2Projection n f = 0) :
    ∀ᵐ y : Class43.TransverseCell ∂volume, rowAmplitude f y n = 0 := by
  have hZ : transverseSectorForcing n f = 0 := by
    apply norm_eq_zero.mp
    rw [norm_transverseSectorForcing, h, norm_zero]
  unfold rowAmplitude
  rw [hZ]
  exact Lp.coeFn_zero _ _ _

private theorem signedEntry_mul_row_eq_of_center_zero (p : DetuningRegime)
    (y : Class43.TransverseCell) (v : ℤ → ℂ) (h0 : v 0 = 0) (h1 : v (-1) = 0)
    (n m : ℤ) :
    conj (v n)*p.signedAxialEntry y n m*v m = conj (v n)*Class59.fullSignedAxialEntry y n m*v m := by
  by_cases h : axialSign m = axialSign n
  · rw [p.signedAxialEntry_same_sign y n m h]
  · have hcases : n = 0 ∨ n = -1 ∨ m = 0 ∨ m = -1 ∨ n-m < -2 ∨ 2 < n-m := by
      by_cases hn : 0 ≤ n <;> by_cases hm : 0 ≤ m <;>
        norm_num [axialSign, hn, hm] at h <;> omega
    rcases hcases with rfl | rfl | rfl | rfl | hfar | hfar
    · simp [h0]
    · simp [h1]
    · simp [h0]
    · simp [h1]
    all_goals
      rw [p.signedAxialEntry_zero_far y n m (by omega), Class59.fullSignedAxialEntry,
        Class56.axialSliceFourierCoeff_alpha_explicit]
      split_ifs <;> first | omega | simp

private theorem class62_secondCenterPairing_eq_zero_of_center_zero (u : formGraph 0)
    (h0 : axialL2Projection 0 (formGraphValue 0 u) = 0)
    (h1 : axialL2Projection (-1) (formGraphValue 0 u) = 0) :
    Class62.secondCenterPairing u = 0 := by
  rw [Class62.secondCenterPairing_eq_integral]
  have h : (∫ y : Class43.TransverseCell, secondCenterQuadratic y (rowAmplitude (formGraphValue 0 u) y)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [rowAmplitude_ae_zero h0, rowAmplitude_ae_zero h1] with y h₀ h₁
    unfold secondCenterQuadratic
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    unfold secondCenterEntry
    split
    · rename_i hc
      rcases hc.1 with hi | hj
      · rcases hi with hi | hi <;> simp [hi,h₀,h₁]
      · rcases hj with hj | hj <;> simp [hj,h₀,h₁]
    · simp
  rw [h, Complex.zero_re]

private theorem dividedSignedForm_class59_of_finite_center_zero (p : DetuningRegime)
    (e : ℝ) (β : TransversePhase) (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u))
    (h0 : axialL2Projection 0 (formGraphValue 0 u) = 0)
    (h1 : axialL2Projection (-1) (formGraphValue 0 u) = 0) :
    p.dividedSignedForm e β u = Class59.dividedSignedForm e β u := by
  rw [p.dividedSignedForm_eq_integral_finiteAxial e β J u hu, Class59.dividedSignedForm_eq_integral_finiteAxial e β J u hu]
  congr 1
  apply integral_congr_ae
  filter_upwards [rowAmplitude_ae_zero h0, rowAmplitude_ae_zero h1] with y h₀ h₁
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
    p.signedEntry_mul_row_eq_of_center_zero y _ h₀ h₁ n m

private theorem projection_zero_of_band (K : ℕ) (u : formGraph 0) (r : ℤ)
    (h : axialL2Projection r (formGraphValue 0 u) = 0) :
    axialL2Projection r (formGraphValue 0 (axialBandGraphProjection K u)) = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have hz0 : mFourierCoeff (0 : CellL2) n = 0 := by rw [← coefficientCLM_apply, map_zero]
  simp only [mFourierBasis_repr, axialL2Projection_coeff, axialBandGraphProjection_value_coeff, hz0]
  by_cases hnr : n 0 = r
  · have hz := congrArg (fun f : CellL2 => mFourierCoeff f n) h
    simp only [axialL2Projection_coeff, hnr, ite_true, hz0] at hz ⊢
    simp [hz]
  · simp [hnr]

theorem dividedSignedForm_class59_of_center_zero (p : DetuningRegime) (e : ℝ)
    (β : TransversePhase) (u : formGraph 0)
    (h0 : axialL2Projection 0 (formGraphValue 0 u) = 0)
    (h1 : axialL2Projection (-1) (formGraphValue 0 u) = 0) :
    p.dividedSignedForm e β u = Class59.dividedSignedForm e β u := by
  have he (K : ℕ) :
      p.dividedSignedForm e β (axialBandGraphProjection K u) =
        Class59.dividedSignedForm e β (axialBandGraphProjection K u) := by
    let J := Finset.Icc (-(K : ℤ)) (K : ℤ)
    apply p.dividedSignedForm_class59_of_finite_center_zero e β J
    · intro n hn
      rw [axialBandGraphProjection_value_coeff,
        ite_eq_right (fun hm => hn (Finset.mem_Icc.mpr (abs_le.mp hm)))]
    · exact projection_zero_of_band K u 0 h0
    · exact projection_zero_of_band K u (-1) h1
  have hp := (p.dividedSignedForm_continuous e β).continuousAt (x := u)
  have h59 := (Class59.dividedSignedForm_continuous e β).continuousAt (x := u)
  exact le_antisymm (le_of_axialBandGraphProjection_le u hp h59 (fun K => (he K).le))
    (le_of_axialBandGraphProjection_le u h59 hp (fun K => (he K).ge))

/-- When the two center rows vanish, the original divided form retains
the positive linear exterior baseline on either reflected half. -/
theorem exteriorTail_le_dividedSignedForm_of_center_zero (p : DetuningRegime) (e : ℝ)
    (β : TransversePhase) (u : formGraph 0)
    (h0 : axialL2Projection 0 (formGraphValue 0 u) = 0)
    (h1 : axialL2Projection (-1) (formGraphValue 0 u) = 0) :
    axialExteriorTail 5 (formGraphValue 0 u) ≤ p.dividedSignedForm e β u := by
  have h := Class62.signedCorePhysical_add_exterior_le_dividedSignedForm_sub_secondCenter e β u
  rw [class62_secondCenterPairing_eq_zero_of_center_zero u h0 h1, sub_zero] at h
  rw [p.dividedSignedForm_class59_of_center_zero e β u h0 h1]
  have hc : 0 ≤ signedCorePhysical (formGraphValue 0 u) := by unfold signedCorePhysical; positivity
  linarith only [h,hc]

/-- The exact physical kernel cannot be supported solely outside the
ten signed trace rows. -/
theorem kernel_eq_zero_of_trackedRows_zero (p : DetuningRegime) (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : p.normalizedPencil e β u = 0)
    (hCore : ∀ n : ℤ, -5 ≤ n → n ≤ 4 → axialL2Projection n (formGraphValue 0 u) = 0) : u = 0 := by
  have ht := p.exteriorTail_le_dividedSignedForm_of_center_zero e β u
    (hCore 0 (by norm_num) (by norm_num)) (hCore (-1) (by norm_num) (by norm_num))
  rw [p.dividedSignedForm_of_kernel e β u hu] at ht
  have hrow (n : ℤ) : axialL2Projection n (formGraphValue 0 u) = 0 := by
    by_cases h : n < -5 ∨ 5 ≤ n
    · have hd := (axialTailTerm_le_exterior (summable_axialTailTerm u) 5 n h).trans ht
      have hp : axialMomentumReal n ≠ 0 := by
        rcases h with h | h
        · have h' : (n : ℝ) < -5 := by exact_mod_cast h
          exact ne_of_lt (by unfold axialMomentumReal; linarith)
        · have h' : (5 : ℝ) ≤ n := by exact_mod_cast h
          exact ne_of_gt (by unfold axialMomentumReal; linarith)
      by_contra hz
      exact (not_lt_of_ge hd) (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hp))
        (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    · exact hCore n (by omega) (by omega)
  apply formGraph_zero_of_value_zero 0
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have h := congrArg (fun f : CellL2 => mFourierCoeff f n) (hrow (n 0))
  simpa only [mFourierBasis_repr, axialL2Projection_coeff, eq_self, ite_true] using h

end PeriodicAcoustic.Class65.DetuningRegime
