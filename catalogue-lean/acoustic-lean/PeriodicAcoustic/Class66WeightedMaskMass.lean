import PeriodicAcoustic.Class66MatchedFarWeight
import PeriodicAcoustic.Class66FullPerturbation

/-! The weighted axial mass used by the weak perturbation estimate
agrees with the Fourier mass split by the cosine and sine masks. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class37 Class60

attribute [local instance] circleHaarMeasureSpace

theorem weightedFourierAxialMass_eq_matchedAxialMomentumMass (a : ℝ) (u : formGraph 0) :
    weightedFourierAxialMass a (mFourierCoeff (formGraphValue 0 u)) =
      matchedAxialMomentumMass a u := by
  let f := formGraphValue 0 u
  have hs : Summable fun n : Index => |axialMomentum a (n 0)| * ‖mFourierCoeff f n‖^2 := by
    simpa only [axialFourierMask,Complex.ofReal_one,one_mul] using
      weightedFourierAxialMass_mask_summable a u (fun _ => 1) (fun _ => by norm_num)
  symm
  apply HasSum.tsum_eq
  apply (hs.hasSum.tsum_fiberwise (fun n => n 0)).congr_fun
  intro r
  rw [tsum_subtype ((fun n : Index => n 0) ⁻¹' {r})
      (fun n : Index => |axialMomentum a (n 0)| * ‖mFourierCoeff f n‖^2),
    ← mass_eq_norm, mass, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r <;> simp [Set.indicator,axialL2Projection_coeff,hn,f]

theorem weightedFourierAxialMass_localization (a N : ℝ) (u : formGraph 0) :
    let f := mFourierCoeff (formGraphValue 0 u)
    matchedAxialMomentumMass a u =
      weightedFourierAxialMass a (axialFourierMask (axialCutoffLow N) f) +
      weightedFourierAxialMass a (axialFourierMask (axialCutoffHigh N) f) := by
  let f := mFourierCoeff (formGraphValue 0 u)
  have hx := weightedFourierAxialMass_mask_summable a u (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _)
  have hy := weightedFourierAxialMass_mask_summable a u (axialCutoffHigh N) (fun _ => Real.abs_sin_le_one _)
  change matchedAxialMomentumMass a u = weightedFourierAxialMass a (axialFourierMask (axialCutoffLow N) f) +
    weightedFourierAxialMass a (axialFourierMask (axialCutoffHigh N) f)
  rw [← weightedFourierAxialMass_eq_matchedAxialMomentumMass]
  unfold weightedFourierAxialMass
  rw [← hx.tsum_add hy]
  apply tsum_congr
  intro n
  simp only [axialFourierMask,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have h := Real.cos_sq_add_sin_sq (axialCutoffAngle N (n 0 : ℝ))
  unfold axialCutoffLow axialCutoffHigh
  nlinarith only [congrArg (fun x : ℝ => |axialMomentum a (n 0)| * ‖f n‖^2 * x) h]

theorem weightedFourierAxialMass_low_le (a N : ℝ) (hN : 0 < N) (u : formGraph 0) :
    let y := axialFourierMask (axialCutoffLow N) (mFourierCoeff (formGraphValue 0 u))
    weightedFourierAxialMass a y ≤ (2*N+|a|)*fourierSquareMass y := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffLow N) f
  have hSq : Summable (fun n : Index => ‖y n‖^2) :=
    axialFourierMask_summable_sq (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) (hasSum_sq_mFourierCoeff _).summable
  have hW := weightedFourierAxialMass_mask_summable a u (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _)
  have hLe := hW.tsum_le_tsum (g := fun n => (2*N+|a|)*‖y n‖^2) ?_ (hSq.mul_left _)
  · rw [tsum_mul_left] at hLe
    exact hLe
  · intro n
    by_cases hn : |(n 0 : ℝ)| ≤ 2*N
    · exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hn le_rfl)) (sq_nonneg _)
    · have hZero := axialFourierMask_low_eq_zero_of_outer hN f n (lt_of_not_ge hn).le
      change |axialMomentum a (n 0)| * ‖y n‖^2 ≤ _
      simp [show y n = 0 from hZero]

end PeriodicAcoustic.Class66
