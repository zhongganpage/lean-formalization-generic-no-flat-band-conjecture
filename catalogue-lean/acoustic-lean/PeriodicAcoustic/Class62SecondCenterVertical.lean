import PeriodicAcoustic.Class62RemovedCenterEntries

/-! Exact phases and magnitudes of the four retained vertical shifts. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

theorem secondCenterEntry_conj (y : Class43.TransverseCell) (r m : ℤ) :
    conj (secondCenterEntry y m r) = secondCenterEntry y r m := by
  unfold secondCenterEntry
  have h : ((axialCenter m ∨ axialCenter r) ∧ (m-r = 2 ∨ m-r = -2)) ↔
      ((axialCenter r ∨ axialCenter m) ∧ (r-m = 2 ∨ r-m = -2)) := by
    unfold axialCenter
    omega
  by_cases he : (axialCenter r ∨ axialCenter m) ∧ (r-m = 2 ∨ r-m = -2)
  · rw [ite_eq_left he, ite_eq_left (h.mpr he), fullSignedAxialEntry_conj]
  · simp only [ite_eq_right he, ite_eq_right (fun hn => he (h.mp hn)), map_zero]

/-- The constant Gaussian coefficient of the vertical Fourier shift by one. -/
def secondCenterShiftCoefficient (n : ℤ) : ℂ :=
  if n = -1 ∨ n = 2 then 147/100
  else if n = 0 ∨ n = 1 then (217/250)*Complex.I else 0

theorem secondCenterEntry_upward (y : Class43.TransverseCell) (n : ℤ) :
    secondCenterEntry y n (n-2) =
      secondCenterShiftCoefficient n * fourier 1 (y 1) := by
  have h : (axialCenter n ∨ axialCenter (n-2)) ↔ n = -1 ∨ n = 2 ∨ n = 0 ∨ n = 1 := by
    unfold axialCenter
    omega
  have hg (r m : ℤ) (hm : r-m = 2) :
      fullSignedAxialEntry y r m =
        signedMomentumFactor r m * ((49/100 : ℂ) * fourier 1 (y 1)) := by
    rw [fullSignedAxialEntry, hm]
    norm_num [Class56.axialSliceFourierCoeff_alpha_explicit, Class56.secondAxialHarmonic]
  by_cases hs : n = -1 ∨ n = 2 ∨ n = 0 ∨ n = 1
  · have hm : n-(n-2) = 2 := by omega
    rw [secondCenterEntry, ite_eq_left ⟨h.mpr hs, Or.inl hm⟩, hg _ _ hm]
    rcases hs with rfl | rfl | rfl | rfl
    · have he : signedMomentumFactor (-1) (-3) = 3 := by
        rw [signedMomentumFactor_same_sign (-1) (-3) (by norm_num [axialSign])]
        norm_num [axialSign, axialMomentumReal]
      norm_num [he, secondCenterShiftCoefficient]
      ring
    · have he : signedMomentumFactor 2 0 = 3 := by
        rw [signedMomentumFactor_same_sign 2 0 (by norm_num [axialSign])]
        norm_num [axialSign, axialMomentumReal]
      norm_num [he, secondCenterShiftCoefficient]
      ring
    · have he : signedMomentumFactor 0 (-2) = (62/35 : ℂ)*Complex.I := by
        rw [signedMomentumFactor_opposite_sign 0 (-2) (by norm_num [axialSign])]
        norm_num [theta, axialSign, axialMomentumReal]
      norm_num [he, secondCenterShiftCoefficient]
      ring
    · have he : signedMomentumFactor 1 (-1) = (62/35 : ℂ)*Complex.I := by
        rw [signedMomentumFactor_opposite_sign 1 (-1) (by norm_num [axialSign])]
        norm_num [theta, axialSign, axialMomentumReal]
      norm_num [he, secondCenterShiftCoefficient]
      ring
  · have ho : ¬ (axialCenter n ∨ axialCenter (n-2)) := fun hp => hs (h.mp hp)
    have h₁ : ¬ (n = -1 ∨ n = 2) := by omega
    have h₂ : ¬ (n = 0 ∨ n = 1) := by omega
    simp [secondCenterEntry, ho, secondCenterShiftCoefficient, h₁, h₂]

theorem secondCenterShiftCoefficient_norm (n : ℤ) :
    ‖secondCenterShiftCoefficient n‖ =
      if n = -1 ∨ n = 2 then 147/100
      else if n = 0 ∨ n = 1 then 217/250 else 0 := by
  unfold secondCenterShiftCoefficient
  split
  · norm_num [norm_div]
  · split <;> norm_num [norm_mul, norm_div, Complex.norm_I]

end PeriodicAcoustic.Class62

