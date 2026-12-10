import PeriodicAcoustic.Class48PhysicalCertificate
import PeriodicAcoustic.Class48ProfileCaps
import PeriodicAcoustic.Class48TwoHarmonicShear

/-! The literal Class 48 family, its marked shear and scaling, and the
frozen benchmark at its original transverse conductivity. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class48

open Class35 Class37 Class40 Class43

private theorem profile_slice_le_certificateCap
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : ∀ y, (19/20:ℝ) ≤ a y) (h₁ : ∀ y, ‖β₁ y‖ ≤ (9/40:ℝ))
    (h₂ : ∀ y, ‖β₂ y‖ ≤ (11/50:ℝ)) (y : TransverseCell) (n : ℤ) (hn : n ≠ 0) :
    ‖axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y n‖ ≤ degreeTwoLagCap n := by
  obtain ⟨_,h1,h2,hzero⟩ := twoHarmonicProfile_axialSlice_fourier_caps a β₁ β₂ ha h₁ h₂ y n
  by_cases hn₁ : n.natAbs = 1
  · simp only [degreeTwoLagCap,hn₁,ite_true]
    apply h1
    rw [← Int.natCast_natAbs,hn₁]
    rfl
  · by_cases hn₂ : n.natAbs = 2
    · simp only [degreeTwoLagCap,hn₂,show (2:ℕ) ≠ 1 by decide,ite_true,ite_false]
      apply h2
      rw [← Int.natCast_natAbs,hn₂]
      rfl
    · have hn₀ : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
      have hgt : 2 < |n| := by rw [← Int.natCast_natAbs]; omega
      simp only [degreeTwoLagCap,hn₁,hn₂,ite_false,hzero hgt,norm_zero,le_refl]

/-- The original degree-two coefficient bounds give a no-flat tensor in
the stationary horizontal geometry at every real energy. -/
theorem stationaryTwoHarmonic_noFlatOn
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : Continuous a) (hβ₁ : Continuous β₁) (hβ₂ : Continuous β₂)
    (hMean : ∀ y, (19/20:ℝ) ≤ a y) (h₁ : ∀ y, ‖β₁ y‖ ≤ (9/40:ℝ))
    (h₂ : ∀ y, ‖β₂ y‖ ≤ (11/50:ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) : NoFlatOn (stationaryField (twoHarmonicProfile a β₁ β₂) G c) univ := by
  have hCont := twoHarmonicProfile_continuous a β₁ β₂ ha hβ₁ hβ₂
  exact noFlatOn_univ_of_degreeTwoCaps _ hCont
    (fun x => (by norm_num : (0:ℝ) < 3/50).trans_le (twoHarmonicProfile_floor a β₁ β₂ hMean h₁ h₂ x))
    (twoHarmonicProfile_sameRow_multiplier_lower a β₁ β₂ ha hCont hMean)
    (profile_slice_le_certificateCap a β₁ β₂ hMean h₁ h₂) G hG hGsym hGpos c

/-- A common positive axial scaling and removal of the periodic part
of the marked closed mixed form preserve the all-energy conclusion. -/
theorem closedSlopeTwoHarmonic_scaled_noFlatOn
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : Continuous a) (hβ₁ : Continuous β₁) (hβ₂ : Continuous β₂)
    (hMean : ∀ y, (19/20:ℝ) ≤ a y) (h₁ : ∀ y, ‖β₁ y‖ ≤ (9/40:ℝ))
    (h₂ : ∀ y, ‖β₂ y‖ ≤ (11/50:ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) {ψ : Cell → ℝ}
    (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {R : ℝ} (hR : 0 < R) :
    NoFlatOn (closedSlopeField
      (twoHarmonicProfile (fun y => R*a y) (fun y => (R:ℂ)*β₁ y) (fun y => (R:ℂ)*β₂ y))
      G c ψ) univ := by
  rw [twoHarmonicProfile_scale]
  apply noFlatOn_smulAxial_of_reciprocalTransverse _ _ _ _ hR
  rw [closedSlopeField_noFlatOn_iff _ _ _ hp hψ,transportedAxialProfile_twoHarmonicProfile hp]
  have hcψ : Continuous ψ := torusProjection_quotient.continuous_iff.mpr hψ.continuous
  apply stationaryTwoHarmonic_noFlatOn a _ _ ha
    (transportedHarmonicCoefficient_continuous 1 hcψ hβ₁)
    (transportedHarmonicCoefficient_continuous 2 hcψ hβ₂)
    hMean (fun y => by simpa only [transportedHarmonicCoefficient_norm] using h₁ y)
    (fun y => by simpa only [transportedHarmonicCoefficient_norm] using h₂ y)
  · exact fun i j => continuous_const.mul (hG i j)
  · intro y i j
    simp only [scaleTransverseTensor,hGsym y i j]
  · intro y v hv
    simp only [scaleTransverseTensor,mul_assoc,← Finset.mul_sum]
    exact mul_pos (inv_pos.mpr hR) (hGpos y v hv)

set_option maxHeartbeats 950000 in
/-- The source benchmark at its literal coefficients and identity
transverse conductivity has no flat band. -/
theorem frozenField_noFlatOn : NoFlatOn frozenField univ := by
  have hPos (x : Cell) : 0 < frozenProfile x :=
    (by norm_num : (0:ℝ) < 3/50).trans_le (frozenProfile_floor x)
  have hGpos (_y : TransverseCell) (v : TransversePhase) (hv : v ≠ 0) :
      0 < ∑ i, ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j*(v i*v j) := by
    have he (i : Fin 2) :
        (∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j*(v i*v j)) = (v i)^2 := by
      simp [Matrix.one_apply,pow_two]
    simp_rw [he]
    have ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  exact noFlatOn_univ_of_degreeTwoCaps frozenProfile frozenProfile_continuous hPos
    (twoHarmonicProfile_sameRow_multiplier_lower frozenMean frozenFirst frozenSecond
      frozenMean_continuous frozenProfile_continuous frozenMean_lower)
    (fun y j hj => frozenProfile_slice_norm_le_lagCap y hj)
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ => continuous_const)
    (fun _ i j => by simp only [Matrix.one_apply,Eq.comm (a := i) (b := j)]) hGpos 0

end PeriodicAcoustic.Class48
