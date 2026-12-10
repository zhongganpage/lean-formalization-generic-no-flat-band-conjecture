import PeriodicAcoustic.Class71OpticalSeparatedDensityChart
import PeriodicAcoustic.Class71OpticalSliceSupport
import PeriodicAcoustic.Class71OpticalNormCriterion

/-! Local vanishing of the transverse amplitude makes both axial
coefficients stationary on its entire optical circle. -/

noncomputable section

open Filter UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalLiftPoint_transverse_line (t s : ℝ) (y : TransversePhase) (j : Fin 2) :
    opticalLiftPoint t y+s • coordinateUnit j.succ =
      opticalLiftPoint t (y+s • Pi.single j 1) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [coordinateUnit]
  · by_cases hk : k = j
    · subst k
      simp [coordinateUnit]
    · simp [coordinateUnit,Pi.single_eq_of_ne hk,Pi.single_eq_of_ne (fun h => hk (Fin.succ_injective _ h))]

theorem harmonicOptical_sliceNorm_eq_zero_of_locally_zero
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (f : TransversePhase → ℝ) (φ φ' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (h0 : φ 0 = 0)
    (hDensity : ∀ t y,
      opticalHarmonicTorusValue b (torusProjection (opticalLiftPoint t y)) /
        b (torusProjection (opticalLiftPoint t y)) = 1+f y*φ' t)
    (y : TransversePhase) (hy : f y = 0)
    (hLocal : ∀ j, ∀ᶠ s in 𝓝 (0:ℝ), f (y+s • Pi.single j 1) = 0)
    (H : TransverseCell → Fin 2 → Fin 2 → ℝ) :
    opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D 0)
      (opticalHorizontalDensityCoefficient D 0) H (opticalHorizontalCoefficients_summable D 0)
      (fun j => (y j:UnitAddCircle)) = 0 := by
  let Y : TransverseCell := fun j => (y j:UnitAddCircle)
  let r := displacementLift D.forward (opticalLiftPoint 0 y) 0
  let A (j : Fin 2) := displacementMatrix D.forward (torusProjection (opticalLiftPoint 0 y)) 0 j.succ
  have hMap (t : ℝ) : displacementMap D.forward (torusProjection (opticalLiftPoint t y)) =
      axialCirclePoint ((t+r:ℝ):UnitAddCircle) Y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← displacementLift_descends]
      change ((displacementLift D.forward (opticalLiftPoint t y) 0 : ℝ) : UnitAddCircle) = _
      rw [harmonicOptical_separated_axial_lift D f φ φ' hφ h0 hDensity,hy,zero_mul,add_zero]
      rfl
    · rw [D.hTransverse]
      rfl
  have hPre (s : UnitAddCircle) : ∃ t : ℝ,
      displacementMap D.forward (torusProjection (opticalLiftPoint t y)) = axialCirclePoint s Y := by
    obtain ⟨t,ht⟩ := Quotient.exists_rep (s-(r:UnitAddCircle))
    change (t:UnitAddCircle) = s-(r:UnitAddCircle) at ht
    exact ⟨t,(hMap t).trans (congrArg (fun v => axialCirclePoint v Y)
      (by rw [AddCircle.coe_add,ht,sub_add_cancel]))⟩
  apply opticalPointwiseSliceNorm_eq_zero_of_constant _ _ H _ Y A 0
  · intro j s
    obtain ⟨t,ht⟩ := hPre s
    have hF : HasDerivAt (fun z : ℝ => f (y+z • Pi.single j 1)) 0 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hLocal j)
    rw [← ht]
    unfold opticalHorizontalAxialCoefficient
    rw [D.transportedProfile_at_forward]
    change displacementMatrix D.forward (torusProjection (opticalLiftPoint t y)) 0 j.succ + (0:ℝ)*_ = A j
    rw [zero_mul,add_zero,harmonicOptical_separated_transverse_entry D f φ φ' hφ h0 hDensity t y j 0 hF,
      zero_mul,zero_add]
  · intro j s
    obtain ⟨t,ht⟩ := hPre s
    let p := opticalLiftPoint t y
    have hg : realCoordinateDeriv j.succ D.g (torusProjection p) = 0 := by
      have hEq : ∀ᶠ z in 𝓝 (0:ℝ), D.g (torusProjection p+coordinateShift j.succ z) = 1 := by
        filter_upwards [hLocal j] with z hz
        rw [← torusProjection_translate,opticalLiftPoint_transverse_line]
        have hsq := D.hgSq (torusProjection (opticalLiftPoint t (y+z • Pi.single j 1)))
        rw [hDensity,hz,zero_mul,add_zero] at hsq
        have hp := D.hgPos (torusProjection (opticalLiftPoint t (y+z • Pi.single j 1)))
        nlinarith only [hsq,hp]
      exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hEq).deriv
    rw [← ht]
    unfold opticalHorizontalDensityCoefficient
    rw [D.transportedProfile_at_forward]
    change (realCoordinateDeriv j.succ D.g (torusProjection p)+(0:ℝ)*_) / D.g (torusProjection p) = 0
    rw [hg,zero_mul,add_zero,zero_div]

end PeriodicAcoustic.Class71
