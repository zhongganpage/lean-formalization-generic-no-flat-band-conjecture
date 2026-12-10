import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.Class47LocalPhysicalSchur

/-! The literal normalized constant row remains exactly decoupled along the balanced ray. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark154

open Inertia.R159 Class47

/-- The constant periodic representative in the fixed zero-phase graph. -/
abbrev radialPlaneVector : formGraph 0 := fourierGraphMode 0

private theorem planeInner_right (v : formGraph 0) :
    inner ℂ v radialPlaneVector = inner ℂ (formGraphValue 0 v) (formGraphValue 0 radialPlaneVector) := by
  have h := inner_fourierGraphMode (0 : Index) v
  rw [show modeWeight 0 (0 : Index) = 0 by simp [modeWeight, momentum], Complex.ofReal_zero, add_zero, one_mul] at h
  rw [← inner_conj_symm v radialPlaneVector,
    ← inner_conj_symm (formGraphValue 0 v) (formGraphValue 0 radialPlaneVector), h,
    fourierGraphMode_value, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr]

theorem radialPlaneVector_norm : ‖radialPlaneVector‖ = 1 := by
  have hn : ‖radialPlaneVector‖^2 = 1 := by
    have h := congrArg Complex.re (planeInner_right radialPlaneVector)
    have hn₀ : (inner ℂ radialPlaneVector radialPlaneVector).re = ‖radialPlaneVector‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) radialPlaneVector).symm
    have hn₁ : (inner ℂ (formGraphValue 0 radialPlaneVector) (formGraphValue 0 radialPlaneVector)).re =
        ‖formGraphValue 0 radialPlaneVector‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hn₀, hn₁, fourierGraphMode_value, mFourierBasis.orthonormal.norm_eq_one, one_pow] at h
    exact h
  nlinarith only [hn, norm_nonneg radialPlaneVector]

/-- In the fixed graph pencil the entire radial column is exactly its scalar offset. -/
theorem radialPlaneVector_exact_offset (η : ℝ) (negative : Bool) (b r : ℝ) :
    formPencil (etaField η) (etaField_bounded η) (2*b^2) (etaBalancedPhase negative (b+r)) radialPlaneVector =
      ((4*b*r + 2*r^2 : ℝ) : ℂ) • radialPlaneVector := by
  let k := etaBalancedPhase negative (b+r)
  let A := etaField η
  apply ext_inner_left ℂ
  intro v
  have hmode : etaBalancedMode negative 0 = 0 := by
    ext i
    fin_cases i <;> simp [etaBalancedMode, Class49.g]
  have hE : etaBalancedEnergy (b+r) 0 = 2*(b+r)^2 := by simp [etaBalancedEnergy]
  have hwe := etaBalanced_weakEquation η (b+r) negative 0 (formGraphEquiv k (formGraphShift 0 k v))
  rw [hmode, hE, ← fourierGraphMode_shift k 0] at hwe
  change weakForm A (formGraphEquiv k (formGraphShift 0 k v)) (formGraphEquiv k (formGraphShift 0 k radialPlaneVector)) =
    ((2*(b+r)^2 : ℝ) : ℂ) * inner ℂ (formGraphValue k (formGraphShift 0 k v))
      (formGraphValue k (formGraphShift 0 k radialPlaneVector)) at hwe
  rw [formGraphValue_shift, formGraphValue_shift] at hwe
  rw [inner_formPencil_physical, hwe]
  rw [inner_smul_right v radialPlaneVector ((4*b*r + 2*r^2 : ℝ) : ℂ), planeInner_right]
  push_cast
  ring

theorem radialPlaneVector_central_kernel (η : ℝ) (negative : Bool) (b : ℝ) :
    radialPlaneVector ∈ (formPencil (etaField η) (etaField_bounded η) (2*b^2) (etaBalancedPhase negative b)).ker := by
  change formPencil (etaField η) (etaField_bounded η) (2*b^2) (etaBalancedPhase negative b)
    radialPlaneVector = 0
  simpa only [add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, zero_smul]
    using radialPlaneVector_exact_offset η negative b 0


end PeriodicAcoustic.Remark154
