import PeriodicAcoustic.Class65PhysicalSignedPair
import PeriodicAcoustic.Class59FinitePhysicalSignedForm

/-! Assemble the exact physical signed pairing on a finite axial support. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class37 Class39 Class48
open Class59 (TransversePhase axialSign axialMaterialSlicePair)

variable (p : DetuningRegime)

attribute [local instance] circleHaarMeasureSpace

def dividedSignedForm (e : ℝ) (β : TransversePhase) (u : formGraph 0) : ℝ :=
  (inner ℂ (halfShiftGraphSign u) (p.normalizedPencil e β u)).im/(p.theta : ℝ)

theorem dividedSignedForm_of_kernel (e : ℝ) (β : TransversePhase) (u : formGraph 0)
    (hu : p.normalizedPencil e β u = 0) : p.dividedSignedForm e β u = 0 := by
  simp [dividedSignedForm,hu]

private theorem finiteAxialGraphSum (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    ∑ r ∈ J, axialProjection r u = u := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp_rw [mFourierBasis_repr,← coefficientCLM_apply, map_sum]
  simp only [coefficientCLM_apply,axialProjection_value_coeff]
  by_cases hn : n 0 ∈ J
  · simp [hn]
  · rw [hu n hn]
    exact Finset.sum_eq_zero (fun r _ => by simp)

private theorem dividedImag_eq_real (z : ℂ) :
    ((z-conj z)/(2*((p.theta : ℝ) : ℂ)*Complex.I)).re = z.im/(p.theta : ℝ) := by
  cases p <;> norm_num [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.normSq_apply,theta] <;> ring

/-- The original signed weak form is the exact sum of the polarized
material row pairings. This identity uses no transverse truncation. -/
theorem dividedSignedForm_eq_finiteAxial (e : ℝ) (β : TransversePhase)
    (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    p.dividedSignedForm e β u =
      (∑ r ∈ J, ∑ m ∈ J, p.signedMomentumFactor r m*axialMaterialSlicePair r m u u).re := by
  let Z (r m : ℤ) := (axialSign r : ℂ)*
    inner ℂ (axialProjection r u) (p.normalizedPencil e β (axialProjection m u))
  let W := inner ℂ (halfShiftGraphSign u) (p.normalizedPencil e β u)
  have hW : W = ∑ r ∈ J, ∑ m ∈ J, Z r m := by
    change inner ℂ (halfShiftGraphSign u) (p.normalizedPencil e β u) = _
    rw [halfShiftGraphSign_finite_axial J u hu]
    nth_rw 2 [← finiteAxialGraphSum J u hu]
    simp only [inner_sum,map_sum]
    calc
      _ = ∑ m ∈ J, ∑ r ∈ J, Z r m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [sum_inner J (fun r => (halfShiftSign r : ℂ) • axialProjection r u)
          (p.normalizedPencil e β (axialProjection m u))]
        apply Finset.sum_congr rfl
        intro r _
        simpa only [Complex.conj_ofReal,Z,axialSign,halfShiftSign] using
          (inner_smul_left (𝕜 := ℂ) (axialProjection r u)
            (p.normalizedPencil e β (axialProjection m u)) (halfShiftSign r : ℂ))
      _ = _ := Finset.sum_comm
  have hWConj : conj W = ∑ r ∈ J, ∑ m ∈ J, conj (Z m r) := by
    rw [hW,map_sum]
    simp only [map_sum]
    exact Finset.sum_comm
  have hEntry (r m : ℤ) : p.signedMomentumFactor r m*axialMaterialSlicePair r m u u =
      (Z r m-conj (Z m r))/(2*((p.theta : ℝ) : ℂ)*Complex.I) := by
    symm
    simpa only [Z,map_mul,Complex.conj_ofReal] using p.normalizedPencil_signed_projectedPair_eq e β r m u u
  simp_rw [hEntry,← Finset.sum_div,Finset.sum_sub_distrib,← hWConj,← hW]
  exact (p.dividedImag_eq_real W).symm

theorem dividedSignedForm_continuous (e : ℝ) (β : TransversePhase) :
    Continuous (p.dividedSignedForm e β) := by
  exact (Complex.continuous_im.comp
    (halfShiftGraphSign_isometry.continuous.inner (p.normalizedPencil e β).continuous)).div_const _

end PeriodicAcoustic.Class65.DetuningRegime
