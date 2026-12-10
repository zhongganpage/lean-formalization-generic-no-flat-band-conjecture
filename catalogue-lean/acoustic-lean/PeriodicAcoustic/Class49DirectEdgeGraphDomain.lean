import PeriodicAcoustic.Class49DirectEdgeCommutator

/-! The direct-edge commutator on the maximal free kinetic domain. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class49

open Class35

attribute [local instance] circleHaarMeasureSpace

/-- The maximal domain of multiplication by the free kinetic symbol in
transverse Fourier coordinates. -/
def FreeTransverseKineticDomain (b : Fin 2 → ℝ) (f : TransverseL2) : Prop :=
  Summable (fun m => ‖(freeTransverseKinetic b m : ℂ)*mFourierCoeff f m‖^2)

/-- The free transverse kinetic operator on its maximal domain. -/
def freeTransverseKineticApply (b : Fin 2 → ℝ) (f : TransverseL2)
    (hf : FreeTransverseKineticDomain b f) : TransverseL2 :=
  (mFourierBasis (d := Fin 2)).repr.symm
    ⟨fun m => (freeTransverseKinetic b m : ℂ)*mFourierCoeff f m,
      memℓp_gen (by simpa only [FreeTransverseKineticDomain, ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩

theorem freeTransverseKineticApply_coeff (b : Fin 2 → ℝ) (f : TransverseL2)
    (hf : FreeTransverseKineticDomain b f) (m : TransverseFrequency) :
    mFourierCoeff (freeTransverseKineticApply b f hf) m =
      (freeTransverseKinetic b m : ℂ)*mFourierCoeff f m := by
  rw [← mFourierBasis_repr, freeTransverseKineticApply, LinearIsometryEquiv.apply_symm_apply]

theorem finitelySupportedTransverse_kineticDomain (b : Fin 2 → ℝ) {f : TransverseL2}
    (hf : FinitelySupportedTransverse f) : FreeTransverseKineticDomain b f := by
  obtain ⟨S, hS⟩ := hf
  exact summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hS m hm])

theorem freeTransverseKineticApply_eq_core (b : Fin 2 → ℝ) (f : TransverseL2)
    (hf : FinitelySupportedTransverse f) :
    freeTransverseKineticApply b f (finitelySupportedTransverse_kineticDomain b hf) =
      freeTransverseKineticCore b f hf := rfl

private theorem directCorrection_kinetic_factor (b : Fin 2 → ℝ) (hb : b 1 = 0)
    (m : TransverseFrequency) :
    (freeTransverseKinetic b m : ℂ)*(directEdgeCorrectionWeight (m-verticalFrequency) : ℂ) =
      (directEdgeCorrectionWeight (m-verticalFrequency) : ℂ)*
        (freeTransverseKinetic b (m-verticalFrequency) : ℂ) + (directEdgeAmplitude : ℂ) := by
  let q := m-verticalFrequency
  have hDiff := vertical_kineticDifference b hb q
  have hq : q+verticalFrequency = m := sub_add_cancel _ _
  rw [hq] at hDiff
  have hDenom : 2*(q 1 : ℝ)+1 ≠ 0 := by
    intro he
    have h := oddVerticalDenominator_abs_ge_one q
    rw [he, abs_zero] at h
    norm_num at h
  have hProduct : (freeTransverseKinetic b m-freeTransverseKinetic b q)*
      directEdgeCorrectionWeight q = directEdgeAmplitude := by
    rw [hDiff]
    change (4*Real.pi^2*(2*(q 1 : ℝ)+1))*(-(49/100)/(2*(q 1 : ℝ)+1)) =
      -(4*Real.pi^2)*(49/100)
    field_simp [hDenom]
  have hCast := congrArg Complex.ofReal hProduct
  push_cast at hCast
  change (freeTransverseKinetic b m : ℂ)*(directEdgeCorrectionWeight q : ℂ) =
    (directEdgeCorrectionWeight q : ℂ)*(freeTransverseKinetic b q : ℂ)+(directEdgeAmplitude : ℂ)
  linear_combination hCast

private theorem freeKinetic_directCorrection_coeff (b : Fin 2 → ℝ) (hb : b 1 = 0)
    {f : TransverseL2} (hf : FreeTransverseKineticDomain b f) (m : TransverseFrequency) :
    (freeTransverseKinetic b m : ℂ)*mFourierCoeff (directEdgeCommutatorSolution f) m =
      mFourierCoeff (directEdgeCommutatorSolution (freeTransverseKineticApply b f hf) +
        directTransverseEdge f) m := by
  simp only [← mFourierBasis_repr, map_add, lp.coeFn_add, Pi.add_apply]
  simp only [mFourierBasis_repr, directEdgeCommutatorSolution_coeff,
    freeTransverseKineticApply_coeff, directTransverseEdge_coeff]
  rw [← mul_assoc, directCorrection_kinetic_factor b hb]
  ring

/-- The bounded correction preserves the domain of the unbounded free operator. -/
theorem directEdgeCommutatorSolution_kineticDomain (b : Fin 2 → ℝ) (hb : b 1 = 0)
    {f : TransverseL2} (hf : FreeTransverseKineticDomain b f) :
    FreeTransverseKineticDomain b (directEdgeCommutatorSolution f) := by
  unfold FreeTransverseKineticDomain
  simp_rw [freeKinetic_directCorrection_coeff b hb hf]
  exact (hasSum_sq_mFourierCoeff _).summable

/-- The exact commutator identity holds on the entire free kinetic domain. -/
theorem freeTransverseKinetic_graph_commutator (b : Fin 2 → ℝ) (hb : b 1 = 0)
    (f : TransverseL2) (hf : FreeTransverseKineticDomain b f) :
    freeTransverseKineticApply b (directEdgeCommutatorSolution f)
        (directEdgeCommutatorSolution_kineticDomain b hb hf) -
      directEdgeCommutatorSolution (freeTransverseKineticApply b f hf) = directTransverseEdge f := by
  apply sub_eq_iff_eq_add'.mpr
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  simp only [mFourierBasis_repr, freeTransverseKineticApply_coeff]
  exact freeKinetic_directCorrection_coeff b hb hf m

end PeriodicAcoustic.Class49
