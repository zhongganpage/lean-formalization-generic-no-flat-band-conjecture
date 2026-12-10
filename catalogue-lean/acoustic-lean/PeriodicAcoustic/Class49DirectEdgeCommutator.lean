import PeriodicAcoustic.Class49TransverseWeightedShift
import PeriodicAcoustic.Class49RealCrossing

/-! At zero second-transverse phase, the exact direct axial edge is a
commutator with the free transverse kinetic energy. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class49

open Class35

attribute [local instance] circleHaarMeasureSpace

/-- The real source-to-target entry of the axial edge -1 to 1. -/
def directEdgeAmplitude : ℝ := -(4*Real.pi^2)*(49/100)

/-- The mode weight at the source of the one-step vertical correction. -/
def directEdgeCorrectionWeight (m : TransverseFrequency) : ℝ := realCrossingDivisor (m 1)

theorem oddVerticalDenominator_abs_ge_one (m : TransverseFrequency) :
    1 ≤ |2*(m 1:ℝ)+1| := by
  have h : (1:ℤ) ≤ |2*m 1+1| := by
    by_cases hm : 0 ≤ m 1
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  exact_mod_cast h

private theorem oddVerticalDenominator_ne_zero (m : TransverseFrequency) : 2*(m 1:ℝ)+1 ≠ 0 := by
  intro hm
  have h := oddVerticalDenominator_abs_ge_one m
  rw [hm,abs_zero] at h
  norm_num at h

theorem directEdgeCorrectionWeight_norm_le (m : TransverseFrequency) :
    ‖(directEdgeCorrectionWeight m : ℂ)‖ ≤ (49/100:ℝ) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_realCrossingDivisor_le (m 1)

private theorem directEdgeAmplitude_norm : ‖(directEdgeAmplitude:ℂ)‖ = (4*Real.pi^2)*(49/100) := by
  rw [Complex.norm_real,Real.norm_eq_abs,directEdgeAmplitude,neg_mul,abs_neg,abs_of_nonneg (by positivity)]

/-- The exact literal direct edge in transverse Fourier coordinates. -/
def directTransverseEdge : TransverseL2 →L[ℂ] TransverseL2 :=
  transverseWeightedVerticalShift (fun _ => (directEdgeAmplitude:ℂ))
    ((4*Real.pi^2)*(49/100)) (by positivity) (fun _ => directEdgeAmplitude_norm.le)

/-- The bounded solution of the direct-edge commutator equation. -/
def directEdgeCommutatorSolution : TransverseL2 →L[ℂ] TransverseL2 :=
  transverseWeightedVerticalShift (fun m => (directEdgeCorrectionWeight m:ℂ))
    (49/100) (by norm_num) directEdgeCorrectionWeight_norm_le

theorem directEdgeCommutatorSolution_opNorm_le : ‖directEdgeCommutatorSolution‖ ≤ (49/100:ℝ) :=
  transverseWeightedVerticalShift_opNorm_le _ _ _ _

theorem directEdgeCommutatorSolution_coeff (f : TransverseL2) (m : TransverseFrequency) :
    mFourierCoeff (directEdgeCommutatorSolution f) m =
      (directEdgeCorrectionWeight (m-verticalFrequency):ℂ)*mFourierCoeff f (m-verticalFrequency) :=
  transverseWeightedVerticalShift_coeff _ _ _ _ f m

theorem directTransverseEdge_coeff (f : TransverseL2) (m : TransverseFrequency) :
    mFourierCoeff (directTransverseEdge f) m =
      (directEdgeAmplitude:ℂ)*mFourierCoeff f (m-verticalFrequency) :=
  transverseWeightedVerticalShift_coeff _ _ _ _ f m

/-- The exact action of the physical source-to-target crossing block. -/
theorem directTransverseEdge_physical_coeff (k : Phase) (hk : k 0 = 0)
    (f : TransverseL2) (m : TransverseFrequency) :
    mFourierCoeff (directTransverseEdge f) (m+verticalFrequency) =
      tensor.blochEntry k (g 1 (m 0) (m 1+1)) (g (-1) (m 0) (m 1)) * mFourierCoeff f m := by
  rw [directTransverseEdge_coeff,add_sub_cancel_right,realCrossing_blochEntry k hk]
  congr 1
  rw [Complex.ofReal_inj]
  unfold directEdgeAmplitude
  ring

private theorem transverseCoeff_norm_le (f : TransverseL2) (m : TransverseFrequency) :
    ‖mFourierCoeff f m‖ ≤ ‖f‖ := by
  rw [← mFourierBasis_repr]
  exact (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) _ _).trans_eq
    ((mFourierBasis (d := Fin 2)).repr.norm_map f)

/-- The norm bound is sharp on the source label m=(0,0). -/
theorem directEdgeCommutatorSolution_opNorm : ‖directEdgeCommutatorSolution‖ = (49/100:ℝ) := by
  apply le_antisymm directEdgeCommutatorSolution_opNorm_le
  let f : TransverseL2 := (mFourierBasis (d := Fin 2)) 0
  have hf : ‖f‖ = 1 := (mFourierBasis (d := Fin 2)).orthonormal.norm_eq_one 0
  have hfc : mFourierCoeff f (0:TransverseFrequency) = 1 := by
    rw [← mFourierBasis_repr]
    change (mFourierBasis (d := Fin 2)).repr ((mFourierBasis (d := Fin 2)) 0) 0 = 1
    rw [HilbertBasis.repr_self,lp.single_apply]
    simp
  have hc : mFourierCoeff (directEdgeCommutatorSolution f) verticalFrequency = (-(49/100):ℂ) := by
    rw [directEdgeCommutatorSolution_coeff,sub_self,hfc,mul_one]
    norm_num [directEdgeCorrectionWeight,realCrossingDivisor]
  calc
    _ = ‖mFourierCoeff (directEdgeCommutatorSolution f) verticalFrequency‖ := by rw [hc]; norm_num
    _ ≤ ‖directEdgeCommutatorSolution f‖ := transverseCoeff_norm_le _ _
    _ ≤ ‖directEdgeCommutatorSolution‖*‖f‖ := directEdgeCommutatorSolution.le_opNorm _
    _ = _ := by rw [hf,mul_one]

/-- The free transverse kinetic symbol at real phase b. -/
def freeTransverseKinetic (b : Fin 2 → ℝ) (m : TransverseFrequency) : ℝ :=
  (transverseMomentum b m 0)^2+(transverseMomentum b m 1)^2

theorem vertical_kineticDifference (b : Fin 2 → ℝ) (hb : b 1 = 0) (m : TransverseFrequency) :
    freeTransverseKinetic b (m+verticalFrequency)-freeTransverseKinetic b m =
      4*Real.pi^2*(2*(m 1:ℝ)+1) := by
  simp only [freeTransverseKinetic,transverseMomentum,Pi.add_apply,verticalFrequency,
    Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_add,Int.cast_one,hb,add_zero]
  ring

/-- The domain used for the exact commutator computation. -/
def FinitelySupportedTransverse (f : TransverseL2) : Prop :=
  ∃ S : Finset TransverseFrequency, ∀ m ∉ S, mFourierCoeff f m = 0

private theorem kineticCoefficient_summable (b : Fin 2 → ℝ) {f : TransverseL2}
    (hf : FinitelySupportedTransverse f) :
    Summable (fun m => ‖(freeTransverseKinetic b m : ℂ)*mFourierCoeff f m‖^2) := by
  obtain ⟨S,hS⟩ := hf
  exact summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hS m hm])

/-- Apply free kinetic energy on the finite Fourier core. -/
def freeTransverseKineticCore (b : Fin 2 → ℝ) (f : TransverseL2) (hf : FinitelySupportedTransverse f) :
    TransverseL2 :=
  (mFourierBasis (d := Fin 2)).repr.symm
    ⟨fun m => (freeTransverseKinetic b m:ℂ)*mFourierCoeff f m,
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using kineticCoefficient_summable b hf)⟩

theorem freeTransverseKineticCore_coeff (b : Fin 2 → ℝ) (f : TransverseL2)
    (hf : FinitelySupportedTransverse f) (m : TransverseFrequency) :
    mFourierCoeff (freeTransverseKineticCore b f hf) m =
      (freeTransverseKinetic b m:ℂ)*mFourierCoeff f m := by
  rw [← mFourierBasis_repr,freeTransverseKineticCore,LinearIsometryEquiv.apply_symm_apply]

theorem directEdgeCommutatorSolution_finitelySupported {f : TransverseL2}
    (hf : FinitelySupportedTransverse f) : FinitelySupportedTransverse (directEdgeCommutatorSolution f) := by
  classical
  obtain ⟨S,hS⟩ := hf
  refine ⟨S.image (fun m => m+verticalFrequency),fun m hm => ?_⟩
  have he : m-verticalFrequency ∉ S := fun h => hm (Finset.mem_image.mpr ⟨_,h,sub_add_cancel _ _⟩)
  rw [directEdgeCommutatorSolution_coeff,hS _ he,mul_zero]

/-- Exact commutator on the actual transverse finite Fourier core. -/
theorem freeTransverseKinetic_directEdge_commutator (b : Fin 2 → ℝ) (hb : b 1 = 0)
    (f : TransverseL2) (hf : FinitelySupportedTransverse f) :
    freeTransverseKineticCore b (directEdgeCommutatorSolution f)
        (directEdgeCommutatorSolution_finitelySupported hf) -
      directEdgeCommutatorSolution (freeTransverseKineticCore b f hf) = directTransverseEdge f := by
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply]
  simp only [mFourierBasis_repr,freeTransverseKineticCore_coeff,directEdgeCommutatorSolution_coeff,
    directTransverseEdge_coeff]
  have hg := vertical_kineticDifference b hb (m-verticalFrequency)
  rw [sub_add_cancel] at hg
  have hWeight : ((freeTransverseKinetic b m-freeTransverseKinetic b (m-verticalFrequency) : ℝ):ℂ)*
      (directEdgeCorrectionWeight (m-verticalFrequency):ℂ) = (directEdgeAmplitude:ℂ) := by
    rw [hg,← Complex.ofReal_mul]
    congr 1
    unfold directEdgeCorrectionWeight realCrossingDivisor directEdgeAmplitude
    field_simp [oddVerticalDenominator_ne_zero (m-verticalFrequency)]
    rw [div_self (oddVerticalDenominator_ne_zero (m-verticalFrequency))]
  rw [← hWeight]
  push_cast
  ring

end PeriodicAcoustic.Class49
