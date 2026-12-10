import PeriodicAcoustic.Class38LayeredPhysicalBridge
import PeriodicAcoustic.ScalarLimits

/-! A uniformly small error in the second axial coefficient contributes
only a bounded physical bridge error. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem weightedTransversePair_integrable (D : TransverseCell → ℂ) (hD : Continuous D)
    (v u : TransverseL2) :
    Integrable (fun y => D y*(conj (v y)*u y)) (volume : Measure TransverseCell) := by
  let d : C(TransverseCell,ℂ) := ⟨D,hD⟩
  have hvu : Integrable (fun y => conj (v y)*u y) (volume : Measure TransverseCell) := by
    simpa only [RCLike.inner_apply,mul_comm] using L2.integrable_inner (𝕜 := ℂ) v u
  exact hvu.bdd_mul hD.aestronglyMeasurable (Eventually.of_forall d.norm_coe_le_norm)

private theorem norm_weightedTransversePair_le (D : TransverseCell → ℂ) (hD : Continuous D)
    {ε : ℝ} (hε : ∀ y, ‖D y‖ ≤ ε) (v u : TransverseL2) :
    ‖∫ y : TransverseCell, D y*(conj (v y)*u y)‖ ≤ ε*‖v‖*‖u‖ := by
  let M : C(Cell,ℂ) := ⟨D ∘ transversePoint,hD.comp (continuous_pi fun i => continuous_apply i.succ)⟩
  let U := transverseL2Lift u
  let V := transverseL2Lift v
  let W := continuousScalarL2Mul M U
  have hNorm : ‖W‖ ≤ ε*‖U‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [continuousScalarL2Mul_ae M U] with x hx
    change W x = D (transversePoint x)*U x at hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (hε _) (norm_nonneg _)
  have hPair : inner ℂ V W = ∫ y : TransverseCell, D y*(conj (v y)*u y) := by
    let f (y : TransverseCell) := D y*(conj (v y)*u y)
    have hp := transversePoint_measurePreserving
    have hI := (weightedTransversePair_integrable D hD v u).aestronglyMeasurable
    rw [L2.inner_def]
    calc
      _ = ∫ x : Cell, f (transversePoint x) := by
        apply integral_congr_ae
        filter_upwards [continuousScalarL2Mul_ae M U,transverseL2Lift_ae u,transverseL2Lift_ae v]
          with x hx hu hv
        change W x = D (transversePoint x)*U x at hx
        change U x = _ at hu
        change V x = _ at hv
        simp only [RCLike.inner_apply,hx,hu,hv,f]
        ring
      _ = _ := by
        simpa only [hp.map_eq] using
          (integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hI)).symm
  rw [← hPair]
  calc
    _ ≤ ‖V‖*‖W‖ := norm_inner_le_norm _ _
    _ ≤ ‖V‖*(ε*‖U‖) := mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
    _ = _ := by rw [transverseL2Lift.norm_map,transverseL2Lift.norm_map]; ring

theorem layeredPhysical_lifted_separable_pairing_error (A : Field) (hA : BoundedField A)
    (B : UnitAddCircle → ℝ) (hB : Continuous B) (hentry : ∀ x, A x 1 1 = B (x 2))
    (γ : UnitAddCircle → ℂ) (hγ : Continuous γ) (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = γ (x 1)*u x)
    (D : TransverseCell → ℂ) (hD : Continuous D) {ε : ℝ}
    (hε : ∀ y, ‖D y-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε) (v u : TransverseL2) :
    ‖(∫ y : TransverseCell, D y*(conj (v y)*u y)) -
      inner ℂ (transverseL2Lift v) (fieldEntryCLM A hA 1 1 (C (transverseL2Lift u)))‖ ≤
      ε*‖v‖*‖u‖ := by
  let Q (y : TransverseCell) := (B (y 1) : ℂ)*γ (y 0)
  have h0 : Continuous (fun y : TransverseCell => y 0) := continuous_apply 0
  have h1 : Continuous (fun y : TransverseCell => y 1) := continuous_apply 1
  have hQ : Continuous Q :=
    (Complex.continuous_ofReal.comp (hB.comp h1)).mul (hγ.comp h0)
  have hsub : (∫ y : TransverseCell, D y*(conj (v y)*u y)) -
      (∫ y : TransverseCell, Q y*(conj (v y)*u y)) =
      ∫ y : TransverseCell, (D y-Q y)*(conj (v y)*u y) := by
    rw [← integral_sub (weightedTransversePair_integrable D hD v u)
      (weightedTransversePair_integrable Q hQ v u)]
    congr 1
    funext y
    rw [sub_mul]
  rw [layeredPhysical_lifted_separable_pairing A hA B hB hentry γ hγ C hC,hsub]
  exact norm_weightedTransversePair_le _ (hD.sub hQ) hε v u

theorem degreeTwoAxialBridge_layered_separable_plus_minus_error
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (γ : UnitAddCircle → ℂ) (hγ : Continuous γ)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = γ (x 1)*u x)
    {ε : ℝ} (hε : ∀ y : TransverseCell, ‖axialSliceFourierCoeff α y 2-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε)
    (f g : CellL2) :
    ‖inner ℂ (axialL2Projection 1 f) (degreeTwoAxialBridge α hα τ (axialL2Projection (-1) g)) -
      (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) *
        inner ℂ (transverseL2Lift (transverseSectorForcing 1 f))
          (fieldEntryCLM A hA 1 1 (C (transverseL2Lift (transverseSectorForcing (-1) g)))))‖ ≤
      (((2*Real.pi)^2+τ^2)*ε)*‖axialL2Projection 1 f‖*‖axialL2Projection (-1) g‖ := by
  have h := layeredPhysical_lifted_separable_pairing_error A hA B hB hentry γ hγ C hC
    (fun y => axialSliceFourierCoeff α y 2) (axialSliceFourierCoeff_continuous α hα 2) hε
    (transverseSectorForcing 1 f) (transverseSectorForcing (-1) g)
  rw [degreeTwoAxialBridge_plus_minus_entry,← mul_sub,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (2*Real.pi)^2+τ^2)]
  rw [norm_transverseSectorForcing,norm_transverseSectorForcing] at h
  calc
    _ ≤ ((2*Real.pi)^2+τ^2)*(ε*‖axialL2Projection 1 f‖*‖axialL2Projection (-1) g‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem degreeTwoAxialBridge_layered_separable_minus_plus_error
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (γ : UnitAddCircle → ℂ) (hγ : Continuous γ)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = conj (γ (x 1))*u x)
    {ε : ℝ} (hε : ∀ y : TransverseCell, ‖axialSliceFourierCoeff α y 2-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε)
    (f g : CellL2) :
    ‖inner ℂ (axialL2Projection (-1) f) (degreeTwoAxialBridge α hα τ (axialL2Projection 1 g)) -
      (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) *
        inner ℂ (transverseL2Lift (transverseSectorForcing (-1) f))
          (fieldEntryCLM A hA 1 1 (C (transverseL2Lift (transverseSectorForcing 1 g)))))‖ ≤
      (((2*Real.pi)^2+τ^2)*ε)*‖axialL2Projection (-1) f‖*‖axialL2Projection 1 g‖ := by
  have hε' (y : TransverseCell) :
      ‖conj (axialSliceFourierCoeff α y 2)-(B (y 1) : ℂ)*conj (γ (y 0))‖ ≤ ε := by
    simpa only [map_sub,map_mul,Complex.conj_ofReal,Complex.norm_conj] using
      (show ‖conj (axialSliceFourierCoeff α y 2-(B (y 1) : ℂ)*γ (y 0))‖ ≤ ε from
        (Complex.norm_conj _).trans_le (hε y))
  have h := layeredPhysical_lifted_separable_pairing_error A hA B hB hentry (fun t => conj (γ t))
    (Complex.continuous_conj.comp hγ) C hC (fun y => conj (axialSliceFourierCoeff α y 2))
    (Complex.continuous_conj.comp (axialSliceFourierCoeff_continuous α hα 2)) hε'
    (transverseSectorForcing (-1) f) (transverseSectorForcing 1 g)
  rw [degreeTwoAxialBridge_minus_plus_entry,← mul_sub,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (2*Real.pi)^2+τ^2)]
  rw [norm_transverseSectorForcing,norm_transverseSectorForcing] at h
  calc
    _ ≤ ((2*Real.pi)^2+τ^2)*(ε*‖axialL2Projection (-1) f‖*‖axialL2Projection 1 g‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end PeriodicAcoustic.Class38
