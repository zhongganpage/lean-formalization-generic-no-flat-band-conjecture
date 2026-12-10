import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.Class38BridgeSliceEntries

/-! The axial bridge entry is the same pairing as the weighted first
character shift between the padded physical transverse states. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem mFourier_firstChannelCharacter (q : ℤ) (x : Cell) :
    mFourier (firstChannelCharacter q) x = fourier q (transversePoint x 0) := by
  simp [mFourier,Fin.prod_univ_three,firstChannelCharacter,transversePoint]

set_option maxHeartbeats 600000 in
theorem layeredPhysical_lifted_separable_pairing (A : Field) (hA : BoundedField A)
    (B : UnitAddCircle → ℝ) (hB : Continuous B) (hentry : ∀ x, A x 1 1 = B (x 2))
    (γ : UnitAddCircle → ℂ) (hγ : Continuous γ) (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = γ (x 1)*u x)
    (v u : TransverseL2) :
    inner ℂ (transverseL2Lift v) (fieldEntryCLM A hA 1 1 (C (transverseL2Lift u))) =
      ∫ y : TransverseCell, ((B (y 1) : ℂ)*γ (y 0))*(conj (v y)*u y) := by
  let f (y : TransverseCell) : ℂ := ((B (y 1) : ℂ)*γ (y 0))*(conj (v y)*u y)
  let πT := transversePoint
  have hp := transversePoint_measurePreserving
  have h0 : Continuous (fun y : TransverseCell => y 0) := continuous_apply 0
  have h1 : Continuous (fun y : TransverseCell => y 1) := continuous_apply 1
  have hF : Continuous (fun y : TransverseCell => (B (y 1) : ℂ)*γ (y 0)) :=
    (Complex.continuous_ofReal.comp (hB.comp h1)).mul (hγ.comp h0)
  have hf : AEStronglyMeasurable f (volume : Measure TransverseCell) :=
    hF.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp v).1).mul (Lp.memLp u).1)
  change inner ℂ (transverseL2Lift v) (fieldEntryCLM A hA 1 1 (C (transverseL2Lift u))) = ∫ y, f y
  rw [L2.inner_def]
  calc
    _ = ∫ x : Cell, f (πT x) := by
      apply integral_congr_ae
      filter_upwards [fieldEntryCLM_ae A hA 1 1 (C (transverseL2Lift u)),
        hC (transverseL2Lift u),transverseL2Lift_ae v,transverseL2Lift_ae u] with x hx hC' hv hu
      simp only [RCLike.inner_apply,hx,hC',hv,hu,hentry,f,πT]
      change ((B (x 2) : ℂ) * (γ (transversePoint x 0) * u (transversePoint x))) *
          conj (v (transversePoint x)) = _
      have hb : transversePoint x 1 = x 2 := rfl
      rw [hb]
      ring
    _ = _ := by
      simpa only [hp.map_eq] using
        (integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hf)).symm

theorem layeredPhysical_lifted_character_pairing (A : Field) (hA : BoundedField A)
    (B : UnitAddCircle → ℝ) (hB : Continuous B) (hentry : ∀ x, A x 1 1 = B (x 2))
    (q : ℤ) (v u : TransverseL2) :
    inner ℂ (transverseL2Lift v)
      (fieldEntryCLM A hA 1 1 (characterL2Mul (firstChannelCharacter q) (transverseL2Lift u))) =
      ∫ y : TransverseCell, ((B (y 1) : ℂ)*fourier q (y 0))*(conj (v y)*u y) := by
  apply layeredPhysical_lifted_separable_pairing A hA B hB hentry
    (fourier (T := 1) q) (fourier (T := 1) q).continuous
  intro w
  filter_upwards [characterL2Mul_ae (firstChannelCharacter q) w] with x hx
  rw [hx,mFourier_firstChannelCharacter]
  rfl

/-- The positive bridge entry with a continuous separated envelope is
the corresponding bounded multiplier pairing between padded states. -/
theorem degreeTwoAxialBridge_layered_separable_plus_minus
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (γ : UnitAddCircle → ℂ) (hγ : Continuous γ)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = γ (x 1)*u x)
    (hα2 : ∀ y : TransverseCell, axialSliceFourierCoeff α y 2 = (B (y 1) : ℂ)*γ (y 0))
    (f g : CellL2) :
    inner ℂ (axialL2Projection 1 f) (degreeTwoAxialBridge α hα τ (axialL2Projection (-1) g)) =
      -(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) *
        inner ℂ (transverseL2Lift (transverseSectorForcing 1 f))
          (fieldEntryCLM A hA 1 1 (C (transverseL2Lift (transverseSectorForcing (-1) g)))) := by
  rw [degreeTwoAxialBridge_plus_minus_entry,
    layeredPhysical_lifted_separable_pairing A hA B hB hentry γ hγ C hC]
  simp only [hα2]

/-- The reverse entry uses the pointwise conjugate multiplier. -/
theorem degreeTwoAxialBridge_layered_separable_minus_plus
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (γ : UnitAddCircle → ℂ) (hγ : Continuous γ)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), C u x = conj (γ (x 1))*u x)
    (hα2 : ∀ y : TransverseCell, axialSliceFourierCoeff α y 2 = (B (y 1) : ℂ)*γ (y 0))
    (f g : CellL2) :
    inner ℂ (axialL2Projection (-1) f) (degreeTwoAxialBridge α hα τ (axialL2Projection 1 g)) =
      -(((2*Real.pi)^2+τ^2 : ℝ) : ℂ) *
        inner ℂ (transverseL2Lift (transverseSectorForcing (-1) f))
          (fieldEntryCLM A hA 1 1 (C (transverseL2Lift (transverseSectorForcing 1 g)))) := by
  rw [degreeTwoAxialBridge_minus_plus_entry,
    layeredPhysical_lifted_separable_pairing A hA B hB hentry (fun t => conj (γ t))
      (Complex.continuous_conj.comp hγ) C hC]
  simp only [hα2,map_mul,Complex.conj_ofReal]

/-- From axial label -1 to 1, one layered Fourier hop is exactly the
collared physical character shift, multiplied by its Fourier amplitude. -/
theorem degreeTwoAxialBridge_layered_monohop_plus_minus
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (q : ℤ) (β : ℂ)
    (hα2 : ∀ y : TransverseCell, axialSliceFourierCoeff α y 2 =
      β*((B (y 1) : ℂ)*fourier q (y 0)))
    (f g : CellL2) :
    inner ℂ (axialL2Projection 1 f) (degreeTwoAxialBridge α hα τ (axialL2Projection (-1) g)) =
      (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ)*β) *
        inner ℂ (transverseL2Lift (transverseSectorForcing 1 f))
          (fieldEntryCLM A hA 1 1 (characterL2Mul (firstChannelCharacter q)
            (transverseL2Lift (transverseSectorForcing (-1) g)))) := by
  rw [degreeTwoAxialBridge_plus_minus_entry,layeredPhysical_lifted_character_pairing A hA B hB hentry]
  simp_rw [hα2,mul_assoc]
  rw [integral_const_mul]

/-- The transfer in the opposite direction uses the conjugate amplitude
and the opposite first Fourier hop. -/
theorem degreeTwoAxialBridge_layered_monohop_minus_plus
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ)
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ) (hB : Continuous B)
    (hentry : ∀ x, A x 1 1 = B (x 2)) (q : ℤ) (β : ℂ)
    (hα2 : ∀ y : TransverseCell, axialSliceFourierCoeff α y 2 =
      β*((B (y 1) : ℂ)*fourier q (y 0)))
    (f g : CellL2) :
    inner ℂ (axialL2Projection (-1) f) (degreeTwoAxialBridge α hα τ (axialL2Projection 1 g)) =
      (-(((2*Real.pi)^2+τ^2 : ℝ) : ℂ)*conj β) *
        inner ℂ (transverseL2Lift (transverseSectorForcing (-1) f))
          (fieldEntryCLM A hA 1 1 (characterL2Mul (firstChannelCharacter (-q))
            (transverseL2Lift (transverseSectorForcing 1 g)))) := by
  rw [degreeTwoAxialBridge_minus_plus_entry,layeredPhysical_lifted_character_pairing A hA B hB hentry]
  simp_rw [hα2,map_mul,Complex.conj_ofReal,← fourier_neg,mul_assoc]
  rw [integral_const_mul]

end PeriodicAcoustic.Class38
