import PeriodicAcoustic.Class56CutoffArithmetic
import PeriodicAcoustic.Class43ShellAbsorption

/-! Exact compressed absorption for the Class 56 row bounds. A
normalized weak reference and a bounded shell remainder suffice to
omit the physical energy at a real phase. -/

noncomputable section

open Set UnitAddTorus MeasureTheory

namespace PeriodicAcoustic.Class56

open Class43

attribute [local instance] circleHaarMeasureSpace

section CompressedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Compression that vanishes on the shell is absorbed using the two
exact Class 56 tail estimates on the six-row inverse. -/
theorem compressed_bridge_isUnit (C K χ : F →L[ℂ] F)
    (hC : ‖C‖ ≤ 5) (hK : ‖K‖ ≤ 12/5) (hχ : ‖χ‖ ≤ 1)
    (hzero : χ*K*χ = 0)
    (hLeft : ‖(1-χ)*C‖ ≤ 301/shellHalfWidth)
    (hRight : ‖C*(1-χ)‖ ≤ 301/shellHalfWidth) :
    IsUnit (1+C*K) := by
  let I : F →L[ℂ] F := 1
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hL : ‖(C.comp I).comp (1-χ)‖ ≤ 301/shellHalfWidth := by
    change ‖C*1*(1-χ)‖ ≤ _
    simpa only [mul_one] using hRight
  have hR : ‖(1-χ).comp (I.comp C)‖ ≤ 301/shellHalfWidth := by
    change ‖(1-χ)*(1*C)‖ ≤ _
    simpa only [one_mul] using hLeft
  have hS : ‖χ.comp (K.comp χ)‖ ≤ (0:ℝ) := by
    change ‖χ*(K*χ)‖ ≤ _
    rw [← mul_assoc,hzero,norm_zero]
  have h := shell_sandwich_norm_le C I I K χ hI hI hχ hL hR hS
  change ‖C*(1*(K*1))*C‖ ≤ _ at h
  have hCKC : ‖C*K*C‖ ≤ ‖C‖*‖K‖*(602/shellHalfWidth) := by
    simpa only [one_mul,mul_one,mul_zero,zero_add,← add_div,
      show (301:ℝ)+301 = 602 by norm_num] using h
  apply squareAbsorption_isUnit
  have hWidth : 0 ≤ 602/shellHalfWidth := by norm_num [shellHalfWidth]
  calc
    ‖C*K*C‖*‖K‖ ≤ (‖C‖*‖K‖*(602/shellHalfWidth))*‖K‖ :=
      mul_le_mul_of_nonneg_right hCKC (norm_nonneg _)
    _ ≤ (5*(12/5)*(602/shellHalfWidth))*(12/5) := by
      gcongr
    _ = 5*(12/5)^2*(602/shellHalfWidth) := by ring
    _ < 1 := squareAbsorption_error_lt_one

/-- Absorb a bounded perturbation of a weak reference when the inverse
is measured only after restricting and lifting the affected rows. -/
theorem weakReference_injective_of_compressed_unit
    (D : formGraph 0 ≃L[ℂ] formGraph 0)
    (P : CellL2 →L[ℂ] F) (J : F →L[ℂ] CellL2) (K : F →L[ℂ] F)
    (T : formGraph 0 →L[ℂ] formGraph 0)
    (hT : T = D.toContinuousLinearMap +
      (formGraphValue 0).adjoint.comp (J.comp (K.comp (P.comp (formGraphValue 0)))))
    (hUnit : let R := valueSpaceReferenceInverse D (formGraphValue 0)
      let C := P.comp (R.comp J)
      IsUnit (1+C*K)) : Function.Injective T := by
  let V := formGraphValue 0
  let C := P.comp ((valueSpaceReferenceInverse D V).comp J)
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit).injective
  apply (injective_iff_map_eq_zero T).mpr
  intro u hu
  rw [hT] at hu
  change D u + V.adjoint (J (K (P (V u)))) = 0 at hu
  have h := congrArg (fun y => P (V (D.symm y))) hu
  change P (V (D.symm (D u + V.adjoint (J (K (P (V u))))))) = P (V (D.symm 0)) at h
  simp only [map_add,D.symm_apply_apply,map_zero] at h
  have hz : (1+C*K) (P (V u)) = 0 := h
  have hz' := hi (hz.trans (map_zero _).symm)
  rw [hz',map_zero,map_zero,map_zero,add_zero] at hu
  exact D.map_eq_zero_iff.mp hu

/-- The normalized weak-pencil identity, the exact shell cancellation,
and the stated row bounds imply a nonflat physical energy. -/
theorem not_flat_of_explicit_row_comparison (e : ℝ) (β : Fin 2 → ℝ)
    (D : formGraph 0 ≃L[ℂ] formGraph 0)
    (P : CellL2 →L[ℂ] F) (J : F →L[ℂ] CellL2) (K χ : F →L[ℂ] F)
    (hT : normalizedPencil e β = D.toContinuousLinearMap +
      (formGraphValue 0).adjoint.comp (J.comp (K.comp (P.comp (formGraphValue 0)))))
    (hχ : ‖χ‖ ≤ 1) (hK : ‖K‖ ≤ 12/5) (hzero : χ*K*χ = 0)
    (hC : let C := P.comp ((valueSpaceReferenceInverse D (formGraphValue 0)).comp J)
      ‖C‖ ≤ 5 ∧ ‖(1-χ)*C‖ ≤ 301/shellHalfWidth ∧ ‖C*(1-χ)‖ ≤ 301/shellHalfWidth) :
    ¬ Flat Class49.tensor.field (physicalScale*e) := by
  apply not_flat_of_normalizedPencil_injective e β
  apply weakReference_injective_of_compressed_unit D P J K _ hT
  exact compressed_bridge_isUnit _ _ _ hC.1 hK hχ hzero hC.2.1 hC.2.2

end CompressedSpace

end PeriodicAcoustic.Class56
