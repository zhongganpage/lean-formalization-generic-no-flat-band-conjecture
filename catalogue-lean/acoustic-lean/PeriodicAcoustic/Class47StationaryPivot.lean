import PeriodicAcoustic.Class47SchurSectorTransport
import PeriodicAcoustic.Class43AxialSector

/-! Stationary zero-axial phases supply the sector reduction and the
vanishing axial pivot derivative of the physical crossing. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class43

/-- The full linked pencil commutes exactly with the axial mean
projection along the transverse line through the crossing. -/
theorem stationaryLinkedPencil_transverseSlice_commutes
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c b e : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c))
    (E η : ℝ) :
    (formPencil (stationaryField α G c) hA E (linkedPhase (b+η • e) c 0)).comp
        (passiveMeanGraph {0} 0) =
      (passiveMeanGraph {0} 0).comp
        (formPencil (stationaryField α G c) hA E (linkedPhase (b+η • e) c 0)) := by
  ext u : 1
  exact stationaryField_formPencil_axialMean_reduce α G (b+η • e) c hG hA E u

/-- The physical diagonal derivative on an axial-zero graph vector
vanishes along the linked axial direction. -/
theorem hasDerivAt_stationaryLinkedPencil_axialZero_diagonal
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hA : BoundedField (stationaryField α G c)) (E : ℝ)
    (v : formGraph 0) (hv : passiveMeanGraph {0} 0 v = v) :
    HasDerivAt (fun s : ℝ => inner ℂ v
      (formPencil (stationaryField α G c) hA E (linkedPhase b c s) v)) 0 0 := by
  let P (s : ℝ) := formPencil (stationaryField α G c) hA E (linkedPhase b c s)
  have hphase : AnalyticAt ℝ (linkedPhase b c) 0 := by
    have h : AnalyticAt ℝ (fun s : ℝ => linkedPhase b c 0+s • linkedDirection c) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    simpa only [← linkedPhase_eq_add_direction] using h
  have hP : AnalyticAt ℝ P 0 :=
    (analyticAt_formPencil _ hA E (linkedPhase b c 0)).comp (f := linkedPhase b c) hphase
  let L := ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (formGraph 0) v)).restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hP.differentiableAt.hasDerivAt
  have hz : formGraphGrad 0 0 v = 0 := by
    have hs := fibreChart_grad_eq_zero_on_passiveMean (k := 0) (fun _ _ => rfl) hv
      (Finset.mem_singleton.mpr rfl : (0:Fin 3) ∈ ({0} : Finset (Fin 3)))
    change formGraphGrad 0 0 (formGraphShift 0 0 v) = 0 at hs
    simpa only [formGraphGrad_shift,sub_self,Complex.ofReal_zero,zero_smul,add_zero] using hs
  have he : L (deriv P 0) = 0 := by
    change inner ℂ v (deriv P 0 v) = 0
    rw [show deriv P 0 = axialProfileDerivative α hα from
      stationaryField_deriv_formPencil_linked α G b c hα hG hA E]
    simp only [axialProfileDerivative,add_apply,inner_add_right,ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      hz,map_zero,inner_zero_left,inner_zero_right,add_zero]
  rw [he] at hd
  exact hd

end PeriodicAcoustic.Class47
