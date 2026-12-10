import PeriodicAcoustic.Class66MatchedPhysicalSigned
import PeriodicAcoustic.Class60StationaryRows

/-! The real transverse part of the matched pencil has the exact
anisotropic diagonal in the original physical units. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class66

open Class43 Class60

attribute [local instance] circleHaarMeasureSpace

theorem constantTransverseReference_fourierRow
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (β : Fin 2 → ℝ) (e : ℝ)
    (h0 : BoundedField (stationaryField 0 (fun _ => C) 0))
    (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n)
      (formPencil (stationaryField 0 (fun _ => C) 0) h0
        (Class56.physicalScale*e) (linkedPhase (fun j => 2*Real.pi*β j) 0 0) u) =
      (Class56.physicalScale : ℂ) *
        ((stationaryTransverseEnergy C β (Fin.tail n)-e : ℝ) : ℂ) *
        mFourierCoeff (formGraphValue 0 u) n := by
  let A := stationaryField 0 (fun _ => C) 0
  let D := A 0
  have hD : ∀ i j, D i j = D j i := stationaryField_symmetric 0 (fun _ => C) 0 (fun _ => hC) 0
  have hField : (constantTensor D hD).field = A := by
    funext x i j
    simp [constantTensor,TrigTensor.field,A,D,stationaryField]
  let k := linkedPhase (fun j => 2*Real.pi*β j) 0 0
  let z : Fin 3 → ℂ := fun j => (k j : ℂ)
  have hP :
      formPencil A h0 (Class56.physicalScale*e) k =
        complexFormPencil (constantTensor D hD).field (constantTensor D hD).boundedField
          (Class56.physicalScale*e) z := by
    rw [formPencil_eq_complexFormPencil]
    have hCong (F H : Field) (h : F = H) (hF : BoundedField F) (hH : BoundedField H) :
        complexFormPencil H hH (Class56.physicalScale*e) z =
          complexFormPencil F hF (Class56.physicalScale*e) z := by
      subst H
      rfl
    exact hCong _ _ hField _ _
  change inner ℂ (fourierGraphMode n) (formPencil A h0 (Class56.physicalScale*e) k u) = _
  rw [hP,constantTensor_inner_complexFormPencil]
  have hD0 (j : Fin 3) : D 0 j = 0 := by
    simp [D,A,stationaryField,horizontalLift]
  have hD0' (i : Fin 3) : D i 0 = 0 := (hD i 0).trans (hD0 i)
  have hDs (i j : Fin 2) : D i.succ j.succ = C i j := by
    simp [D,A,stationaryField,horizontalLift]
  have hz (i : Fin 2) : complexMomentum z n i.succ =
      ((2*Real.pi : ℝ) : ℂ)*(stationaryTransverseMomentum β (Fin.tail n) i : ℂ) := by
    simp [z,k,linkedPhase,complexMomentum,stationaryTransverseMomentum,Fin.tail]
    ring
  rw [Fin.sum_univ_succ]
  simp only [hD0,Complex.ofReal_zero,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  simp_rw [Fin.sum_univ_succ (f := fun j =>
    complexMomentum z n _ * (D _ j : ℂ) * complexMomentum z n j),hD0',hDs,hz]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_add,stationaryTransverseEnergy]
  have hrowFactor (x y c : ℂ) :
      (((2*Real.pi : ℝ) : ℂ)*x)*c*(((2*Real.pi : ℝ) : ℂ)*y) =
        (Class56.physicalScale : ℂ)*(x*c*y) := by
    unfold Class56.physicalScale
    push_cast
    ring
  simp_rw [hrowFactor, ← Finset.mul_sum]
  push_cast
  ring

end PeriodicAcoustic.Class66
