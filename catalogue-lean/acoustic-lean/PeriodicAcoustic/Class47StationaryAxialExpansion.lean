import PeriodicAcoustic.Class47PhysicalSchurCoefficients
import PeriodicAcoustic.Class47StationarySchurTest

/-! The exact cubic expansion in the source stationary geometry. -/

noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxRecDepth 3000 in
/-- The actual stationary Schur compression has the source quadratic
and cubic coefficients along the linked axial line. The complementary
inverse is on the whole orthogonal graph complement. -/
theorem stationaryCentralSchur_axial_expansion
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ) :
    let P (z : ℝ × ℝ) := formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e z)
    let K := (P (0,0)).ker
    let : CompleteSpace K := (P (0,0)).isClosed_ker.completeSpace_coe
    let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    let T₁ := axialProfileDerivative α hα
    let T₂ := axialProfileQuadratic α hα
    let R := Ring.inverse (centralSchurBlock Kᗮ Kᗮ (P (0,0)))
    let B₁ := centralSchurBlock K Kᗮ T₁
    let B₂ := centralSchurBlock K Kᗮ T₂
    let C₁ := centralSchurBlock Kᗮ K T₁
    let C₂ := centralSchurBlock Kᗮ K T₂
    let D₁ := centralSchurBlock Kᗮ Kᗮ T₁
    let S₂ := centralSchurBlock K K T₂-B₁.comp (R.comp C₁)
    let S₃ := B₁.comp ((R.comp (D₁.comp R)).comp C₁)-
      (B₂.comp (R.comp C₁)+B₁.comp (R.comp C₂))
    (fun s : ℝ => centralSchurCompression P (s,0)-
      (s • centralSchurBlock K K T₁+s^2 • S₂+s^3 • S₃)) =o[𝓝 0] (fun s : ℝ => s^3) := by
  let A := stationaryField α G c
  let P (z : ℝ × ℝ) := formPencil A hA E (stationarySchurPhase b c e z)
  have hSym : (P (0,0)).toLinearMap.IsSymmetric :=
    Inertia.formPencil_symmetric A hA (stationaryField_symmetric α G c hGsym) E _
  have hClosed : IsClosed ((P (0,0)).range : Set (formGraph 0)) :=
    (formPencil_finite_ker_closed_range A hA a ha hell E _).2
  have hQuad (s : ℝ) : P (s,0) = P (0,0)+s • axialProfileDerivative α hα+
      s^2 • axialProfileQuadratic α hα :=
    stationaryFormPencil_linked_quadratic α G (b+(0:ℝ) • e) c hα hG hA E s
  exact centralSchurCompression_quadratic_coefficients P hSym
    (centralSchurExterior_isUnit (P (0,0)) hSym hClosed)
    (axialProfileDerivative α hα) (axialProfileQuadratic α hα) hQuad

end PeriodicAcoustic.Class47
