import PeriodicAcoustic.Class43NeumannBound
import PeriodicAcoustic.Class43DeterminantBound

/-! The determinant error and the exterior inverse error combine into a
physical approximate Schur certificate. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace
attribute [local instance] graphNormedSpace lowNormedSpace exteriorNormedSpace

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A strict approximate determinant margin at a real phase excludes a
kernel of the actual weak fibre. -/
theorem not_present_of_neumann_determinant_margin (A : Field) (hA : BoundedField A)
    (E : ℝ) (k : Phase) (S : Finset Index) (m : ℕ) {γ Γ C : ℝ}
    (hγ : 0 < γ) (hγΓ : γ ≤ Γ)
    (hs : ∀ x y : exteriorGraph 0 S,
      inner ℂ (graphExterior S (formPencil A hA E k) x) y =
        inner ℂ x (graphExterior S (formPencil A hA E k) y))
    (hlo : ∀ x : exteriorGraph 0 S,
      γ*‖x‖^2 ≤ (inner ℂ x (graphExterior S (formPencil A hA E k) x)).re)
    (hup : ∀ x : exteriorGraph 0 S,
      (inner ℂ x (graphExterior S (formPencil A hA E k) x)).re ≤ Γ*‖x‖^2) :
    let T := formPencil A hA E k
    let D := graphExterior S T
    let B := graphSchurWithInverse S T (finiteNeumannInverse (H := exteriorGraph 0 S) D Γ m)
    let err := ‖T‖^2*(γ⁻¹*(1-γ/Γ)^(m+1))
    ‖graphSchur S T‖ ≤ C → ‖B‖ ≤ C →
      (S.card : ℝ)*C^(S.card-1)*err < ‖B.det‖ → ¬ Present A k E := by
  intro T D B err hExact hApprox hMargin hp
  have hbound : ‖graphSchur S T-B‖ ≤ err :=
    graphSchur_finiteNeumann_error S T hs hγ hγΓ hlo hup m
  have hmargin' : (Module.finrank ℂ (lowGraph 0 S) : ℝ) *
      C^(Module.finrank ℂ (lowGraph 0 S)-1)*err < ‖B.det‖ := by
    simpa only [lowGraph_finrank] using hMargin
  have hd : (graphSchur S T).det ≠ 0 :=
    @det_ne_zero_of_approximation (lowGraph 0 S) _ (Submodule.innerProductSpace _) _
      (graphSchur S T) B C err hExact hApprox hbound hmargin'
  have hco : @ComplexCoercive (exteriorGraph 0 S) _ (Submodule.innerProductSpace _) D γ :=
    fun x => hlo x
  have hunit : IsUnit D := @ComplexCoercive.isUnit_operator (exteriorGraph 0 S) _
    (Submodule.innerProductSpace _) _ D γ hco hγ
  exact hd ((graphSchur_det_eq_zero_iff_kernel S T hunit).mpr
    ((present_iff_formPencil_kernel A hA E k).mp hp))

end PeriodicAcoustic.Class43
