import PeriodicAcoustic.Class69ComplexTransportPairing
import PeriodicAcoustic.Class69MassTransportEllipticity
import PeriodicAcoustic.AdjugateConductivity

/-! The literal positive-Jacobian pushforward preserves the same complex
phase in the physical and weighted source weak pencils. -/

noncomputable section

open MeasureTheory Filter Set UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem map_leftInverse {χ ψ : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) :
    Function.LeftInverse (displacementMap ψ) (displacementMap χ) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,h]

private theorem inverse_shift {χ ψ : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) (i : Fin 3) :
    ψ i (displacementMap χ x) = -χ i x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have hh := congrFun (h y) i
  change y i+χ i (torusProjection y)+ψ i (torusProjection (displacementLift χ y)) = y i at hh
  linarith

private theorem bounded_chart_of_inverse {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ)) :
    BoundedChartMap (displacementMap χ) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hχ.jacobian_continuous.continuousOn
  exact BoundedChartMap.of_integral_substitution _ hχ.map_continuous.measurable _
    (hχ.jacobian_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ (displacementJacobian_pos_of_inverse hχ hψ hl x)
    (Eventually.of_forall fun y => hx (mem_univ y)) (hχ.integral_substitution ⟨hl.injective,hr.surjective⟩)

private theorem conductivityChange_massTransport
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hl : Function.LeftInverse (displacementLift ε) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B : Field) (ρ : Cell → ℝ) (hJac : displacementJacobian δ = ρ) :
    ConductivityChange (displacementMap ε) (displacementMatrix ε) (massTransportedField δ ε B ρ) B
      (displacementJacobian ε) ρ := by
  let F := displacementMap ε
  let J := displacementJacobian ε
  let A := massTransportedField δ ε B ρ
  have hRight := map_leftInverse hr
  have hInv (y : Cell) : J y*ρ (F y) = 1 := by
    have hi := inverse_displacement_jacobian hε hδ hr y
    simpa only [hJac] using hi
  refine ⟨hε.integral_substitution ⟨hr.injective,hl.surjective⟩,Eventually.of_forall hInv,?_⟩
  apply Eventually.of_forall
  intro y i j
  let M := Matrix.of (displacementMatrix δ (F y))
  let N := Matrix.of (displacementMatrix ε y)
  have hNM : N*M = 1 := by
    have hRF : displacementMap δ (F y) = y := hRight y
    have hi := displacementMatrix_leftInverse hδ hε hl (F y)
    simpa only [hRF,M,N] using hi
  have hJ : J y = (ρ (F y))⁻¹ :=
    (eq_inv_of_mul_eq_one_left (hInv y))
  have hB : J y • Matrix.of (B (F y)) = N*Matrix.of (A y)*Nᵀ := by
    change J y • Matrix.of (B (F y)) = N*((ρ (F y))⁻¹ • (M*Matrix.of (B (F y))*Mᵀ))*Nᵀ
    rw [hJ,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    rw [show N*(M*Matrix.of (B (F y))*Mᵀ)*Nᵀ =
      (N*M)*Matrix.of (B (F y))*(N*M)ᵀ by
        rw [Matrix.transpose_mul]
        simp only [mul_assoc],hNM,Matrix.transpose_one,one_mul,mul_one]
  have hEntry := congrArg (fun T : Matrix (Fin 3) (Fin 3) ℝ => T i j) hB
  rw [mul_assoc] at hEntry
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.mul_sum,mul_assoc,F,J,A,N] using hEntry

theorem massTransportedField_complexInjective_iff
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hl : Function.LeftInverse (displacementLift ε) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B : Field) (ρ : Cell → ℝ) (hJac : displacementJacobian δ = ρ)
    (hA : BoundedField (massTransportedField δ ε B ρ)) (hB : BoundedField B)
    (hρ : BoundedPotential ρ) (z : Fin 3 → ℂ) (E : ℝ) :
    Function.Injective (complexFormPencil (massTransportedField δ ε B ρ) hA E z) ↔
      Function.Injective (complexPencilWithPotential B hB 0 (-(E:ℂ) • potentialOperator ρ hρ) z) := by
  have hF := bounded_chart_of_inverse hε hδ hr hl
  have hG := bounded_chart_of_inverse hδ hε hl hr
  obtain ⟨P⟩ := exists_fibreCoordinatePullback_of_bounded_displacements 0 ε δ
    hε.complex_coord hδ.complex_coord (displacementMatrix ε) (displacementMatrix δ)
    (continuous_boundedField hε.matrix_continuous) (continuous_boundedField hδ.matrix_continuous)
    hε.matrix_complex hδ.matrix_complex hF hG (map_leftInverse hr) (map_leftInverse hl) (inverse_shift hr)
  exact conductivityChange_complexInjective_iff (conductivityChange_massTransport δ ε hδ hε hl hr B ρ hJac)
    hA hB hρ z E (complexFibreCoordinatePullback ε hε z hF.quasiMeasurePreserving P)
    (complexFibreCoordinatePullback ε hε (fun i => conj (z i)) hF.quasiMeasurePreserving P)
    (complexFibreCoordinatePullback_cancel ε hε z hF.quasiMeasurePreserving P)

open Class39 in
/-- The complex normalized acoustic fibre is invertible at the identical
phase as its weighted source fibre. -/
theorem massTransportedField_complexIsUnit_of_weighted
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hl : Function.LeftInverse (displacementLift ε) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B : Field) (ρ : Cell → ℝ) (hJac : displacementJacobian δ = ρ)
    (hA : BoundedField (massTransportedField δ ε B ρ)) (hB : BoundedField B)
    (hρ : BoundedPotential ρ) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (massTransportedField δ ε B ρ) a) (z : Fin 3 → ℂ) (E : ℝ)
    (h : IsUnit (complexPencilWithPotential B hB 0 (-(E:ℂ) • potentialOperator ρ hρ) z)) :
    IsUnit (complexFormPencil (massTransportedField δ ε B ρ) hA E z) := by
  let A := massTransportedField δ ε B ρ
  have hi := (massTransportedField_complexInjective_iff δ ε hδ hε hl hr B ρ hJac hA hB hρ z E).mpr
    (ContinuousLinearMap.isUnit_iff_bijective.mp h).injective
  let R := ∑ i, ‖z i‖
  have hR (i : Fin 3) : ‖z i‖ ≤ R := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨K,hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell E R
  let S := exteriorGraph 0 (modeCube K)
  let Q := S.orthogonalProjectionOnto.comp ((complexFormPencil A hA E z).comp S.subtypeL)
  have hQ : ComplexCoercive (H := S) Q (a/4) := by
    intro u
    change _ ≤ (inner ℂ u (S.orthogonalProjectionOnto _)).re
    rw [S.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hK z hR E le_rfl u
  exact isUnit_graphPencil_of_injective _ (modeCube K) ⟨(hQ.equiv (by positivity)).toUnit,rfl⟩ hi

end PeriodicAcoustic.Class69

