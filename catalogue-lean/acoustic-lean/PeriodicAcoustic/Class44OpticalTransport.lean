import PeriodicAcoustic.Class44FirstTransverseOptical
import PeriodicAcoustic.Class37TransverseDensity
import PeriodicAcoustic.Class37LayeredOpticalChart

/-! The first transverse optical chart turns the product conductivity
into a layered one, preserving the two untouched coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem circleLift_periodic (d : UnitAddCircle → ℝ) :
    Function.Periodic (fun x : ℝ => d (x : UnitAddCircle)) 1 := by
  intro x
  change d ((x+1 : ℝ) : UnitAddCircle) = d (x : UnitAddCircle)
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The degree-one optical chart of the positive first-coordinate factor. -/
def firstTransverseOpticalChart (d : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle))) (hpos : ∀ x, 0 < d x) :
    AxialOpticalChart (opticalJacobian (fun x : ℝ => d (x : UnitAddCircle)) (fun _ => 1)) :=
  axialOpticalChart _ _ hd contDiff_const (fun x => hpos x) (fun _ => zero_lt_one)
    (circleLift_periodic d) (fun _ => rfl)

/-- The original transverse conductivity. Its first entry is a product
of the first- and last-coordinate factors. -/
def productTransverseMatrix (d B F : UnitAddCircle → ℝ) (y : TransverseCell) :
    Matrix (Fin 2) (Fin 2) ℝ := !![d (y 0)*B (y 1), 0; 0, F (y 1)]

/-- The transformed principal part has constant optical factor in
the first entry and is layered only in the last coordinate. -/
def firstOpticalLayeredMatrix (d B F : UnitAddCircle → ℝ) : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ :=
  layeredTransverseMatrix (fun z => layeredOpticalStrength d*B z) 0 F

theorem firstOpticalTransverse_congruence (d B F : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle))) (hpos : ∀ x, 0 < d x)
    (y : TransversePhase) (i j : Fin 2) :
    let C := firstTransverseOpticalChart d hd hpos
    let η := firstOpticalForwardDisplacement C
    let D := transverseDisplacementMatrix η (transverseTorusProjection y)
    let G := productTransverseMatrix d B F (transverseTorusProjection y)
    (∑ p, ∑ q, D i p*G p q*D j q) =
      firstOpticalLayeredMatrix d B F (transverseTorusProjection (transverseDisplacementLift η y)) i j := by
  dsimp only
  rw [firstOpticalForwardDisplacement_matrix, firstOpticalForwardDisplacement_lift]
  let a (x : ℝ) := d (x : UnitAddCircle)
  let J := opticalJacobian a (fun _ => 1)
  have hbal : a (y 0)*(J (y 0))^2 = layeredOpticalStrength d := by
    exact opticalJacobian_balance a (fun _ => 1) (y 0) (hpos _) zero_lt_one
  have he : J (y 0)*(a (y 0)*B (y 1 : UnitAddCircle))*J (y 0) =
      layeredOpticalStrength d*B (y 1 : UnitAddCircle) := by
    rw [← hbal]
    ring
  fin_cases i <;> fin_cases j <;>
    simp [firstOpticalLayeredMatrix, layeredTransverseMatrix, productTransverseMatrix,
      transverseTorusProjection, Fin.sum_univ_two, ← he, a, J]

private theorem padded_congruence (a : ℝ) (D G H : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, (∑ p, ∑ r, D i p*G p r*D j r) = H i j) (i j : Fin 3) :
    (∑ p, ∑ r, paddedTransverseMatrix 1 D i p*paddedTransverseMatrix a G p r*
      paddedTransverseMatrix 1 D j r) = paddedTransverseMatrix a H i j := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]
      simp only [h1,h2,paddedTransverseMatrix_zero_succ,zero_mul,add_zero]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]
      rw [h1,h2]
      simpa only [paddedTransverseMatrix_succ_succ, Fin.sum_univ_two] using h i j

/-- In the weighted pencil, the arbitrary axial entry is pulled back
by composition. The inverse Jacobian multiplies the entire transformed
principal matrix and the mass. -/
theorem firstOptical_present_iff_weighted
    (d B F : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle))) (hpos : ∀ x, 0 < d x)
    (α : Cell → ℝ) :
    let C := firstTransverseOpticalChart d hd hpos
    let ζ := firstOpticalInverseDisplacement C
    let ρ := displacementJacobian (transverseProductDisplacement ζ)
    let a := firstOpticalTransport C α
    ∃ hρ : BoundedPotential ρ, ∀ (k : Phase) (E : ℝ),
      Present (stationaryField α (productTransverseMatrix d B F) 0) k E ↔
        PresentWithPotential (fun x i j => ρ x*stationaryField a (firstOpticalLayeredMatrix d B F) 0 x i j)
          (-(E : ℂ) • potentialOperator ρ hρ) k 0 := by
  let C := firstTransverseOpticalChart d hd hpos
  let η := firstOpticalForwardDisplacement C
  let ζ := firstOpticalInverseDisplacement C
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hχ := transverseProductDisplacement_smooth η (firstOpticalForwardDisplacement_smooth C)
  have hψ := transverseProductDisplacement_smooth ζ (firstOpticalInverseDisplacement_smooth C)
  have hl := transverseProductDisplacement_leftInverse η ζ (firstOpticalDisplacement_leftInverse C)
  have hr := transverseProductDisplacement_leftInverse ζ η (firstOpticalDisplacement_rightInverse C)
  let ρ := displacementJacobian ψ
  let a := firstOpticalTransport C α
  let A := stationaryField α (productTransverseMatrix d B F) 0
  let B' := stationaryField a (firstOpticalLayeredMatrix d B F) 0
  obtain ⟨hρ, hh⟩ := smooth_displacement_present_iff_weighted χ ψ hχ hψ hl hr A
    (fun x i j => ρ x*B' x i j) (by
      intro x i j
      have hback : displacementMap ψ (displacementMap χ x) = x := by
        obtain ⟨v,rfl⟩ := torusProjection_quotient.surjective x
        rw [← displacementLift_descends, ← displacementLift_descends, hl]
      have ha : a (displacementMap χ x) = α x := by
        change firstOpticalTransport C α (displacementMap χ x) = α x
        rw [firstOpticalTransport_eq_productPullback]
        exact congrArg α hback
      rw [← mul_assoc, inverse_displacement_jacobian hχ hψ hl, one_mul, transverseProductDisplacement_matrix]
      obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
      let Y : TransversePhase := fun l => y l.succ
      have hy : transversePoint (torusProjection y) = transverseTorusProjection Y := rfl
      have hxy : transversePoint (displacementMap χ (torusProjection y)) =
          transverseTorusProjection (transverseDisplacementLift η Y) := by
        rw [← displacementLift_descends]
        rfl
      change paddedTransverseMatrix (a (displacementMap χ (torusProjection y)))
        (firstOpticalLayeredMatrix d B F (transversePoint (displacementMap χ (torusProjection y)))) i j = _
      rw [ha,hxy]
      exact (padded_congruence _ _ _ _ (firstOpticalTransverse_congruence d B F hd hpos Y) i j).symm)
  exact ⟨hρ, fun k E => hh E k⟩

end PeriodicAcoustic.Class44

