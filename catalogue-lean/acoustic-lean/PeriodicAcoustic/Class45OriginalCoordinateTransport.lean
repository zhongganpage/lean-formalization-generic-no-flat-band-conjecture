import PeriodicAcoustic.Class45PreliminaryTiltShear
import PeriodicAcoustic.Class45TiltedChannel
import PeriodicAcoustic.Class45WindingCharacters
import PeriodicAcoustic.Class39TransverseCoordinateTransport
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Exact unit-mass weak-fibre transfer through the preliminary
triangular shear of Class 45. -/

noncomputable section

open Function Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class39 Class43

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
      simpa only [paddedTransverseMatrix_succ_succ,Fin.sum_univ_two] using h i j

private theorem potentialOperator_eq_one
    {ρ : Cell → ℝ} (hρ : BoundedPotential ρ) (h : ∀ x, ρ x = 1) :
    potentialOperator ρ hρ = (1 : CellL2 →L[ℂ] CellL2) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [potentialOperator_ae ρ hρ u] with x hx
  change potentialOperator ρ hρ u x = u x
  simpa only [h, Complex.ofReal_one, one_mul] using hx

private theorem inverse_map_of_inverse_lift {η ζ : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift ζ) (displacementLift η)) :
    Function.LeftInverse (displacementMap ζ) (displacementMap η) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends, ← displacementLift_descends, h]

/-- In a volume-one marked transverse chart, the physical real weak
fibre has exactly the same energy and phase after transport. The axial
coefficient in the source is the pullback of the target coefficient. -/
theorem transverseProductDisplacement_present_iff_volumeOne
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hleft : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hright : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hdet : ∀ y, Matrix.det (transverseDisplacementMatrix η y) = 1)
    (G H : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η (transverseTorusProjection y) i p *
      G (transverseTorusProjection y) p r * transverseDisplacementMatrix η (transverseTorusProjection y) j r) =
      H (transverseTorusProjection (transverseDisplacementLift η y)) i j)
    (α : Cell → ℝ) (k : Phase) (E : ℝ) :
    Present (stationaryField (α ∘ displacementMap (transverseProductDisplacement η)) G 0) k E ↔
      Present (stationaryField α H 0) k E := by
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  let S := stationaryField (α ∘ displacementMap χ) G 0
  let T := stationaryField α H 0
  have hχ := transverseProductDisplacement_smooth η hη
  have hψ := transverseProductDisplacement_smooth ζ hζ
  have hl := transverseProductDisplacement_leftInverse η ζ hleft
  have hr := transverseProductDisplacement_leftInverse ζ η hright
  have hJac (x : Cell) : displacementJacobian χ x = 1 := by
    change displacementJacobian (transverseProductDisplacement η) x = 1
    rw [transverseProductDisplacement_jacobian, hdet, abs_one]
  have hInvJac (x : Cell) : displacementJacobian ψ x = 1 := by
    have h := inverse_displacement_jacobian hψ hχ hr x
    rw [hJac, mul_one] at h
    exact h
  obtain ⟨hρ, hTransport⟩ := smooth_displacement_present_iff_weighted χ ψ hχ hψ hl hr S T (by
    intro x i j
    rw [hJac, one_mul, transverseProductDisplacement_matrix]
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    let z : TransversePhase := fun l => y l.succ
    have hx : transversePoint (torusProjection y) = transverseTorusProjection z := rfl
    have hy : transversePoint (displacementMap χ (torusProjection y)) =
        transverseTorusProjection (transverseDisplacementLift η z) := by
      rw [← displacementLift_descends]
      rfl
    change paddedTransverseMatrix (α (displacementMap χ (torusProjection y)))
      (H (transversePoint (displacementMap χ (torusProjection y)))) i j = _
    rw [hy]
    change _ = ∑ p, ∑ r,
      paddedTransverseMatrix 1 (transverseDisplacementMatrix η (transversePoint (torusProjection y))) i p *
      paddedTransverseMatrix (α (displacementMap χ (torusProjection y))) (G (transversePoint (torusProjection y))) p r *
      paddedTransverseMatrix 1 (transverseDisplacementMatrix η (transversePoint (torusProjection y))) j r
    rw [hx]
    exact (padded_congruence _ _ _ _ (hG z) i j).symm)
  have h := hTransport E k
  rw [potentialOperator_eq_one hρ hInvJac] at h
  have hShift := presentWithPotential_shift_iff T 0 k E (-E)
  rw [zero_add, Complex.ofReal_neg, add_neg_cancel, presentWithPotential_zero] at hShift
  exact h.trans hShift

/-- The original mixed block, with the axial profile specified in the
source's sheared coordinates. -/
def originalMixedLayeredField (η : Fin 2 → TransverseCell → ℝ)
    (D J F : UnitAddCircle → ℝ) (α : Cell → ℝ) : Field :=
  stationaryField (α ∘ displacementMap (transverseProductDisplacement η))
    (layeredTransverseMatrix D J F) 0

/-- The same pair of marked inverse charts preserves the axial and last
coordinates and transfers real fibre presence for every axial profile.
The omission statements have exactly the same sets of energies. -/
theorem exists_preliminaryTilt_present_iff
    (D J F : UnitAddCircle → ℝ)
    (hJ : ContDiff ℝ ∞ (fun z : ℝ => J (z : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) :
    let c := layeredMeanSlope J F
    let B := layeredPerpendicularConductivity D J F
    ∃ (η ζ : Fin 2 → TransverseCell → ℝ),
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) ∧
      Function.LeftInverse (displacementMap (transverseProductDisplacement ζ))
        (displacementMap (transverseProductDisplacement η)) ∧
      Function.RightInverse (displacementMap (transverseProductDisplacement ζ))
        (displacementMap (transverseProductDisplacement η)) ∧
      (∀ x, displacementMap (transverseProductDisplacement η) x 0 = x 0 ∧
        displacementMap (transverseProductDisplacement η) x 2 = x 2) ∧
      (∀ α k E, Present (originalMixedLayeredField η D J F α) k E ↔
        Present (tiltedLayeredField α B F c) k E) ∧
      (∀ α (I : Set ℝ), NoFlatOn (originalMixedLayeredField η D J F α) I ↔
        NoFlatOn (tiltedLayeredField α B F c) I) := by
  dsimp only
  obtain ⟨η,ζ,hη,hζ,hl,hr,hLast,hDet,hG⟩ := exists_preliminaryTiltShear D J F hJ hF hFpos
  have hPresent (α : Cell → ℝ) (k : Phase) (E : ℝ) :
      Present (originalMixedLayeredField η D J F α) k E ↔ Present
        (tiltedLayeredField α (layeredPerpendicularConductivity D J F) F (layeredMeanSlope J F)) k E :=
    transverseProductDisplacement_present_iff_volumeOne η ζ hη hζ hl hr hDet _ _ hG α k E
  refine ⟨η,ζ,hη,hζ, inverse_map_of_inverse_lift (transverseProductDisplacement_leftInverse η ζ hl),
    inverse_map_of_inverse_lift (transverseProductDisplacement_leftInverse ζ η hr), ?_, hPresent, ?_⟩
  · intro x
    refine ⟨transverseProductDisplacement_fixed_axial η x, ?_⟩
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends]
    exact congrArg (fun t : ℝ => (t : UnitAddCircle)) (hLast (fun i => y i.succ))
  · intro α I
    unfold NoFlatOn
    exact forall_congr' (fun E => imp_congr_right fun _ =>
      exists_congr (fun k => not_congr (hPresent α k E)))

/-- The source winding with the slow separated reference, compensating
first fast label, independent last fast label, and an axial error. -/
def tiltedCompensatedAxialProfile (a₀ : UnitAddCircle → ℝ) (a₁ : TransverseCell → ℝ)
    (β : TransverseFastCell → ℝ) (N M : ℕ) (k : ℤ) (p : Cell → ℝ) (x : Cell) : ℝ :=
  a₀ (x 0)*a₁ ![x 2,M • x 2] + β (compensatedFastPoint N M k x) + p x

/-- In the original variables only the first transverse coordinate is
replaced by the sheared coordinate X in the sampled profile. -/
theorem tiltedCompensatedAxialProfile_pullback
    (η : Fin 2 → TransverseCell → ℝ)
    (hLast : ∀ x, displacementMap (transverseProductDisplacement η) x 2 = x 2)
    (a₀ : UnitAddCircle → ℝ) (a₁ : TransverseCell → ℝ) (β : TransverseFastCell → ℝ)
    (N M : ℕ) (k : ℤ) (p : Cell → ℝ) (x : Cell) :
    let T := displacementMap (transverseProductDisplacement η)
    let X := T x 1
    tiltedCompensatedAxialProfile a₀ a₁ β N M k p (T x) =
      a₀ (x 0)*a₁ ![x 2,M • x 2] +
        β (transverseFastPoint ![x 0,X,x 2] ![N • X+k • x 2,M • x 2]) + p (T x) := by
  dsimp only
  have h₀ := transverseProductDisplacement_fixed_axial η x
  have h₂ := hLast x
  have hPoint : displacementMap (transverseProductDisplacement η) x =
      ![x 0, displacementMap (transverseProductDisplacement η) x 1, x 2] := by
    funext j
    fin_cases j
    · exact h₀
    · rfl
    · exact h₂
  unfold tiltedCompensatedAxialProfile compensatedFastPoint
  rw [h₀,h₂]
  exact congrArg (fun z => a₀ (x 0)*a₁ ![x 2,M • x 2] +
    β (transverseFastPoint z ![N • displacementMap (transverseProductDisplacement η) x 1+k • x 2,
      M • x 2]) + p (displacementMap (transverseProductDisplacement η) x)) hPoint

end PeriodicAcoustic.Class45

