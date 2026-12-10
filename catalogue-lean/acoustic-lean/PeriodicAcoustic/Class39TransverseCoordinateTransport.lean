import PeriodicAcoustic.Class37TransverseCoordinateTransport

/-! A product chart changes only the transverse variables of the full
stationary tensor, including when its axial coefficient varies. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

open Class37 Class43

/-- The axial coefficient in the new transverse chart is its pullback
through the inverse product displacement. -/
def transverseTransportedAxialProfile (ζ : Fin 2 → TransverseCell → ℝ) (α : Cell → ℝ) : Cell → ℝ :=
  α ∘ displacementMap (transverseProductDisplacement ζ)

theorem transverseTransportedAxialProfile_continuous (ζ : Fin 2 → TransverseCell → ℝ)
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    {α : Cell → ℝ} (hα : Continuous α) :
    Continuous (transverseTransportedAxialProfile ζ α) :=
  hα.comp (transverseProductDisplacement_smooth ζ hζ).map_continuous

theorem transverseTransportedAxialProfile_smooth (ζ : Fin 2 → TransverseCell → ℝ)
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (transverseTransportedAxialProfile ζ α x : ℂ)) := by
  change ContDiff ℝ ∞ (fun y : Phase =>
    (α (displacementMap (transverseProductDisplacement ζ) (torusProjection y)) : ℂ))
  simp_rw [← displacementLift_descends]
  exact hα.comp (transverseProductDisplacement_smooth ζ hζ).lift

theorem transverseProductDisplacement_fixed_axial (ζ : Fin 2 → TransverseCell → ℝ) (x : Cell) :
    displacementMap (transverseProductDisplacement ζ) x 0 = x 0 := by
  change x 0 + ((0 : ℝ) : UnitAddCircle) = x 0
  rw [AddCircle.coe_zero,add_zero]

/-- Both composed physical translations are evaluated on the same
axial line, since the chart changes only the transverse coordinates. -/
theorem transverseProductDisplacement_axial_translate (ζ : Fin 2 → TransverseCell → ℝ)
    (x : Cell) (t : ℝ) :
    displacementMap (transverseProductDisplacement ζ) (x+coordinateShift 0 t) =
      displacementMap (transverseProductDisplacement ζ) x + coordinateShift 0 t := by
  have ht : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext j
    simp [transversePoint,coordinateShift]
  have he (i : Fin 3) :
      transverseProductDisplacement ζ i (x+coordinateShift 0 t) =
        transverseProductDisplacement ζ i x := by
    refine Fin.cases rfl (fun j => ?_) i
    change ζ j (transversePoint (x+coordinateShift 0 t)) = ζ j (transversePoint x)
    rw [ht]
  simp only [displacementMap,he]
  abel

theorem scalarMomentum_zero_comp_transverseProductDisplacement
    (ζ : Fin 2 → TransverseCell → ℝ) (f : Cell → ℂ) :
    scalarMomentum 0 (f ∘ displacementMap (transverseProductDisplacement ζ)) =
      (scalarMomentum 0 f) ∘ displacementMap (transverseProductDisplacement ζ) := by
  funext x
  simp only [scalarMomentum,coordinateDeriv,Function.comp_apply,
    transverseProductDisplacement_axial_translate]

/-- Every axial derivative is transported by composition, preserving the
given pointwise derivative bounds for the whole family. -/
theorem iterate_scalarMomentum_zero_comp_transverseProductDisplacement
    (ζ : Fin 2 → TransverseCell → ℝ) (f : Cell → ℂ) (p : ℕ) :
    (scalarMomentum 0)^[p] (f ∘ displacementMap (transverseProductDisplacement ζ)) =
      ((scalarMomentum 0)^[p] f) ∘ displacementMap (transverseProductDisplacement ζ) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      scalarMomentum_zero_comp_transverseProductDisplacement]

private theorem padded_congruence (a : ℝ) (D G H : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, (∑ p, ∑ r, D i p * G p r * D j r) = H i j) (i j : Fin 3) :
    (∑ p, ∑ r, paddedTransverseMatrix 1 D i p * paddedTransverseMatrix a G p r *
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

/-- The inverse Jacobian weights both coefficients and mass after the
chart. The arbitrary varying axial coefficient is transported by ordinary
composition, with no additional Jacobian beyond that common density. -/
theorem transverseProductDisplacement_present_iff_profile_weighted
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (α : Cell → ℝ) (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j) :
    let ρ := displacementJacobian (transverseProductDisplacement ζ)
    let a := transverseTransportedAxialProfile ζ α
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      Present (stationaryField α G 0) k E ↔
        PresentWithPotential (fun x i j => ρ x*stationaryField a (fun _ => C) 0 x i j)
          (-(E : ℂ) • potentialOperator ρ hρ) k 0 := by
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hχ := transverseProductDisplacement_smooth η hη
  have hψ := transverseProductDisplacement_smooth ζ hζ
  have hleft := transverseProductDisplacement_leftInverse η ζ hl
  have hright := transverseProductDisplacement_leftInverse ζ η hr
  let ρ := displacementJacobian ψ
  let a := transverseTransportedAxialProfile ζ α
  apply smooth_displacement_present_iff_weighted χ ψ hχ hψ hleft hright (stationaryField α G 0)
    (fun x i j => ρ x*stationaryField a (fun _ => C) 0 x i j)
  intro x i j
  have hback : displacementMap ψ (displacementMap χ x) = x := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,← displacementLift_descends,hleft]
  have ha : a (displacementMap χ x) = α x := congrArg α hback
  rw [← mul_assoc,inverse_displacement_jacobian hχ hψ hleft,one_mul,transverseProductDisplacement_matrix]
  change paddedTransverseMatrix (a (displacementMap χ x)) C i j =
    ∑ p, ∑ r, paddedTransverseMatrix 1 (transverseDisplacementMatrix η (transversePoint x)) i p *
      paddedTransverseMatrix (α x) (G (transversePoint x)) p r *
      paddedTransverseMatrix 1 (transverseDisplacementMatrix η (transversePoint x)) j r
  rw [ha]
  exact (padded_congruence (α x) _ _ _ (hG (transversePoint x)) i j).symm

end PeriodicAcoustic.Class39
