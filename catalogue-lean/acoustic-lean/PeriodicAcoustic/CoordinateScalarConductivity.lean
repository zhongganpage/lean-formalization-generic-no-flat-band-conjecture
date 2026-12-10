import PeriodicAcoustic.DisplacementDifferential
import PeriodicAcoustic.JacobianChartBounds

/-! Smooth equivariant coordinate reduction of a periodic conductivity to a
positive scalar times a constant tensor, with the physical Jacobian density. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem inverse_displacement_map {χ ψ : Fin 3 → Cell → ℝ}
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) :
    Function.LeftInverse (displacementMap ψ) (displacementMap χ) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends, ← displacementLift_descends, hl]

private theorem inverse_displacement_shift {χ ψ : Fin 3 → Cell → ℝ}
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) (i : Fin 3) :
    ψ i (displacementMap χ x) = -χ i x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have h := congrFun (hl y) i
  change y i + χ i (torusProjection y) + ψ i (torusProjection (displacementLift χ y)) = y i at h
  linarith

private theorem bounded_displacement_map {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ)) :
    BoundedChartMap (displacementMap χ) := by
  have hpos (x : Cell) : 0 < displacementJacobian χ x := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro hz
    change 0 = displacementJacobian χ x at hz
    have he := inverse_displacement_jacobian hχ hψ hl x
    rw [← hz,zero_mul] at he
    exact zero_ne_one he
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hχ.jacobian_continuous.continuousOn
  exact BoundedChartMap.of_integral_substitution _ hχ.map_continuous.measurable _
    (hχ.jacobian_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ (hpos x) (Eventually.of_forall fun y => hx (mem_univ y))
    (hχ.integral_substitution ⟨hl.injective,hr.surjective⟩)

/-- A smooth pair of inverse lifts transports the original weak fibre to
the target operator with mass equal to the absolute inverse Jacobian. All
Sobolev maps, Jacobian substitutions, and bounded multipliers are derived. -/
theorem smooth_displacement_present_iff_weighted (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ)) (A C : Field)
    (htransform : ∀ x i j, displacementJacobian χ x * C (displacementMap χ x) i j =
      ∑ p, ∑ r, displacementMatrix χ x i p * A x p r * displacementMatrix χ x j r) :
    ∃ hρ : BoundedPotential (displacementJacobian ψ), ∀ E k,
      Present A k E ↔ PresentWithPotential C (-(E : ℂ) • potentialOperator (displacementJacobian ψ) hρ) k 0 := by
  have change : ConductivityChange (displacementMap χ) (displacementMatrix χ) A C
      (displacementJacobian χ) (displacementJacobian ψ) :=
    ⟨hχ.integral_substitution ⟨hl.injective,hr.surjective⟩,
      Eventually.of_forall (inverse_displacement_jacobian hχ hψ hl),Eventually.of_forall htransform⟩
  let hρ := continuous_boundedPotential hψ.jacobian_continuous
  refine ⟨hρ, fun E k => ?_⟩
  obtain ⟨P⟩ := exists_fibreCoordinatePullback_of_bounded_displacements k χ ψ hχ.complex_coord hψ.complex_coord
    (displacementMatrix χ) (displacementMatrix ψ) (continuous_boundedField hχ.matrix_continuous)
    (continuous_boundedField hψ.matrix_continuous) hχ.matrix_complex hψ.matrix_complex
    (bounded_displacement_map hχ hψ hl hr) (bounded_displacement_map hψ hχ hr hl)
    (inverse_displacement_map hl) (inverse_displacement_map hr) (inverse_displacement_shift hl)
  exact change.present_iff_weighted P hρ E

/-- Class 04 in the identity lattice marking. If a smooth equivariant
diffeomorphism sends the principal tensor to f²B, every energy is omitted
in every nonempty open set of real phases. -/
theorem scalar_in_smooth_coordinates_omitted_in_open (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a)
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (A : Field) (htransform : ∀ x i j,
      displacementJacobian χ x * (B i j * f (displacementMap χ x)^2) =
        ∑ p, ∑ r, displacementMatrix χ x i p * A x p r * displacementMatrix χ x j r)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) : ∃ k ∈ U, ¬ Present A k E := by
  let C : Field := fun x i j => B i j * f x ^ 2
  obtain ⟨hρ, ht⟩ := smooth_displacement_present_iff_weighted χ ψ hχ hψ hl hr A C htransform
  have hF : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hc : Continuous f := torusProjection_quotient.continuous_iff.mpr hf.continuous
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hc.continuousOn
  let p := smoothScalarApproximation B f hF (fourierIndex_summable_real_norm_inv_pow 4 (by decide))
  have hC : BoundedField C := continuous_boundedField fun i j => continuous_const.mul (hc.pow 2)
  obtain ⟨k,hk,hn⟩ := p.perturbed_omitted_in_open hB (f x) (hpos x)
    (Eventually.of_forall fun y => hx (mem_univ y)) C hC (fun _ _ _ => rfl) a ha hell
    (-(E : ℂ) • potentialOperator (displacementJacobian ψ) hρ) 0 U ho hne
  exact ⟨k,hk,fun hp => hn ((ht E k).mp hp)⟩

end PeriodicAcoustic
