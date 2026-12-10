import PeriodicAcoustic.CoordinateScalarConductivity
import PeriodicAcoustic.VariableScalarConductivity

/-! Weak transport to a scalar multiple of an axially invariant oblique
reference, with the physical inverse Jacobian as the mass. -/

noncomputable section

open Set
open scoped ContDiff

namespace PeriodicAcoustic

/-- All-energy omission after a smooth periodic change of coordinates to a
positive scalar multiple of an invariant oblique reference tensor. -/
theorem obliqueMetric_scalar_in_smooth_coordinates_omitted_in_open (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (B : Field) (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hsym : ∀ x i j, B x i j = B x j i) (d : Phase) (hn : d 0 = 1) (hinv : AxiallyInvariant B)
    (hcol : ∀ x i, i ≠ 0 → ∑ j, d j * B x i j = 0) (a : ℝ) (ha : 0 < a) (hell : RealElliptic B a)
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (A : Field) (htransform : ∀ x i j,
      displacementJacobian χ x * (B (displacementMap χ x) i j * f (displacementMap χ x)^2) =
        ∑ p, ∑ r, displacementMatrix χ x i p * A x p r * displacementMatrix χ x j r)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) : ∃ k ∈ U, ¬ Present A k E := by
  let C : Field := fun x i j => B x i j * f x ^ 2
  obtain ⟨hρ, htransport⟩ := smooth_displacement_present_iff_weighted χ ψ hχ hψ hl hr A C htransform
  obtain ⟨k, hk, homit⟩ := obliqueMetric_scalarSmooth_omitted_in_open B hB hsym d hn hinv hcol
    a ha hell f hf hpos (-(E : ℂ) • potentialOperator (displacementJacobian ψ) hρ) 0 U ho hne
  exact ⟨k, hk, fun hp => homit ((htransport E k).mp hp)⟩

end PeriodicAcoustic
