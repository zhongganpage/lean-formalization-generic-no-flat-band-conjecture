import PeriodicAcoustic.ComplexPhysicalPersistence
import PeriodicAcoustic.ReflectedBoundaryPencil
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Attachment point of the full-cell reflection argument to the actual
complex fibre. The hypotheses isolate the analytic boundary model
that is required at the fixed energy. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic

variable {S H V : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- The reflection boundary argument excludes the fixed energy if the
cylinder realization, a one-face Poisson lift, Cauchy uniqueness, and
the finite nonpositive index bound have been established for that energy. -/
theorem not_flat_of_reflection_boundary_model (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic A a) (E : ℝ) (j : Fin 3)
    (D : ReflectedBoundaryTraces (S := S) (H := H)) [D.obstruction.HasOrthogonalProjection]
    (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ v, D.leftValue (P v) = (v : H)) (hr : ∀ v, D.rightValue (P v) = 0)
    (hGreen : D.GreenIdentity)
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0)
    (Q : D.obstructionᗮ →ₗ[ℂ] V)
    (hQ : ∀ v ≠ 0, Q v = 0 → 0 < (inner ℂ v (D.compressedTrace D.leftFlux P v)).re)
    (hRealize : ∀ k : ℂ, ComplexPresent A hA E (Pi.single j k) →
      ∃ u : S, u ≠ 0 ∧ D.rightValue u = Complex.exp (Complex.I*k) • D.leftValue u ∧
        D.matchingFlux (Complex.exp (Complex.I*k)) u = 0) :
    ¬ Flat A E := by
  obtain ⟨z,hz,_,homit⟩ := D.exists_omitting_matching_multiplier P hl hr hGreen hCauchy Q hQ
  let k := Complex.I⁻¹ * Complex.log z
  have hzeta : Complex.exp (Complex.I*k) = z := by
    rw [show Complex.I*k = Complex.log z from by
      change Complex.I * (Complex.I⁻¹ * Complex.log z) = Complex.log z
      rw [← mul_assoc,mul_inv_cancel₀ Complex.I_ne_zero,one_mul],Complex.exp_log hz]
  intro hflat
  obtain ⟨u,hu,hv,hf⟩ := hRealize k
    ((flat_iff_complex_persistence A hA a ha hEll E).mp hflat _)
  rw [hzeta] at hv hf
  exact hu (homit u hv hf)

end PeriodicAcoustic
