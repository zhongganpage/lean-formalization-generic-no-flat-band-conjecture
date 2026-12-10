import PeriodicAcoustic.Class47SchurPhysicalOmission
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The simple transverse pivot omits the energy near the crossing when
there is no complementary mean-zero kernel direction in the reduction. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

/-- With no mean-zero direction, a simple transverse crossing gives
omission at every sufficiently close noncentral transverse phase where
the local Schur chart is valid. -/
theorem eventually_not_present_of_simpleSchurPivot
    {ι : Type*} [IsEmpty ι] [Fintype ι] [DecidableEq ι]
    (A : Field) (hA : BoundedField A) (E : ℝ) (k : ℝ → Phase)
    (S : ℝ → Matrix (Option ι) (Option ι) ℂ)
    (hEquiv : ∀ᶠ t : ℝ in 𝓝 0,
      Nonempty ((formPencil A hA E (k t)).ker ≃ₗ[ℂ] (S t).mulVecLin.ker))
    {d : ℂ} (hPivot : HasDerivAt (fun t => S t none none) d 0) (hd : d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ¬ Present A (k t) E := by
  let : Unique (Option ι) := ⟨⟨none⟩,fun x => by
    cases x with
    | none => rfl
    | some i => exact isEmptyElim i⟩
  have hNe : ∀ᶠ t : ℝ in 𝓝[≠] 0, S t none none ≠ 0 := hPivot.eventually_ne hd
  filter_upwards [hNe,hEquiv.filter_mono nhdsWithin_le_nhds] with t ht ⟨eqv⟩
  intro h
  have he := (present_iff_schur_det_eq_zero_of_kernelEquiv A hA E (k t) (S t) eqv).1 h
  rw [Matrix.det_unique] at he
  exact ht he

end PeriodicAcoustic.Class47
