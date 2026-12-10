import PeriodicAcoustic.Class39OpticalC1Input
import PeriodicAcoustic.Class39ConstantTransverseNoFlat

/-! The fixed constant-transverse result with the source's (C^1)
condition on each lifted transverse Fourier mode. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Uniform convergence of each transverse Fourier mode of the profile
difference and of its usual axial derivative implies eventual simultaneous
exclusion of every flat energy. -/
theorem eventually_noFlatOn_univ_of_transverse_modes_C1
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (hC1 : ∀ q : TransverseIndex,
      TendstoUniformly (fun i (t : ℝ) => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) 0 l ∧
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) s) 0 l) :
    ∀ᶠ i in l, NoFlatOn (stationaryField (α i) (fun _ => C) 0) univ := by
  let β (i : ι) := α i-axialProfile a₀
  have hp : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub hp
  apply eventually_noFlatOn_univ_of_uniform_transverse_modes l C hCsym hc₀ hC a₀ ha₀ hper hpos
    α hα ha hB hFloor hBudget
  · intro q
    exact (tendstoUniformly_optical_circle_iff_real_lift l
      (fun i s => opticalTransverseSliceCoeff (β i) s q)).mpr (hC1 q).1
  · intro q
    exact (tendstoUniformly_opticalTransverseSlice_derivative_iff l β hβ q).mpr (hC1 q).2

end PeriodicAcoustic.Class39

