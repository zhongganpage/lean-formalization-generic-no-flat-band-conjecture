import PeriodicAcoustic.Class44ProductFourierExample
import PeriodicAcoustic.Class44AllEnergyNoFlat

/-! All-energy omission for the literal two-cosine Class 44 example. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class41 Class43

/-- The explicit finite-Fourier two-transverse-factor example has
all-energy omission at all sufficiently large winding labels. -/
theorem eventually_productExampleField_noFlatOn_univ :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, NoFlatOn (productExampleField N) univ := by
  let a₀ := layeredExampleReferenceAxial_periodic.lift
  have hLift (t : ℝ) : a₀ (t : UnitAddCircle) = layeredExampleReferenceAxial t :=
    layeredExampleReferenceAxial_periodic.lift_coe t
  have hA₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)) := by
    simp_rw [hLift]
    exact layeredExampleReferenceAxial_smooth
  have hA₀p (x : UnitAddCircle) : 0 < a₀ x := by
    obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico x
    rw [hLift]
    exact layeredExampleReferenceAxial_pos t
  have hAEq (x : Cell) : axialProfile layeredExampleReferenceAxial x = a₀ (x 0) := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [axialProfile_lift _ layeredExampleReferenceAxial_periodic]
    exact (hLift (y 0)).symm
  have hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      (13/6 : ℝ) ≤ a₀ (x 0) * layeredExampleReferenceLayer (x 2) +
        layeredExampleFastProfile (fastCirclePoint x (N • x 1)) :=
    Eventually.of_forall fun N x => by
      rw [← hAEq, ← layeredExampleAxialProfile_eq_winding]
      exact layeredExampleAxialProfile_floor N x
  obtain ⟨N₀,hN₀⟩ := eventually_class44_cartesian_noFlatOn_univ
    productExampleTransverseProfile productExampleTransverseProfile (fun _ => 1)
    a₀ layeredExampleReferenceLayer productExampleTransverseProfile_smooth
    productExampleTransverseProfile_smooth contDiff_const hA₀ layeredExampleReferenceLayer_smooth
    productExampleTransverseProfile_pos productExampleTransverseProfile_pos (fun _ => zero_lt_one)
    hA₀p layeredExampleReferenceLayer_pos layeredExampleFastProfile layeredExampleFastProfile_smooth
    layeredExampleFastProfile_fastMean (by norm_num) hFloor
  refine ⟨N₀,fun N hN => ?_⟩
  have hE : productTransverseWindingField productExampleTransverseProfile
      productExampleTransverseProfile (fun _ => 1) a₀ layeredExampleReferenceLayer
      layeredExampleFastProfile N 0 = productExampleField N := by
    rw [productExampleField_eq_stationaryField]
    unfold productTransverseWindingField
    congr 1
    funext x
    simp only [hAEq, Pi.zero_apply, add_zero]
  exact hE ▸ hN₀ N hN


end PeriodicAcoustic.Class44

