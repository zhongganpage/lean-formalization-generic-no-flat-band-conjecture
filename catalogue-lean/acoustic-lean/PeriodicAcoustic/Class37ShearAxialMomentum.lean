import PeriodicAcoustic.Class37StrongTransverse

/-! A transverse-dependent axial translation commutes with every
axial momentum, including the higher derivatives used in Fourier tails. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class37

open Class43

private theorem displacementMap_shear_axial_translate {ψ : Cell → ℝ}
    (hp : TransverseFunction ψ) (x : Cell) (t : ℝ) :
    displacementMap (shearDisplacement ψ) (x+coordinateShift 0 t) =
      displacementMap (shearDisplacement ψ) x+coordinateShift 0 t := by
  have hψ : ψ (x+coordinateShift 0 t) = ψ x := by
    apply hp
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  have he : (fun i => shearDisplacement ψ i (x+coordinateShift 0 t)) =
      fun i => shearDisplacement ψ i x := by
    funext i
    by_cases hi : i = 0 <;> simp [shearDisplacement,hi,hψ]
  simp only [displacementMap,he]
  abel

/-- One axial momentum commutes with the physical shear for any complex
profile. This identity is specific to axial differentiation. -/
theorem scalarMomentum_zero_comp_shear (f : Cell → ℂ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ) :
    scalarMomentum 0 (f ∘ displacementMap (shearDisplacement ψ)) =
      (scalarMomentum 0 f) ∘ displacementMap (shearDisplacement ψ) := by
  funext x
  have he : (fun t : ℝ => f (displacementMap (shearDisplacement ψ) (x+coordinateShift 0 t))) =
      fun t => f (displacementMap (shearDisplacement ψ) x+coordinateShift 0 t) := by
    funext t
    rw [displacementMap_shear_axial_translate hp]
  simp only [scalarMomentum,coordinateDeriv,Function.comp_apply,he]

theorem iterate_scalarMomentum_zero_comp_shear (f : Cell → ℂ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (p : ℕ) :
    (scalarMomentum 0)^[p] (f ∘ displacementMap (shearDisplacement ψ)) =
      ((scalarMomentum 0)^[p] f) ∘ displacementMap (shearDisplacement ψ) := by
  induction p with
  | zero => rfl
  | succ p ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,scalarMomentum_zero_comp_shear _ hp]

/-- Pointwise bounds on the original axial derivatives are valid with
exactly the same constants after every smooth transverse shear. -/
theorem iterate_scalarMomentum_zero_shear_norm_le (f : Cell → ℂ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (p : ℕ) {A : ℝ}
    (hA : ∀ x, ‖((scalarMomentum 0)^[p] f) x‖ ≤ A) (x : Cell) :
    ‖((scalarMomentum 0)^[p] (f ∘ displacementMap (shearDisplacement ψ))) x‖ ≤ A := by
  rw [iterate_scalarMomentum_zero_comp_shear f hp p]
  exact hA _

end PeriodicAcoustic.Class37
