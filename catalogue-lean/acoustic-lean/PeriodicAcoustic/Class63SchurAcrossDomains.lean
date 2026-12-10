import PeriodicAcoustic.Class63TailDiskGain

/-! The disk criterion also applies to a centered operator whose
strong domain carries a separate graph norm. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class63

attribute [local instance] circleHaarMeasureSpace

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem schur_injective_across_domains_of_disk_gain
    (M : X ≃L[ℂ] Z) (L : Y →L[ℂ] Z) (R : X →L[ℂ] Y) (D : Y →L[ℂ] Y)
    (hDisk : ‖D‖ ≤ (1/2:ℝ))
    (hGain : ‖R.comp (M.symm.toContinuousLinearMap.comp L)‖ < (2:ℝ)) :
    Function.Injective (M.toContinuousLinearMap-L.comp (D.comp R)) := by
  let J := ContinuousLinearEquiv.refl ℂ X
  let A := M.symm.toContinuousLinearMap.comp L
  have hSmall : ‖R.comp (J.symm.toContinuousLinearMap.comp A)‖ < (2:ℝ) := by
    have hA : J.symm.toContinuousLinearMap.comp A = A := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hA]
    exact hGain
  have hInjective := schur_injective_of_disk_gain J A R D hDisk hSmall
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply (injective_iff_map_eq_zero _).mp hInjective x
  have hx' := congrArg M.symm hx
  change M.symm (M x-L (D (R x))) = M.symm 0 at hx'
  rw [map_sub,M.symm_apply_apply,map_zero] at hx'
  exact hx'

/-- A strong centered-core inverse and the literal tail disk rule out
the middle-window kernel via the physical graph-to-domain reduction. -/
theorem noFlatOn_middle_of_domain_disk_gain
    (M : Fin 7 → ℝ → X ≃L[ℂ] Z) (L : Fin 7 → Y →L[ℂ] Z)
    (R : Fin 7 → X →L[ℂ] Y) (D : Fin 7 → ℝ → Y →L[ℂ] Y)
    (hDisk : ∀ i e, e ∈ Set.Icc ((windowRow i).lower:ℝ) ((windowRow i).upper:ℝ) →
      ‖D i e‖ ≤ (1/2:ℝ))
    (hGain : ∀ i e, e ∈ Set.Icc ((windowRow i).lower:ℝ) ((windowRow i).upper:ℝ) →
      ‖(R i).comp ((M i e).symm.toContinuousLinearMap.comp (L i))‖ < (2:ℝ))
    (hSchur : ∀ i e u, Class56.normalizedPencil e (windowRow i).transversePhase u = 0 → u ≠ 0 →
      ∃ x : X, x ≠ 0 ∧ ((M i e).toContinuousLinearMap-(L i).comp ((D i e).comp (R i))) x = 0) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_normalizedPencil_injective
  intro i e he
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra hne
  obtain ⟨x,hx,hZero⟩ := hSchur i e u hu hne
  exact hx ((injective_iff_map_eq_zero _).mp
    (schur_injective_across_domains_of_disk_gain (M i e) (L i) (R i) (D i e) (hDisk i e he) (hGain i e he))
    x hZero)

end PeriodicAcoustic.Class63
