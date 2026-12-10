import PeriodicAcoustic.Class63SchurAcrossDomains

/-! The physical disk supplies a norm bound on the boundary forcing.
The strong Fourier chart only needs that bound on the forced vector. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class63

attribute [local instance] circleHaarMeasureSpace

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem strongCentered_solution_zero_of_forcing_bound
    (M : X ≃L[ℂ] Z) (L : Y →L[ℂ] Z) (R : X →L[ℂ] Y)
    (hGain : ‖R.comp (M.symm.toContinuousLinearMap.comp L)‖ < (2:ℝ))
    {x : X} {f : Y} (hEq : M x = L f) (hF : ‖f‖ ≤ (1/2:ℝ)*‖R x‖) : x = 0 := by
  let G := R.comp (M.symm.toContinuousLinearMap.comp L)
  have hx : x = M.symm (L f) := by rw [← hEq,M.symm_apply_apply]
  have hR : R x = G f := congrArg R hx
  have h : ‖R x‖ ≤ (‖G‖*(1/2:ℝ))*‖R x‖ := by
    rw [hR,mul_assoc]
    exact (G.le_opNorm f).trans (mul_le_mul_of_nonneg_left (hR ▸ hF) (norm_nonneg G))
  have hSmall : ‖G‖*(1/2:ℝ) < 1 := by
    change ‖G‖ < (2:ℝ) at hGain
    linarith only [hGain]
  have hzero : R x = 0 := norm_eq_zero.mp (by nlinarith only [h,hSmall,norm_nonneg (R x)])
  have hfNorm : ‖f‖ ≤ 0 := by simpa only [hzero,norm_zero,mul_zero] using hF
  have hf : f = 0 := norm_eq_zero.mp (le_antisymm hfNorm (norm_nonneg f))
  rw [hf,map_zero,map_zero] at hx
  exact hx

/-- It is sufficient to transfer the actual physical disk's bound on
each kernel forcing into the strong transverse chart. -/
theorem noFlatOn_middle_of_strong_forced_gain
    (M : Fin 7 → ℝ → X ≃L[ℂ] Z) (L : Fin 7 → Y →L[ℂ] Z) (R : Fin 7 → X →L[ℂ] Y)
    (hGain : ∀ i e, e ∈ Set.Icc ((windowRow i).lower:ℝ) ((windowRow i).upper:ℝ) →
      ‖(R i).comp ((M i e).symm.toContinuousLinearMap.comp (L i))‖ < (2:ℝ))
    (hReduce : ∀ i e u, Class56.normalizedPencil e (windowRow i).transversePhase u = 0 → u ≠ 0 →
      ∃ (x : X) (f : Y), x ≠ 0 ∧ M i e x = L i f ∧ ‖f‖ ≤ (1/2:ℝ)*‖R i x‖) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_normalizedPencil_injective
  intro i e he
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra hne
  obtain ⟨x,f,hx,hEq,hF⟩ := hReduce i e u hu hne
  exact hx (strongCentered_solution_zero_of_forcing_bound (M i e) (L i) (R i) (hGain i e he) hEq hF)

end PeriodicAcoustic.Class63
