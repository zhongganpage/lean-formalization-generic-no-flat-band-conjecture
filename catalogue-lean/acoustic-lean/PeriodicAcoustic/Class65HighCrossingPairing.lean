import PeriodicAcoustic.Class65CrossingEntry

/-! Exact Class 65 high crossing pairing on horizontal ℓ² fibers. The
kernel equations supply the free residuals without a domain assumption
on the ambient unbounded diagonal. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class65

open Class49.AnalyticStrip

set_option maxHeartbeats 500000 in
/-- The exact two-fiber commutator pairing obtained directly from the two
horizontal equations with their axial force residuals. -/
theorem horizontal_freeDifference_pairing (β e : ℝ) (r : ℤ) (x : ℂ)
    (U V F G : Horizontal)
    (hU : RowEquation β e (r-1) U (-F)) (hV : RowEquation β e r V (-G)) :
    ⟪(((2*(r : ℝ)-1 : ℝ) : ℂ)*x) • U,V⟫_ℂ =
      ⟪x • F,V⟫_ℂ-⟪x • U,G⟫_ℂ := by
  have hL := lp.hasSum_inner (𝕜 := ℂ) ((((2*(r : ℝ)-1 : ℝ) : ℂ)*x) • U) V
  have hR := (lp.hasSum_inner (𝕜 := ℂ) (x • F) V).sub (lp.hasSum_inner (𝕜 := ℂ) (x • U) G)
  apply hL.unique
  apply hR.congr_fun
  intro m
  have hUm : (horizontalSymbol β e (r-1) m : ℂ)*U m = -F m := hU m
  have hVm : (horizontalSymbol β e r m : ℂ)*V m = -G m := hV m
  have hUc := congrArg (starRingEnd ℂ) hUm
  simp only [map_mul, map_neg, Complex.conj_ofReal] at hUc
  rw [← DetuningRegime.horizontalSymbol_verticalDifference β e r m]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
    map_mul, Complex.ofReal_sub, map_sub, Complex.conj_ofReal]
  linear_combination (conj x*conj (U m))*hVm-(conj x*V m)*hUc

namespace DetuningRegime

/-- The physical high crossing has the exact oriented pairing of the
Class 65 certificate's commutator, evaluated on an actual kernel. -/
theorem highCrossing_pairing_eq_kernelForce (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) :
    let f := formGraphValue 0 u
    let x := GaussianRat.toComplex (p.crossingEntry r)
    let U := horizontalFourierRow f (n-2) (r-1)
    let V := horizontalFourierRow f n r
    let F := p.horizontalForce f (n-2) (r-1)
    let G := p.horizontalForce f n r
    ⟪(Complex.I*((p.removedCrossing : ℝ) : ℂ)) • U,V⟫_ℂ =
      ⟪x • F,V⟫_ℂ-⟪x • U,G⟫_ℂ := by
  dsimp only
  have h := horizontal_freeDifference_pairing β e r (GaussianRat.toComplex (p.crossingEntry r))
    _ _ _ _ (p.horizontalRowEquation_of_kernel β e u hu (n-2) (r-1))
    (p.horizontalRowEquation_of_kernel β e u hu n r)
  have hscalar := p.crossingEntry_freeDifference β e r 0
  rw [horizontalSymbol_verticalDifference] at hscalar
  rw [hscalar] at h
  exact h

end DetuningRegime
end PeriodicAcoustic.Class65
