import PeriodicAcoustic.Class63StrongInverseLimit

/-! The return-gain bound survives the strong limit of the finite
inverse. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem norm_returnGain_le_of_strong_sections
    (l : Filter ι) [l.NeBot]
    (M : X ≃L[ℂ] X) (F : ι → X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y)
    (K G : ℝ) (hG : 0 ≤ G)
    (hM : ∀ u, Tendsto (fun j => F j u) l (𝓝 (M u)))
    (hInv : ∀ j, ‖(F j).symm.toContinuousLinearMap‖ ≤ K)
    (hGain : ∀ j, ‖R.comp ((F j).symm.toContinuousLinearMap.comp L)‖ ≤ G) :
    ‖R.comp (M.symm.toContinuousLinearMap.comp L)‖ ≤ G := by
  apply ContinuousLinearMap.opNorm_le_bound _ hG
  intro u
  have hX : Tendsto (fun j => (F j).symm (L u)) l (𝓝 (M.symm (L u))) :=
    tendsto_finiteSection_inverses l M F K hM hInv (L u)
  have hY : Tendsto (fun j => R ((F j).symm (L u))) l (𝓝 (R (M.symm (L u)))) :=
    R.continuous.continuousAt.tendsto.comp hX
  refine le_of_tendsto hY.norm (Eventually.of_forall fun j => ?_)
  exact ((R.comp ((F j).symm.toContinuousLinearMap.comp L)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (hGain j) (norm_nonneg _))

end PeriodicAcoustic.Class63
