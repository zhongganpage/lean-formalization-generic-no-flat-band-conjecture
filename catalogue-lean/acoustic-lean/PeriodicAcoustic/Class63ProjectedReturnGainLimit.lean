import PeriodicAcoustic.Class63ProjectionSectionLimit

/-! Boundary forcing is projected before solving the finite section.
The uniform strict gain still passes to the original boundaries. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class63

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem norm_returnGain_le_of_projected_sections
    (l : Filter ι) [l.NeBot]
    (M : X ≃L[ℂ] X) (F : ι → X ≃L[ℂ] X) (P : ι → X →L[ℂ] X)
    (L : Y →L[ℂ] X) (R : X →L[ℂ] Y) (K G : ℝ) (hG : 0 ≤ G)
    (hP : ∀ u, Tendsto (fun j => P j u) l (𝓝 u))
    (hM : ∀ u, Tendsto (fun j => F j u) l (𝓝 (M u)))
    (hInv : ∀ j, ‖(F j).symm.toContinuousLinearMap‖ ≤ K)
    (hGain : ∀ j, ‖R.comp ((F j).symm.toContinuousLinearMap.comp ((P j).comp L))‖ ≤ G) :
    ‖R.comp (M.symm.toContinuousLinearMap.comp L)‖ ≤ G := by
  apply ContinuousLinearMap.opNorm_le_bound _ hG
  intro u
  have hStrong (x : X) :
      Tendsto (fun j => (F j).symm x) l (𝓝 (M.symm x)) :=
    tendsto_finiteSection_inverses l M F K hM hInv x
  have hX : Tendsto (fun j => (F j).symm (P j (L u))) l (𝓝 (M.symm (L u))) :=
    tendsto_apply_of_strong_uniform_norm l
      (fun j => (F j).symm.toContinuousLinearMap) M.symm.toContinuousLinearMap K hInv hStrong
      (fun j => P j (L u)) (L u) (hP (L u))
  have hY : Tendsto (fun j => R ((F j).symm (P j (L u)))) l (𝓝 (R (M.symm (L u)))) :=
    R.continuous.continuousAt.tendsto.comp hX
  refine le_of_tendsto hY.norm (Eventually.of_forall fun j => ?_)
  exact ((R.comp ((F j).symm.toContinuousLinearMap.comp ((P j).comp L))).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (hGain j) (norm_nonneg _))

end PeriodicAcoustic.Class63

