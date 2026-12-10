import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The optimum for a finite-section least-squares residual in operator norm.
Project the target onto the range of the trial map and lift that projection
back to the finite-dimensional trial space. -/

noncomputable section

namespace PeriodicAcoustic

namespace ResidualLeastSquares

variable {𝕜 X Y H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- One continuous linear trial realizes the orthogonal projection of every
target vector simultaneously. Only the trial space needs finite dimension. -/
theorem exists_projected_trial (D : X →L[𝕜] H) (I : Y →L[𝕜] H) :
    ∃ U : Y →L[𝕜] X, D.comp U = D.toLinearMap.range.starProjection.comp I := by
  let V := D.toLinearMap.range
  let L := D.toLinearMap.rangeRestrict
  obtain ⟨g, hg⟩ := L.exists_rightInverse_of_surjective D.toLinearMap.range_rangeRestrict
  let g' : V →L[𝕜] X := LinearMap.toContinuousLinearMap g
  refine ⟨g'.comp (V.orthogonalProjectionOnto.comp I), ?_⟩
  ext y
  let p := V.orthogonalProjectionOnto (I y)
  exact congrArg ((↑) : V → H) (LinearMap.congr_fun hg p)

/-- The residual orthogonal to the trial range gives a lower bound for
every candidate right inverse, in the operator norm. -/
theorem orthogonal_residual_le (D : X →L[𝕜] H) (I : Y →L[𝕜] H) (U : Y →L[𝕜] X) :
    ‖I - D.toLinearMap.range.starProjection.comp I‖ ≤ ‖D.comp U - I‖ := by
  let V := D.toLinearMap.range
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  change ‖I y - V.starProjection (I y)‖ ≤ ‖D.comp U - I‖ * ‖y‖
  rw [Submodule.starProjection_minimal]
  let candidate : V := ⟨D (U y), ⟨U y, rfl⟩⟩
  calc
    _ ≤ ‖I y - (candidate : H)‖ :=
      ciInf_le (f := fun x : V => ‖I y - (x : H)‖)
        ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ candidate
    _ = ‖(D.comp U - I) y‖ := norm_sub_rev _ _
    _ ≤ _ := (D.comp U - I).le_opNorm y

/-- The best operator-norm residual equals the norm of the target component
orthogonal to the trial range. This gives both attainment and minimality. -/
theorem optimal_residual_attained (D : X →L[𝕜] H) (I : Y →L[𝕜] H) :
    ∃ U : Y →L[𝕜] X,
      ‖D.comp U - I‖ = ‖I - D.toLinearMap.range.starProjection.comp I‖ ∧
      ∀ W : Y →L[𝕜] X, ‖D.comp U - I‖ ≤ ‖D.comp W - I‖ := by
  obtain ⟨U, hU⟩ := exists_projected_trial D I
  have h : ‖D.comp U - I‖ = ‖I - D.toLinearMap.range.starProjection.comp I‖ := by
    rw [hU, norm_sub_rev]
  exact ⟨U, h, fun W => h.le.trans (orthogonal_residual_le D I W)⟩

theorem infimum_residual (D : X →L[𝕜] H) (I : Y →L[𝕜] H) :
    (⨅ U : Y →L[𝕜] X, ‖D.comp U - I‖) = ‖I - D.toLinearMap.range.starProjection.comp I‖ := by
  obtain ⟨U, hU, _⟩ := optimal_residual_attained D I
  exact le_antisymm ((ciInf_le (f := fun W : Y →L[𝕜] X => ‖D.comp W - I‖)
    ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ U).trans hU.le)
    (le_ciInf (orthogonal_residual_le D I))

end ResidualLeastSquares

end PeriodicAcoustic
