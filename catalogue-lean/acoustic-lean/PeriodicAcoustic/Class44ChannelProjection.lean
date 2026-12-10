import PeriodicAcoustic.Class44RankWeightedShell

/-! Orthogonal projections onto the actual channel shells. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class38 Class43

/-- The joint shell-channel projection is the product of the two
commuting physical projections. -/
theorem physicalChannelShell_starProjection_eq
    (A : Field) (hA : BoundedField A)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ) :
    (physicalChannelShell A hA a ha hell hs k lo hi m).starProjection =
      (firstChannelL2Projection m).comp (realFibreSpectralShellProjection A hA a ha hell hs k lo hi) := by
  let W := realFibreSpectralShell A hA a ha hell hs k lo hi
  let C := firstChannelL2Projection m
  let S := physicalChannelShell A hA a ha hell hs k lo hi m
  ext x : 1
  change S.starProjection x = C (W.starProjection x)
  have hw : C (W.starProjection x) ∈ W := by
    have hcomm := firstChannelL2Projection_realFibreSpectralShell_commute
      A hA hinv a ha hell hs k lo hi m x
    change W.starProjection (C x) = C (W.starProjection x) at hcomm
    rw [← hcomm]
    exact W.starProjection_apply_mem _
  have hc : physicalFirstChannel m (C (W.starProjection x)) :=
    (firstChannelL2Projection_eq_self_iff _ _).mp (firstChannelL2Projection_idempotent _ _)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_physicalChannelShell_iff A hA a ha hell hs k lo hi m _).mpr ⟨hw,hc⟩)
  intro y hy
  obtain ⟨hyw,hyc⟩ := (mem_physicalChannelShell_iff A hA a ha hell hs k lo hi m _).mp hy
  have hcy : C y = y := (firstChannelL2Projection_eq_self_iff _ _).mpr hyc
  have hwy : W.starProjection y = y := W.starProjection_eq_self_iff.mpr hyw
  rw [inner_sub_left, firstChannelL2Projection_inner, hcy,
    W.inner_starProjection_left_eq_right, hwy, sub_self]

end PeriodicAcoustic.Class44
