import PeriodicAcoustic.InertiaBracket

/-! At a comparison endpoint, a kernel vector is forced into the side
where the strict form inequality becomes weak. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Inertia

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

private theorem quadratic_sub_of_kernel (T : H →ₗ[ℂ] H) (hT : T.IsSymmetric)
    (u v : H) (hu : T u = 0) :
    (inner ℂ (u-v) (T (u-v))).re = (inner ℂ v (T v)).re := by
  have hcross : inner ℂ u (T v) = 0 := by rw [← hT, hu, inner_zero_left]
  rw [map_sub, hu, zero_sub, inner_neg_right, inner_sub_left, hcross, zero_sub, neg_neg]

/-- At an upper comparison endpoint, any exact kernel vector belongs to
the finite trial space, provided the observed complement stays positive. -/
theorem kernel_mem_trials_of_nonpos_of_pos (T : H →ₗ[ℂ] H) (hT : T.IsSymmetric)
    (J : F →ₗ[ℂ] H) (hJ : Function.Injective J) (O : H →ₗ[ℂ] F)
    (hneg : ∀ v : F, (inner ℂ (J v) (T (J v))).re ≤ 0)
    (hpos : ∀ z : H, z ≠ 0 → O z = 0 → 0 < (inner ℂ z (T z)).re)
    (u : H) (hu : T u = 0) : u ∈ LinearMap.range J := by
  have hinj : Function.Injective (O.comp J) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv₀
    have hne : J v ≠ 0 := fun hz => hv₀ (hJ (hz.trans J.map_zero.symm))
    exact (not_lt_of_ge (hneg v)) (hpos (J v) hne hv)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hinj (O u)
  have hz : O (u-J v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv.symm
  refine ⟨v,?_⟩
  by_contra hne
  have hp := hpos (u-J v) (sub_ne_zero.mpr (Ne.symm hne)) hz
  rw [quadratic_sub_of_kernel T hT _ _ hu] at hp
  exact (not_lt_of_ge (hneg v)) hp

/-- At a lower comparison endpoint, any exact kernel vector belongs to
the observed complement if the trial space is still strictly negative. -/
theorem kernel_observed_zero_of_neg_of_nonneg (T : H →ₗ[ℂ] H) (hT : T.IsSymmetric)
    (J : F →ₗ[ℂ] H) (O : H →ₗ[ℂ] F)
    (hneg : ∀ v : F, v ≠ 0 → (inner ℂ (J v) (T (J v))).re < 0)
    (hpos : ∀ z : H, O z = 0 → 0 ≤ (inner ℂ z (T z)).re)
    (u : H) (hu : T u = 0) : O u = 0 := by
  have hinj : Function.Injective (O.comp J) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv₀
    exact (not_lt_of_ge (hpos (J v) hv)) (hneg v hv₀)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hinj (O u)
  have hz : O (u-J v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv.symm
  have hnonneg := hpos (u-J v) hz
  rw [quadratic_sub_of_kernel T hT _ _ hu] at hnonneg
  have hzero : v = 0 := by
    by_contra hne
    exact (not_lt_of_ge hnonneg) (hneg v hne)
  simpa only [hzero, map_zero] using hv.symm

end PeriodicAcoustic.Inertia
