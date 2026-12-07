import FlatBands.AnalyticBranches
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Filter Set
open scoped InnerProductSpace Topology

namespace FlatBands

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A real diagonal coefficient of an operator at a fixed unit vector. -/
noncomputable def realDiagonalCoefficient (e : H) : (H →L[ℂ] H) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ H e)).restrictScalars ℝ)

@[simp] theorem realDiagonalCoefficient_apply (e : H) (A : H →L[ℂ] H) :
    realDiagonalCoefficient e A = (inner ℂ e (A e)).re := rfl

theorem realDiagonalCoefficient_one (e : H) (he : ‖e‖ = 1) : realDiagonalCoefficient e 1 = 1 := by
  simp [inner_self_eq_norm_sq_to_K, he]

variable [CompleteSpace H]

/-- A real analytic self-adjoint operator germ is either scalar throughout a
neighborhood or has a non-scalar self-adjoint leading coefficient after
subtracting its scalar part and factoring its first nonzero power. -/
theorem analyticAt_scalar_or_nonscalar_factor {A : ℝ → H →L[ℂ] H} {a : ℝ}
    (hA : AnalyticAt ℝ A a) (hS : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (A t)) (e : H) (he : ‖e‖ = 1) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c a ∧
      ((A =ᶠ[𝓝 a] fun t => c t • (1 : H →L[ℂ] H)) ∨
      ∃ (m : ℕ) (B : ℝ → H →L[ℂ] H), AnalyticAt ℝ B a ∧
        (∀ᶠ t in 𝓝 a, IsSelfAdjoint (B t)) ∧
        (∀ x : ℝ, B a ≠ x • (1 : H →L[ℂ] H)) ∧
        (A =ᶠ[𝓝 a] fun t => c t • (1 : H →L[ℂ] H) + (t - a) ^ m • B t)) := by
  let L := realDiagonalCoefficient e
  let c := L ∘ A
  let C (t : ℝ) := A t - c t • (1 : H →L[ℂ] H)
  have hc : AnalyticAt ℝ c a := (L.analyticAt (A a)).comp hA
  have hC : AnalyticAt ℝ C a := hA.sub (hc.smul analyticAt_const)
  refine ⟨c, hc, ?_⟩
  by_cases hz : C =ᶠ[𝓝 a] 0
  · exact Or.inl (hz.mono fun t ht => sub_eq_zero.mp ht)
  have hL1 : L (1 : H →L[ℂ] H) = 1 := realDiagonalCoefficient_one e he
  obtain ⟨m, B, hB, hB0, hC_eq, hL⟩ := analytic_factor_in_kernel L hC hz (by
    filter_upwards with t
    simp only [C, map_sub, map_smul, hL1, smul_eq_mul, mul_one, c, Function.comp_apply, sub_self])
  have hstar_punctured : ∀ᶠ t in 𝓝[≠] a, IsSelfAdjoint (B t) := by
    have hne : ∀ᶠ t in 𝓝[≠] a, t ≠ a := self_mem_nhdsWithin
    filter_upwards [hS.filter_mono nhdsWithin_le_nhds, hC_eq.filter_mono nhdsWithin_le_nhds, hne]
      with t ht htC hta
    have hCstar : IsSelfAdjoint (C t) := by
      simp only [C, isSelfAdjoint_iff, star_sub, ht.star_eq, star_smul, star_trivial, star_one]
    have h := hCstar.star_eq
    rw [htC, star_smul, star_trivial] at h
    rw [isSelfAdjoint_iff]
    exact (smul_right_injective _ (pow_ne_zero m (sub_ne_zero.mpr hta))) h
  have hclosed : IsClosed {T : H →L[ℂ] H | IsSelfAdjoint T} :=
    isClosed_eq continuous_star continuous_id
  have hBa : IsSelfAdjoint (B a) :=
    hclosed.mem_of_tendsto (hB.continuousAt.mono_left nhdsWithin_le_nhds) hstar_punctured
  have hstar : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (B t) := by
    have h := eventually_nhdsWithin_iff.mp hstar_punctured
    filter_upwards [h] with t ht
    by_cases hta : t = a
    · simpa [hta] using hBa
    · exact ht hta
  refine Or.inr ⟨m, B, hB, hstar, ?_, hC_eq.mono ?_⟩
  · intro x hx
    have hzero := hL.self_of_nhds
    rw [hx, map_smul, hL1, smul_eq_mul, mul_one] at hzero
    exact hB0 (by simp [hx, hzero])
  · intro t ht
    change A t - c t • (1 : H →L[ℂ] H) = (t - a) ^ m • B t at ht
    simpa only [add_comm] using eq_add_of_sub_eq ht

end FlatBands
