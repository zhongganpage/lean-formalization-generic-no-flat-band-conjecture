import PeriodicAcoustic.Class37OuterAxialGap
import Mathlib.Analysis.Normed.Group.Tannery

/-! Axial band truncations converge in the form graph norm and preserve
every existing restriction on the axial Fourier support. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace

theorem axialBandGraphProjection_grad_coeff (K : ℕ) (u : formGraph 0) (j : Fin 3) (n : Index) :
    mFourierCoeff (formGraphGrad 0 j (axialBandGraphProjection K u)) n =
      if |n 0| ≤ (K : ℤ) then mFourierCoeff (formGraphGrad 0 j u) n else 0 := by
  have h₁ := (mem_formGraph 0 _).mp (axialBandGraphProjection K u).property j n
  have h₂ := (mem_formGraph 0 _).mp u.property j n
  change mFourierCoeff (formGraphGrad 0 j (axialBandGraphProjection K u)) n =
    (momentum 0 n j : ℂ) * mFourierCoeff (formGraphValue 0 (axialBandGraphProjection K u)) n at h₁
  change mFourierCoeff (formGraphGrad 0 j u) n =
    (momentum 0 n j : ℂ) * mFourierCoeff (formGraphValue 0 u) n at h₂
  rw [h₁,axialBandGraphProjection_value_coeff,h₂]
  split_ifs <;> simp

private theorem axialBandGraphProjection_coord_coeff (K : ℕ) (u : formGraph 0)
    (j : Option (Fin 3)) (n : Index) :
    mFourierCoeff ((axialBandGraphProjection K u).1 j) n =
      if |n 0| ≤ (K : ℤ) then mFourierCoeff (u.1 j) n else 0 := by
  cases j with
  | none => exact axialBandGraphProjection_value_coeff K u n
  | some j => exact axialBandGraphProjection_grad_coeff K u j n

/-- A finite axial band cutoff retains any previous axial support
constraint. The retained support is contained in its intersection with
the integer band. -/
theorem axialBandGraphProjection_axialSupport_inter (K : ℕ) {S : Set ℤ} {u : formGraph 0}
    (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    AxialL2SupportedOn (Icc (-(K : ℤ)) (K : ℤ) ∩ S)
      (formGraphValue 0 (axialBandGraphProjection K u)) := by
  intro n hn
  rw [axialBandGraphProjection_value_coeff]
  by_cases h : |n 0| ≤ (K : ℤ)
  · rw [ite_eq_left h]
    exact hu n (fun hs => hn ⟨abs_le.mp h,hs⟩)
  · rw [ite_eq_right h]

private theorem axialBandGraphProjection_sub_coord_coeff (K : ℕ) (u : formGraph 0)
    (j : Option (Fin 3)) (n : Index) :
    mFourierCoeff (((axialBandGraphProjection K u)-u).1 j) n =
      if |n 0| ≤ (K : ℤ) then 0 else -mFourierCoeff (u.1 j) n := by
  have hsub : ((axialBandGraphProjection K u-u).1 j) =
      (axialBandGraphProjection K u).1 j - u.1 j := rfl
  rw [hsub,← coefficientCLM_apply,map_sub,coefficientCLM_apply,coefficientCLM_apply,
    axialBandGraphProjection_coord_coeff]
  split_ifs <;> simp

private theorem tendsto_axialBandGraphProjection_coord_norm_sq (u : formGraph 0) (j : Option (Fin 3)) :
    Tendsto (fun K : ℕ => ‖((axialBandGraphProjection K u-u).1 j)‖^2) atTop (𝓝 0) := by
  let F (K : ℕ) (n : Index) := ‖mFourierCoeff (((axialBandGraphProjection K u-u).1 j)) n‖^2
  have hpoint (n : Index) : Tendsto (fun K => F K n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n 0).natAbs] with K hK
    have h : |n 0| ≤ (K : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hK
    unfold F
    rw [axialBandGraphProjection_sub_coord_coeff,ite_eq_left h]
    norm_num
  have hbound : ∀ᶠ K : ℕ in atTop, ∀ n : Index, ‖F K n‖ ≤ ‖mFourierCoeff (u.1 j) n‖^2 := by
    apply Eventually.of_forall
    intro K n
    unfold F
    rw [axialBandGraphProjection_sub_coord_coeff]
    by_cases h : |n 0| ≤ (K : ℤ)
    · simpa only [ite_eq_left h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        sq_nonneg ‖mFourierCoeff (u.1 j) n‖
    · rw [ite_eq_right h,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
  have ht := tendsto_tsum_of_dominated_convergence (hasSum_sq_mFourierCoeff (u.1 j)).summable hpoint hbound
  have hEq (K : ℕ) : (∑' n, F K n) = ‖((axialBandGraphProjection K u-u).1 j)‖^2 :=
    mass_eq_norm ((axialBandGraphProjection K u-u).1 j)
  simpa only [hEq,tsum_zero] using ht

/-- Keeping more axial labels converges in the norm that controls both
the value and all three derivatives. There is no transverse truncation. -/
theorem tendsto_axialBandGraphProjection (u : formGraph 0) :
    Tendsto (fun K : ℕ => axialBandGraphProjection K u) atTop (𝓝 u) := by
  have hvalue := tendsto_axialBandGraphProjection_coord_norm_sq u none
  have hgrad := tendsto_finsetSum (Finset.univ : Finset (Fin 3))
    (fun j _ => tendsto_axialBandGraphProjection_coord_norm_sq u (some j))
  have hnorm (K : ℕ) : ‖axialBandGraphProjection K u-u‖^2 =
      ‖((axialBandGraphProjection K u-u).1 none)‖^2 +
        ∑ j : Fin 3, ‖((axialBandGraphProjection K u-u).1 (some j))‖^2 :=
    formGraph_norm_sq 0 _
  have hsq : Tendsto (fun K : ℕ => ‖axialBandGraphProjection K u-u‖^2) atTop (𝓝 0) := by
    simpa only [hnorm,Finset.sum_const_zero,add_zero] using hvalue.add hgrad
  have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  rw [Metric.tendsto_nhds] at hsqrt ⊢
  intro ε hε
  filter_upwards [hsqrt ε hε] with K hK
  simpa only [Function.comp_apply,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),Real.dist_eq,
    sub_zero,dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hK

/-- A closed inequality between continuous quantities on every axial
band truncation passes to the full form-domain vector. -/
theorem le_of_axialBandGraphProjection_le (u : formGraph 0) {f g : formGraph 0 → ℝ}
    (hf : ContinuousAt f u) (hg : ContinuousAt g u)
    (h : ∀ K, f (axialBandGraphProjection K u) ≤ g (axialBandGraphProjection K u)) : f u ≤ g u :=
  le_of_tendsto_of_tendsto (hf.tendsto.comp (tendsto_axialBandGraphProjection u))
    (hg.tendsto.comp (tendsto_axialBandGraphProjection u)) (Eventually.of_forall h)

end PeriodicAcoustic.Class37
