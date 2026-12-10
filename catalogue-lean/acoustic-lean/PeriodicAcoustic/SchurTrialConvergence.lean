import PeriodicAcoustic.TwoSidedSchurResidual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! The strict two-sided test eventually passes when its trial operators
converge to the exact elimination maps. -/

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

namespace PeriodicAcoustic.Schur

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem tendsto_comp {ι : Type*} {l : Filter ι} {F : ι → Y →L[ℂ] Z} {f : Y →L[ℂ] Z}
    {G : ι → X →L[ℂ] Y} {g : X →L[ℂ] Y} (hF : Tendsto F l (𝓝 f)) (hG : Tendsto G l (𝓝 g)) :
    Tendsto (fun i => (F i).comp (G i)) l (𝓝 (f.comp g)) :=
  ((compL ℂ X Y Z).continuous₂.tendsto (f,g)).comp (hF.prodMk_nhds hG)

/-- Injectivity of the full block makes the exact effective operator
invertible whenever the low space is finite dimensional. -/
theorem isUnit_effective_of_block_injective [FiniteDimensional ℂ X] (A : X →L[ℂ] X)
    (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y)
    (h : Function.Injective (continuousBlock A B C D)) : IsUnit (effective A B C D) := by
  let := FiniteDimensional.complete ℂ X
  have hinj : Function.Injective (effective A B C D).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change A x - B (D.symm (C x)) = 0 at hx
    have hp : continuousBlock A B C D (x, -D.symm (C x)) = 0 := by
      apply Prod.ext
      · simpa only [continuousBlock_apply, map_neg, ← sub_eq_add_neg, Prod.fst_zero] using hx
      · simp
    have hzero := h (hp.trans (map_zero _).symm)
    exact congrArg Prod.fst hzero
  exact ⟨(ContinuousLinearEquiv.ofBijective (effective A B C D) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))).toUnit, rfl⟩

/-- Convergent right and left trials eventually have a positive retained
Schur margin even when the residual product is multiplied by any fixed
inverse bound chosen for a neighborhood. -/
theorem eventually_passes_with_inverse_bound_of_tendsto {ι : Type*} {l : Filter ι}
    (A : X →L[ℂ] X)
    (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) {XR : ι → X →L[ℂ] Y}
    {XL : ι → Y →L[ℂ] X} (hR : Tendsto XR l (𝓝 (D.symm.toContinuousLinearMap.comp C)))
    (hL : Tendsto XL l (𝓝 (B.comp D.symm.toContinuousLinearMap)))
    (hu : IsUnit (effective A B C D)) (K : ℝ) : ∃ m > 0, ∀ᶠ i in l,
      (∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D (XR i) (XL i) v‖) ∧
      ‖leftResidual B D (XL i)‖ * K * ‖rightResidual C D (XR i)‖ < m := by
  let r := D.symm.toContinuousLinearMap.comp C
  let s := B.comp D.symm.toContinuousLinearMap
  have hr : rightResidual C D r = 0 := by
    ext v
    simp [rightResidual, r]
  have hs : leftResidual B D s = 0 := by
    ext v
    simp [leftResidual, s]
  have he : trialEffective A B C D r s = effective A B C D := by
    rw [effective_eq_trial_sub_residual A B C D r s, hr, comp_zero, comp_zero, sub_zero]
  have hh : Tendsto (fun i => trialEffective A B C D (XR i) (XL i)) l
      (𝓝 (trialEffective A B C D r s)) := by
    simpa only [trialEffective] using
      ((tendsto_const_nhds.sub (tendsto_comp (tendsto_const_nhds (x := B)) hR)).sub
        (tendsto_comp hL (tendsto_const_nhds (x := C)))).add
          (tendsto_comp hL (tendsto_comp (tendsto_const_nhds (x := D.toContinuousLinearMap)) hR))
  have hR₀ : Tendsto (fun i => rightResidual C D (XR i)) l (𝓝 0) := by
    rw [← hr]
    exact tendsto_const_nhds.sub (tendsto_comp (tendsto_const_nhds (x := D.toContinuousLinearMap)) hR)
  have hL₀ : Tendsto (fun i => leftResidual B D (XL i)) l (𝓝 0) := by
    rw [← hs]
    exact tendsto_const_nhds.sub (tendsto_comp hL (tendsto_const_nhds (x := D.toContinuousLinearMap)))
  obtain ⟨U,hU⟩ := hu
  let V : X →L[ℂ] X := ↑U⁻¹
  let c : ℝ := (‖V‖+1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hlow (v : X) : c*‖v‖ ≤ ‖effective A B C D v‖ := by
    have hinv : V (effective A B C D v) = v := by
      change (V * effective A B C D) v = v
      rw [← hU]
      change (↑(U⁻¹*U) : X →L[ℂ] X) v = v
      simp
    apply (inv_mul_le_iff₀ (by positivity : 0 < ‖V‖+1)).mpr
    calc
      ‖v‖ = ‖V (effective A B C D v)‖ := by rw [hinv]
      _ ≤ ‖V‖*‖effective A B C D v‖ := V.le_opNorm _
      _ ≤ (‖V‖+1)*‖effective A B C D v‖ := by gcongr; exact le_add_of_nonneg_right zero_le_one
  have hl : Tendsto (fun i => ‖trialEffective A B C D (XR i) (XL i) - effective A B C D‖) l (𝓝 0) := by
    simpa only [he, sub_self, norm_zero] using (hh.sub (tendsto_const_nhds (x := effective A B C D))).norm
  have hc₀ : Tendsto (fun i => ‖leftResidual B D (XL i)‖ * K *
      ‖rightResidual C D (XR i)‖) l (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using (hL₀.norm.mul
      (tendsto_const_nhds (x := K))).mul hR₀.norm
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hc)), hc₀.eventually (gt_mem_nhds (half_pos hc))]
    with i hi hi'
  refine ⟨fun v => ?_, hi'⟩
  let T := trialEffective A B C D (XR i) (XL i)
  have ht : ‖T v-effective A B C D v‖ ≤ (c/2)*‖v‖ := by
    rw [← sub_apply]
    exact ((T-effective A B C D).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))
  have hh' := norm_sub_norm_le (effective A B C D v) (T v)
  rw [norm_sub_rev (effective A B C D v) (T v)] at hh'
  change c / 2 * ‖v‖ ≤ ‖T v‖
  linarith only [hh', ht, hlow v]

/-- At one energy, use the norm of the actual exterior inverse. -/
theorem eventually_passes_of_tendsto {ι : Type*} {l : Filter ι} (A : X →L[ℂ] X)
    (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) {XR : ι → X →L[ℂ] Y}
    {XL : ι → Y →L[ℂ] X} (hR : Tendsto XR l (𝓝 (D.symm.toContinuousLinearMap.comp C)))
    (hL : Tendsto XL l (𝓝 (B.comp D.symm.toContinuousLinearMap)))
    (hu : IsUnit (effective A B C D)) : ∃ m > 0, ∀ᶠ i in l,
      (∀ v, m * ‖v‖ ≤ ‖trialEffective A B C D (XR i) (XL i) v‖) ∧
      ‖leftResidual B D (XL i)‖ * ‖D.symm.toContinuousLinearMap‖ * ‖rightResidual C D (XR i)‖ < m :=
  eventually_passes_with_inverse_bound_of_tendsto A B C D hR hL hu _

end PeriodicAcoustic.Schur
