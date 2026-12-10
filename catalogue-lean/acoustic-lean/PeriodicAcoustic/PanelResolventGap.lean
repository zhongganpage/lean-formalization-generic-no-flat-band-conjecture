import PeriodicAcoustic.CoerciveInverse
import Mathlib.Topology.Compactness.Compact

/-! Uniform mass-space separation from local invertibility on a compact
energy window. The comparison phase may depend on the energy. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An invertible bounded operator has a positive lower norm bound. This
remains uniform for sufficiently small operator-norm perturbations. -/
theorem eventually_operator_lower_bound {F : ℝ → H →L[ℂ] H} {E : ℝ}
    (hF : ContinuousAt F E) (hunit : IsUnit (F E)) :
    ∃ ε > 0, ∀ᶠ e in 𝓝 E, ∀ f : H, ε*‖f‖ ≤ ‖F e f‖ := by
  obtain ⟨T,hT⟩ := hunit
  let S : H →L[ℂ] H := (↑T⁻¹ : H →L[ℂ] H)
  let c := (‖S‖+1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hlow (f : H) : c*‖f‖ ≤ ‖F E f‖ := by
    have hinv : S (F E f) = f := by
      change (S * F E) f = f
      rw [← hT]
      change (↑(T⁻¹*T) : H →L[ℂ] H) f = f
      simp
    have hnorm : ‖f‖ ≤ (‖S‖+1)*‖F E f‖ := calc
      _ = ‖S (F E f)‖ := by rw [hinv]
      _ ≤ ‖S‖*‖F E f‖ := S.le_opNorm (F E f)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    change (‖S‖+1)⁻¹ * ‖f‖ ≤ _
    exact (inv_mul_le_iff₀ (by positivity)).mpr hnorm
  have hh : ContinuousAt (fun e : ℝ => ‖F e-F E‖) E := (hF.sub continuousAt_const).norm
  have hsmall : ∀ᶠ e in 𝓝 E, ‖F e-F E‖ < c/2 :=
    hh.tendsto.eventually (gt_mem_nhds (show ‖F E-F E‖ < c/2 by simpa using half_pos hc))
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hsmall] with e he
  intro f
  have hdiff : ‖F E f-F e f‖ ≤ c/2*‖f‖ := by
    rw [← norm_neg,neg_sub,← sub_apply]
    exact ((F e-F E).le_opNorm f).trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
  have ht := norm_sub_le (F E f-F e f) (-F e f)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at ht
  linarith only [hlow f,hdiff,ht]

/-- If one panel entry is invertible at each energy, a common positive
lower bound applies to at least one entry on the whole compact window. -/
theorem compact_panel_operator_lower_bound {ι : Type*} (F : ι → ℝ → H →L[ℂ] H)
    (hF : ∀ j, Continuous (F j)) {W : Set ℝ} (hW : IsCompact W)
    (hsep : ∀ E ∈ W, ∃ j, IsUnit (F j E)) :
    ∃ ε > 0, ∀ E ∈ W, ∃ j, ∀ f : H, ε*‖f‖ ≤ ‖F j E f‖ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,zero_lt_one,fun E h => False.elim h⟩
  have hl (E : W) : ∃ j ε, 0 < ε ∧ ∀ᶠ e in 𝓝 E.1, ∀ f : H, ε*‖f‖ ≤ ‖F j e f‖ := by
    obtain ⟨j,hj⟩ := hsep E E.2
    obtain ⟨ε,hε,h⟩ := eventually_operator_lower_bound (hF j).continuousAt hj
    exact ⟨j,ε,hε,h⟩
  choose J ε hε hloc using hl
  choose U hU ho hself using fun E => eventually_nhds_iff.mp (hloc E)
  obtain ⟨Ufin,hfin⟩ := hW.elim_finite_subcover U ho (fun e he => mem_iUnion.mpr ⟨⟨e,he⟩,hself ⟨e,he⟩⟩)
  obtain ⟨e,he⟩ := hne
  have hcover (E : ℝ) (hE : E ∈ W) := mem_iUnion₂.mp (hfin hE)
  obtain ⟨x,hx,_⟩ := hcover e he
  obtain ⟨z,_,hz⟩ := Ufin.exists_min_image ε ⟨x,hx⟩
  refine ⟨ε z,hε z,fun E hE => ?_⟩
  obtain ⟨p,hp,hpU⟩ := hcover E hE
  exact ⟨J p,fun f => (mul_le_mul_of_nonneg_right (hz p hp) (norm_nonneg _)).trans (hU p E hpU f)⟩

end PeriodicAcoustic
