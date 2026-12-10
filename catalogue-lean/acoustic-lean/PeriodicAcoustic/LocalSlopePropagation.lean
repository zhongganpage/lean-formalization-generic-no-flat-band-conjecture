import PeriodicAcoustic.CollisionPropagation

/-! Integrating right-local drift estimates for continuous spectral
extrema, without an eigenbranch or a uniform neighborhood radius. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- A continuous scalar function satisfying a right-local linear drop on a
closed interval satisfies the same drop between its endpoints. -/
theorem linear_drop_of_eventually_right_drop {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hlocal : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, s ∈ Icc a b → f s ≤ f t - c*(s-t)) :
    f b ≤ f a - c*(b-a) := by
  let g (t : ℝ) := f t + c*(t-a)
  have hg : ContinuousOn g (Icc a b) := hf.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  let S := {t ∈ Icc a b | g t ≤ f a}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hg continuousOn_const) (fun _ h => h.1)
  have ha : a ∈ S := ⟨⟨le_rfl,hab⟩,by simp [g]⟩
  obtain ⟨t,ht,htmax⟩ := hS.exists_isGreatest ⟨a,ha⟩
  have htEq : t = b := by
    apply le_antisymm ht.1.2
    by_contra! ht'
    have hw := (hlocal t ⟨ht.1.1,ht'⟩).and (Ioo_mem_nhdsGT ht')
    obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
    obtain ⟨s,hs⟩ := nonempty_Ioo.mpr (show t < u from hu)
    obtain ⟨hsDrop,hsI⟩ := hU hs
    have hsW : s ∈ Icc a b := ⟨ht.1.1.trans hsI.1.le,hsI.2.le⟩
    have hcap : g s ≤ g t := by
      dsimp [g]
      linarith only [hsDrop hsW,mul_sub c s a,mul_sub c t a,mul_sub c s t]
    exact (not_le_of_gt hs.1) (htmax (show s ∈ S from ⟨hsW,hcap.trans ht.2⟩))
  rw [htEq] at ht
  exact le_sub_iff_add_le.mpr ht.2

/-- The drift between endpoints survives taking limits of continuous
upper spectral envelopes with a common local constant. -/
theorem limit_linear_drop_of_eventually_right_drop {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ → ℝ} {F : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (ha : Tendsto (fun i => f i a) l (𝓝 (F a))) (hb : Tendsto (fun i => f i b) l (𝓝 (F b)))
    (h : ∀ᶠ i in l, ContinuousOn (f i) (Icc a b) ∧ ∀ t ∈ Ico a b,
      ∀ᶠ s in 𝓝[>] t, s ∈ Icc a b → f i s ≤ f i t - c*(s-t)) :
    F b ≤ F a - c*(b-a) := by
  exact le_of_tendsto_of_tendsto hb (ha.sub_const _) (h.mono fun i hi =>
    linear_drop_of_eventually_right_drop hab hi.1 hi.2)

end PeriodicAcoustic
