import PeriodicAcoustic.LocalSlopePropagation
import PeriodicAcoustic.AxialLogCollisions

/-! Rescaled local stiffness bounds pass to endpoint differences of
continuous spectral envelopes and then to their pointwise limits. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- A common positive rescaled drift constant passes to a logarithmic
energy drop for the limit. The comparison neighborhoods of the approximants
can depend on both the approximation and the central parameter. -/
theorem limit_logarithmic_drop_of_local_rescaled_drift {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ → ℝ} {F : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (ha : Tendsto (fun i => f i a) l (𝓝 (F a))) (hb : Tendsto (fun i => f i b) l (𝓝 (F b)))
    (h : ∀ᶠ i in l, ContinuousOn (f i) (Icc a b) ∧ ∀ t ∈ Ico a b,
      ∀ᶠ s in 𝓝[>] t, s ∈ Icc a b →
        c / Real.exp (-t) * (Real.exp (-t)-Real.exp (-s)) ≤ f i t-f i s) :
    F b ≤ F a - (c/2)*(b-a) := by
  apply limit_linear_drop_of_eventually_right_drop hab ha hb
  filter_upwards [h] with i ⟨hcont,hlocal⟩
  refine ⟨hcont,?_⟩
  intro t ht
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hnear : ∀ᶠ s in 𝓝 t, r/2 < Real.exp (-s) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.eventually (lt_mem_nhds (half_lt_self hr))
  filter_upwards [hlocal t ht,nhdsWithin_le_nhds hnear,self_mem_nhdsWithin] with s hs hhalf hts
  intro hsI
  have hstep := logAxial_step_le t s (show t < s from hts).le hhalf.le
  have hdrop := hs hsI
  have h := mul_le_mul_of_nonneg_left hstep (div_nonneg hc (by norm_num : 0 ≤ (2 : ℝ)))
  have he : (c/2)*(2*((Real.exp (-t)-Real.exp (-s))/Real.exp (-t))) =
      c/Real.exp (-t)*(Real.exp (-t)-Real.exp (-s)) := by ring
  rw [he] at h
  linarith only [h,hdrop]

end PeriodicAcoustic
