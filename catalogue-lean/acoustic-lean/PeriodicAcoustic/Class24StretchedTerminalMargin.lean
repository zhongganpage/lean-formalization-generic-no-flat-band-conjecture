import PeriodicAcoustic.Class20FinalGap
import PeriodicAcoustic.Class21AnalyticTail

/-! At each fixed positive stretch, a superquadratically small
remainder is eventually below the actual determinant-scaled phase gap. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class24

theorem eventually_error_lt_stretchedPhaseGap
    (c : ℝ) (hc : 0 < c) (d : Phase) (hd : ∀ i, 0 < d i)
    (r : ℝ → ℝ)
    (hSmall : Tendsto (fun h => r h/h^2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), r h < stretchedPhaseGap c h d := by
  let g := c*Real.sqrt (d 0*d 1*d 2)
  have hg : 0 < g := mul_pos hc (Real.sqrt_pos.mpr (mul_pos (mul_pos (hd 0) (hd 1)) (hd 2)))
  have hErr : ∀ᶠ h in 𝓝[>] (0 : ℝ), r h/h^2 < g := (tendsto_order.1 hSmall).2 _ hg
  have hOne₀ : ∀ᶠ h in 𝓝 (0 : ℝ), h < 1 := Iio_mem_nhds zero_lt_one
  have hOne : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 := hOne₀.filter_mono nhdsWithin_le_nhds
  filter_upwards [hErr,(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)),hOne] with h hr hh h₁
  have hr' : r h < g*h^2 := (div_lt_iff₀ (sq_pos_of_pos hh)).mp hr
  have hPow : h^2 ≤ h^(3/2 : ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh h₁.le (by norm_num)
  rw [stretchedPhaseGap_eq_rpow c h d hh]
  exact hr'.trans_le (mul_le_mul_of_nonneg_left hPow hg.le)

theorem eventually_exp_error_lt_stretchedPhaseGap
    (c : ℝ) (hc : 0 < c) (d : Phase) (hd : ∀ i, 0 < d i)
    (M a : ℝ) (ha : 0 < a) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), M*Real.exp (-a/h) < stretchedPhaseGap c h d := by
  have ht := (Class21.tendsto_exp_tail_div_pow a ha 2).const_mul M
  apply eventually_error_lt_stretchedPhaseGap c hc d hd (fun h => M*Real.exp (-a/h))
  simpa only [mul_zero,mul_div_assoc] using ht

end PeriodicAcoustic.Class24
