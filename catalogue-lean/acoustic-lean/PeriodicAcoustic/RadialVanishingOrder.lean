import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Rearranging the radial second-derivative identity gives the odd-order companion. -/

open Filter Asymptotics Set
open scoped Topology

namespace PeriodicAcoustic.Remark154

/-- If `B` has first nonzero order `2*j`, cancellation against a simple radial offset
forces the other offset to have order `2*j+1`, with opposite sign. -/
theorem radial_companion_normalized_limit (a ell A B error : ℝ → ℝ) (j : ℕ)
    {a₁ A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (ha₁ : a₁ ≠ 0)
    (ha : Tendsto (fun r => a r / r) (𝓝[≠] (0 : ℝ)) (𝓝 a₁))
    (hA : Tendsto A (𝓝[≠] (0 : ℝ)) (𝓝 A₀))
    (hB : Tendsto (fun r => B r / r^(2*j)) (𝓝[≠] (0 : ℝ)) (𝓝 B₀))
    (hsmall : Tendsto (fun r => a r * error r) (𝓝[≠] (0 : ℝ)) (𝓝 0))
    (heq : ∀ᶠ r in 𝓝[≠] (0 : ℝ), a r ≠ 0 ∧ ell r ≠ 0 ∧
      A r / a r + B r / ell r = error r) :
    Tendsto (fun r => ell r / r^(2*j+1)) (𝓝[≠] (0 : ℝ)) (𝓝 (-a₁*B₀/A₀)) ∧
      (-a₁*B₀/A₀) ≠ 0 ∧ ∀ᶠ r in 𝓝[≠] (0 : ℝ), ell r / a r < 0 := by
  have hD : Tendsto (fun r => A r - a r * error r) (𝓝[≠] (0 : ℝ)) (𝓝 A₀) := by
    simpa only [sub_zero] using hA.sub hsmall
  have hDpos := hD.eventually (eventually_gt_nhds hA₀)
  have hBpos : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < B r := by
    filter_upwards [hB.eventually (eventually_gt_nhds hB₀), self_mem_nhdsWithin] with r hr hr0
    have hpow : 0 < r^(2*j) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (mem_compl_singleton_iff.mp hr0)) _
    simpa only [zero_mul] using (lt_div_iff₀ hpow).mp hr
  have hratio : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ell r / a r = -B r / (A r - a r * error r) := by
    filter_upwards [heq, hDpos] with r ⟨ha0, hℓ, hh⟩ hpos
    have hcross : A r * ell r + B r * a r = error r * (a r * ell r) := by
      field_simp [ha0, hℓ] at hh
      linear_combination hh
    apply (div_eq_div_iff ha0 hpos.ne').mpr
    linear_combination hcross
  refine ⟨?_, div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₁) hB₀.ne') hA₀.ne', ?_⟩
  · have hL := ((ha.neg.mul hB).div hD hA₀.ne')
    apply hL.congr' ?_
    filter_upwards [hratio, heq, hDpos, self_mem_nhdsWithin] with r hr ⟨ha0, _, _⟩ hpos hr0
    have hnon := mem_compl_singleton_iff.mp hr0
    have hℓ : ell r = (-B r / (A r - a r * error r)) * a r := (div_eq_iff ha0).mp hr
    change -(a r / r) * (B r / r ^ (2*j)) / (A r - a r * error r) = ell r / r ^ (2*j+1)
    rw [hℓ, pow_succ]
    field_simp [hnon, hpos.ne']
  · filter_upwards [hratio, hDpos, hBpos] with r hr hd hb
    rw [hr]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hd


end PeriodicAcoustic.Remark154
