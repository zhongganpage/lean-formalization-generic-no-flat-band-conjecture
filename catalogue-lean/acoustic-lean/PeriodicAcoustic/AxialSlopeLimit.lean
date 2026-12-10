import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LeftRightNhds

/-! The divergent derivative bound in the large-stiffness branch argument. -/

open Filter Set
open scoped Topology

namespace PeriodicAcoustic

/-- A lower bound `c/r` on the derivative near zero is incompatible with a
finite right limit. Subtracting `c log r` gives a monotone comparison. -/
theorem not_tendsto_nhdsGT_of_deriv_ge_const_div
    {μ μ' : ℝ → ℝ} {L c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hd : ∀ r ∈ Ioo 0 b, HasDerivAt μ (μ' r) r) (hgap : ∀ r ∈ Ioo 0 b, c ≤ r * μ' r) :
    ¬ Tendsto μ (𝓝[>] 0) (𝓝 L) := by
  intro hlim
  let g (r : ℝ) := μ r - c * Real.log r
  have hg (r : ℝ) (hr : r ∈ Ioo 0 b) : HasDerivAt g (μ' r - c * r⁻¹) r :=
    (hd r hr).sub ((Real.hasDerivAt_log hr.1.ne').const_mul c)
  have hmono : MonotoneOn g (Ioo 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
    · exact fun r hr => (hg r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun r hr => (hg r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hg r hr).deriv, sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hr.1, mul_comm]
      exact hgap r hr
  let y := b / 2
  have hy : y ∈ Ioo 0 b := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hry : ∀ᶠ r in 𝓝[>] 0, r < y := nhdsWithin_le_nhds (gt_mem_nhds hy.1)
  have hrμ : ∀ᶠ r in 𝓝[>] 0, L - 1 < μ r := hlim (lt_mem_nhds (by linarith))
  have hrlog : ∀ᶠ r in 𝓝[>] 0, Real.log r < (L - 1 - g y) / c :=
    Real.tendsto_log_nhdsGT_zero (eventually_lt_atBot _)
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < y ∧ L - 1 < μ r ∧
      Real.log r < (L - 1 - g y) / c := hrpos.and (hry.and (hrμ.and hrlog))
  obtain ⟨r, hr0, hry', hrμ', hrlog'⟩ := hev.exists
  have hrgy := hmono ⟨hr0, hry'.trans hy.2⟩ hy hry'.le
  have hrlog'' := (lt_div_iff₀ hc).mp hrlog'
  dsimp [g] at hrgy hrlog''
  linarith only [hrμ', hrlog'', hrgy, mul_comm c (Real.log r)]

/-- An omitted candidate slope admits a positive uniform derivative bound
whenever the branch is near that slope. Its finite limit lies among the
allowed slopes. -/
theorem limit_mem_of_local_slope_gap {μ μ' : ℝ → ℝ} {S : Set ℝ} {L b : ℝ} (hb : 0 < b)
    (hd : ∀ r ∈ Ioo 0 b, HasDerivAt μ (μ' r) r) (hlim : Tendsto μ (𝓝[>] 0) (𝓝 L))
    (hgap : ∀ ℓ ∉ S, ∃ c > 0, ∃ δ > 0, ∀ r ∈ Ioo 0 b, μ r ∈ Ioo (ℓ - δ) (ℓ + δ) → c ≤ r * μ' r) :
    L ∈ S := by
  by_contra hL
  obtain ⟨c, hc, δ, hδ, h⟩ := hgap L hL
  have hnear : {r | μ r ∈ Ioo (L - δ) (L + δ)} ∈ 𝓝[>] 0 :=
    hlim (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨b', hb', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hm : 0 < min b b' := lt_min hb hb'
  have hsmall (r : ℝ) (hr : r ∈ Ioo 0 (min b b')) : r ∈ Ioo 0 b :=
    ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  exact not_tendsto_nhdsGT_of_deriv_ge_const_div hc hm (fun r hr => hd r (hsmall r hr))
    (fun r hr => h r (hsmall r hr) (hsub ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩)) hlim

/-- A nonnegative branch with nonnegative speed has a finite limit at the
degenerate end of the rescaled interval. -/
theorem exists_finite_right_limit_of_nonneg_derivative {μ μ' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : ∀ r ∈ Ioo 0 b, HasDerivAt μ (μ' r) r) (hμ : ∀ r ∈ Ioo 0 b, 0 ≤ μ r)
    (hμ' : ∀ r ∈ Ioo 0 b, 0 ≤ μ' r) :
    ∃ L : ℝ, Tendsto μ (𝓝[>] 0) (𝓝 L) ∧ 0 ≤ L := by
  have hm : MonotoneOn μ (Ioo 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
    · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hd r hr).deriv]
      exact hμ' r hr
  let S := μ '' Ioo 0 b
  have hnon : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hlow : BddBelow S := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hμ r hr⟩
  exact ⟨sInf S, hm.tendsto_nhdsWithin_Ioo_right hnon hlow,
    le_csInf (hnon.image _) (by rintro _ ⟨r, hr, rfl⟩; exact hμ r hr)⟩

end PeriodicAcoustic
