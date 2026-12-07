import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter Set
open scoped Topology

namespace FlatBands

/-- The possible slopes for a perturbation in one coordinate. -/
def axialSpectrum (k : ℝ) : Set ℝ :=
  range fun n : ℤ => (2 * Real.pi * (n : ℝ) + k) ^ 2

theorem isClosed_axialSpectrum (k : ℝ) : IsClosed (axialSpectrum k) := by
  have hm : IsClosedMap (fun x : ℝ => 2 * Real.pi * x) := by
    simpa only [smul_eq_mul] using (isClosedMap_smul₀ (E := ℝ) (2 * Real.pi))
  have hclosed : IsClosedMap (fun x : ℝ => (2 * Real.pi * x + k) ^ 2) :=
    (isClosedMap_pow ℝ 2).comp <|
      (Homeomorph.addRight k).isClosedMap.comp hm
  simpa only [axialSpectrum, ← Set.range_comp, Function.comp_def] using
    hclosed _ Real.isClosed_range_intCast

theorem axialSpectrum_zero_disjoint_pi : Disjoint (axialSpectrum 0) (axialSpectrum Real.pi) := by
  rw [Set.disjoint_left]
  rintro x ⟨n, rfl⟩ ⟨m, hm⟩
  have hp : 0 < Real.pi := Real.pi_pos
  have h : ((2 * (m : ℝ) + 1) ^ 2 - (2 * (n : ℝ)) ^ 2) * Real.pi ^ 2 = 0 := by
    linear_combination hm
  have hs : (2 * (m : ℝ) + 1) ^ 2 = (2 * (n : ℝ)) ^ 2 := by
    rcases mul_eq_zero.mp h with hh | hh
    · linarith
    · exact ((pow_pos hp 2).ne' hh).elim
  have hsInt : (2 * m + 1) ^ 2 = (2 * n) ^ 2 := by exact_mod_cast hs
  have hleft : ((2 * m + 1) * (2 * m + 1)) % 4 = 1 := by
    have ht : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
    rw [ht]
    omega
  have hright : ((2 * n) * (2 * n)) % 4 = 0 := by
    have ht : (2 * n) * (2 * n) = 4 * (n * n) := by ring
    rw [ht]
    omega
  have hmod := congrArg (fun a : ℤ => a % 4) hsInt
  change (2 * m + 1) ^ 2 % 4 = (2 * n) ^ 2 % 4 at hmod
  simp only [pow_two, hleft, hright, one_ne_zero] at hmod

/-- The rescaled energies converge when nonnegative and monotone on the positive axis. -/
theorem exists_rescaled_limit (μ : ℝ → ℝ) (hnonneg : ∀ r > 0, 0 ≤ μ r)
    (hmono : MonotoneOn μ (Ioi 0)) : ∃ l, Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  let f : Ioi (0 : ℝ) → ℝ := fun r => μ r
  have hm : Monotone f := fun a b hab => hmono a.2 b.2 hab
  have hb : BddBelow (range f) := ⟨0, by rintro _ ⟨r, rfl⟩; exact hnonneg r r.2⟩
  refine ⟨⨅ r, f r, ?_⟩
  rw [← map_coe_Ioi_atBot (0 : ℝ), tendsto_map'_iff]
  exact tendsto_atBot_ciInf hm hb

/-- A finite right limit precludes a derivative bound of the form c/r
uniformly for small positive r. The mean value theorem on [r/2,r] suffices. -/
theorem not_uniform_gap_derivative {μ : ℝ → ℝ} {l c ρ : ℝ}
    (hlim : Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 l))
    (hdiff : ∀ r > 0, DifferentiableAt ℝ μ r)
    (hc : 0 < c) (hρ : 0 < ρ)
    (hder : ∀ r ∈ Ioo (0 : ℝ) ρ, c ≤ r * deriv μ r) : False := by
  have hnear := hlim.eventually (Metric.ball_mem_nhds l (show 0 < c / 8 by linarith))
  obtain ⟨η, hη, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let r := min ρ η / 2
  have hr : 0 < r := div_pos (lt_min hρ hη) (by norm_num)
  have hrmin : r < min ρ η := by dsimp [r]; linarith [lt_min hρ hη]
  have hrρ : r < ρ := hrmin.trans_le (min_le_left _ _)
  have hrη : r < η := hrmin.trans_le (min_le_right _ _)
  have hrhalf : 0 < r / 2 := by positivity
  have hhalf : r / 2 < r := by linarith
  have hcont : ContinuousOn μ (Icc (r / 2) r) := fun x hx =>
    (hdiff x (hrhalf.trans_le hx.1)).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ μ (Ioo (r / 2) r) := fun x hx =>
    (hdiff x (hrhalf.trans hx.1)).differentiableWithinAt
  obtain ⟨x, hx, heq⟩ := exists_deriv_eq_slope μ hhalf hcont hdiffOn
  have hxpos := hrhalf.trans hx.1
  have hd := hder x ⟨hxpos, hx.2.trans hrρ⟩
  have hp : 0 ≤ deriv μ x := by
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg hxpos hn]
  have hbig : c ≤ r * deriv μ x := hd.trans (mul_le_mul_of_nonneg_right hx.2.le hp)
  have hmul := (eq_div_iff (sub_ne_zero.mpr hhalf.ne')).mp heq
  have hra : |μ r - l| < c / 8 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hnear (show r ∈ Ioo 0 η from ⟨hr, hrη⟩)
  have hrb : |μ (r / 2) - l| < c / 8 := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      hnear (show r / 2 ∈ Ioo 0 η from ⟨hrhalf, hhalf.trans hrη⟩)
  nlinarith [(abs_lt.mp hra).2, (abs_lt.mp hrb).1]

/-- The numerical part of the Fourier gap argument. The gap estimate furnishes
the lower derivative bound. -/
theorem rescaled_limit_mem_of_gap_estimate {μ : ℝ → ℝ} {S : Set ℝ} {l : ℝ}
    (hS : IsClosed S) (hlim : Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 l))
    (hdiff : ∀ r > 0, DifferentiableAt ℝ μ r)
    (hgap : ∀ δ > 0, ∃ c > 0, ∀ r > 0,
      (∀ E ∈ S, δ ≤ dist (μ r) E) → c ≤ r * deriv μ r) :
    l ∈ S := by
  by_contra hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl l hn
  have hsep (E : ℝ) (hE : E ∈ S) : ε ≤ dist E l := by
    by_contra! hl
    exact (hball (Metric.mem_ball.mpr hl)) hE
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨c, hc, hbound⟩ := hgap (ε / 2) hε₂
  obtain ⟨ρ, hρ, hclose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    hlim.eventually (Metric.ball_mem_nhds l hε₂)
  apply not_uniform_gap_derivative hlim hdiff hc hρ
  intro r hr
  apply hbound r hr.1
  intro E hE
  have ht := dist_triangle E (μ r) l
  rw [dist_comm E (μ r)] at ht
  have hnear := Metric.mem_ball.mp (hclose hr)
  linarith [hsep E hE]

/-- Given the form estimates for a rescaled branch, its limiting slope exists
and belongs to the axial spectrum. -/
theorem axial_slope_of_gap_estimate (k : ℝ) (branch : ℝ → ℝ)
    (hnonneg : ∀ r > 0, 0 ≤ r * branch r⁻¹)
    (hdiff : ∀ r > 0, DifferentiableAt ℝ (fun t => t * branch t⁻¹) r)
    (hder : ∀ r > 0, 0 ≤ deriv (fun t => t * branch t⁻¹) r)
    (hgap : ∀ δ > 0, ∃ c > 0, ∀ r > 0,
      (∀ E ∈ axialSpectrum k, δ ≤ dist (r * branch r⁻¹) E) →
      c ≤ r * deriv (fun t => t * branch t⁻¹) r) :
    ∃ l ∈ axialSpectrum k, Tendsto (fun s => branch s / s) atTop (𝓝 l) := by
  let μ : ℝ → ℝ := fun r => r * branch r⁻¹
  have hmono : MonotoneOn μ (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun r hr => (hdiff r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hdiff r (interior_subset hr)).differentiableWithinAt
    · exact fun r hr => hder r (interior_subset hr)
  obtain ⟨l, hl⟩ := exists_rescaled_limit μ hnonneg hmono
  refine ⟨l, rescaled_limit_mem_of_gap_estimate (isClosed_axialSpectrum k) hl hdiff hgap, ?_⟩
  have hcomp := hl.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  simpa [μ, Function.comp_def, div_eq_mul_inv, mul_comm] using hcomp

end FlatBands
