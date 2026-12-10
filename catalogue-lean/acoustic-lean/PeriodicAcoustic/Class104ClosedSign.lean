import PeriodicAcoustic.PotentialFibre
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Strictness of the two closed lower-form comparisons used in Class 104. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace PeriodicAcoustic.Class104

/-- A multiplier with an almost-everywhere strict upper bound spends
strictly less than its reserve against any nonzero nonnegative mass. -/
theorem integral_multiplier_lt_reserve
    {X : Type*} [MeasurableSpace X] {ν : Measure X} (g f : X → ℝ) (d : ℝ)
    (hf : Integrable f ν) (hgf : Integrable (fun x => g x*f x) ν)
    (hf₀ : ∀ᵐ x ∂ν, 0 ≤ f x) (hg : ∀ᵐ x ∂ν, g x < d)
    (hfpos : 0 < ∫ x, f x ∂ν) :
    (∫ x, g x*f x ∂ν) < d*(∫ x, f x ∂ν) := by
  let G (x : X) := (d-g x)*f x
  have he : G = fun x => d*f x-g x*f x := by
    funext x
    dsimp [G]
    ring
  have hdf : Integrable (fun x => d*f x) ν := hf.const_mul d
  have hG : Integrable G ν := by rw [he]; exact hdf.sub hgf
  have hG₀ : ∀ᵐ x ∂ν, 0 ≤ G x := by
    filter_upwards [hg,hf₀] with x hx hfx
    exact mul_nonneg (sub_nonneg.mpr hx.le) hfx
  have hsupport : ∀ᵐ x ∂ν, x ∈ Function.support f → x ∈ Function.support G := by
    filter_upwards [hg] with x hx hx'
    exact mul_ne_zero (sub_pos.mpr hx).ne' hx'
  have hmass := (integral_pos_iff_support_of_nonneg_ae hf₀ hf).mp hfpos
  have hpos := (integral_pos_iff_support_of_nonneg_ae hG₀ hG).mpr
    (hmass.trans_le (measure_mono_ae hsupport))
  rw [he,integral_sub hdf hgf,integral_const_mul] at hpos
  linarith only [hpos]

/-- A difference-square form on a half-line has no nonzero square
summable null vector when every edge weight is positive. -/
theorem positive_of_halfLine_edge_control
    (u : ℕ → ℂ) (ω : ℂ) (w : ℕ → ℝ) (q : ℝ) (hω : ‖ω‖ = 1)
    (hw : ∀ n, 0 < w n) (hu : Summable (fun n => ‖u n‖^2)) (hu₀ : u ≠ 0)
    (hq : ∀ n, w n*‖u (n+1)-ω*u n‖^2 ≤ q) : 0 < q := by
  by_contra! hbad
  have hz (n : ℕ) : u (n+1) = ω*u n := by
    by_contra hn
    have hnorm : 0 < ‖u (n+1)-ω*u n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    exact (lt_irrefl (0:ℝ)) ((mul_pos (hw n) (sq_pos_of_pos hnorm)).trans_le ((hq n).trans hbad))
  have hconst : ∀ n, ‖u n‖^2 = ‖u 0‖^2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.succ_eq_add_one,hz n,norm_mul,hω,one_mul] using ih
  have hlim : Tendsto (fun n => ‖u n‖^2) atTop (𝓝 (‖u 0‖^2)) := by
    simp_rw [hconst]
    exact tendsto_const_nhds
  have hzero : ‖u 0‖^2 = 0 := tendsto_nhds_unique hlim hu.tendsto_atTop_zero
  apply hu₀
  funext n
  change u n = 0
  have hn : ‖u n‖^2 = 0 := (hconst n).trans hzero
  by_contra hν
  exact (sq_pos_of_pos (norm_pos_iff.mpr hν)).ne' hn

end PeriodicAcoustic.Class104
