import PeriodicAcoustic.Class24DyadicScaleMargins
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A single initial cutoff absorbs both polynomial cutoff losses and
geometric stage losses in the linear exponential tail. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class24

theorem exists_uniform_scaled_dyadic_damping
    (A R a : ℝ) (p : ℕ) (hA : 0 ≤ A) (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ K₀ ≥ (1 : ℝ), ∀ j : ℕ, A*K₀^p*R^j*Real.exp (-a*K₀*dyadicCubicScale j) ≤ 1/2 := by
  obtain ⟨m,hm,hCubic⟩ := exists_pos_le_dyadicCubicScale
  let q (j : ℕ) := R^j*Real.exp (-a*dyadicCubicScale j)
  let Z := ∑' j, q j
  let w := a*m
  have hw : 0 < w := mul_pos ha hm
  have hq (j : ℕ) : 0 ≤ q j := mul_nonneg (pow_nonneg hR _) (Real.exp_nonneg _)
  have hSum : Summable q := by
    simpa only [q,dyadicCubicScale,mul_div_assoc] using summable_geometric_mul_exp_neg_dyadic_cubic R a hR ha
  have hZ : 0 ≤ Z := tsum_nonneg hq
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) w hw).const_mul (A*Z*Real.exp w)
  have hEq (x : ℝ) :
      (A*Z*Real.exp w)*(x^(p : ℝ)*Real.exp (-w*x)) = A*Z*(x^p*Real.exp (-(x-1)*w)) := by
    rw [Real.rpow_natCast]
    have he : Real.exp (-(x-1)*w) = Real.exp w*Real.exp (-w*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hT' : Tendsto (fun x : ℝ => A*Z*(x^p*Real.exp (-(x-1)*w))) atTop (𝓝 0) := by
    simpa only [hEq,mul_zero] using hT
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.1 hT').2 (1/2) (by norm_num))
  let K₀ := max 1 K
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  have hSmall := hK K₀ (le_max_right _ _)
  refine ⟨K₀,hK₀,fun j => ?_⟩
  have hExp : Real.exp (-a*K₀*dyadicCubicScale j) =
      Real.exp (-a*dyadicCubicScale j)*Real.exp (-(K₀-1)*(a*dyadicCubicScale j)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hLe : Real.exp (-(K₀-1)*(a*dyadicCubicScale j)) ≤ Real.exp (-(K₀-1)*w) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (hCubic j) ha.le)
      (neg_nonpos.mpr (sub_nonneg.mpr hK₀))
  calc
    _ = (A*K₀^p)*q j*Real.exp (-(K₀-1)*(a*dyadicCubicScale j)) := by rw [hExp]; dsimp only [q]; ring
    _ ≤ (A*K₀^p)*Z*Real.exp (-(K₀-1)*w) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Summable.le_tsum hSum j (fun k _ => hq k))
        (mul_nonneg hA (pow_nonneg (zero_le_one.trans hK₀) _))) hLe (Real.exp_nonneg _)
        (mul_nonneg (mul_nonneg hA (pow_nonneg (zero_le_one.trans hK₀) _)) hZ)
    _ = A*Z*(K₀^p*Real.exp (-(K₀-1)*w)) := by ring
    _ ≤ _ := hSmall.le

end PeriodicAcoustic.Class24
