import PeriodicAcoustic.Class21AnalyticTail

/-! The weak transverse scale keeps a uniform positive width surplus
after paying the actual anisotropic gauge costs. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21

theorem norm_weakTransverseGaugeHop_le
    (F : (Fin 2 → ℂ) → ℂ) (D : ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ)
    (ξ : Fin 2 → ℂ) (h d : ℝ) (hh : 0 < h) (hd : 0 ≤ d)
    (K : Fin 2 → ℝ) (g : Fin 2 → ℤ)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt F (D t) (transverseHopPath ξ h (fun _ => d) g t))
    (hCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2*Real.pi*|(D t (Pi.single j (1 : ℂ))).re| ≤ K j) :
    ‖Complex.exp ((F ξ-F (ξ-scaledTransverseHop h (fun _ => d) g))/(h : ℂ))‖ ≤
      Real.exp (∑ j, (d*K j)*|(g j : ℝ)|) := by
  simpa only [one_mul,mul_one,gaugeAngularCost,div_one] using
    norm_gaugeHop_le F D ξ h 1 hh zero_lt_one (fun _ => d) K (fun _ => hd) g hDiff hCap

theorem exists_weakTransverseGaugeWidth_margin
    (γ K : Fin 2 → ℝ) (hγ : ∀ j, 0 < γ j) (hK : ∀ j, 0 ≤ K j) :
    ∃ d₀ > 0, d₀ ≤ 1 ∧ ∃ δ > 0, ∀ d ∈ Icc 0 d₀, ∀ j, δ+d*K j ≤ γ j := by
  let γmin := min (γ 0) (γ 1)
  let Ksum := ∑ j, K j
  let δ := γmin/2
  let d₀ := min 1 (δ/(1+Ksum))
  have hγmin : 0 < γmin := lt_min (hγ 0) (hγ 1)
  have hKsum : 0 ≤ Ksum := Finset.sum_nonneg fun j _ => hK j
  have hδ : 0 < δ := half_pos hγmin
  have hd₀ : 0 < d₀ := lt_min zero_lt_one (div_pos hδ (by positivity))
  refine ⟨d₀,hd₀,min_le_left _ _,δ,hδ,fun d hd j => ?_⟩
  have hKj : K j ≤ Ksum := Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ j)
  have hδ' : d*(1+Ksum) ≤ δ := (le_div_iff₀ (by positivity : 0 < 1+Ksum)).mp
    (hd.2.trans (min_le_right _ _))
  have hγj : γmin ≤ γ j := by
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hj : d*K j ≤ d*(1+Ksum) := mul_le_mul_of_nonneg_left (hKj.trans (by linarith)) hd.1
  calc
    δ+d*K j ≤ δ+δ := by simpa only [add_comm] using add_le_add_left (hj.trans hδ') δ
    _ = γmin := by dsimp only [δ]; ring
    _ ≤ γ j := hγj

end PeriodicAcoustic.Class70
