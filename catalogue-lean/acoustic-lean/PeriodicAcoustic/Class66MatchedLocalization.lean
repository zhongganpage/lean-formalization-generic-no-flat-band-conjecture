import PeriodicAcoustic.Class66MatchedSignedHeight
import PeriodicAcoustic.Class60FullLocalizationError
import PeriodicAcoustic.Class60FullFarAxial

/-! Increasing the matched height leaves the exact reference
localization error and the far-row signed form unchanged. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class66

open Class60

attribute [local instance] circleHaarMeasureSpace

/-- The matched height scales each opposite-sign coupling by the
reference-to-actual height ratio. Same-sign couplings are unchanged. -/
theorem matchedReferenceSignedEntry_eq_mul (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : θ₀ ≠ 0) (hθ : θ ≠ 0) (n m : Index) :
    matchedReferenceSignedEntry A a θ₀ θ n m =
      ((if axialMomentumSign a (n 0) = axialMomentumSign a (m 0) then (1 : ℝ) else θ₀/θ) : ℂ) *
        stationarySignedFourierEntry A a θ₀ n m := by
  rw [← matchedReferenceSignedEntry_at_reference A a θ₀ hθ₀]
  unfold matchedReferenceSignedEntry
  rw [matchedSignedFactor_eq _ _ _ _ θ₀ θ hθ, matchedSignedFactor_eq _ _ _ _ θ₀ θ₀ hθ₀]
  let s := axialMomentumSign a (n 0)
  let t := axialMomentumSign a (m 0)
  by_cases h : s = t
  · have he : axialMomentumSign a (n 0) = axialMomentumSign a (m 0) := h
    simp [he]
  · have hn : axialMomentumSign a (n 0) ≠ axialMomentumSign a (m 0) := h
    have hz : s+t = 0 := by
      dsimp only [s,t]
      by_cases h₁ : 0 ≤ axialMomentum a (n 0) <;> by_cases h₂ : 0 ≤ axialMomentum a (m 0)
      · exact False.elim (hn (by simp [axialMomentumSign,h₁,h₂]))
      · norm_num [axialMomentumSign,h₁,h₂]
      · norm_num [axialMomentumSign,h₁,h₂]
      · exact False.elim (hn (by simp [axialMomentumSign,h₁,h₂]))
    dsimp only [s,t] at hz
    simp only [hn,ite_false,hz,zero_div,zero_mul,Complex.ofReal_zero,zero_add]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hθ₀, Complex.ofReal_ne_zero.mpr hθ]

def matchedReferenceSignedFourierTerm (A : TrigTensor) (a θ₀ θ : ℝ)
    (f : Index → ℂ) (n g : Index) : ℝ :=
  (conj (f n)*matchedReferenceSignedEntry A a θ₀ θ n (n-g)*f (n-g)).re

def matchedReferenceSignedFourierForm (A : TrigTensor) (a θ₀ θ : ℝ) (f : Index → ℂ) : ℝ :=
  ∑ g ∈ stationaryShifts A, ∑' n : Index, matchedReferenceSignedFourierTerm A a θ₀ θ f n g

private theorem matchedReferenceSignedFourierTerm_eq_mul (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : θ₀ ≠ 0) (hθ : θ ≠ 0) (f : Index → ℂ) (n g : Index) :
    matchedReferenceSignedFourierTerm A a θ₀ θ f n g =
      (if axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0) then (1 : ℝ) else θ₀/θ) *
        stationarySignedFourierTerm A a θ₀ f n g := by
  let w := if axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0) then (1 : ℝ) else θ₀/θ
  have hEntry : matchedReferenceSignedEntry A a θ₀ θ n (n-g) =
      (w : ℂ)*stationarySignedFourierEntry A a θ₀ n (n-g) := by
    by_cases hSign : axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0)
    · simpa only [w,ite_eq_left hSign,Complex.ofReal_one] using
        matchedReferenceSignedEntry_eq_mul A a θ₀ θ hθ₀ hθ n (n-g)
    · simpa only [w,ite_eq_right hSign,Complex.ofReal_div] using
        matchedReferenceSignedEntry_eq_mul A a θ₀ θ hθ₀ hθ n (n-g)
  change (conj (f n)*matchedReferenceSignedEntry A a θ₀ θ n (n-g)*f (n-g)).re = _
  rw [hEntry]
  rw [show conj (f n)*((w : ℂ)*stationarySignedFourierEntry A a θ₀ n (n-g))*f (n-g) =
    (w : ℂ)*(conj (f n)*stationarySignedFourierEntry A a θ₀ n (n-g)*f (n-g)) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,stationarySignedFourierTerm,w]

private theorem matchedReferenceSignedFourierTerm_mask (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : θ₀ ≠ 0) (hθ : θ ≠ 0) (f : Index → ℂ) (ψ : ℝ → ℝ) (n g : Index) :
    matchedReferenceSignedFourierTerm A a θ₀ θ (axialFourierMask ψ f) n g =
      (ψ (n 0 : ℝ)*ψ ((n-g) 0 : ℝ))*matchedReferenceSignedFourierTerm A a θ₀ θ f n g := by
  rw [matchedReferenceSignedFourierTerm_eq_mul A a θ₀ θ hθ₀ hθ,
    matchedReferenceSignedFourierTerm_eq_mul A a θ₀ θ hθ₀ hθ, stationarySignedFourierTerm_mask]
  ring

private theorem matchedReferenceSignedFourierTerm_mask_summable (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (u : formGraph 0) (g : Index)
    (ψ : ℝ → ℝ) (hψ : ∀ t, |ψ t| ≤ 1) :
    Summable fun n => matchedReferenceSignedFourierTerm A a θ₀ θ
      (axialFourierMask ψ (mFourierCoeff (formGraphValue 0 u))) n g := by
  have hpos := hθ₀.trans_le hθ
  apply (stationarySignedFourierTerm_summable_norm A a θ₀ hθ₀.ne' u g).of_norm_bounded
  intro n
  rw [matchedReferenceSignedFourierTerm_eq_mul A a θ₀ θ hθ₀.ne' hpos.ne', norm_mul,
    stationarySignedFourierTerm_mask, norm_mul]
  have hw : ‖if axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0) then (1 : ℝ) else θ₀/θ‖ ≤ 1 := by
    split
    · simp
    · rw [Real.norm_of_nonneg (div_nonneg hθ₀.le hpos.le)]
      exact (div_le_one hpos).mpr hθ
  have hm : ‖ψ (n 0 : ℝ)*ψ ((n-g) 0 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hψ _) (abs_nonneg _) (hψ _)
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw).trans
    (mul_le_of_le_one_left (norm_nonneg _) hm)

private theorem axial_lag_le_band (A : TrigTensor) (n g : Index) (hg : g ∈ stationaryShifts A) :
    |(n 0 : ℝ) - ((n-g) 0 : ℝ)| ≤ stationaryAxialBand A := by
  have h : |(g 0 : ℝ)| ≤ stationaryAxialBand A := Finset.single_le_sum (fun q _ => abs_nonneg (q 0 : ℝ)) hg
  simpa only [Pi.sub_apply,Int.cast_sub,sub_sub_cancel] using h

/-- The IMS error at any matched height is exactly the original
reference-height error. -/
theorem matchedReferenceSignedFourierForm_localization (A : TrigTensor) (a θ₀ θ N : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hN : 0 < N) (hBand : stationaryAxialBand A + |a| ≤ N)
    (u : formGraph 0) :
    let f := mFourierCoeff (formGraphValue 0 u)
    matchedReferenceSignedFourierForm A a θ₀ θ f =
      matchedReferenceSignedFourierForm A a θ₀ θ (axialFourierMask (axialCutoffLow N) f) +
      matchedReferenceSignedFourierForm A a θ₀ θ (axialFourierMask (axialCutoffHigh N) f) +
      stationaryFourierLocalizationError A a θ₀ N f := by
  let f := mFourierCoeff (formGraphValue 0 u)
  have hpos := hθ₀.trans_le hθ
  change matchedReferenceSignedFourierForm A a θ₀ θ f = _
  unfold matchedReferenceSignedFourierForm stationaryFourierLocalizationError
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  let F (n : Index) := matchedReferenceSignedFourierTerm A a θ₀ θ (axialFourierMask (axialCutoffLow N) f) n g
  let G (n : Index) := matchedReferenceSignedFourierTerm A a θ₀ θ (axialFourierMask (axialCutoffHigh N) f) n g
  let H (n : Index) := axialCutoffDefect N (n 0 : ℝ) ((n-g) 0 : ℝ) *
    stationarySignedFourierTerm A a θ₀ f n g
  have hF : Summable F := matchedReferenceSignedFourierTerm_mask_summable A a θ₀ θ hθ₀ hθ u g _
    (fun _ => Real.abs_cos_le_one _)
  have hG : Summable G := matchedReferenceSignedFourierTerm_mask_summable A a θ₀ θ hθ₀ hθ u g _
    (fun _ => Real.abs_sin_le_one _)
  have hH : Summable H := stationaryFourierLocalizationError_summable A a θ₀ N hθ₀.ne' u g
  change _ = (∑' n, F n)+(∑' n, G n)+∑' n, H n
  rw [← hF.tsum_add hG,← (hF.add hG).tsum_add hH]
  apply tsum_congr
  intro n
  have hTerm : H n = axialCutoffDefect N (n 0 : ℝ) ((n-g) 0 : ℝ) *
      matchedReferenceSignedFourierTerm A a θ₀ θ f n g := by
    rw [matchedReferenceSignedFourierTerm_eq_mul A a θ₀ θ hθ₀.ne' hpos.ne']
    by_cases hSign : axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0)
    · simp [H,hSign]
    · have hn : |(n 0 : ℝ)| ≤ N := le_of_not_gt (fun hn =>
        hSign (axialMomentumSign_eq_of_band_of_outer hBand (axial_lag_le_band A n g hg) (Or.inl hn)))
      have hm : |((n-g) 0 : ℝ)| ≤ N := le_of_not_gt (fun hm =>
        hSign (axialMomentumSign_eq_of_band_of_outer hBand (axial_lag_le_band A n g hg) (Or.inr hm)))
      dsimp only [H]
      rw [axialCutoffDefect_eq_zero_of_inner hN hn hm,zero_mul,zero_mul]
  rw [show F n = _ from matchedReferenceSignedFourierTerm_mask A a θ₀ θ hθ₀.ne' hpos.ne' _ _ n g,
    show G n = _ from matchedReferenceSignedFourierTerm_mask A a θ₀ θ hθ₀.ne' hpos.ne' _ _ n g,
    hTerm,axialCutoffDefect_eq_sub_products]
  ring

/-- The sine exterior mask kills every changed opposite-sign coupling. -/
theorem matchedReferenceSignedFourierForm_high_eq_reference (A : TrigTensor)
    (a θ₀ θ N : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hN : 0 < N)
    (hBand : stationaryAxialBand A + |a| ≤ N) (f : Index → ℂ) :
    matchedReferenceSignedFourierForm A a θ₀ θ (axialFourierMask (axialCutoffHigh N) f) =
      stationarySignedFourierForm A a θ₀ (axialFourierMask (axialCutoffHigh N) f) := by
  unfold matchedReferenceSignedFourierForm stationarySignedFourierForm
  apply Finset.sum_congr rfl
  intro g hg
  apply tsum_congr
  intro n
  rw [matchedReferenceSignedFourierTerm_eq_mul A a θ₀ θ hθ₀.ne' (hθ₀.trans_le hθ).ne']
  by_cases hSign : axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0)
  · rw [ite_eq_left hSign,one_mul]
    rfl
  · have hn : |(n 0 : ℝ)| ≤ N := le_of_not_gt (fun hn =>
      hSign (axialMomentumSign_eq_of_band_of_outer hBand (axial_lag_le_band A n g hg) (Or.inl hn)))
    have hZero := axialFourierMask_high_eq_zero_of_inner hN f n hn
    simp only [stationarySignedFourierTerm,hZero,map_zero,zero_mul,Complex.zero_re,mul_zero]

end PeriodicAcoustic.Class66
