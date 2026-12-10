import PeriodicAcoustic.Class71OpticalAnalyticExceptions

/-! Finite-exception transfer from the unit parameter interval to a
compact interval of physical scales. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class71

def opticalScaleIntervalParam (d₀ d₁ : ℝ) (t : ℝ) : ℝ :=
  d₀+(d₁-d₀)*t

theorem opticalScaleIntervalParam_mem (d₀ d₁ : ℝ) (hD : d₀ ≤ d₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : opticalScaleIntervalParam d₀ d₁ t ∈ Icc d₀ d₁ := by
  have hp := mul_nonneg (sub_nonneg.mpr hD) ht.1
  have hq := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hD)
  dsimp only [opticalScaleIntervalParam]
  constructor <;> linarith

theorem opticalFlatScales_finite_on_interval (A : ℝ → Field) (d₀ d₁ : ℝ) (hD : d₀ < d₁)
    {I : Set ℝ} (hI : IsPreconnected I) (hJ : Icc (0 : ℝ) 1 ⊆ I)
    (k₀ : Phase) (L : ∀ k : Phase, AnalyticFibreList (A ∘ opticalScaleIntervalParam d₀ d₁) I k)
    (hAnchor : NoFlatOn (A d₀) univ) (C M : ℝ) (hC : 0 ≤ C)
    (hFinite : ∀ k B, {i | (L k).branch i 0 ≤ B}.Finite)
    (hNonneg : ∀ k i t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ (L k).branch i t)
    (hSpeed : ∀ k i t, t ∈ Icc (0 : ℝ) 1 →
      |deriv ((L k).branch i) t| ≤ C*(1+(L k).branch i t))
    (hHigh : ∀ d ∈ Icc d₀ d₁, NoFlatOn (A d) (Ioi M)) :
    {d ∈ Icc d₀ d₁ | ∃ E, Flat (A d) E}.Finite := by
  let p := opticalScaleIntervalParam d₀ d₁
  have h0 : NoFlatOn ((A ∘ p) 0) univ := by
    simpa only [p,Function.comp_apply,opticalScaleIntervalParam,mul_zero,add_zero] using hAnchor
  have hF := opticalFlatScales_finite_of_analyticLists (A ∘ p) hI hJ k₀ L h0 C M hC hFinite hNonneg hSpeed
    (fun t ht => hHigh (p t) (opticalScaleIntervalParam_mem d₀ d₁ hD.le ht))
  apply (hF.image p).subset
  rintro d ⟨hd,E,hE⟩
  let t := (d-d₀)/(d₁-d₀)
  have hPos : 0 < d₁-d₀ := sub_pos.mpr hD
  have ht : t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hd.1) hPos.le,?_⟩
    exact (div_le_one₀ hPos).2 (sub_le_sub_right hd.2 _)
  have hdt : p t = d := by
    dsimp only [p,opticalScaleIntervalParam,t]
    rw [mul_div_cancel₀ _ hPos.ne']
    ring
  exact ⟨t,⟨ht,E,by change Flat (A (p t)) E; rwa [hdt]⟩,hdt⟩

end PeriodicAcoustic.Class71

