import PeriodicAcoustic.Class20ExteriorOpticalSlope
import PeriodicAcoustic.Class20ExteriorPrincipalSymbol

/-! The literal smooth exterior slope gives a quantitative principal
symbol gap uniformly away from the characteristic oval. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

/-- The exterior interpolation has uniform signed optical separation
both on bounded momentum ranges and in the large-momentum region. -/
theorem exists_uniformExteriorOpticalGap {κ K ε : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ J v : ℝ, 0 ≤ J → ε ≤ |J-1| → κ*J ≤ v → v ≤ K*J →
        δ*(1+J) ≤ layeredExteriorOpticalSlope κ K J v+v ∧
        δ*(1+J) ≤ |layeredExteriorOpticalSlope κ K J v-v| := by
  let R : ℝ := 4/κ
  have hR : 0 < R := by dsimp [R]; positivity
  have hKR : R ≤ K*R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hR.le
  let P : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ R ∧ ε ≤ |p.1-1| ∧ κ*p.1 ≤ p.2 ∧ p.2 ≤ K*p.1}
  let s (p : ℝ × ℝ) := layeredExteriorOpticalSlope κ K p.1 p.2
  let m (p : ℝ × ℝ) := min (s p+p.2) |s p-p.2|
  have hs : Continuous s := continuous_layeredExteriorOpticalSlope hκ hκ₁ hK
  have hm : Continuous m := (hs.add continuous_snd).min ((hs.sub continuous_snd).abs)
  have hClosed : IsClosed P :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.sub continuous_const).abs).inter
          ((isClosed_le (continuous_const.mul continuous_fst) continuous_snd).inter
            (isClosed_le continuous_snd (continuous_const.mul continuous_fst)))))
  have hP : IsCompact P := (isCompact_closedBall (0 : ℝ × ℝ) (K*R)).of_isClosed_subset hClosed <| by
    intro x hx
    rcases hx with ⟨hJ₀,hJ,_,hv,hv'⟩
    have hv₀ := (mul_nonneg hκ.le hJ₀).trans hv
    have hKv := hv'.trans (mul_le_mul_of_nonneg_left hJ (zero_le_one.trans hK))
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hJ₀,abs_of_nonneg hv₀]
    exact max_le (hJ.trans hKR) hKv
  have hMP (p : ℝ × ℝ) (hp : p ∈ P) : 0 < m p := by
    rcases hp with ⟨hJ₀,_,hOff,hv,hv'⟩
    have hv₀ := (mul_nonneg hκ.le hJ₀).trans hv
    have hNe : p.1 ≠ 1 := by
      intro he
      rw [he,sub_self,abs_zero] at hOff
      linarith
    rcases lt_or_gt_of_ne hNe with h | h
    · have he := lt_layeredExteriorOpticalSlope_below hκ hκ₁ hJ₀ h hv'
      have hMinus : 0 < s p-p.2 := sub_pos.mpr he
      have hPlus : 0 < s p+p.2 := add_pos_of_pos_of_nonneg (hv₀.trans_lt he) hv₀
      exact lt_min hPlus (abs_pos.mpr hMinus.ne')
    · have he := layeredExteriorOpticalSlope_pos_lt_above hκ hκ₁ hK h hv
      exact lt_min (add_pos_of_pos_of_nonneg he.1 hv₀) (abs_pos.mpr (sub_neg.mpr he.2).ne)
  have hUniform : ∃ C > (0 : ℝ), ∀ p ∈ P, C ≤ m p := by
    by_cases h : P.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hP.exists_isMinOn h hm.continuousOn
      exact ⟨m p,hMP p hp,fun y hy => hmin hy⟩
    · exact ⟨1,zero_lt_one,fun p hp => False.elim (h ⟨p,hp⟩)⟩
  obtain ⟨C,hC,hMin⟩ := hUniform
  let δ := min 1 (min (C/(1+R)) (κ/4))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδC : δ ≤ C/(1+R) := (min_le_right _ _).trans (min_le_left _ _)
  have hδκ : δ ≤ κ/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,min_le_left _ _,fun J v hJ₀ hOff hv hv' => ?_⟩
  by_cases hJ : J ≤ R
  · have hJv : (J,v) ∈ P := ⟨hJ₀,hJ,hOff,hv,hv'⟩
    have hDB : δ*(1+J) ≤ C :=
      (mul_le_mul_of_nonneg_left (by linarith : 1+J ≤ 1+R) hδ.le).trans
        ((le_div_iff₀ (by positivity : 0 < 1+R)).mp hδC)
    have hBoth := hDB.trans (hMin (J,v) hJv)
    exact ⟨hBoth.trans (min_le_left _ _),hBoth.trans (min_le_right _ _)⟩
  · have hLarge : 4 < κ*J := by
      have h := (div_lt_iff₀ hκ).mp (lt_of_not_ge hJ)
      simpa only [mul_comm] using h
    have hκJ := mul_le_mul_of_nonneg_right hκ₁ hJ₀
    have hJ₁ : 1 ≤ J := by linarith
    have hv₄ : 4 ≤ v := hLarge.le.trans hv
    have hScale : δ*(1+J) ≤ v/2 := by
      calc
        _ ≤ (κ/4)*(1+J) := mul_le_mul_of_nonneg_right hδκ (by positivity)
        _ ≤ κ*J/2 := by nlinarith [mul_le_mul_of_nonneg_left hJ₁ hκ.le]
        _ ≤ _ := by linarith
    rw [layeredExteriorOpticalSlope_eq_one_high hLarge.le,abs_of_nonpos (by linarith : 1-v ≤ 0)]
    constructor <;> linarith

/-- The real exterior principal symbol is uniformly elliptic of
order two away from the oval. -/
theorem exists_uniformExteriorPrincipalEllipticity {κ K ε : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ η J v : ℝ, 0 ≤ J → ε ≤ |J-1| → κ*J ≤ v → v ≤ K*J →
        δ^2*(1+η^2+J^2) ≤ ‖exteriorPrincipalSymbol η (layeredExteriorOpticalSlope κ K J v) v‖ := by
  obtain ⟨δ,hδ,hδ₁,hGap⟩ := exists_uniformExteriorOpticalGap hκ hκ₁ hK hε
  refine ⟨δ,hδ,fun η J v hJ hOff hv hv' => ?_⟩
  obtain ⟨hPlus,hMinus⟩ := hGap J v hJ hOff hv hv'
  exact norm_exteriorPrincipalSymbol_ge η _ v J hδ hδ₁ hJ hPlus hMinus

end PeriodicAcoustic.Class20
