import PeriodicAcoustic.Class62LiteralArcWindow

/-! The literal preliminary and sharpened phase tests each certify
disconnected windows below their uniform thresholds. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class62

private theorem not_isPreconnected_of_gap {U : Set ℝ} {a b c : ℝ}
    (ha : a ∈ U) (hc : c ∈ U) (hab : a ≤ b) (hbc : b ≤ c) (hb : b ∉ U) :
    ¬ IsPreconnected U := by
  intro h
  exact hb (h.ordConnected.out ha hc ⟨hab, hbc⟩)

theorem not_isPreconnected_preliminary_horizontalArcWindows_below_cutoff :
    ¬ IsPreconnected (horizontalArcWindow 368 12 ∩ Iio 144579) := by
  let a := energyAtRadiusSum 368 12 381
  let b := energyAtRadiusSum 368 12 (763/2)
  let c := energyAtRadiusSum 368 12 382
  apply not_isPreconnected_of_gap (a := a) (b := b) (c := c)
  · exact ⟨preliminary_horizontalArcWindow_example.2, preliminary_horizontalArcWindow_example.1⟩
  · refine ⟨⟨by norm_num [c, energyAtRadiusSum], ?_⟩, by norm_num [c, energyAtRadiusSum]⟩
    rw [show squareBandRadiusSum 368 12 c = 382 from
      squareBandRadiusSum_energyAtRadiusSum 368 12 382 (by norm_num) (by norm_num) (by norm_num),
      phaseIntegerDistance_eq_round]
    norm_num
  · norm_num [a, b, energyAtRadiusSum]
  · norm_num [b, c, energyAtRadiusSum]
  · rintro ⟨⟨_, hGap⟩, _⟩
    rw [show squareBandRadiusSum 368 12 b = 763/2 from
      squareBandRadiusSum_energyAtRadiusSum 368 12 (763/2) (by norm_num) (by norm_num) (by norm_num),
      phaseIntegerDistance_eq_round] at hGap
    norm_num [round] at hGap

theorem not_isPreconnected_sharpened_horizontalArcWindows_below_cutoff :
    ¬ IsPreconnected (horizontalArcWindow 293 12 ∩ Iio 93166) := by
  let a := energyAtRadiusSum 293 12 306
  let b := energyAtRadiusSum 293 12 (613/2)
  let c := energyAtRadiusSum 293 12 307
  apply not_isPreconnected_of_gap (a := a) (b := b) (c := c)
  · exact ⟨sharpened_horizontalArcWindow_example.2, sharpened_horizontalArcWindow_example.1⟩
  · refine ⟨⟨by norm_num [c, energyAtRadiusSum], ?_⟩, by norm_num [c, energyAtRadiusSum]⟩
    rw [show squareBandRadiusSum 293 12 c = 307 from
      squareBandRadiusSum_energyAtRadiusSum 293 12 307 (by norm_num) (by norm_num) (by norm_num),
      phaseIntegerDistance_eq_round]
    norm_num
  · norm_num [a, b, energyAtRadiusSum]
  · norm_num [b, c, energyAtRadiusSum]
  · rintro ⟨⟨_, hGap⟩, _⟩
    rw [show squareBandRadiusSum 293 12 b = 613/2 from
      squareBandRadiusSum_energyAtRadiusSum 293 12 (613/2) (by norm_num) (by norm_num) (by norm_num),
      phaseIntegerDistance_eq_round] at hGap
    norm_num [round] at hGap

private theorem not_isPreconnected_scaledArcWindow {U : Set ℝ} {c : ℝ}
    (h : ¬ IsPreconnected (U ∩ Iio c)) :
    ¬ IsPreconnected (((fun E : ℝ => E / Class56.physicalScale) ⁻¹' U) ∩
      Iio (c * Class56.physicalScale)) := by
  intro hConnected
  let scale := Class56.physicalScale
  have hs : 0 < scale := Class56.physicalScale_pos
  have hImage : (fun E : ℝ => E / scale) ''
      (((fun E : ℝ => E / scale) ⁻¹' U) ∩ Iio (c * scale)) = U ∩ Iio c := by
    ext e
    constructor
    · rintro ⟨E, ⟨hU, hc⟩, rfl⟩
      exact ⟨hU, (div_lt_iff₀ hs).mpr hc⟩
    · intro he
      have hScale : (e * scale) / scale = e := by field_simp [hs.ne']
      refine ⟨e * scale, ⟨?_, mul_lt_mul_of_pos_right he.2 hs⟩, hScale⟩
      change (e * scale) / scale ∈ U
      simpa only [hScale] using he.1
  apply h
  rw [← hImage]
  exact hConnected.image _ (continuous_id.div_const _).continuousOn

theorem not_isPreconnected_physicalPreliminaryArcWindows_below_cutoff :
    ¬ IsPreconnected (physicalPreliminaryArcWindow ∩ Iio (578316 * Real.pi^2)) := by
  simpa only [physicalPreliminaryArcWindow,
    show (144579 : ℝ) * Class56.physicalScale = 578316 * Real.pi^2 by
    unfold Class56.physicalScale; ring] using
    not_isPreconnected_scaledArcWindow not_isPreconnected_preliminary_horizontalArcWindows_below_cutoff

theorem not_isPreconnected_physicalSharpenedArcWindows_below_cutoff :
    ¬ IsPreconnected (physicalSharpenedArcWindow ∩ Iio (372664 * Real.pi^2)) := by
  simpa only [physicalSharpenedArcWindow,
    show (93166 : ℝ) * Class56.physicalScale = 372664 * Real.pi^2 by
    unfold Class56.physicalScale; ring] using
    not_isPreconnected_scaledArcWindow not_isPreconnected_sharpened_horizontalArcWindows_below_cutoff

#print axioms not_isPreconnected_preliminary_horizontalArcWindows_below_cutoff
#print axioms not_isPreconnected_sharpened_horizontalArcWindows_below_cutoff
#print axioms not_isPreconnected_physicalPreliminaryArcWindows_below_cutoff
#print axioms not_isPreconnected_physicalSharpenedArcWindows_below_cutoff

end PeriodicAcoustic.Class62
