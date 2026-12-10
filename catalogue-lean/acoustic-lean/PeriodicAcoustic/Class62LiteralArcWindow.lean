import PeriodicAcoustic.Class62GlobalRowCertificate

/-! The exact sharpened phase gaps give open physical exclusion windows. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class62

def physicalSharpenedArcWindow : Set ℝ :=
  (fun E : ℝ => E / Class56.physicalScale) ⁻¹' horizontalArcWindow 293 12

theorem isOpen_physicalSharpenedArcWindow : IsOpen physicalSharpenedArcWindow :=
  (isOpen_horizontalArcWindow 293 12).preimage (continuous_id.div_const _)

theorem noFlatOn_sharpenedArcWindow_of_interior_certificate (hChecked : sharpenedInteriorRowsChecked) :
    NoFlatOn Class49.tensor.field physicalSharpenedArcWindow := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E / Class56.physicalScale
  have he : e ∈ horizontalArcWindow 293 12 := hE
  have hGap : 305/squareBandRadiusSum 293 12 e <
      1-phaseIntegerDistance (squareBandRadiusSum 293 12 e) := by
    simpa only [show (293 : ℝ)+12 = 305 by norm_num] using he.2
  have hm : Class56.physicalScale*e = E := by
    unfold e
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hm]
  apply not_flat_of_sharpened_arcGap_of_physical_comparison e he.1 hGap
  intro β hβ
  exact sharpened_physical_comparison_of_rows hβ (fun p => (sharpenedGlobalWitness p : ℝ))
    (fun p => by exact_mod_cast sharpenedGlobalWitness_pos p)
    (sharpenedGlobalWitness_row_certificate hChecked)

/-- The source's radius-sum 306 gives a strict open window below
the general sharpened cutoff in the original physical units. -/
theorem exists_open_noFlat_window_near_sharpened_example (hChecked : sharpenedInteriorRowsChecked) :
    ∃ U : Set ℝ, IsOpen U ∧ Class56.physicalScale*energyAtRadiusSum 293 12 306 ∈ U ∧
      U ⊆ Iio (372664*Real.pi^2) ∧ NoFlatOn Class49.tensor.field U := by
  let U := physicalSharpenedArcWindow ∩ Iio (372664*Real.pi^2)
  let e := energyAtRadiusSum 293 12 306
  have he := sharpened_horizontalArcWindow_example
  have hcenter : Class56.physicalScale*e ∈ physicalSharpenedArcWindow := by
    change (Class56.physicalScale*e)/Class56.physicalScale ∈ horizontalArcWindow 293 12
    have h : (Class56.physicalScale*e)/Class56.physicalScale = e := by
      field_simp [Class56.physicalScale_pos.ne']
    rw [h]
    exact he.2
  have hcut : Class56.physicalScale*e < 372664*Real.pi^2 := by
    calc
      _ < Class56.physicalScale*93166 := mul_lt_mul_of_pos_left he.1 Class56.physicalScale_pos
      _ = _ := by unfold Class56.physicalScale; ring
  refine ⟨U,isOpen_physicalSharpenedArcWindow.inter isOpen_Iio,⟨hcenter,hcut⟩,
    inter_subset_right,?_⟩
  intro E hE
  exact noFlatOn_sharpenedArcWindow_of_interior_certificate hChecked E hE.1

def physicalPreliminaryArcWindow : Set ℝ :=
  (fun E : ℝ => E / Class56.physicalScale) ⁻¹' horizontalArcWindow 368 12

theorem isOpen_physicalPreliminaryArcWindow : IsOpen physicalPreliminaryArcWindow :=
  (isOpen_horizontalArcWindow 368 12).preimage (continuous_id.div_const _)

/-- The original preliminary windows also follow because their
phase omission holds for the narrower sharpened forbidden band. -/
theorem noFlatOn_preliminaryArcWindow_of_interior_certificate
    (hChecked : sharpenedInteriorRowsChecked) :
    NoFlatOn Class49.tensor.field physicalPreliminaryArcWindow := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E / Class56.physicalScale
  have he : e ∈ horizontalArcWindow 368 12 := hE
  have hGap : 380/squareBandRadiusSum 368 12 e <
      1-phaseIntegerDistance (squareBandRadiusSum 368 12 e) := by
    simpa only [show (368 : ℝ)+12 = 380 by norm_num] using he.2
  obtain ⟨β,_,hβ⟩ := exists_preliminary_horizontalPhase_of_arcGap he.1 hGap
  have hβ' : HorizontalSquaresAvoid e 293 12 β := by
    intro m hm
    exact hβ m ⟨(by linarith : e-368 ≤ e-293).trans hm.1,hm.2⟩
  have hm : Class56.physicalScale*e = E := by
    unfold e
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hm]
  apply not_flat_of_sharpened_detuning_comparison e β
  exact sharpened_physical_comparison_of_rows hβ' (fun p => (sharpenedGlobalWitness p : ℝ))
    (fun p => by exact_mod_cast sharpenedGlobalWitness_pos p)
    (sharpenedGlobalWitness_row_certificate hChecked)

theorem noFlatOn_preliminaryCutoff_of_interior_certificate
    (hChecked : sharpenedInteriorRowsChecked) :
    NoFlatOn Class49.tensor.field (Ici (578316*Real.pi^2)) := by
  intro E hE
  apply noFlatOn_sharpenedCutoff_of_interior_certificate hChecked E
  exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Real.pi)).trans hE

theorem exists_open_noFlat_window_near_preliminary_example
    (hChecked : sharpenedInteriorRowsChecked) :
    ∃ U : Set ℝ, IsOpen U ∧ Class56.physicalScale*energyAtRadiusSum 368 12 381 ∈ U ∧
      U ⊆ Iio (578316*Real.pi^2) ∧ NoFlatOn Class49.tensor.field U := by
  let U := physicalPreliminaryArcWindow ∩ Iio (578316*Real.pi^2)
  let e := energyAtRadiusSum 368 12 381
  have he := preliminary_horizontalArcWindow_example
  have hcenter : Class56.physicalScale*e ∈ physicalPreliminaryArcWindow := by
    change (Class56.physicalScale*e)/Class56.physicalScale ∈ horizontalArcWindow 368 12
    have h : (Class56.physicalScale*e)/Class56.physicalScale = e := by
      field_simp [Class56.physicalScale_pos.ne']
    rw [h]
    exact he.2
  have hcut : Class56.physicalScale*e < 578316*Real.pi^2 := by
    calc
      _ < Class56.physicalScale*144579 := mul_lt_mul_of_pos_left he.1 Class56.physicalScale_pos
      _ = _ := by
        unfold Class56.physicalScale
        ring
  refine ⟨U,isOpen_physicalPreliminaryArcWindow.inter isOpen_Iio,⟨hcenter,hcut⟩,
    inter_subset_right,?_⟩
  intro E hE
  exact noFlatOn_preliminaryArcWindow_of_interior_certificate hChecked E hE.1

end PeriodicAcoustic.Class62
