import PeriodicAcoustic.Class62PreliminaryAmbientPhysicalLiteral
import PeriodicAcoustic.Class62VerifiedEndpoint

/-! The strict real phase thresholds of Class 62 in normalized and
physical units. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class62

theorem not_flat_of_preliminary_strict_real_cutoff {e : ℝ} (he : (2313249/16 : ℝ) < e) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  have he' : (368+12+1/4 : ℝ)^2-12 < e := by
    rw [show (368+12+1/4 : ℝ)^2-12 = 2313249/16 by norm_num]
    exact he
  obtain ⟨θ,_,hθ⟩ :=
    exists_phase_avoids_horizontalSquares_of_cutoff 368 12 e (by norm_num) he'
  exact not_flat_of_preliminary_checked hθ checkPreliminaryStoredWitness_literal

theorem not_flat_of_sharpened_strict_real_cutoff {e : ℝ} (he : (1490649/16 : ℝ) < e) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  have he' : (293+12+1/4 : ℝ)^2-12 < e := by
    rw [show (293+12+1/4 : ℝ)^2-12 = 1490649/16 by norm_num]
    exact he
  obtain ⟨θ,_,hθ⟩ :=
    exists_phase_avoids_horizontalSquares_of_cutoff 293 12 e (by norm_num) he'
  apply not_flat_of_sharpened_detuning_comparison e θ
  exact sharpened_physical_comparison_of_rows hθ (fun p => (sharpenedGlobalWitness p : ℝ))
    (fun p => by exact_mod_cast sharpenedGlobalWitness_pos p)
    (sharpenedGlobalWitness_row_certificate sharpenedInteriorRowsChecked_literal)

private theorem noFlatOn_scaled_strict_real_cutoff (c : ℝ)
    (h : ∀ e : ℝ, c < e → ¬ Flat Class49.tensor.field (Class56.physicalScale*e)) :
    NoFlatOn Class49.tensor.field (Ioi (4*c*Real.pi^2)) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E/Class56.physicalScale
  have he : c < e := by
    apply (lt_div_iff₀ Class56.physicalScale_pos).mpr
    rw [show c*Class56.physicalScale = 4*c*Real.pi^2 by
      unfold Class56.physicalScale
      ring]
    exact hE
  have hScale : Class56.physicalScale*e = E := by
    unfold e
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hScale]
  exact h e he

theorem noFlatOn_preliminaryStrictRealCutoff_literal :
    NoFlatOn Class49.tensor.field (Ioi ((2313249/4 : ℝ)*Real.pi^2)) := by
  simpa only [show 4*(2313249/16 : ℝ)*Real.pi^2 = (2313249/4 : ℝ)*Real.pi^2 by ring] using
    (noFlatOn_scaled_strict_real_cutoff (2313249/16) (fun _ => not_flat_of_preliminary_strict_real_cutoff))

theorem noFlatOn_sharpenedStrictRealCutoff_literal :
    NoFlatOn Class49.tensor.field (Ioi ((1490649/4 : ℝ)*Real.pi^2)) := by
  simpa only [show 4*(1490649/16 : ℝ)*Real.pi^2 = (1490649/4 : ℝ)*Real.pi^2 by ring] using
    (noFlatOn_scaled_strict_real_cutoff (1490649/16) (fun _ => not_flat_of_sharpened_strict_real_cutoff))

#print axioms not_flat_of_preliminary_strict_real_cutoff
#print axioms not_flat_of_sharpened_strict_real_cutoff
#print axioms noFlatOn_preliminaryStrictRealCutoff_literal
#print axioms noFlatOn_sharpenedStrictRealCutoff_literal

end PeriodicAcoustic.Class62
