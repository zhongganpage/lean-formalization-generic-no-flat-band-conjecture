import PeriodicAcoustic.Class35ShortCellFibre
import PeriodicAcoustic.Class35HarmonicNoFlat
import PeriodicAcoustic.TransverseOmissionPersistence
import PeriodicAcoustic.Class37LayeredNoFlat

/-! Simultaneous phase selection for the short-cell characters and the
all-energy specialization to smooth positive layered transverse blocks. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class35

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem shortCellLinkedPhase_affine (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) :
    shortCellLinkedPhase m j b c s = shortCellLinkedPhase m j b c 0 +
      s • ((m : ℝ)⁻¹ • linkedDirection (fun i => (m : ℝ) * c i)) := by
  have h (u v : ℝ) : (u+v)/(m : ℝ) = v/(m : ℝ)+u*(m : ℝ)⁻¹ := by
    rw [add_div, div_eq_mul_inv u, add_comm]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [shortCellLinkedPhase, linkedPhase, linkedDirection, h]
  · simp only [shortCellLinkedPhase, linkedPhase, linkedDirection, h, Fin.cases_succ,
      Pi.add_apply, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]
    ring

private theorem scaledShortFirstHarmonic (a : TransverseCell → ℝ) (β : TransverseCell → ℂ)
    (t : ℝ) :
    (fun x => t * firstHarmonicProfile a β x) =
      firstHarmonicProfile (fun y => t*a y) (fun y => (t : ℂ)*β y) := by
  funext x
  unfold firstHarmonicProfile
  rw [mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- At a given energy, one transverse omission permits a common long-cell
linked phase omitting that energy in every short-cell character. The
horizontal base phase can be selected in any nonempty open set. -/
theorem exists_shortCell_common_linked_omission (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) (E : ℝ) (homit : ∃ b, ¬ TransversePresent G b E)
    (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b ∈ U, ∃ s : ℝ,
      ¬ Present (stationaryField (axialHarmonicProfile (m : ℤ) a β) G c)
        (linkedPhase b c s) E := by
  let offset (j : Fin m) (i : Fin 2) := 2*Real.pi*(j.val : ℝ)*c i
  obtain ⟨b, hbU, hb⟩ :=
    exists_common_transverse_omitted_in_open G hG hGsym hGpos E homit offset U hU hne
  let t := (m : ℝ)^2
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < t := pow_pos hm' 2
  let a' (y : TransverseCell) := t*a y
  let β' (y : TransverseCell) := (t : ℂ)*β y
  let c' (i : Fin 2) := (m : ℝ)*c i
  have hca : Continuous a' := continuous_const.mul ha
  have hcβ : Continuous β' := continuous_const.mul hβ
  have hct (y : TransverseCell) : 2*‖β' y‖ < a' y := by
    dsimp [a', β']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_left_comm]
    exact mul_lt_mul_of_pos_left (hcontrast y) ht
  let A := stationaryField (firstHarmonicProfile a' β') G c'
  have hA := stationaryField_continuous (firstHarmonicProfile a' β') G c'
    (firstHarmonicProfile_continuous hca hcβ) hG
  obtain ⟨e, he, hell⟩ := (positiveField_iff_uniform hA).mp
    (stationaryField_positive _ G c' (firstHarmonicProfile_pos a' β' hct) hGpos)
  let k (j : Fin m) := shortCellLinkedPhase m j b c 0
  let d : Phase := (m : ℝ)⁻¹ • linkedDirection c'
  have hline (j : Fin m) : ∃ s : ℝ, ¬ Present A (k j+s • d) E := by
    obtain ⟨r, hr⟩ := (stationaryFirstHarmonic_eventually_omitted
      a' hca β' hcβ hct G hG hGsym hGpos (b+offset j) c' E (hb j)).exists
    let s : ℝ := (m : ℝ)*r - 2*Real.pi*(j.val : ℝ)
    refine ⟨s, ?_⟩
    have hh : shortCellLinkedPhase m j b c s = linkedPhase (b+offset j) c' r := by
      have hs : (s + 2*Real.pi*(j.val : ℝ))/(m : ℝ) = r := by
        dsimp only [s]
        rw [sub_add_cancel, mul_comm, mul_div_cancel_right₀ _ hm'.ne']
      rw [shortCellLinkedPhase, hs]
      rfl
    have hmark : shortCellLinkedPhase m j b c s = k j+s • d :=
      shortCellLinkedPhase_affine m j b c s
    rwa [← hmark, hh]
  obtain ⟨s, hs⟩ := exists_common_line_parameter_of_omitted (ι := Fin m)
    (fun _ => A) (fun _ => continuous_boundedField hA) (fun _ => e)
    (fun _ => he) (fun _ => hell) E k (fun _ => d) hline
  refine ⟨b, hbU, s, fun hp => ?_⟩
  rw [← firstHarmonicProfile_comp_axialCoverCell m a β] at hp
  obtain ⟨j, hj⟩ := (present_stationary_axialCover_iff_shortCell m hm
    (firstHarmonicProfile a β) (firstHarmonicProfile_continuous ha hβ)
    G hG b c s E).mp hp
  apply hs j
  have hmark : shortCellLinkedPhase m j b c s = k j+s • d :=
    shortCellLinkedPhase_affine m j b c s
  change Present (stationaryField (fun x => t*firstHarmonicProfile a β x) G c')
    (shortCellLinkedPhase m j b c s) E at hj
  rw [scaledShortFirstHarmonic a β t, hmark] at hj
  exact hj

/-- Smooth positive layered transverse blocks supply the short-cell
argument at every energy and every axial contrast. -/
theorem closedSlopeAxialHarmonic_noFlatOn_layeredTransverse
    (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun x : ℝ => J (x : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (hSchur : ∀ z, 0 < layeredPerpendicularConductivity B J F z)
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hT : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    NoFlatOn (closedSlopeField (axialHarmonicProfile (m : ℤ) a β)
      (layeredTransverseMatrix B J F) c ψ) univ := by
  let G := layeredTransverseMatrix B J F
  have hGc : ∀ i j, Continuous fun x => G x i j :=
    layeredTransverseMatrix_continuous B J F (continuous_of_smooth_circle hB)
      (continuous_of_smooth_circle hJ) (continuous_of_smooth_circle hF)
  have hGs := layeredTransverseMatrix_symmetric B J F
  have hGp := layeredTransverseMatrix_positive B J F hFpos hSchur
  have hThin := (layeredTransverseMatrix_uniformThinBand_and_centralGap B J F
    hB hJ hF hFpos hSchur).1
  obtain ⟨g, hg, hAvoid⟩ := exists_uniform_transverseWeak_phase_avoidance (ι := Unit)
    G hGc hGs hGp hThin
  apply closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission m hm a ha β hβ hcontrast
    G hGc hGs hGp c hT hψ univ
  intro E _
  obtain ⟨b, _, hb⟩ := hAvoid (fun _ => 0) (fun _ => E)
  refine ⟨b, fun hP => hb () E
    (mem_Icc.mpr ⟨sub_le_self _ hg.le, le_add_of_nonneg_right hg.le⟩) ?_⟩
  simpa only [add_zero] using (transversePresent_iff_transverseWeakPresent G hGc b E).mp hP

end PeriodicAcoustic.Class35

