import PeriodicAcoustic.Class37SchrodingerBadPhaseMeasure
import PeriodicAcoustic.Class37VariableTransversePanel

/-! Pointwise physical spectral equivalence transfers the uniform
transverse thin-band property, in either phase-cell area convention. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private abbrev phaseCell : Set TransversePhase := transversePhaseBox (2*Real.pi)

/-- Lebesgue phase-cell area before normalization. -/
def transversePhaseCellArea : ℝ≥0∞ := volume phaseCell

theorem transversePhaseCellArea_eq : transversePhaseCellArea = ENNReal.ofReal ((2*Real.pi)^2) :=
  transversePhaseBox_volume (by positivity)

private theorem transversePhaseCellArea_pos : 0 < transversePhaseCellArea := by
  rw [transversePhaseCellArea_eq]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private theorem transversePhaseCellArea_ne_top : transversePhaseCellArea ≠ ∞ := by
  rw [transversePhaseCellArea_eq]
  exact ENNReal.ofReal_ne_top

/-- The probability measure on one transverse phase cell used in Class 37. -/
def normalizedTransversePhaseMeasure : Measure TransversePhase :=
  transversePhaseCellArea⁻¹ • (volume.restrict phaseCell)

theorem normalizedTransversePhaseMeasure_apply (S : Set TransversePhase) :
    normalizedTransversePhaseMeasure S = transversePhaseCellArea⁻¹ * volume (phaseCell ∩ S) := by
  rw [normalizedTransversePhaseMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply' (transversePhaseBox_measurable _),inter_comm S phaseCell]

theorem normalizedTransversePhaseMeasure_univ : normalizedTransversePhaseMeasure univ = 1 := by
  rw [normalizedTransversePhaseMeasure_apply,inter_univ,← transversePhaseCellArea,
    ENNReal.inv_mul_cancel transversePhaseCellArea_pos.ne' transversePhaseCellArea_ne_top]

/-- Uniform vanishing measured in Lebesgue cell area is equivalent to
uniform vanishing measured with the cell normalized to mass one. -/
theorem uniformTransverseThinBand_iff_normalized (G : TransverseCell → Fin 2 → Fin 2 → ℝ) :
    UniformTransverseThinBand G ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ e,
        normalizedTransversePhaseMeasure {b | ∃ E : ℝ, |E-e| < δ ∧ TransverseWeakPresent G b E} < ε := by
  let A := transversePhaseCellArea
  have hA : 0 < A := transversePhaseCellArea_pos
  have hAtop : A ≠ ∞ := transversePhaseCellArea_ne_top
  have hInv : A⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hAtop
  have hInvtop : A⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hA.ne'
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hmeasure⟩ := h (A*ε) (ENNReal.mul_pos hA.ne' hε.ne')
    refine ⟨δ,hδ,fun e => ?_⟩
    rw [normalizedTransversePhaseMeasure_apply]
    have hm := ENNReal.mul_lt_mul_right hInv hInvtop (hmeasure e)
    rw [← mul_assoc,ENNReal.inv_mul_cancel hA.ne' hAtop,one_mul] at hm
    exact hm
  · intro h ε hε
    obtain ⟨δ,hδ,hmeasure⟩ := h (A⁻¹*ε) (ENNReal.mul_pos hInv hε.ne')
    refine ⟨δ,hδ,fun e => ?_⟩
    have hm := hmeasure e
    rw [normalizedTransversePhaseMeasure_apply] at hm
    have hscaled := ENNReal.mul_lt_mul_right hA.ne' hAtop hm
    rw [← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel hA.ne' hAtop,one_mul,one_mul] at hscaled
    exact hscaled

/-- An area-preserving phase chart carrying weak spectral incidences
to the Schrödinger fibre cannot increase the area of a closed bad band. -/
theorem transverseWeak_badPhase_measure_le_schrodinger_of_chart
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) (φ : TransversePhase → TransversePhase)
    (hφ : MeasurePreserving φ (volume.restrict phaseCell) (volume.restrict phaseCell))
    (hφbox : MapsTo φ phaseCell phaseCell)
    (hSpec : ∀ b ∈ phaseCell, ∀ E, TransverseWeakPresent G b E → TransverseSchrodingerPresent M V hV (φ b) E)
    (e g : ℝ) : volume (phaseCell ∩ transverseWeakBadSet G e g) ≤ volume (schrodingerBadPhases M V hV e g) := by
  let S := schrodingerBadPhases M V hV e g
  have hS : MeasurableSet S := schrodingerBadPhases_measurable M hMsym ha hell V hV e g
  have hSub : S ⊆ phaseCell := fun _ h => h.1
  have hChart : (volume.restrict phaseCell) (φ ⁻¹' S) = volume S := by
    calc
      _ = (Measure.map φ (volume.restrict phaseCell)) S := (Measure.map_apply hφ.measurable hS).symm
      _ = (volume.restrict phaseCell) S := by rw [hφ.map_eq]
      _ = _ := by rw [Measure.restrict_apply hS,inter_eq_left.mpr hSub]
  calc
    _ ≤ volume (phaseCell ∩ φ ⁻¹' S) := by
      apply measure_mono
      rintro b ⟨hb,E,hE,hp⟩
      exact ⟨hb,hφbox hb,E,hE,hSpec b hb E hp⟩
    _ = (volume.restrict phaseCell) (φ ⁻¹' S) := by
      rw [Measure.restrict_apply' (transversePhaseBox_measurable _),inter_comm]
    _ = _ := hChart

/-- The uniform all-energy Schrödinger estimate transfers through a
measure-preserving phase chart. The spectral implication may be one-sided. -/
theorem uniformTransverseThinBand_of_schrodinger_phase_chart
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) (φ : TransversePhase → TransversePhase)
    (hφ : MeasurePreserving φ (volume.restrict phaseCell) (volume.restrict phaseCell))
    (hφbox : MapsTo φ phaseCell phaseCell)
    (hSpec : ∀ b ∈ phaseCell, ∀ E, TransverseWeakPresent G b E → TransverseSchrodingerPresent M V hV (φ b) E) :
    UniformTransverseThinBand G := by
  intro ε hε
  let B := min ε 1
  have hB : 0 < B := lt_min hε zero_lt_one
  have hBtop : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨δ,hδ,hmeasure⟩ := exists_uniform_schrodingerBadPhases_measure_lt M hMsym ha hell V hV
    (ENNReal.toReal_pos hB.ne' hBtop)
  refine ⟨δ,hδ,fun e => ?_⟩
  have hthin : {b ∈ phaseCell | ∃ E : ℝ, |E-e| < δ ∧ TransverseWeakPresent G b E} ⊆
      phaseCell ∩ transverseWeakBadSet G e δ := by
    rintro b ⟨hb,E,hE,hp⟩
    have he := abs_lt.mp hE
    exact ⟨hb,E,⟨by linarith,by linarith⟩,hp⟩
  exact ((measure_mono hthin).trans (transverseWeak_badPhase_measure_le_schrodinger_of_chart
    G M hMsym ha hell V hV φ hφ hφbox hSpec e δ)).trans_lt
    ((hmeasure e δ ⟨hδ.le,le_rfl⟩).trans_le ((ENNReal.ofReal_toReal hBtop).le.trans (min_le_left _ _)))

/-- Pointwise equivalence at the same phase transfers the thin-band
condition needed by the Class 37 outer-gap and transverse-panel argument. -/
theorem uniformTransverseThinBand_of_schrodinger_equivalence
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V)
    (hSpec : ∀ b E, TransverseWeakPresent G b E ↔ TransverseSchrodingerPresent M V hV b E) :
    UniformTransverseThinBand G :=
  uniformTransverseThinBand_of_schrodinger_phase_chart G M hMsym ha hell V hV id
    (MeasurePreserving.id _) (fun _ h => h) (fun b _ E => (hSpec b E).mp)

end PeriodicAcoustic.Class37
