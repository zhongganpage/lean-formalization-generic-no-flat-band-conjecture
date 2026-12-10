import PeriodicAcoustic.Class37FiniteShellResonance
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Phase averaging keeps the multiplicity of shell pairs. For each fixed
displacement the translated phase cells are disjoint after unfolding. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class39

open Class37 Class43

/-- A phase retains the ordered pair from transverse label `m` to `m+q`. -/
def freeShellPairPhases (C : Matrix (Fin 2) (Fin 2) ℝ) (p E L : ℝ) (q m : TransverseIndex) :
    Set TransversePhase :=
  {b | m ∈ freeTransverseShell C p E L b ∧ m+q ∈ freeTransverseShell C p E L b}

theorem freeShellPairPhases_eq_preimage (C : Matrix (Fin 2) (Fin 2) ℝ) (p E L : ℝ)
    (q m : TransverseIndex) :
    freeShellPairPhases C p E L q m =
      (fun b => b+transverseLatticeShift p m) ⁻¹' transverseShellPair C E L (transverseLatticeShift p q) := by
  have hadd : transverseLatticeShift p (m+q) = transverseLatticeShift p m+transverseLatticeShift p q := by
    funext i
    simp only [transverseLatticeShift,Pi.add_apply,Int.cast_add,mul_add]
  ext b
  change (|freeTransverseEnergy C p b m-E| ≤ L ∧ |freeTransverseEnergy C p b (m+q)-E| ≤ L) ↔ _
  simp only [freeTransverseEnergy,hadd,mem_preimage,transverseShellPair,mem_ofPred,add_assoc]

theorem freeShellPairPhases_measurable (C : Matrix (Fin 2) (Fin 2) ℝ) (p E L : ℝ)
    (q m : TransverseIndex) : MeasurableSet (freeShellPairPhases C p E L q m) := by
  rw [freeShellPairPhases_eq_preimage]
  exact (transverseShellPair_measurable C E L _).preimage (continuous_id.add continuous_const).measurable

/-- The nonnegative Fourier coefficient mass counted over all retained
ordered shell pairs. The two summation indices are hop and source label. -/
def shellCoefficientMass (C : Matrix (Fin 2) (Fin 2) ℝ) (p E L : ℝ)
    (c : TransverseIndex → ℝ) (b : TransversePhase) : ℝ≥0∞ :=
  ∑' q : TransverseIndex, ∑' m : TransverseIndex,
    (freeShellPairPhases C p E L q m).indicator (fun _ => ENNReal.ofReal (c q)) b

theorem shellCoefficientMass_measurable (C : Matrix (Fin 2) (Fin 2) ℝ) (p E L : ℝ)
    (c : TransverseIndex → ℝ) : Measurable (shellCoefficientMass C p E L c) := by
  unfold shellCoefficientMass
  exact Measurable.tsum fun q => Measurable.tsum fun m =>
    measurable_const.indicator (freeShellPairPhases_measurable C p E L q m)

/-- Averaging a fixed displacement counts each source label exactly once
in its translated phase cell, even when multiple pairs occur at one phase. -/
theorem lintegral_freeShellPair_weight_le (C : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ} (hp : 0 < p)
    (E L : ℝ) (q : TransverseIndex) (w : ℝ≥0∞) :
    (∫⁻ b in transversePhaseBox p, ∑' m : TransverseIndex,
      (freeShellPairPhases C p E L q m).indicator (fun _ => w) b) ≤
      w*volume (transverseShellPair C E L (transverseLatticeShift p q)) := by
  let A (m : TransverseIndex) := freeShellPairPhases C p E L q m
  have hA (m : TransverseIndex) : MeasurableSet (A m) := freeShellPairPhases_measurable C p E L q m
  have hm (m : TransverseIndex) : AEMeasurable ((A m).indicator (fun _ => w)) (volume.restrict (transversePhaseBox p)) :=
    (measurable_const.indicator (hA m)).aemeasurable
  change (∫⁻ b in transversePhaseBox p, ∑' m, (A m).indicator (fun _ => w) b) ≤ _
  rw [lintegral_tsum hm]
  simp_rw [lintegral_indicator_const (hA _),Measure.restrict_apply (hA _),← inter_comm (transversePhaseBox p)]
  rw [ENNReal.tsum_mul_left]
  gcongr
  simp only [A,freeShellPairPhases_eq_preimage]
  simpa only [zero_add] using transversePeriodizedSet_tsum_volume_le hp 0
    (transverseShellPair_measurable C E L (transverseLatticeShift p q))

/-- The phase integral of the compressed coefficient mass is controlled
by the weighted areas of the unfolded shell overlaps. -/
theorem lintegral_shellCoefficientMass_le_pairVolumes (C : Matrix (Fin 2) (Fin 2) ℝ) {p : ℝ}
    (hp : 0 < p) (E L : ℝ) (c : TransverseIndex → ℝ) :
    (∫⁻ b in transversePhaseBox p, shellCoefficientMass C p E L c b) ≤
      ∑' q : TransverseIndex, ENNReal.ofReal (c q)*volume (transverseShellPair C E L (transverseLatticeShift p q)) := by
  unfold shellCoefficientMass
  rw [lintegral_tsum (fun q => (Measurable.tsum fun m =>
    measurable_const.indicator (freeShellPairPhases_measurable C p E L q m)).aemeasurable)]
  exact ENNReal.tsum_le_tsum fun q => lintegral_freeShellPair_weight_le C hp E L q (ENNReal.ofReal (c q))

end PeriodicAcoustic.Class39
