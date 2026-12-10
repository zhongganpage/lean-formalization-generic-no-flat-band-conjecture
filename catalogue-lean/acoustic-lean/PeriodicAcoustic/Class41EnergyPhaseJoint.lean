import PeriodicAcoustic.Class41NormalizedChannelWidth
import PeriodicAcoustic.Class41DangerousPhaseMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The energy-dependent free phase obstruction is jointly measurable
in the marked last phase and the unfolded momentum. This supplies a
measurable envelope for actual physical channels without choosing
individual eigenvectors or eigenvalue branches measurably. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class41

/-- The normalized energy is continuous as the first momentum varies. -/
theorem continuous_layeredEnergyOpticalLevel (F B : ℝ → ℝ) (E : ℝ)
    (hF : Continuous F) (hB : Continuous B) (hFne : ∀ z, F z ≠ 0) :
    Continuous (fun q => E*opticalLength F (layeredEnergyWeight B (q^2/E))^2) := by
  let f (q z : ℝ) := Real.sqrt (layeredEnergyWeight B (q^2/E) z / F z)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ => Real.sqrt ((1-(p.1^2/E)*B p.2)/F p.2))
    apply Continuous.sqrt
    exact (continuous_const.sub (((continuous_fst.pow 2).div_const E).mul
      (hB.comp continuous_snd))).div (hF.comp continuous_snd) (fun p => hFne p.2)
  have hLen := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1
  exact continuous_const.mul (hLen.pow 2)

/-- Majorant on pairs of last phase and unfolded first momentum. -/
def layeredEnergyPhaseEnvelope (F B : ℝ → ℝ) (p E K : ℝ) (J : Set ℝ) :
    Set (ℝ × ℝ) :=
  {z | z.2 ∈ J ∧ z.1 ∈ Ioc 0 p ∧ ∃ j : ℤ,
    |(z.1+p*(j : ℝ))^2-E*opticalLength F (layeredEnergyWeight B (z.2^2/E))^2| ≤ K}

theorem measurableSet_layeredEnergyPhaseEnvelope (F B : ℝ → ℝ) (p E K : ℝ)
    (hF : Continuous F) (hB : Continuous B) (hFne : ∀ z, F z ≠ 0)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (layeredEnergyPhaseEnvelope F B p E K J) := by
  let C (j : ℤ) : Set (ℝ × ℝ) := {z |
    |(z.1+p*(j : ℝ))^2-E*opticalLength F (layeredEnergyWeight B (z.2^2/E))^2| ≤ K}
  have hC (j : ℤ) : MeasurableSet (C j) := by
    apply IsClosed.measurableSet
    exact isClosed_le (((continuous_fst.add continuous_const).pow 2).sub
      ((continuous_layeredEnergyOpticalLevel F B E hF hB hFne).comp continuous_snd)).abs
      continuous_const
  have hEq : layeredEnergyPhaseEnvelope F B p E K J =
      (Prod.snd ⁻¹' J) ∩ (Prod.fst ⁻¹' Ioc 0 p) ∩ ⋃ j, C j := by
    ext z
    simp only [layeredEnergyPhaseEnvelope,C,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iUnion,and_assoc]
  rw [hEq]
  exact ((hJ.preimage measurable_snd).inter (measurableSet_Ioc.preimage measurable_fst)).inter
    (MeasurableSet.iUnion hC)

/-- The high-energy folded bad-phase envelope has area at most its
uniform section width times the dangerous-momentum interval length. -/
theorem volume_folded_layeredEnergyPhaseEnvelope_le (F B : ℝ → ℝ)
    {Bmax Flo Fhi p E K : ℝ} (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hp : 0 < p) (hE : 0 < E) (hK : 0 ≤ K) (hLarge : 4*Fhi*K ≤ E)
    {J : Set ℝ} (hJ : MeasurableSet J) (hRange : ∀ q ∈ J, q^2*Bmax ≤ E/2) :
    volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 p ∧ z.2 ∈ Ioc 0 p ∧
      ∃ m : ℤ, (z.2,z.1+p*(m : ℝ)) ∈ layeredEnergyPhaseEnvelope F B p E K J} ≤
        ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J := by
  let H := layeredEnergyPhaseEnvelope F B p E K J
  have hH : MeasurableSet H :=
    measurableSet_layeredEnergyPhaseEnvelope F B p E K hF hB
      (fun z => (hFlo.trans_le (hFbounds z).1).ne') hJ
  refine volume_dangerousPhase_union_le hp hH hJ (fun _ h => h.1) ?_
  intro q hq
  have hi :
      ((fun b : ℝ => (b,q)) ⁻¹' H) =
      {b ∈ Ioc (0 : ℝ) p | ∃ j : ℤ,
        |(b+p*(j : ℝ))^2-E*opticalLength F (layeredEnergyWeight B (q^2/E))^2| ≤ K} := by
    ext b
    change q ∈ J ∧ _ ↔ _
    simp only [hq,true_and]
    rfl
  rw [hi]
  exact (Measure.restrict_apply_le _ _).trans
    (volume_layeredEnergy_freePhases_le F B hF hB hFlo hFbounds hB0 hBmax hp hK hE (hRange q hq) hLarge)

end PeriodicAcoustic.Class41
