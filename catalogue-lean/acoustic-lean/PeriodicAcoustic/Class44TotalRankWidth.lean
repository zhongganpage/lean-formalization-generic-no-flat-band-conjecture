import PeriodicAcoustic.Class41VariationalChannelWidth
import PeriodicAcoustic.Class41ShiftedCircleCountMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The integral of a trial count difference counts all occupied
levels in the window, retaining multiplicity. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal BigOperators

namespace PeriodicAcoustic.Class44

open Class41

/-- Joint Borel dependence of the strict circle trial count follows
from its open superlevel sets. -/
theorem measurable_shiftedCircle_strictTrialCount {κ : ℝ} (hκ : 0 < κ)
    (E : ℝ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) :
    Measurable (fun p : ℝ × ℝ => strictTrialCount
      (shiftedCircleQuadratic (β := p.2) κ (p.1^2) V B hV hB) shiftedCircleMass E) := by
  apply measurable_to_countable'
  intro n
  let f (p : ℝ × ℝ) := strictTrialCount
    (shiftedCircleQuadratic (β := p.2) κ (p.1^2) V B hV hB) shiftedCircleMass E
  have he : f ⁻¹' {n} = {p | n ≤ f p} \ {p | n+1 ≤ f p} := by
    ext p
    simp only [mem_preimage,mem_singleton_iff,mem_sdiff,mem_ofPred_eq]
    omega
  rw [show _ ⁻¹' {n} = f ⁻¹' {n} from rfl,he]
  exact (isOpen_shiftedCircle_strictTrialCount_ge hκ E V B hV hB n).measurableSet.diff
    (isOpen_shiftedCircle_strictTrialCount_ge hκ E V B hV hB (n+1)).measurableSet

/-- A strict upper cutoff at the larger momentum fits inside the strict
lower cutoff at the smaller momentum once the form rise exceeds the
energy window. -/
theorem strictTrialCount_shiftedCircle_le_of_rise
    {β κ eLo eHi a bmax q r : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hE : eLo ≤ eHi)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hBmin : ∀ z, a ≤ B z) (hBmax : ∀ z, B z ≤ bmax)
    (hGap : eHi-eLo < a*(r^2-q^2)) :
    strictTrialCount (shiftedCircleQuadratic (β := β) κ (r^2) V B hV hB) shiftedCircleMass eHi ≤
      strictTrialCount (shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB) shiftedCircleMass eLo := by
  let Q (s : ℝ) := shiftedCircleQuadratic (β := β) κ (s^2) V B hV hB
  have hqr : q^2 ≤ r^2 := by
    by_contra! hn
    have hNonpos := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hn.le)
    linarith only [hE,hGap,hNonpos]
  have hclosed : strictTrialCount (Q r) shiftedCircleMass eHi ≤
      closedTrialCount (Q r) shiftedCircleMass eHi :=
    trialCount_mono (bddAbove_shiftedCircle_closedTrialDimensions hκ (r^2) eHi V B hV hB)
      (fun _ _ h => h.le)
  refine hclosed.trans (closedTrialCount_le_strictTrialCount_of_rise (Q q) (Q r) shiftedCircleMass
    (fun _ hu => shiftedCircleMass_pos hu) hGap ?_
    (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) eLo V B hV hB))
  intro u
  rw [mul_comm a (r^2-q^2)]
  exact (shiftedCircleQuadratic_affine_bounds κ V B hV hB hBmin hBmax hqr u).1

/-- On a fixed-sign momentum set, every occupied trial index contributes
at most the same width. The integral retains multiplicity where indices
overlap. -/
theorem lintegral_trialGap_le (J : Set ℝ) (hJ : MeasurableSet J)
    (lower upper : ℝ → ℕ) (lo hi : ℕ) (hlower : Measurable lower)
    (hupper : Measurable upper)
    {a d L : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hSameSign : ∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) (hAway : ∀ q ∈ J, d ≤ |q|)
    (hCenter : ∀ q ∈ J, lo ≤ lower q ∧ upper q ≤ hi)
    (hRise : ∀ q ∈ J, ∀ r ∈ J, 2*L < a*(r^2-q^2) → upper r ≤ lower q) :
    (∫⁻ q in J, ((upper q - lower q : ℕ) : ℝ≥0∞)) ≤
      ((hi-lo : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L/(a*d)) := by
  classical
  let S (i : ℕ) : Set ℝ := {q ∈ J | lower q ≤ i ∧ i < upper q}
  let I := Finset.Ico lo hi
  have hS (i : ℕ) : MeasurableSet (S i) :=
    hJ.inter ((measurableSet_le hlower measurable_const).inter
      (measurableSet_lt measurable_const hupper))
  have hWidth (i : ℕ) : volume (S i) ≤ ENNReal.ofReal (L/(a*d)) := by
    simpa using Class41.volume_variationalChannelWindow_le
      (S i) (fun _ => 0) (fun _ => 1) 0 1 ha hd
      (fun q hq r hr => hSameSign q hq.1 r hr.1) (fun q hq => hAway q hq.1)
      (fun _ _ => ⟨le_rfl,le_rfl⟩) (fun q hq r hr hGap =>
        (not_lt_of_ge ((hRise q hq.1 r hr.1 hGap).trans hq.2.1) hr.2.2).elim)
  have hSum (q : ℝ) :
      J.indicator (fun r => ((upper r - lower r : ℕ) : ℝ≥0∞)) q =
        ∑ i ∈ I, (S i).indicator (fun _ => (1 : ℝ≥0∞)) q := by
    by_cases hq : q ∈ J
    · have hfilter : I.filter (fun i => q ∈ S i) = Finset.Ico (lower q) (upper q) := by
        ext i
        simp only [I,Finset.mem_filter,Finset.mem_Ico,S,mem_ofPred_eq,hq,true_and]
        exact ⟨fun h => h.2,fun h =>
          ⟨⟨(hCenter q hq).1.trans h.1,h.2.trans_le (hCenter q hq).2⟩,h⟩⟩
      rw [indicator_of_mem hq]
      simp only [indicator_apply]
      rw [← Finset.sum_filter, hfilter]
      simp
    · rw [indicator_of_notMem hq]
      exact (Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun hi => hq hi.1) _).symm
  rw [← lintegral_indicator hJ]
  simp_rw [hSum]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hS i))]
  calc
    _ = ∑ i ∈ I, volume (S i) := Finset.sum_congr rfl (fun i _ =>
        by rw [lintegral_indicator_const (hS i) 1,one_mul])
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (L/(a*d)) := Finset.sum_le_sum fun i _ => hWidth i
    _ = _ := by simp [I,nsmul_eq_mul]

end PeriodicAcoustic.Class44
