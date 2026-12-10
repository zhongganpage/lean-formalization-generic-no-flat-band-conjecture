import PeriodicAcoustic.FourierGap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! Exact three-dimensional real phase unfolding through the
stretched, tilted momentum lattice. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class24

def phaseBox (p : ℝ) : Set Phase :=
  Set.pi Set.univ fun _ => Ico 0 p

def latticeShift (p : ℝ) (n : Index) : Phase :=
  fun i => p * (n i : ℝ)

private def phaseTile (p : ℝ) (n : Index) : Set Phase :=
  (fun r => r + latticeShift p n) '' phaseBox p

private theorem mem_phaseBox (p : ℝ) (r : Phase) :
    r ∈ phaseBox p ↔ ∀ i, 0 ≤ r i ∧ r i < p := by
  simp [phaseBox]

private theorem mem_phaseTile (p : ℝ) (n : Index) (x : Phase) :
    x ∈ phaseTile p n ↔ ∀ i, latticeShift p n i ≤ x i ∧ x i < latticeShift p n i + p := by
  constructor
  · rintro ⟨r, hr, rfl⟩ i
    have hi := (mem_phaseBox p r).mp hr i
    simp only [Pi.add_apply]
    constructor <;> linarith only [hi.1, hi.2]
  · intro h
    refine ⟨x - latticeShift p n, (mem_phaseBox p _).mpr ?_, sub_add_cancel _ _⟩
    intro i
    have hi := h i
    simp only [Pi.sub_apply]
    exact ⟨sub_nonneg.mpr hi.1, sub_lt_iff_lt_add.mpr (by linarith only [hi.2])⟩

theorem volume_phaseBox (p : ℝ) : volume (phaseBox p) = (ENNReal.ofReal p)^3 := by
  simp [phaseBox, Real.volume_pi_Ico]

private theorem phaseBox_measurable (p : ℝ) : MeasurableSet (phaseBox p) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)

private theorem phaseTile_measurable (p : ℝ) (n : Index) : MeasurableSet (phaseTile p n) :=
  (Homeomorph.addRight (latticeShift p n)).measurableEmbedding.measurableSet_image.mpr
    (phaseBox_measurable p)

private theorem iUnion_phaseTile (p : ℝ) (hp : 0 < p) : (⋃ n, phaseTile p n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let n (i : Fin 3) := ⌊x i / p⌋
  refine Set.mem_iUnion.mpr ⟨n, (mem_phaseTile p n x).mpr ?_⟩
  intro i
  have hL := (le_div_iff₀ hp).mp (Int.floor_le (x i / p))
  have hU := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x i / p))
  change p * (n i : ℝ) ≤ x i ∧ x i < p * (n i : ℝ) + p
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

private theorem pairwiseDisjoint_phaseTile (p : ℝ) (hp : 0 < p) :
    Pairwise (fun n m => Disjoint (phaseTile p n) (phaseTile p m)) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro x hn hm
  have hex : ∃ i, n i ≠ m i := by
    by_contra! h
    exact hnm (funext h)
  obtain ⟨i,hi⟩ := hex
  have hni := (mem_phaseTile p n x).mp hn i
  have hmi := (mem_phaseTile p m x).mp hm i
  have hOrder (a b : ℤ) (h : a < b) : p * (a : ℝ) + p ≤ p * (b : ℝ) := by
    have hab : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hab hp.le
  rcases lt_or_gt_of_ne hi with h | h
  · have hh := hOrder (n i) (m i) h
    exact (hni.2.trans_le (hh.trans hmi.1)).false.elim
  · have hh := hOrder (m i) (n i) h
    exact (hmi.2.trans_le (hh.trans hni.1)).false.elim

/-- Summing all lattice rows and integrating over the full real
phase box is ordinary integration over real momentum. -/
theorem lintegral_phaseLattice_eq (p : ℝ) (hp : 0 < p) (f : Phase → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r in phaseBox p, ∑' n : Index, f (r + latticeShift p n)) = ∫⁻ z, f z := by
  have hM (n : Index) : Measurable (fun r : Phase => f (r + latticeShift p n)) :=
    hf.comp (measurable_id.add measurable_const)
  rw [lintegral_tsum (fun n => (hM n).aemeasurable)]
  calc
    _ = ∑' n : Index, ∫⁻ z in phaseTile p n, f z := by
      apply tsum_congr
      intro n
      exact (measurePreserving_add_right (volume : Measure Phase) (latticeShift p n)).setLIntegral_comp_emb
        (Homeomorph.addRight (latticeShift p n)).measurableEmbedding f (phaseBox p)
    _ = ∫⁻ z in ⋃ n : Index, phaseTile p n, f z :=
      (lintegral_iUnion (phaseTile_measurable p) (pairwiseDisjoint_phaseTile p hp) f).symm
    _ = _ := by rw [iUnion_phaseTile p hp, Measure.restrict_univ]

/-- Exact determinant penalty for the stretched, tilted momentum
map. The phase box is always taken in the original phase variables. -/
theorem lintegral_phaseLattice_linear_eq (p : ℝ) (hp : 0 < p)
    (L : Phase →ₗ[ℝ] Phase) (hL : LinearMap.det L ≠ 0) (f : Phase → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r in phaseBox p, ∑' n : Index, f (L (r + latticeShift p n))) =
      ENNReal.ofReal (|(LinearMap.det L)⁻¹|) * ∫⁻ z, f z := by
  have hM : Measurable L := (LinearMap.continuous_on_pi L).measurable
  let a := ENNReal.ofReal (|(LinearMap.det L)⁻¹|)
  have hMap : Measure.map L (volume : Measure Phase) = a • volume :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hL
  calc
    _ = ∫⁻ z, f (L z) := lintegral_phaseLattice_eq p hp (f ∘ L) (hf.comp hM)
    _ = ∫⁻ z, f z ∂(Measure.map L (volume : Measure Phase)) := (lintegral_map hf hM).symm
    _ = ∫⁻ z, f z ∂(a • (volume : Measure Phase)) :=
      congrArg (fun μ : Measure Phase => ∫⁻ z, f z ∂μ) hMap
    _ = _ := lintegral_smul_measure (μ := (volume : Measure Phase)) a f

end PeriodicAcoustic.Class24
