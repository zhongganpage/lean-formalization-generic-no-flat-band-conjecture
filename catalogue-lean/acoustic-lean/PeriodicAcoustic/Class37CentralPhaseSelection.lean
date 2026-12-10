import PeriodicAcoustic.Class43EllipseCounting
import Mathlib.Algebra.Order.ToIntervalMod

/-! Simultaneous avoidance of finitely many translated periodic bad sets.
The bound is uniform in the translations and in the selected energy centers. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class37

open Class43

theorem exists_shift_mem_transversePhaseBox {p : ℝ} (hp : 0 < p) (x : TransversePhase) :
    ∃ m : TransverseIndex, x + transverseLatticeShift p m ∈ transversePhaseBox p := by
  refine ⟨fun i => -toIocDiv hp 0 (x i), fun i => ?_⟩
  have heq : x i + p*((-toIocDiv hp 0 (x i) : ℤ) : ℝ) = toIocMod hp 0 (x i) := by
    rw [← self_sub_toIocDiv_zsmul hp 0 (x i)]
    simp only [Int.cast_neg, zsmul_eq_mul]
    ring
  change x i + p*((-toIocDiv hp 0 (x i) : ℤ) : ℝ) ∈ Ioc 0 p
  rw [heq]
  simpa only [zero_add] using toIocMod_mem_Ioc hp 0 (x i)

/-- Moving a periodic bad set by an arbitrary shift cannot increase its
area inside the phase square. Only measurability inside that square is needed. -/
theorem volume_translated_periodic_set_le {p : ℝ} (hp : 0 < p) (s : TransversePhase)
    (K : Set TransversePhase) (hK : MeasurableSet (transversePhaseBox p ∩ K))
    (hper : ∀ x m, x ∈ K → x + transverseLatticeShift p m ∈ K) :
    volume (transversePhaseBox p ∩ (fun b => b+s) ⁻¹' K) ≤ volume (transversePhaseBox p ∩ K) := by
  have hsub : transversePhaseBox p ∩ (fun b => b+s) ⁻¹' K ⊆
      transversePeriodizedSet p s (transversePhaseBox p ∩ K) := by
    rintro b ⟨hb,hbad⟩
    obtain ⟨m,hm⟩ := exists_shift_mem_transversePhaseBox hp (b+s)
    refine ⟨hb,mem_iUnion.mpr ⟨m,?_⟩⟩
    simpa only [mem_preimage, ← add_assoc] using
      (show (b+s)+transverseLatticeShift p m ∈ transversePhaseBox p ∩ K from
        ⟨hm,hper (b+s) m hbad⟩)
  exact (measure_mono hsub).trans (transversePeriodizedSet_volume_le hp s hK)

/-- One phase avoids all the translated bad sets if their individual
areas in one period sum to less than the area of the period. -/
theorem exists_phase_avoiding_translated_periodic_sets {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 0 < p) (K : ι → Set TransversePhase) (s : ι → TransversePhase)
    (hK : ∀ i, MeasurableSet (transversePhaseBox p ∩ K i))
    (hper : ∀ i x m, x ∈ K i → x + transverseLatticeShift p m ∈ K i)
    (hsmall : (∑ i, volume (transversePhaseBox p ∩ K i)) < ENNReal.ofReal (p^2)) :
    ∃ b ∈ transversePhaseBox p, ∀ i, b+s i ∉ K i := by
  let W (i : ι) := transversePhaseBox p ∩ (fun b => b+s i) ⁻¹' K i
  have hsum : volume (⋃ i, W i) < volume (transversePhaseBox p) := by
    rw [transversePhaseBox_volume hp.le]
    refine ((measure_iUnion_fintype_le volume W).trans (Finset.sum_le_sum (fun i _ => ?_))).trans_lt hsmall
    exact volume_translated_periodic_set_le hp (s i) (K i) (hK i) (hper i)
  obtain ⟨b,hb,havoid⟩ := not_subset.mp (fun h => hsum.not_ge (measure_mono h))
  refine ⟨b,hb,fun i hi => havoid (mem_iUnion.mpr ⟨i,?_⟩)⟩
  exact ⟨hb,hi⟩

/-- A uniform thin-band measure estimate makes it possible to choose a
single radius for any finite number of offsets, regardless of the offsets
and energies eventually used. -/
theorem exists_uniform_translated_phase_avoidance {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 0 < p) (Bad : ℝ → ℝ → Set TransversePhase)
    (hBad : ∀ e g, MeasurableSet (transversePhaseBox p ∩ Bad e g))
    (hper : ∀ e g x m, x ∈ Bad e g → x + transverseLatticeShift p m ∈ Bad e g)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : ℝ, 0 < g ∧
      ∀ e, volume (transversePhaseBox p ∩ Bad e g) < ε) :
    ∃ g > 0, ∀ (offset : ι → TransversePhase) (center : ι → ℝ),
      ∃ b ∈ transversePhaseBox p, ∀ i, b+offset i ∉ Bad (center i) g := by
  let ε : ℝ := p^2/((Fintype.card ι : ℝ)+1)
  have hε : 0 < ε := div_pos (sq_pos_of_pos hp) (by positivity)
  obtain ⟨g,hg,harea⟩ := hsmall (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨g,hg,fun offset center => exists_phase_avoiding_translated_periodic_sets hp
    (fun i => Bad (center i) g) offset (fun i => hBad (center i) g) (fun i => hper (center i) g) ?_⟩
  calc
    _ ≤ ∑ _ : ι, ENNReal.ofReal ε := Finset.sum_le_sum (fun i _ => (harea (center i)).le)
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ)*ε) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal (p^2) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hp)).mpr
      dsimp [ε]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [sq_pos_of_pos hp]

end PeriodicAcoustic.Class37
