import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Continuity

/-! Uniform small measure of thin energy bands on a compact energy window,
given closed joint incidence and null exact slices. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class37

variable {X : Type*}

/-- For a fixed phase carrier, project the incidence points whose energy
lies within the closed band of radius `g` about `e`. -/
def bandIncidence (S : Set (X × ℝ)) (B : Set X) (e g : ℝ) : Set X :=
  {b ∈ B | ∃ E ∈ Icc (e-g) (e+g), (b,E) ∈ S}

variable [TopologicalSpace X]

theorem bandIncidence_isCompact {S : Set (X × ℝ)} {B : Set X}
    (hS : IsClosed S) (hB : IsCompact B) (e g : ℝ) : IsCompact (bandIncidence S B e g) := by
  have heq : bandIncidence S B e g = Prod.fst '' ((B ×ˢ Icc (e-g) (e+g)) ∩ S) := by
    ext b
    constructor
    · rintro ⟨hb,E,hE,hbe⟩
      exact ⟨(b,E), ⟨⟨hb,hE⟩,hbe⟩, rfl⟩
    · rintro ⟨⟨b',E⟩, ⟨⟨hb,hE⟩,hbe⟩, rfl⟩
      exact ⟨hb,E,hE,hbe⟩
  rw [heq]
  exact ((hB.prod isCompact_Icc).inter_right hS).image continuous_fst

omit [TopologicalSpace X] in
theorem bandIncidence_subset_of_dist {S : Set (X × ℝ)} {B : Set X} {e e' g g' : ℝ}
    (h : g + |e-e'| ≤ g') : bandIncidence S B e g ⊆ bandIncidence S B e' g' := by
  rintro b ⟨hb,E,hE,hs⟩
  have hdist := abs_le.mp (show |e-e'| ≤ g'-g by linarith only [h])
  exact ⟨hb,E,⟨by linarith only [hE.1,hdist.1], by linarith only [hE.2,hdist.2]⟩,hs⟩

private theorem iInter_bandIncidence (S : Set (X × ℝ)) (B : Set X)
    (hS : IsClosed S) (e : ℝ) :
    (⋂ n : ℕ, bandIncidence S B e (1/((n : ℝ)+1))) = {b ∈ B | (b,e) ∈ S} := by
  ext b
  rw [mem_iInter]
  constructor
  · intro h
    refine ⟨(h 0).1,?_⟩
    by_contra hbad
    have hclosed : IsClosed {E : ℝ | (b,E) ∈ S} := hS.preimage (continuous_const.prodMk continuous_id)
    have hop := hclosed.isOpen_compl.mem_nhds (show e ∈ {E : ℝ | (b,E) ∈ S}ᶜ from hbad)
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hop
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
    obtain ⟨_,E,hInt,hES⟩ := h n
    have hdist : dist E e < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hInt.1,hn], by linarith only [hInt.2,hn]⟩
    exact hrsub hdist hES
  · rintro ⟨hb,he⟩ n
    have hn : (0 : ℝ) ≤ 1/((n : ℝ)+1) := by positivity
    exact ⟨hb,e,⟨sub_le_self _ hn,le_add_of_nonneg_right hn⟩,he⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- At a single energy with null exact incidence, the measure of closed
nearby bands tends to zero along reciprocals of positive integers. -/
theorem tendsto_bandIncidence_measure_of_slice_null (μ : Measure X)
    {S : Set (X × ℝ)} {B : Set X} (hS : IsClosed S) (hB : IsCompact B) (hfin : μ B ≠ ∞)
    (e : ℝ) (hzero : μ {b ∈ B | (b,e) ∈ S} = 0) :
    Tendsto (fun n : ℕ => μ (bandIncidence S B e (1/((n : ℝ)+1)))) atTop (𝓝 0) := by
  let Q (n : ℕ) := bandIncidence S B e (1/((n : ℝ)+1))
  have hQ : Antitone Q := by
    intro n m hnm
    apply bandIncidence_subset_of_dist
    rw [sub_self, abs_zero, add_zero]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hnm) le_rfl)
  have hQfin : μ (Q 0) ≠ ∞ := measure_ne_top_of_subset (fun _ h => h.1) hfin
  have hMeas (n : ℕ) : NullMeasurableSet (Q n) μ :=
    (bandIncidence_isCompact hS hB e (1/((n : ℝ)+1))).isClosed.measurableSet.nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hMeas hQ ⟨0,hQfin⟩
  simpa only [Q, Function.comp_def, iInter_bandIncidence S B hS e, hzero] using hlim

/-- For a compact energy window, null exact slices of a closed incidence
set imply one radius preassigned for all centers in that window. -/
theorem exists_uniform_bandIncidence_measure_lt (μ : Measure X)
    {S : Set (X × ℝ)} {B : Set X} {I : Set ℝ} (hS : IsClosed S) (hB : IsCompact B)
    (hfin : μ B ≠ ∞) (hI : IsCompact I) (hzero : ∀ e ∈ I, μ {b ∈ B | (b,e) ∈ S} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g₀ > 0, ∀ e ∈ I, ∀ g ∈ Icc (0 : ℝ) g₀, μ (bandIncidence S B e g) < ε := by
  have hnear : ∀ᶠ g : ℝ in 𝓝 0, ∀ e ∈ I, μ (bandIncidence S B e g) < ε := by
    apply hI.eventually_forall_of_forall_eventually
    intro e he
    have hlim := tendsto_bandIncidence_measure_of_slice_null μ hS hB hfin e (hzero e he)
    have hev : ∀ᶠ n : ℕ in atTop, μ (bandIncidence S B e (1/((n : ℝ)+1))) < ε :=
      hlim.eventually (isOpen_Iio.mem_nhds hε)
    obtain ⟨n,hn⟩ := hev.exists
    let r : ℝ := 1/((n : ℝ)+1)
    have hr : 0 < r := by dsimp [r]; positivity
    refine Metric.eventually_nhds_iff.mpr ⟨r/2, by positivity, fun p hp => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hp
    have hp₀ : p.1 ≤ |p.1| := le_abs_self _
    exact (measure_mono (bandIncidence_subset_of_dist (S := S) (B := B)
      (show p.1 + |p.2-e| ≤ r by linarith only [hp.1, hp.2, hp₀]))).trans_lt hn
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨r/2,by positivity,fun e he g hg => hball ?_ e he⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hg.1]
  exact hg.2.trans_lt (half_lt_self hr)

end PeriodicAcoustic.Class37
