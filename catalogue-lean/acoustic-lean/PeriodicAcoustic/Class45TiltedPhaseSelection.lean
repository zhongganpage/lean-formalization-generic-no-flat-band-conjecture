import PeriodicAcoustic.Class37LayeredShearedPhase
import Mathlib.Algebra.Order.Floor.Ring

/-! The shifted last phases can be folded into a single phase box
simultaneously for every retained first-channel hop. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class45

open Class37

/-- Every sheared second phase has an integer representative in the
same half-open phase interval as the physical unfolding. -/
theorem exists_tiltedPhaseRepresentative {p : ℝ} (hp : 0 < p) (b q c : ℝ) :
    ∃ l : ℤ, b+p*(l:ℝ)+c*q ∈ Ioc 0 p := by
  let x := (b+c*q)/p
  have hx : x*p = b+c*q := div_mul_cancel₀ _ hp.ne'
  have hlo : (⌈x⌉ : ℝ) < x+1 := Int.ceil_lt_add_one x
  have hhi : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  refine ⟨1-⌈x⌉,?_⟩
  have he : b+p*((↑(1-⌈x⌉ : ℤ)) : ℝ)+c*q = (x+1-(⌈x⌉ : ℝ))*p := by
    push_cast
    linear_combination -hx
  rw [he]
  have hu : x+1-(⌈x⌉ : ℝ) ≤ 1 := by linarith
  refine ⟨mul_pos (by linarith) hp,?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hp.le

/-- All of a finite family's unfolded bad channel sets are avoided by
one marked transverse phase whenever their total unfolded volume is
smaller than the physical phase box. -/
theorem exists_phase_avoiding_finite_tiltedChannelSets {ι : Type*}
    (I : Finset ι) {p : ℝ} (hp : 0 < p) (c : ℝ) (H : ι → Set (ℝ × ℝ))
    (hH : ∀ i ∈ I, MeasurableSet (H i))
    (hSize : (∑ i ∈ I, ((volume.restrict (Ioc 0 p)).prod volume) (H i)) <
      (ENNReal.ofReal p)^2) :
    ∃ b ∈ Ioc 0 p ×ˢ Ioc 0 p, ∀ i ∈ I, ∀ j l : ℤ,
      let q := b.1+p*(j:ℝ)
      let η := b.2+p*(l:ℝ)+c*q
      η ∈ Ioc 0 p → (η,q) ∉ H i := by
  let s (q : ℝ) := c*q
  have hs : Measurable s := measurable_const.mul measurable_id
  let T (i : ι) := shearedLayeredPhaseBad p s (H i)
  have hArea : volume (Ioc 0 p ×ˢ Ioc 0 p) = (ENNReal.ofReal p)^2 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,sub_zero,pow_two]
  have hUnion : volume (⋃ i ∈ I, T i) < volume (Ioc 0 p ×ˢ Ioc 0 p) := by
    rw [hArea]
    exact ((measure_biUnion_finset_le I T).trans
      (Finset.sum_le_sum fun i hi => volume_shearedLayeredPhaseBad_le hp s hs (hH i hi))).trans_lt hSize
  have hNot : ¬ (Ioc 0 p ×ˢ Ioc 0 p) ⊆ ⋃ i ∈ I, T i :=
    fun h => hUnion.not_ge (measure_mono h)
  obtain ⟨b,hb,hgood⟩ := not_subset.mp hNot
  refine ⟨b,hb,fun i hi j l hη hbad => hgood (mem_iUnion₂.mpr ⟨i,hi,?_⟩)⟩
  exact mem_shearedLayeredPhaseBad_of_channel s hb.1 hb.2 j l hη hbad

end PeriodicAcoustic.Class45

