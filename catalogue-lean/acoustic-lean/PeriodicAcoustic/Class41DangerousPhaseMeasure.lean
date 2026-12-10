import PeriodicAcoustic.Class37LayeredShearedPhase

/-! A uniform last-phase width for each dangerous momentum yields
the product of that width and the length of the dangerous interval.
Unfolding avoids counting the integer channels separately. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class41

open Class37

/-- The measurable set `H` uses coordinates `(last phase, momentum)`.
The physical bad set counts every shifted copy of its momentum coordinate. -/
theorem volume_dangerousPhase_union_le
    {p : ℝ} (hp : 0 < p) {H : Set (ℝ × ℝ)} (hH : MeasurableSet H)
    {J : Set ℝ} (hJ : MeasurableSet J) {W : ℝ≥0∞}
    (hsupport : ∀ z ∈ H, z.2 ∈ J)
    (hwidth : ∀ q ∈ J, (volume.restrict (Ioc 0 p)) ((fun b : ℝ => (b,q)) ⁻¹' H) ≤ W) :
    volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 p ∧ z.2 ∈ Ioc 0 p ∧
      ∃ m : ℤ, (z.2,z.1+p*(m : ℝ)) ∈ H} ≤ W*volume J := by
  refine (measure_mono ?_).trans ((volume_shearedLayeredPhaseBad_le hp (fun _ => 0) measurable_const hH).trans ?_)
  · rintro ⟨b₁,b₂⟩ ⟨hb₁,hb₂,m,hm⟩
    apply mem_shearedLayeredPhaseBad_of_channel (fun _ => 0) hb₁ hb₂ m (0 : ℤ)
    · simpa using hb₂
    · simpa using hm
  · rw [Measure.prod_apply_symm hH]
    calc
      _ ≤ ∫⁻ q, J.indicator (fun _ => W) q := by
        apply lintegral_mono
        intro q
        by_cases hq : q ∈ J
        · rw [indicator_of_mem hq]
          exact hwidth q hq
        · rw [indicator_of_notMem hq]
          have he : (fun b : ℝ => (b,q)) ⁻¹' H = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro b hb
            exact hq (hsupport (b,q) hb)
          change (volume.restrict (Ioc 0 p)) ((fun b : ℝ => (b,q)) ⁻¹' H) ≤ 0
          rw [he,measure_empty]
      _ = _ := lintegral_indicator_const hJ W

end PeriodicAcoustic.Class41
