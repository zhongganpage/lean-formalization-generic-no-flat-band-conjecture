import PeriodicAcoustic.Class44RankEnvelope

/-! A common measurable envelope with separate total and restricted bounds. -/

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

/-- Combine a total rank majorant and an independent restricted majorant
without any measurability premise for the underlying physical rank. -/
theorem exists_measurable_rankEnvelope_of_two_bounds
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {M : Type*} (D : M → Set X) (hD : ∀ m, MeasurableSet (D m))
    (r R S : M → X → ℝ≥0∞) (hR : ∀ m, Measurable (R m)) (hS : ∀ m, Measurable (S m))
    (hr : ∀ m x, r m x ≤ R m x) (hs : ∀ m x, x ∈ D m → r m x ≤ S m x) :
    ∃ T : M → X → ℝ≥0∞, (∀ m, Measurable (T m)) ∧ (∀ m x, r m x ≤ T m x) ∧
      (∫⁻ x, ∑' m, T m x ∂μ) ≤ (∫⁻ x, ∑' m, R m x ∂μ) ∧
      (∫⁻ x, ∑' m, (D m).indicator (T m) x ∂μ) ≤
        (∫⁻ x, ∑' m, (D m).indicator (S m) x ∂μ) := by
  classical
  let T (m : M) := (D m).piecewise (fun x => min (R m x) (S m x)) (R m)
  have hT (m : M) : Measurable (T m) :=
    ((hR m).min (hS m)).piecewise (hD m) (hR m)
  have hin (m : M) (x : X) (hx : x ∈ D m) : T m x = min (R m x) (S m x) :=
    piecewise_eq_of_mem (D m) (fun y => min (R m y) (S m y)) (R m) hx
  have hout (m : M) (x : X) (hx : x ∉ D m) : T m x = R m x :=
    piecewise_eq_of_notMem (D m) (fun y => min (R m y) (S m y)) (R m) hx
  refine ⟨T,hT,?_,?_,?_⟩
  · intro m x
    by_cases hx : x ∈ D m
    · rw [hin m x hx]
      exact le_min (hr m x) (hs m x hx)
    · exact (hr m x).trans_eq (hout m x hx).symm
  · refine lintegral_mono (fun x => ENNReal.tsum_le_tsum (fun m => ?_))
    by_cases hx : x ∈ D m
    · exact (hin m x hx).trans_le (min_le_left _ _)
    · exact (hout m x hx).le
  · refine lintegral_mono (fun x => ENNReal.tsum_le_tsum (fun m => ?_))
    by_cases hx : x ∈ D m
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact (hin m x hx).trans_le (min_le_right _ _)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

end PeriodicAcoustic.Class44
