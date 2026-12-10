import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Averaging actual channel compressions through measurable rank bounds. -/

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

private theorem tsum_shell_sq_le_rank_envelope
    {X M : Type*} (D : M → Set X) (H R : M → X → ℝ≥0∞) (K B : ℝ≥0∞)
    (hInside : ∀ m x, x ∈ D m → H m x ≤ B * R m x)
    (hOutside : ∀ m x, x ∉ D m → H m x ≤ K * R m x) (x : X) :
    (∑' m, H m x) ≤ K * (∑' m, R m x) + B * (∑' m, (D m).indicator (R m) x) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro m
  by_cases hx : x ∈ D m
  · rw [indicator_of_mem hx]
    exact (hInside m x hx).trans le_add_self
  · simpa only [indicator_of_notMem hx, mul_zero, add_zero] using hOutside m x hx

/-- A measurable upper bound for the source rank suffices to average
channel compressions. The compressed norm itself need not be used to
define the measurable envelope. -/
theorem lintegral_shell_sq_le_of_rank_envelope
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {M : Type*} [Countable M] (D : M → Set X) (hD : ∀ m, MeasurableSet (D m))
    (H R : M → X → ℝ≥0∞) (K B : ℝ≥0∞) (hR : ∀ m, Measurable (R m))
    (hInside : ∀ m x, x ∈ D m → H m x ≤ B * R m x)
    (hOutside : ∀ m x, x ∉ D m → H m x ≤ K * R m x) :
    (∫⁻ x, ∑' m, H m x ∂μ) ≤
      K * (∫⁻ x, ∑' m, R m x ∂μ) + B * (∫⁻ x, ∑' m, (D m).indicator (R m) x ∂μ) := by
  let S (x : X) := ∑' m, R m x
  let T (x : X) := ∑' m, (D m).indicator (R m) x
  have hS : Measurable S := Measurable.tsum hR
  have hT : Measurable T := Measurable.tsum (fun m => (hR m).indicator (hD m))
  have hbound (x : X) : (∑' m, H m x) ≤ K * S x + B * T x :=
    tsum_shell_sq_le_rank_envelope D H R K B hInside hOutside x
  refine (lintegral_mono hbound).trans_eq ?_
  have hKS : Measurable (fun x => K * S x) := measurable_const.mul hS
  rw [lintegral_add_left hKS,
    lintegral_const_mul K hS, lintegral_const_mul B hT]

/-- Sum the rank envelopes over all Fourier shifts. This bounds the average
of the entire compressed matrix even when its entries have only pointwise
upper bounds by measurable trial counts. -/
theorem lintegral_all_shell_sq_le_weighted_rank_envelopes
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Q M : Type*} [Countable Q] [Countable M]
    (D : Q → M → Set X) (hD : ∀ q m, MeasurableSet (D q m))
    (H R : Q → M → X → ℝ≥0∞) (K B : Q → ℝ≥0∞) (hR : ∀ q m, Measurable (R q m))
    (hInside : ∀ q m x, x ∈ D q m → H q m x ≤ B q * R q m x)
    (hOutside : ∀ q m x, x ∉ D q m → H q m x ≤ K q * R q m x)
    (w a : Q → ℝ≥0∞)
    (hAvg : ∀ q, K q * (∫⁻ x, ∑' m, R q m x ∂μ) +
      B q * (∫⁻ x, ∑' m, (D q m).indicator (R q m) x ∂μ) ≤ w q * a q) :
    (∫⁻ x, ∑' q, ∑' m, H q m x ∂μ) ≤ ∑' q, w q * a q := by
  let S (q : Q) (x : X) := ∑' m, R q m x
  let T (q : Q) (x : X) := ∑' m, (D q m).indicator (R q m) x
  let f (q : Q) (x : X) := K q * S q x + B q * T q x
  have hS (q : Q) : Measurable (S q) := Measurable.tsum (hR q)
  have hT (q : Q) : Measurable (T q) := Measurable.tsum (fun m => (hR q m).indicator (hD q m))
  have hKS (q : Q) : Measurable (fun x => K q * S q x) := measurable_const.mul (hS q)
  have hf (q : Q) : Measurable (f q) := (hKS q).add (measurable_const.mul (hT q))
  refine (lintegral_mono (fun x => ENNReal.tsum_le_tsum (fun q =>
    tsum_shell_sq_le_rank_envelope (D q) (H q) (R q) (K q) (B q)
      (hInside q) (hOutside q) x))).trans ?_
  rw [lintegral_tsum (fun q => (hf q).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro q
  change (∫⁻ x, K q * S q x + B q * T q x ∂μ) ≤ _
  rw [lintegral_add_left (hKS q), lintegral_const_mul _ (hS q), lintegral_const_mul _ (hT q)]
  exact hAvg q

end PeriodicAcoustic.Class44
