import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A sequence of small bad-set bounds yields one uniform clearance
profile across a countable list of energy windows. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PeriodicAcoustic

/-- If every window has its own positive power saving, one common
tolerance sequence fits the countable union of bad sets into any
prescribed positive measure budget. No measurability is needed. -/
theorem exists_uniform_clearance_profile
    {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {B : ℝ} (hB : 0 < B)
    (C γ : ℕ → ℝ) (hC : ∀ n, 0 < C n) (hγ : ∀ n, 0 < γ n)
    (bad : X → ℕ → ℝ → Set Ω)
    (hbad : ∀ x n ε, 0 < ε → ε ≤ 1 →
      μ (bad x n ε) ≤ ENNReal.ofReal (C n*ε^γ n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ x, μ (⋃ n, bad x n (ε n)) ≤ ENNReal.ofReal B := by
  let q (n : ℕ) := (B/2) * (1/2 : ℝ)^n
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hgeo : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
    simpa only [show ((1 : ℝ)-1/2)⁻¹ = 2 by norm_num] using
      (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1))
  have hqSum : HasSum q B := by
    simpa only [q,show (B/2)*2 = B by ring] using hgeo.mul_left (B/2)
  let ε (n : ℕ) := min 1 ((q n/C n)^(γ n)⁻¹)
  have hε (n : ℕ) : 0 < ε n ∧ ε n ≤ 1 :=
    ⟨lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos (hq n) (hC n)) _),min_le_left _ _⟩
  have hcost (n : ℕ) : C n*(ε n)^γ n ≤ q n := by
    have hdiv : 0 < q n/C n := div_pos (hq n) (hC n)
    have hpower : ((q n/C n)^(γ n)⁻¹)^γ n = q n/C n := by
      rw [← Real.rpow_mul hdiv.le,inv_mul_cancel₀ (hγ n).ne',Real.rpow_one]
    calc
      _ ≤ C n*(((q n/C n)^(γ n)⁻¹)^γ n) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hε n).1.le (min_le_right _ _) (hγ n).le) (hC n).le
      _ = q n := by rw [hpower,mul_comm (C n),div_mul_cancel₀ _ (hC n).ne']
  refine ⟨ε,hε,fun x => ?_⟩
  calc
    μ (⋃ n, bad x n (ε n)) ≤ ∑' n, μ (bad x n (ε n)) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (q n) := ENNReal.tsum_le_tsum fun n =>
      (hbad x n (ε n) (hε n).1 (hε n).2).trans (ENNReal.ofReal_le_ofReal (hcost n))
    _ = ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hq n).le) hqSum.summable,hqSum.tsum_eq]

/-- Removing a set of measure at most δ times the reference length
leaves measure at least (1−δ) times that length. -/
theorem measure_good_clearance_of_bad_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {J S : Set Ω} {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hJ : μ J = ENNReal.ofReal L)
    (hS : μ S ≤ ENNReal.ofReal (δ*L)) :
    ENNReal.ofReal ((1-δ)*L) ≤ μ (J \ S) := by
  have hsub : J ⊆ (J \ S) ∪ S := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Or.inr hs
    · exact Or.inl ⟨hx,hs⟩
  have hsum : μ J ≤ μ (J \ S) + ENNReal.ofReal (δ*L) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (le_refl _) hS))
  have hdiff : μ J - ENNReal.ofReal (δ*L) ≤ μ (J \ S) := tsub_le_iff_right.mpr hsum
  rw [hJ,← ENNReal.ofReal_sub _ (mul_nonneg hδ hL)] at hdiff
  simpa only [sub_mul,one_mul] using hdiff

/-- A common clearance profile on a finite interval. Its bad union uses
at most the prescribed fraction of the length, and the good subset
retains the complementary measure. -/
theorem exists_uniform_clearance_profile_on_Icc {X : Type*}
    {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ) (C γ : ℕ → ℝ)
    (hC : ∀ n, 0 < C n) (hγ : ∀ n, 0 < γ n)
    (bad : X → ℕ → ℝ → Set ℝ)
    (hbad : ∀ x n ε, 0 < ε → ε ≤ 1 →
      volume (bad x n ε) ≤ ENNReal.ofReal (C n*ε^γ n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧ ∀ x,
      volume (⋃ n, bad x n (ε n)) ≤ ENNReal.ofReal (δ*(r-l)) ∧
      ENNReal.ofReal ((1-δ)*(r-l)) ≤ volume (Icc l r \ ⋃ n, bad x n (ε n)) := by
  have hL : 0 < r-l := sub_pos.mpr hlr
  obtain ⟨ε,hε,hmeasure⟩ := exists_uniform_clearance_profile volume (mul_pos hδ hL) C γ hC hγ bad hbad
  exact ⟨ε,hε,fun x => ⟨hmeasure x,
    measure_good_clearance_of_bad_budget volume hL.le hδ.le Real.volume_Icc (hmeasure x)⟩⟩

end PeriodicAcoustic
