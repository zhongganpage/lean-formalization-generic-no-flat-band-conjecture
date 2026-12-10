import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar tail used for the matrix Wiener-norm approximation. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class53

/-- Majorant for one error degree: the binomial coefficient bound, the
size of its frequency cube, and the exponential norm of its matrix power. -/
def halfBinomialWienerMajorant (N : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ)+1)*(2*(k : ℝ)*N+1)^3*q^k

theorem halfBinomialWienerMajorant_nonneg (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ halfBinomialWienerMajorant N q k := by
  unfold halfBinomialWienerMajorant
  positivity

theorem summable_halfBinomialWienerMajorant (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (halfBinomialWienerMajorant N q) := by
  have hBase (d : ℕ) : Summable (fun k : ℕ => (k : ℝ)^d*q^k) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hq])
  have hPoly : Summable (fun k : ℕ => ((k : ℝ)+1)^4*q^k) := by
    have h := ((((hBase 4).add ((hBase 3).mul_left 4)).add
      ((hBase 2).mul_left 6)).add ((hBase 1).mul_left 4)).add (hBase 0)
    refine h.congr (fun k => ?_)
    ring
  refine Summable.of_nonneg_of_le (halfBinomialWienerMajorant_nonneg N hq)
    (fun k => ?_) (hPoly.mul_left ((2*(N : ℝ)+1)^3))
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCube : (2*(k : ℝ)*N+1)^3 ≤ ((2*(N : ℝ)+1)*((k : ℝ)+1))^3 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hK,hN]
  have hP := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hCube (show 0 ≤ (k : ℝ)+1 by positivity)) (pow_nonneg hq k)
  unfold halfBinomialWienerMajorant
  refine hP.trans_eq ?_
  ring

/-- The entire finite band of possible error degrees tends to zero. -/
theorem tendsto_halfBinomialWiener_tail (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.Ico (m+1) (2*m+1), halfBinomialWienerMajorant N q k)
      atTop (𝓝 0) := by
  let f := halfBinomialWienerMajorant N q
  have hS : Summable f := summable_halfBinomialWienerMajorant N hq hq1
  have hSub : Tendsto (fun m : ℕ => (∑' k, f k)-(∑ k ∈ Finset.range (m+1), f k))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' k, f k)).sub
      (hS.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, sub_self] using h
  refine squeeze_zero (fun m => Finset.sum_nonneg fun _ _ => halfBinomialWienerMajorant_nonneg N hq _)
    (fun m => ?_) hSub
  have hd : Disjoint (Finset.range (m+1)) (Finset.Ico (m+1) (2*m+1)) := by
    apply Finset.disjoint_left.mpr
    intro k h₁ h₂
    rw [Finset.mem_range] at h₁
    rw [Finset.mem_Ico] at h₂
    omega
  have h := hS.sum_le_tsum
    (Finset.range (m+1) ∪ Finset.Ico (m+1) (2*m+1))
    (fun k _ => halfBinomialWienerMajorant_nonneg N hq k)
  rw [Finset.sum_union hd] at h
  exact le_sub_iff_add_le.mpr (by simpa only [add_comm] using h)

end PeriodicAcoustic.Class53
