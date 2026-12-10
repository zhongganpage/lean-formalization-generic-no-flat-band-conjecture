import PeriodicAcoustic.BoundaryBilateralQuantitative
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! The Gaussian cubic envelope also bounds the actual two-sided
Hilbert-space tail, rather than only the individual coordinates. -/

noncomputable section

open scoped ENNReal

namespace PeriodicAcoustic.BoundaryBilateral

def bilateralTail (x : Seq) (N : ℕ) : Seq :=
  mkSeq (fun n => if N ≤ n.natAbs then x n else 0) (by
    apply (seqSummable x).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    split
    · exact le_rfl
    · simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg ‖x n‖)

@[simp] theorem bilateralTail_apply (x : Seq) (N : ℕ) (n : ℤ) :
    bilateralTail x N n = if N ≤ n.natAbs then x n else 0 := rfl

def tailGeometricMass : ℝ := ∑' n : ℤ, Real.exp (-(n.natAbs : ℝ)/24)

theorem tailGeometricMass_nonneg : 0 ≤ tailGeometricMass := tsum_nonneg (fun _ => Real.exp_nonneg _)

private theorem tailGeometricMass_summable : Summable (fun n : ℤ => Real.exp (-(n.natAbs : ℝ)/24)) := by
  have hExp (k : ℕ) : Real.exp (-(k : ℝ)/24) = (Real.exp (-(1 : ℝ)/24))^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hGeom : Summable (fun k : ℕ => (Real.exp (-(1 : ℝ)/24))^k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  apply Summable.of_nat_of_neg
  · simpa only [Int.natAbs_natCast, hExp] using hGeom
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast, hExp] using hGeom

/-- The squared ℓ² mass of the Gaussian bilateral tail decays with a
cubic exponent and an explicit constant independent of the cutoff. -/
theorem gaussian_bilateral_tail_norm_sq (x : Seq) {ρ : ℝ} (hρ : 0 < ρ)
    (hRec : ∀ n : ℤ,
      (gaussianWeight (n-1) : ℂ)*x (n-1)+(gaussianWeight n : ℂ)*x (n+1) = -((ρ : ℂ)*x n)) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ‖bilateralTail x M‖^2 ≤
      ‖x‖^2*Real.exp (-((M : ℝ)^3)/24)*tailGeometricMass := by
  obtain ⟨N,hDecay⟩ := gaussian_bilateral_eigenvector_eventual_cubic_decay x hρ hRec
  refine ⟨max 1 N,fun M hM => ?_⟩
  let C := ‖x‖^2*Real.exp (-((M : ℝ)^3)/24)
  rw [seqNorm]
  have hBound (n : ℤ) : ‖bilateralTail x M n‖^2 ≤ C*Real.exp (-(n.natAbs : ℝ)/24) := by
    rw [bilateralTail_apply]
    by_cases hn : M ≤ n.natAbs
    · rw [ite_eq_left hn]
      let k := (n.natAbs : ℝ)
      have hkM : (M : ℝ) ≤ k := by
        change (M : ℝ) ≤ (n.natAbs : ℝ)
        exact_mod_cast hn
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_left 1 N).trans hM
      have hk1 : 1 ≤ k := hM1.trans hkM
      have hk0 : 0 ≤ k := zero_le_one.trans hk1
      have hCubM : (M : ℝ)^3 ≤ k^3 := pow_le_pow_left₀ (by positivity) hkM 3
      have hCubk : k ≤ k^3 := by
        have h2 : k ≤ k^2 := by nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk1)]
        nlinarith only [mul_le_mul_of_nonneg_left h2 hk0,h2]
      have hExp : -(k^3)/12 ≤ -((M : ℝ)^3)/24+(-k/24) := by linarith only [hCubM,hCubk]
      have hx := hDecay n ((le_max_right 1 N).trans (hM.trans hn))
      calc
        _ ≤ (‖x‖*Real.exp (-(k^3)/24))^2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ = ‖x‖^2*Real.exp (-(k^3)/12) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          norm_num
          ring
        _ ≤ ‖x‖^2*Real.exp (-((M : ℝ)^3)/24+(-k/24)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (sq_nonneg _)
        _ = _ := by rw [Real.exp_add]; exact (mul_assoc _ _ _).symm
    · rw [ite_eq_right hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      dsimp only [C]
      positivity
  have hSum := (seqSummable (bilateralTail x M)).tsum_le_tsum hBound (tailGeometricMass_summable.mul_left C)
  rwa [tsum_mul_left] at hSum


end PeriodicAcoustic.BoundaryBilateral
