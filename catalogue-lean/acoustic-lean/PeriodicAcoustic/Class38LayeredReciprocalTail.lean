import PeriodicAcoustic.Class37LayeredChannelRestriction
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! An explicit Cauchy–Schwarz estimate for every high transverse Fourier
tail, without a finite-support hypothesis. -/

noncomputable section

open UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class38

open Class37

attribute [local instance] circleHaarMeasureSpace

private def reciprocalSquareTailNat (N n : ℕ) : ℝ :=
  if N ≤ n then ((n : ℝ)^2)⁻¹ else 0

private theorem reciprocalSquareTailNat_nonneg (N n : ℕ) : 0 ≤ reciprocalSquareTailNat N n := by
  unfold reciprocalSquareTailNat
  split_ifs <;> positivity

private theorem reciprocalSquareTailNat_sum_le {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ) :
    (∑ n ∈ s, reciprocalSquareTailNat N n) ≤ ((N-1 : ℕ) : ℝ)⁻¹ := by
  let k := N-1
  let m := max k (s.sup id)
  have hkm : k ≤ m := le_max_left _ _
  have hk : k ≠ 0 := by dsimp only [k]; omega
  unfold reciprocalSquareTailNat
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ioc k m) ?_
    (fun n _ _ => by positivity)).trans ?_
  · intro n hn
    obtain ⟨hs,hn'⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_Ioc.mpr ⟨?_, (Finset.le_sup (f := id) hs).trans (le_max_right _ _)⟩
    dsimp only [k]
    omega
  · exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hk hkm).trans (sub_le_self _ (by positivity))

set_option maxHeartbeats 800000 in
private theorem reciprocalSquareTailInt_tsum_le {N : ℕ} (hN : 2 ≤ N) :
    let f := fun q : ℤ => reciprocalSquareTailNat N q.natAbs
    Summable f ∧ (∑' q : ℤ, f q) ≤ 2*((N-1 : ℕ) : ℝ)⁻¹ := by
  dsimp only
  let f : ℕ → ℝ := reciprocalSquareTailNat N
  let S := ∑' n : ℕ, f n
  have hNat : Summable f := summable_of_sum_le (reciprocalSquareTailNat_nonneg N)
    (reciprocalSquareTailNat_sum_le hN)
  have hS : S ≤ ((N-1 : ℕ) : ℝ)⁻¹ := hNat.tsum_le_of_sum_le (reciprocalSquareTailNat_sum_le hN)
  have h₀ : f 0 = 0 := ite_eq_right (by omega)
  have hpos : HasSum (fun n : ℕ => reciprocalSquareTailNat N (n : ℤ).natAbs) S := by
    simpa only [Int.natAbs_natCast] using hNat.hasSum
  have hneg : HasSum (fun n : ℕ => reciprocalSquareTailNat N (-(n+1 : ℤ)).natAbs) S := by
    have hs := (hasSum_nat_add_iff' 1).mpr hNat.hasSum
    have hAbs (n : ℕ) : (-(n+1 : ℤ)).natAbs = n+1 := by
      rw [Int.natAbs_neg,← Nat.cast_succ,Int.natAbs_natCast]
    simpa only [Finset.sum_range_one,h₀,sub_zero,hAbs] using hs
  have hsum : HasSum (fun q : ℤ => reciprocalSquareTailNat N q.natAbs) (S+S) :=
    HasSum.of_nat_of_neg_add_one hpos hneg
  exact ⟨hsum.summable,by rw [hsum.tsum_eq]; linarith only [hS]⟩

/-- Weight of a shifted reciprocal on the high part of the integer lattice. -/
def layeredReciprocalTailWeight (N : ℕ) (d : ℝ) (q : ℤ) : ℝ :=
  if N ≤ q.natAbs then |(q : ℝ)+d|⁻¹ else 0

theorem layeredReciprocalTailWeight_nonneg (N : ℕ) (d : ℝ) (q : ℤ) :
    0 ≤ layeredReciprocalTailWeight N d q := by
  unfold layeredReciprocalTailWeight
  split_ifs <;> positivity

/-- A reciprocal shift whose absolute size is at most half the cutoff has
square sum at most `8/(N-1)` over the two high-frequency tails. -/
theorem layeredReciprocalTailWeight_square_sum {N : ℕ} (hN : 2 ≤ N) {d : ℝ}
    (hd : 2*|d| ≤ N) :
    Summable (fun q : ℤ => (layeredReciprocalTailWeight N d q)^2) ∧
      (∑' q : ℤ, (layeredReciprocalTailWeight N d q)^2) ≤ 8*((N-1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨hS,hSle⟩ := reciprocalSquareTailInt_tsum_le hN
  have hq (q : ℤ) : (layeredReciprocalTailWeight N d q)^2 ≤ 4*reciprocalSquareTailNat N q.natAbs := by
    unfold layeredReciprocalTailWeight reciprocalSquareTailNat
    split_ifs with hhigh
    · have hν : (N : ℝ) ≤ q.natAbs := by exact_mod_cast hhigh
      have hνpos : 0 < (q.natAbs : ℝ) := by
        have hNpos : 0 < N := by omega
        exact (Nat.cast_pos.mpr hNpos).trans_le hν
      have htri : (q.natAbs : ℝ) ≤ |(q : ℝ)+d|+|d| := by
        rw [Nat.cast_natAbs,Int.cast_abs]
        simpa only [add_neg_cancel_right,abs_neg] using abs_add_le ((q : ℝ)+d) (-d)
      have hlo : (q.natAbs : ℝ)/2 ≤ |(q : ℝ)+d| := by linarith only [htri,hd,hν]
      have hi : |(q : ℝ)+d|⁻¹ ≤ ((q.natAbs : ℝ)/2)⁻¹ := inv_anti₀ (by positivity) hlo
      have hs := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hi 2
      have hsq : (((q.natAbs : ℝ)/2)⁻¹)^2 = 4*((q.natAbs : ℝ)^2)⁻¹ := by
        rw [inv_div,div_pow,div_eq_mul_inv]
        norm_num
      exact hs.trans_eq hsq
    · norm_num
  have hv : Summable (fun q : ℤ => (layeredReciprocalTailWeight N d q)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hq (hS.mul_left 4)
  refine ⟨hv, (hv.tsum_le_tsum hq (hS.mul_left 4)).trans ?_⟩
  rw [tsum_mul_left]
  linarith only [hSle]

/-- The weighted Fourier tail of any square-integrable layer envelope is
summable and decays at rate at least `(N-1)^(-1/2)`. -/
theorem layered_fourierReciprocal_tail_le {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 2*|d| ≤ N)
    (γ : LayeredCircleL2) :
    Summable (fun q : ℤ => ‖fourierBasis.repr γ q‖*layeredReciprocalTailWeight N d q) ∧
      (∑' q : ℤ, ‖fourierBasis.repr γ q‖*layeredReciprocalTailWeight N d q) ≤
        ‖γ‖*Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨hs,hsle⟩ := layeredReciprocalTailWeight_square_sum hN hd
  let w := layeredReciprocalTailWeight N d
  have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hwn (q : ℤ) : ‖(w q : ℂ)‖ = w q := Complex.norm_of_nonneg (layeredReciprocalTailWeight_nonneg N d q)
  have hw : Memℓp (fun q : ℤ => (w q : ℂ)) 2 := (memℓp_gen_iff htwo).mpr (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hwn] using hs)
  let v : lp (fun _ : ℤ => ℂ) 2 := ⟨fun q => (w q : ℂ),hw⟩
  have hv (q : ℤ) : ‖v q‖ = w q := by
    change ‖(w q : ℂ)‖ = w q
    exact Complex.norm_of_nonneg (layeredReciprocalTailWeight_nonneg N d q)
  have hpair := lp.tsum_mul_le_mul_norm (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two :
    ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal)) (fourierBasis.repr γ) v
  simp only [hv,fourierBasis.repr.norm_map] at hpair
  refine ⟨hpair.1, hpair.2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg γ))⟩
  apply (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  have he := lp.norm_rpow_eq_tsum htwo v
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,hv] at he
  exact he.le.trans hsle

end PeriodicAcoustic.Class38
