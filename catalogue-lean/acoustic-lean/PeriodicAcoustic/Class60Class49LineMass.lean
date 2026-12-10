import PeriodicAcoustic.Class59PositiveTail

/-! The literal retained gap and the restored positive exterior baseline
control the whole physical mass. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class60

open Class59

theorem class49_mass_le_retainedGap_add_axialExteriorTail (u : formGraph 0) :
    (1/25 : ℝ)*‖formGraphValue 0 u‖^2 ≤
      retainedGapForm (retainedPhysicalFourier (formGraphValue 0 u)) +
        axialExteriorTail 4 (formGraphValue 0 u) := by
  let f := formGraphValue 0 u
  let J : Finset ℤ := {-4,-3,-2,-1,0,1,2,3}
  let μ (n : ℤ) := ‖axialL2Projection n f‖^2
  let M (n : ℤ) := if n ∈ J then (1/25 : ℝ)*μ n else 0
  let T (n : ℤ) := if n < -4 ∨ 4 ≤ n then axialTailTerm f n else 0
  have hJ (n : ℤ) : n ∉ J ↔ n < -4 ∨ 4 ≤ n := by
    simp [J]
    omega
  have hT₀ (n : ℤ) : 0 ≤ T n := by unfold T; split <;> simp [axialTailTerm_nonneg]
  have hTs : Summable T :=
    (summable_axialTailTerm u).of_nonneg_of_le hT₀ (fun n => by
      unfold T
      split
      · exact le_rfl
      · exact axialTailTerm_nonneg f n)
  have hμ : HasSum μ (‖f‖^2) := axialL2Projection_norm_hasSum f
  have hMs : Summable M := (hμ.summable.mul_left (1/25 : ℝ)).of_nonneg_of_le
    (fun n => by unfold M μ; split <;> positivity) (fun n => by
      unfold M
      split
      · exact le_rfl
      · unfold μ; positivity)
  have hM : (∑' n, M n) = (1/25 : ℝ)*∑ n ∈ J, μ n := by
    rw [tsum_eq_sum (s := J) (fun n hn => by simp [M,hn]), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n hn => by simp [M,hn])
  have hPoint (n : ℤ) : (1/25 : ℝ)*μ n ≤ M n + T n := by
    by_cases hn : n ∈ J
    · have ho : ¬ (n < -4 ∨ 4 ≤ n) := fun ho => (hJ n).mpr ho hn
      simp [M,T,hn,ho]
    · have ho : n < -4 ∨ 4 ≤ n := (hJ n).mp hn
      simp only [M,T,ite_eq_right hn,ite_eq_left ho,zero_add]
      have hp : 1 ≤ |axialMomentumReal n| := by
        rcases ho with ho | ho
        · have h : (n : ℝ) < -4 := by exact_mod_cast ho
          rw [axialMomentumReal,abs_of_nonpos (by linarith)]
          linarith
        · have h : (4 : ℝ) ≤ n := by exact_mod_cast ho
          rw [axialMomentumReal,abs_of_nonneg (by linarith)]
          linarith
      unfold axialTailTerm μ
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) hp) (sq_nonneg _)
  have hGap (i : Fin 4) : (1/25 : ℝ) ≤ (gap (i.castAdd 2) : ℝ) := by
    have h : ∀ i : Fin 4, (1/25 : ℚ) ≤ gap (i.castAdd 2) := by decide +kernel
    have hcast : ((1/25 : ℚ) : ℝ) ≤ (gap (i.castAdd 2) : ℝ) := Rat.cast_le.mpr (h i)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hJGap : (1/25 : ℝ)*∑ n ∈ J, μ n ≤ retainedGapForm (retainedPhysicalFourier f) := by
    have hIdent : (∑ n ∈ J, μ n) = ∑ i : Fin 4, axialPairNorm f (i.castAdd 2)^2 := by
      norm_num [J,μ,Fin.sum_univ_four,axialPairNorm_sq]
      ring
    rw [hIdent,Finset.mul_sum,retainedGapForm]
    simp only [retainedPhysicalFourier_pair_norm]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hGap i) (sq_nonneg _))
  have hBound := (hμ.summable.mul_left (1/25 : ℝ)).tsum_le_tsum hPoint (hMs.add hTs)
  rw [tsum_mul_left,hμ.tsum_eq,hMs.tsum_add hTs,hM] at hBound
  exact hBound.trans (add_le_add hJGap le_rfl)

end PeriodicAcoustic.Class60
