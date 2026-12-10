import PeriodicAcoustic.BoundaryBilateralAnalytic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! The bilateral recurrence with decaying weights forces exponential
summability at every rate, for each nonzero eigenvalue. -/

noncomputable section

open Set
open scoped ENNReal

namespace PeriodicAcoustic.BoundaryBilateral

private def tailValues (x : Seq) (N : ℕ) : Set ℝ :=
  {v | ∃ n : ℤ, N ≤ n.natAbs ∧ v = ‖x n‖}

private def tailSup (x : Seq) (N : ℕ) : ℝ := sSup (tailValues x N)

private theorem tail_nonempty (x : Seq) (N : ℕ) : (tailValues x N).Nonempty :=
  ⟨‖x (N : ℤ)‖, (N : ℤ), le_rfl, rfl⟩

private theorem tail_bounded (x : Seq) (N : ℕ) : BddAbove (tailValues x N) := by
  refine ⟨‖x‖,?_⟩
  rintro v ⟨n,_,rfl⟩
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n

private theorem norm_le_tailSup (x : Seq) {N : ℕ} {n : ℤ} (hn : N ≤ n.natAbs) :
    ‖x n‖ ≤ tailSup x N := le_csSup (tail_bounded x N) ⟨n,hn,rfl⟩

private theorem tailSup_le_norm (x : Seq) (N : ℕ) : tailSup x N ≤ ‖x‖ := by
  apply csSup_le (tail_nonempty x N)
  rintro v ⟨n,_,rfl⟩
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n

private theorem finite_tail_to_cutoff {w : ℤ → ℝ}
    (hw : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |w n| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |w n| ≤ ε := by
  obtain ⟨S,hS⟩ := hw ε hε
  refine ⟨S.sup Int.natAbs+1, fun n hn => hS n ?_⟩
  intro h
  have h' : n.natAbs ≤ S.sup Int.natAbs := Finset.le_sup h
  omega

private theorem tail_recurrence (w : ℤ → ℝ) (x : Seq) {ρ q : ℝ} (hρ : 0 < ρ)
    (hq : 0 ≤ q) (hRec : ∀ n : ℤ,
      (w (n-1) : ℂ)*x (n-1)+(w n : ℂ)*x (n+1) = -((ρ : ℂ)*x n))
    (N : ℕ) (hTail : ∀ n : ℤ, N ≤ n.natAbs → |w n| ≤ ρ*q/2) :
    tailSup x (N+1) ≤ q*tailSup x N := by
  apply csSup_le (tail_nonempty x (N+1))
  rintro v ⟨n,hn,rfl⟩
  have hLeft : N ≤ (n-1).natAbs := by omega
  have hRight : N ≤ (n+1).natAbs := by omega
  have hCenter : N ≤ n.natAbs := by omega
  have hL := mul_le_mul (hTail (n-1) hLeft) (norm_le_tailSup x hLeft)
    (norm_nonneg _) (by positivity : 0 ≤ ρ*q/2)
  have hR := mul_le_mul (hTail n hCenter) (norm_le_tailSup x hRight)
    (norm_nonneg _) (by positivity : 0 ≤ ρ*q/2)
  have hNorm := norm_add_le ((w (n-1) : ℂ)*x (n-1)) ((w n : ℂ)*x (n+1))
  rw [hRec n, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hNorm
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hNorm
  apply (mul_le_mul_iff_right₀ hρ).mp
  nlinarith only [hL,hR,hNorm]

/-- Any bilateral eigenvector of nonzero eigenvalue has enough decay to
define the analytic gauge for every nonzero complex parameter. -/
theorem absolutelyExponential_of_bilateral_recurrence (w : ℤ → ℝ) (x : Seq) {ρ : ℝ}
    (hρ : 0 < ρ) (hRec : ∀ n : ℤ,
      (w (n-1) : ℂ)*x (n-1)+(w n : ℂ)*x (n+1) = -((ρ : ℂ)*x n))
    (hw : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |w n| ≤ ε) : AbsolutelyExponential x := by
  intro R hR
  have hR0 : 0 < R := zero_lt_one.trans hR
  let q := (2*R)⁻¹
  have hq : 0 < q := by dsimp only [q]; positivity
  obtain ⟨N,hN⟩ := finite_tail_to_cutoff hw (by positivity : 0 < ρ*q/2)
  have hPow (k : ℕ) : tailSup x (N+k) ≤ q^k*‖x‖ := by
    induction k with
    | zero => simpa only [Nat.add_zero, pow_zero, one_mul] using tailSup_le_norm x N
    | succ k ih =>
      calc
        _ ≤ q*tailSup x (N+k) := tail_recurrence w x hρ hq.le hRec (N+k)
          (fun n hn => hN n (by omega))
        _ ≤ q*(q^k*‖x‖) := mul_le_mul_of_nonneg_left ih hq.le
        _ = _ := by rw [pow_succ]; ring
  have hHalf (j : ℕ) : R^j*q^j = (1/2 : ℝ)^j := by
    rw [← mul_pow]
    congr 1
    dsimp only [q]
    field_simp [hR0.ne']
  have hFactor (j : ℕ) : (2*R)^j*(1/2 : ℝ)^j = R^j := by
    rw [← mul_pow]
    congr 1
    ring
  have hGeom : Summable (fun n : ℤ => (1/2 : ℝ)^n.natAbs) := by
    apply Summable.of_nat_of_neg
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1))
  apply (hGeom.mul_left ((2*R)^N*‖x‖)).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    let k := n.natAbs
    change R^k*‖x n‖ ≤ ((2*R)^N*‖x‖)*(1/2 : ℝ)^k
    by_cases hNk : N ≤ k
    · let j := k-N
      have hEq : N+j = k := Nat.add_sub_of_le hNk
      have hn := le_trans (norm_le_tailSup x (show k ≤ n.natAbs from le_rfl))
        (hEq ▸ hPow j)
      calc
        _ ≤ R^k*(q^j*‖x‖) := mul_le_mul_of_nonneg_left hn (pow_nonneg hR0.le _)
        _ = R^N*(1/2 : ℝ)^j*‖x‖ := by rw [← hEq, pow_add, ← hHalf j]; ring
        _ = _ := by rw [← hEq, pow_add, ← hFactor N]; ring
    · have hn := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n
      have h2R : (1 : ℝ) ≤ 2*R := by linarith
      calc
        _ ≤ R^k*‖x‖ := mul_le_mul_of_nonneg_left hn (pow_nonneg hR0.le _)
        _ = ((2*R)^k*‖x‖)*(1/2 : ℝ)^k := by rw [← hFactor k]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2R (le_of_lt (lt_of_not_ge hNk)))
            (norm_nonneg _)) (by positivity)


end PeriodicAcoustic.BoundaryBilateral
