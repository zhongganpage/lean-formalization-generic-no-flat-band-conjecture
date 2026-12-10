import PeriodicAcoustic.BoundaryBilateralShift
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! Coordinate gauge transport for the bilateral Laurent pencil. -/

noncomputable section

open Set
open scoped InnerProductSpace Topology ENNReal

namespace PeriodicAcoustic.BoundaryBilateral

def pencil (K : Seq →L[ℂ] Seq) (z : ℂ) : Seq →L[ℂ] Seq :=
  1+z • K+z⁻¹ • K.adjoint

theorem pencil_coordinate (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (z : ℂ) (x : Seq) (n : ℤ) :
    pencil (weightedShift w M hM hw) z x n =
      x n+z*((w (n-1) : ℂ)*x (n-1))+z⁻¹*((w n : ℂ)*x (n+1)) := by
  simp only [pencil, add_apply, one_apply_eq_self,
    smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, weightedShift_apply, weightedShift_adjoint_apply]

def gauge (z : ℂ) (x : Seq) (hx : Summable (fun n : ℤ => ‖z^n*x n‖^2)) : Seq :=
  mkSeq (fun n => z^n*x n) hx

@[simp] theorem gauge_apply (z : ℂ) (x : Seq) (hx) (n : ℤ) : gauge z x hx n = z^n*x n := rfl

theorem gauge_ne_zero {z : ℂ} (hz : z ≠ 0) {x : Seq} (hx0 : x ≠ 0)
    (hx : Summable (fun n : ℤ => ‖z^n*x n‖^2)) : gauge z x hx ≠ 0 := by
  intro h
  apply hx0
  apply lp.ext
  funext n
  have hn := congrArg (fun u : Seq => u n) h
  simp only [gauge_apply, lp.coeFn_zero, Pi.zero_apply] at hn ⊢
  exact (mul_eq_zero.mp hn).resolve_left (zpow_ne_zero _ hz)

/-- Once the gauge belongs to ℓ², the coordinate recurrence transports
the kernel vector at `z=1` to the kernel at the prescribed nonzero `z`. -/
theorem gauge_kernel_of_kernel_one (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) {z : ℂ} (hz : z ≠ 0) (x : Seq)
    (hx : pencil (weightedShift w M hM hw) 1 x = 0)
    (hGauge : Summable (fun n : ℤ => ‖z^n*x n‖^2)) :
    pencil (weightedShift w M hM hw) z (gauge z x hGauge) = 0 := by
  apply lp.ext
  funext n
  have hn := congrArg (fun u : Seq => u n) hx
  simp only [pencil_coordinate, one_mul, inv_one, lp.coeFn_zero, Pi.zero_apply] at hn
  have hL : z*z^(n-1) = z^n := by
    calc
      _ = z^(1 : ℤ)*z^(n-1) := by rw [zpow_one]
      _ = z^(1+(n-1)) := (zpow_add₀ hz _ _).symm
      _ = z^n := by congr 1; omega
  have hR : z⁻¹*z^(n+1) = z^n := by
    have h := zpow_add₀ hz (-1 : ℤ) (n+1)
    rw [show -1+(n+1) = n by omega, zpow_neg, zpow_one] at h
    exact h.symm
  simp only [pencil_coordinate, gauge_apply, lp.coeFn_zero, Pi.zero_apply]
  calc
    _ = z^n*x n+(w (n-1) : ℂ)*(z*z^(n-1))*x (n-1)+
          (w n : ℂ)*(z⁻¹*z^(n+1))*x (n+1) := by ring
    _ = z^n*(x n+(w (n-1) : ℂ)*x (n-1)+(w n : ℂ)*x (n+1)) := by rw [hL,hR]; ring
    _ = 0 := by rw [hn,mul_zero]

theorem pencil_one_kernel_not_finitely_supported (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : ∀ n, w n ≠ 0) (x : Seq) (hx0 : x ≠ 0)
    (hx : pencil (weightedShift w M hM hw) 1 x = 0) :
    ¬ (∃ S : Finset ℤ, ∀ n ∉ S, x n = 0) := by
  classical
  rintro ⟨S,hS⟩
  let A := S.filter (fun n => x n ≠ 0)
  have hnz : ∃ n, x n ≠ 0 := by
    by_contra! hnz
    apply hx0
    apply lp.ext
    funext n
    simpa only [lp.coeFn_zero, Pi.zero_apply] using hnz n
  have hA : A.Nonempty := by
    obtain ⟨n,hn⟩ := hnz
    exact ⟨n,Finset.mem_filter.mpr ⟨by_contra (fun h => hn (hS n h)),hn⟩⟩
  let b := A.max' hA
  have hB : x b ≠ 0 := (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hAbove (j : ℤ) (hj : b < j) : x j = 0 := by
    by_contra h
    have hS' : j ∈ S := by_contra fun hs => h (hS j hs)
    exact (not_le_of_gt hj) (A.le_max' j (Finset.mem_filter.mpr ⟨hS',h⟩))
  have hn := congrArg (fun u : Seq => u (b+1)) hx
  simp only [pencil_coordinate, one_mul, inv_one, add_sub_cancel_right, lp.coeFn_zero, Pi.zero_apply,
    hAbove (b+1) (by omega), hAbove (b+1+1) (by omega), mul_zero, zero_add, add_zero] at hn
  exact hB ((mul_eq_zero.mp hn).resolve_left (Complex.ofReal_ne_zero.mpr (h0 b)))


end PeriodicAcoustic.BoundaryBilateral
