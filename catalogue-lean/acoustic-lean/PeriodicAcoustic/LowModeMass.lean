import PeriodicAcoustic.WeakFibre
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-! A physical weak eigenfunction must concentrate a prescribed fraction of
its mass on any finite set whose complement has sufficiently high momentum. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Parseval's mass outside a finite set is bounded by the kinetic energy
divided by any positive lower bound for the exterior mode weights. -/
theorem exterior_mass_bound (k : Phase) (S : Finset Index) (u : Index → ℂ)
    (w : ℝ) (hfloor : ∀ n ∉ S, w ≤ modeWeight k n)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight k n * ‖u n‖ ^ 2) :
    w * (mass u - ∑ n ∈ S, ‖u n‖ ^ 2) ≤ kinetic k u := by
  have hsplit := hm.sum_add_tsum_compl (s := S)
  have htail : mass u - ∑ n ∈ S, ‖u n‖ ^ 2 =
      ∑' n : ↑(S : Set Index)ᶜ, ‖u n‖ ^ 2 := by
    unfold mass
    linarith
  rw [htail, ← tsum_mul_left]
  calc
    _ ≤ ∑' n : ↑(S : Set Index)ᶜ, modeWeight k n * ‖u n‖ ^ 2 :=
      ((hm.subtype _).mul_left w).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (hfloor n n.property) (sq_nonneg _)) (hk.subtype _)
    _ ≤ kinetic k u := by
      have hsum : 0 ≤ ∑ n ∈ S, modeWeight k n * ‖u n‖ ^ 2 :=
        Finset.sum_nonneg fun n _ => mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _)
      have h := hk.sum_add_tsum_compl (s := S)
      unfold kinetic
      linarith

/-- Every weak solution obeys the physical finite-mode mass bound. -/
theorem weak_solution_low_mode_mass {A : Field} {a E w : ℝ} (ha : 0 ≤ a)
    (hb : BoundedField A) (he : RealElliptic A a) {k : Phase} (S : Finset Index)
    (hfloor : ∀ n ∉ S, w ≤ modeWeight k n) (u : FormVector k)
    (hw : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    a * w * (mass (mFourierCoeff u.val) - ∑ n ∈ S, ‖mFourierCoeff u.val n‖ ^ 2)
      ≤ E * mass (mFourierCoeff u.val) := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
      (exterior_mass_bound k S _ w hfloor (hasSum_sq_mFourierCoeff u.val).summable
        (gradient_parseval k u.val u.grad u.grad_coeff).summable) ha).trans
    (weak_solution_energy_bound hb he u hw)

/-- The cube of integral Fourier indices with component size at most K. -/
def modeCube (K : ℕ) : Finset Index :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Throughout the closed Brillouin cube, leaving the index cube forces
one physical momentum component to have absolute value at least 2π(K+1/2). -/
theorem outside_modeCube_floor (K : ℕ) (k : Phase) (hk : ∀ j, |k j| ≤ Real.pi)
    (n : Index) (hn : n ∉ modeCube K) :
    (2 * Real.pi * ((K : ℝ) + 1 / 2)) ^ 2 ≤ modeWeight k n := by
  obtain ⟨j, hj⟩ : ∃ j, n j ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    simpa only [modeCube, Fintype.mem_piFinset, not_forall] using hn
  have hsize : (K : ℤ) + 1 ≤ |n j| := by
    simp only [Finset.mem_Icc] at hj
    rcases le_or_gt 0 (n j) with hp | hp
    · rw [abs_of_nonneg hp]
      omega
    · rw [abs_of_neg hp]
      omega
  have hr : (K : ℝ) + 1 ≤ |(n j : ℝ)| := by exact_mod_cast hsize
  have htri := abs_sub (2 * Real.pi * (n j : ℝ) + k j) (k j)
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)] at htri
  have hmoment : 2 * Real.pi * ((K : ℝ) + 1 / 2) ≤ |momentum k n j| := by
    unfold momentum
    nlinarith only [htri, hk j, mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * Real.pi by positivity)]
  calc
    _ ≤ |momentum k n j| ^ 2 :=
      (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hmoment
    _ = momentum k n j ^ 2 := sq_abs _
    _ ≤ modeWeight k n :=
      Finset.single_le_sum (fun i _ => sq_nonneg (momentum k n i)) (Finset.mem_univ j)

end PeriodicAcoustic
