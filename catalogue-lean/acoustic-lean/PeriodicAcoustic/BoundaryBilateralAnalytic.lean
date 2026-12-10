import PeriodicAcoustic.BoundaryBilateralGauge
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! A two-sided exponentially summable vector gives an analytic
kernel section on punctured complex parameter space. -/

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace PeriodicAcoustic.BoundaryBilateral

def AbsolutelyExponential (x : Seq) : Prop :=
  ∀ R : ℝ, 1 < R → Summable (fun n : ℤ => R^n.natAbs*‖x n‖)

private def gaugeAnnulus (R : ℝ) : Set ℂ := {z | R⁻¹ < ‖z‖ ∧ ‖z‖ < R}

private theorem gaugeAnnulus_open (R : ℝ) : IsOpen (gaugeAnnulus R) := by
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem zero_not_mem_annulus {R : ℝ} (hR : 0 < R) : (0 : ℂ) ∉ gaugeAnnulus R := by
  intro h
  have h' : R⁻¹ < 0 := by simpa only [norm_zero] using h.1
  exact (not_lt_of_ge (inv_nonneg.mpr hR.le)) h'

private theorem exists_gaugeAnnulus {z : ℂ} (hz : z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ z ∈ gaugeAnnulus R := by
  have hNorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let R := max 1 (max ‖z‖ ‖z‖⁻¹)+1
  have hR : 1 < R := by dsimp only [R]; linarith [le_max_left (1 : ℝ) (max ‖z‖ ‖z‖⁻¹)]
  have hInv : ‖z‖⁻¹ < R := by
    have h := (le_max_right ‖z‖ ‖z‖⁻¹).trans (le_max_right 1 (max ‖z‖ ‖z‖⁻¹))
    dsimp only [R]
    linarith
  have hUp : ‖z‖ < R := by
    have h := (le_max_left ‖z‖ ‖z‖⁻¹).trans (le_max_right 1 (max ‖z‖ ‖z‖⁻¹))
    dsimp only [R]
    linarith
  exact ⟨R,hR,(inv_lt_comm₀ (zero_lt_one.trans hR) hNorm).mpr hInv,hUp⟩

private theorem norm_zpow_le_of_mem_annulus {R : ℝ} (hR : 1 < R) {z : ℂ}
    (hz : z ∈ gaugeAnnulus R) (n : ℤ) : ‖z^n‖ ≤ R^n.natAbs := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hz0 : 0 < ‖z‖ := (inv_pos.mpr hR0).trans hz.1
  have hInv : ‖z‖⁻¹ ≤ R := (inv_le_comm₀ hz0 hR0).mpr hz.1.le
  cases n with
  | ofNat n =>
      change ‖z^(n : ℤ)‖ ≤ R^n
      rw [norm_zpow, zpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg z) hz.2.le n
  | negSucc n =>
      change ‖z^(-((n+1 : ℕ) : ℤ))‖ ≤ R^(n+1)
      rw [norm_zpow, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) hInv (n+1)

private def gaugeTerm (x : Seq) (n : ℤ) (z : ℂ) : Seq := (z^n*x n) • coordinate n

def gaugeSeries (x : Seq) (z : ℂ) : Seq := ∑' n : ℤ, gaugeTerm x n z

private theorem gaugeTerm_bound (x : Seq) {R : ℝ} (hR : 1 < R) {z : ℂ}
    (hz : z ∈ gaugeAnnulus R) (n : ℤ) : ‖gaugeTerm x n z‖ ≤ R^n.natAbs*‖x n‖ := by
  rw [gaugeTerm, norm_smul, norm_mul, coordinate, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)),
    norm_one, mul_one]
  exact mul_le_mul_of_nonneg_right (norm_zpow_le_of_mem_annulus hR hz n) (norm_nonneg _)

private theorem gaugeTerm_summable (x : Seq) (hx : AbsolutelyExponential x)
    {z : ℂ} (hz : z ≠ 0) : Summable (fun n : ℤ => gaugeTerm x n z) := by
  obtain ⟨R,hR,hzR⟩ := exists_gaugeAnnulus hz
  apply Summable.of_norm
  exact (hx R hR).of_nonneg_of_le (fun _ => norm_nonneg _) (gaugeTerm_bound x hR hzR)

theorem gaugeSeries_apply (x : Seq) (hx : AbsolutelyExponential x) {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    gaugeSeries x z j = z^j*x j := by
  let E := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j
  change E (∑' n : ℤ, gaugeTerm x n z) = _
  rw [E.map_tsum (gaugeTerm_summable x hx hz), tsum_eq_single j]
  · change (gaugeTerm x j z) j = _
    simp [gaugeTerm, coordinate, lp.single_apply]
  · intro n hn
    change (gaugeTerm x n z) j = 0
    simp [gaugeTerm, coordinate, lp.single_apply, Ne.symm hn]

theorem gaugeSeries_analytic (x : Seq) (hx : AbsolutelyExponential x) :
    AnalyticOnNhd ℂ (gaugeSeries x) ({0}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isClosed_singleton.isOpen_compl
  intro z hz
  have hz0 : z ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hz
  obtain ⟨R,hR,hzR⟩ := exists_gaugeAnnulus hz0
  have hD (n : ℤ) : DifferentiableOn ℂ (gaugeTerm x n) (gaugeAnnulus R) :=
    (((differentiableOn_zpow n (gaugeAnnulus R)
      (Or.inl (zero_not_mem_annulus (zero_lt_one.trans hR)))).mul_const (x n)).smul_const (coordinate n))
  have hOpen := gaugeAnnulus_open R
  have h := Complex.differentiableOn_tsum_of_summable_norm (hx R hR) hD hOpen
    (fun n _ hz' => gaugeTerm_bound x hR hz' n)
  exact (h.differentiableAt (hOpen.mem_nhds hzR)).differentiableWithinAt

theorem gaugeSeries_kernel (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ n, |w n| ≤ M)
    {x : Seq} (hx : AbsolutelyExponential x) (hx0 : x ≠ 0)
    (hKernel : pencil (weightedShift w M hM hw) 1 x = 0) :
    ∀ z : ℂ, z ≠ 0 → gaugeSeries x z ≠ 0 ∧
      pencil (weightedShift w M hM hw) z (gaugeSeries x z) = 0 := by
  intro z hz
  have hEq (n : ℤ) := gaugeSeries_apply x hx hz n
  have hGauge : Summable (fun n : ℤ => ‖z^n*x n‖^2) :=
    (seqSummable (gaugeSeries x z)).congr (fun n => congrArg (fun y : ℂ => ‖y‖^2) (hEq n))
  have hVector : gaugeSeries x z = gauge z x hGauge := by
    apply lp.ext
    funext n
    exact hEq n
  rw [hVector]
  exact ⟨gauge_ne_zero hz hx0 hGauge, gauge_kernel_of_kernel_one w M hM hw hz x hKernel hGauge⟩


end PeriodicAcoustic.BoundaryBilateral
