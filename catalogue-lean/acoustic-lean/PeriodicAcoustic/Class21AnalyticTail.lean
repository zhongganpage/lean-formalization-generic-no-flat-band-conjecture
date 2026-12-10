import PeriodicAcoustic.Class21GaugeHop
import PeriodicAcoustic.FourierGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The separate axial and transverse Fourier widths after a gauge
hop, with exponential control of the modes outside the analytic collar. -/

noncomputable section

open Filter UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class21

def axialLength (n : Index) : ℝ := |(n 0 : ℝ)|

def transverseLength (n : Index) : ℝ :=
  Real.sqrt (∑ j : Fin 2, (n j.succ : ℝ)^2)

def transverseWeight (K : Fin 2 → ℝ) (n : Index) : ℝ :=
  ∑ j, K j * |(n j.succ : ℝ)|

def anisotropicAnalyticWeight (α : ℝ) (γ : Fin 2 → ℝ) (n : Index) : ℝ :=
  (1 + axialLength n + transverseLength n)^4 *
    Real.exp (α * axialLength n + transverseWeight γ n)

def anisotropicAnalyticNorm {X : Type*} [SeminormedAddCommGroup X]
    (α : ℝ) (γ : Fin 2 → ℝ) (A : Index → X) : ℝ :=
  ∑' n, anisotropicAnalyticWeight α γ n * ‖A n‖

theorem anisotropicAnalyticWeight_nonneg (α : ℝ) (γ : Fin 2 → ℝ) (n : Index) :
    0 ≤ anisotropicAnalyticWeight α γ n := by
  unfold anisotropicAnalyticWeight
  positivity

theorem transverseLength_le_abs_sum (n : Index) :
    transverseLength n ≤ ∑ j : Fin 2, |(n j.succ : ℝ)| := by
  unfold transverseLength
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  apply Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) |>.mpr
  rw [add_pow_two, sq_abs, sq_abs]
  nlinarith only [mul_nonneg (abs_nonneg (n (Fin.succ 0) : ℝ))
    (abs_nonneg (n (Fin.succ 1) : ℝ))]

private theorem transverseWidth_cost_le (γ γ' K : Fin 2 → ℝ) (δ : ℝ)
    (hγ : ∀ j, γ' j + K j + δ ≤ γ j) (n : Index) :
    transverseWeight γ' n + transverseWeight K n + δ * ∑ j : Fin 2, |(n j.succ : ℝ)| ≤
      transverseWeight γ n := by
  unfold transverseWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (hγ j) (abs_nonneg _)

theorem gauge_weightedCoefficient_le {X : Type*} [SeminormedAddCommGroup X]
    (A B : Index → X) (α α' : ℝ) (γ γ' K : Fin 2 → ℝ) (δ P : ℝ)
    (hα : α' ≤ α) (hγ : ∀ j, γ' j + K j + δ ≤ γ j)
    (hδ : 0 ≤ δ) (n : Index) (hP : P ≤ δ * transverseLength n)
    (hGauge : ‖B n‖ ≤ Real.exp (transverseWeight K n) * ‖A n‖) :
    anisotropicAnalyticWeight α' γ' n * ‖B n‖ ≤
      Real.exp (-P) * (anisotropicAnalyticWeight α γ n * ‖A n‖) := by
  have hAng := transverseWidth_cost_le γ γ' K δ hγ n
  have hTail := hP.trans (mul_le_mul_of_nonneg_left (transverseLength_le_abs_sum n) hδ)
  have hAx := mul_le_mul_of_nonneg_right hα (abs_nonneg (n 0 : ℝ))
  change α' * axialLength n ≤ α * axialLength n at hAx
  let p := (1 + axialLength n + transverseLength n)^4
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hExp : Real.exp (α' * axialLength n + transverseWeight γ' n + transverseWeight K n) ≤
      Real.exp (-P + (α * axialLength n + transverseWeight γ n)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hAng, hTail, hAx]
  calc
    _ ≤ anisotropicAnalyticWeight α' γ' n * (Real.exp (transverseWeight K n) * ‖A n‖) :=
      mul_le_mul_of_nonneg_left hGauge (anisotropicAnalyticWeight_nonneg _ _ _)
    _ = p * Real.exp (α' * axialLength n + transverseWeight γ' n + transverseWeight K n) * ‖A n‖ := by
      rw [Real.exp_add]
      unfold anisotropicAnalyticWeight
      dsimp only [p]
      ring
    _ ≤ p * Real.exp (-P + (α * axialLength n + transverseWeight γ n)) * ‖A n‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hp) (norm_nonneg _)
    _ = _ := by
      rw [Real.exp_add]
      unfold anisotropicAnalyticWeight
      dsimp only [p]
      ring

/-- With exactly the required angular width cost, the gauge preserves
a smaller weighted coefficient budget. The axial width is reduced
independently. -/
theorem summable_and_analyticNorm_le_of_gauge {X : Type*} [SeminormedAddCommGroup X]
    (A B : Index → X) (α α' : ℝ) (γ γ' K : Fin 2 → ℝ) (hα : α' ≤ α)
    (hγ : ∀ j, γ' j + K j ≤ γ j)
    (hA : Summable fun n => anisotropicAnalyticWeight α γ n * ‖A n‖)
    (hGauge : ∀ n, ‖B n‖ ≤ Real.exp (transverseWeight K n) * ‖A n‖) :
    Summable (fun n => anisotropicAnalyticWeight α' γ' n * ‖B n‖) ∧
      anisotropicAnalyticNorm α' γ' B ≤ anisotropicAnalyticNorm α γ A := by
  have hLe (n : Index) : anisotropicAnalyticWeight α' γ' n * ‖B n‖ ≤
      anisotropicAnalyticWeight α γ n * ‖A n‖ := by
    simpa only [add_zero, zero_mul, neg_zero, Real.exp_zero, one_mul] using
      gauge_weightedCoefficient_le A B α α' γ γ' K 0 0 hα
        (fun j => by simpa only [add_zero] using hγ j) le_rfl n (by simp) (hGauge n)
  have hB := hA.of_nonneg_of_le
    (fun n => mul_nonneg (anisotropicAnalyticWeight_nonneg α' γ' n) (norm_nonneg (B n))) hLe
  exact ⟨hB, hB.tsum_le_tsum hLe hA⟩

/-- Discarding transverse shifts at least `d₀/h` leaves an
exponentially small tail in the smaller coefficient norm, with rate
`δ*d₀` supplied entirely by the angular width margins. -/
theorem summable_and_transverseTail_le {X : Type*} [SeminormedAddCommGroup X]
    (A B : Index → X) (α α' : ℝ) (γ γ' K : Fin 2 → ℝ) (δ d₀ h : ℝ)
    (hα : α' ≤ α) (hγ : ∀ j, γ' j + K j + δ ≤ γ j)
    (hδ : 0 ≤ δ)
    (hA : Summable fun n => anisotropicAnalyticWeight α γ n * ‖A n‖)
    (hGauge : ∀ n, ‖B n‖ ≤ Real.exp (transverseWeight K n) * ‖A n‖) :
    let tail (n : Index) :=
      if d₀/h ≤ transverseLength n then anisotropicAnalyticWeight α' γ' n * ‖B n‖ else 0
    Summable tail ∧ (∑' n, tail n) ≤ Real.exp (-(δ * d₀)/h) * anisotropicAnalyticNorm α γ A := by
  intro tail
  let T := Real.exp (-(δ * d₀)/h)
  have hT : 0 ≤ T := (Real.exp_pos _).le
  have hLe (n : Index) : tail n ≤ T * (anisotropicAnalyticWeight α γ n * ‖A n‖) := by
    dsimp only [tail]
    by_cases hn : d₀/h ≤ transverseLength n
    · rw [ite_eq_left hn]
      have hp : δ * d₀/h ≤ δ * transverseLength n := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hn hδ
      simpa only [T, neg_div] using
        gauge_weightedCoefficient_le A B α α' γ γ' K δ (δ * d₀/h) hα hγ hδ n hp (hGauge n)
    · rw [ite_eq_right hn]
      exact mul_nonneg hT (mul_nonneg (anisotropicAnalyticWeight_nonneg _ _ _) (norm_nonneg _))
  have hs := (hA.mul_left T).of_nonneg_of_le
    (fun n => by dsimp only [tail]; split <;>
      first | exact mul_nonneg (anisotropicAnalyticWeight_nonneg _ _ _) (norm_nonneg _) | exact le_rfl) hLe
  exact ⟨hs, (hs.tsum_le_tsum hLe (hA.mul_left T)).trans_eq tsum_mul_left⟩

theorem exp_amplification_mul_exp_tail_le (C ε d h : ℝ) (hh : 0 < h) (hε : C * ε ≤ d / 2) :
    Real.exp (C * ε / h) * Real.exp (-d / h) ≤ Real.exp (-(d / 2) / h) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
  exact (div_le_div_iff_of_pos_right hh).mpr (by linarith only [hε])

/-- The attenuated tail is smaller than every power of the
semiclassical scaling parameter. -/
theorem tendsto_exp_tail_div_pow (d : ℝ) (hd : 0 < d) (m : ℕ) :
    Tendsto (fun h : ℝ => Real.exp (-d/h) / h^m) (𝓝[>] 0) (𝓝 0) := by
  have hInv : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  convert ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) d hd).comp hInv) using 1
  funext h
  simp only [Function.comp_apply, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  ring

end PeriodicAcoustic.Class21
