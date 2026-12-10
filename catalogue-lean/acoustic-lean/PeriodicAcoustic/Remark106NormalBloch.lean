import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas
import PeriodicAcoustic.Class69Monodromy


/-! Explicit two-component normal transfer factors for Remark 106. -/

open Matrix
open scoped Matrix

namespace PeriodicAcoustic.Remark106

noncomputable section

abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev ComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ

def diagonalFactor (a : ℝ) : RealMatrix :=
  !![Real.exp a, 0; 0, Real.exp (-a)]

def symmetricFactor (a : ℝ) : RealMatrix :=
  !![Real.cosh a, Real.sinh a; Real.sinh a, Real.cosh a]

def commutatorTransfer (a : ℝ) : RealMatrix :=
  diagonalFactor a * symmetricFactor a * diagonalFactor (-a) * symmetricFactor (-a)

theorem diagonalFactor_det (a : ℝ) : (diagonalFactor a).det = 1 := by
  simp [diagonalFactor, Matrix.det_fin_two, ← Real.exp_add]

theorem symmetricFactor_det (a : ℝ) : (symmetricFactor a).det = 1 := by
  simpa [symmetricFactor, Matrix.det_fin_two, pow_two] using Real.cosh_sq_sub_sinh_sq a

theorem diagonalFactor_posDef (a : ℝ) : (diagonalFactor a).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalFactor, Matrix.conjTranspose_apply]
  · intro x hx
    have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagonalFactor]
    rw [show x 0 * (Real.exp a * x 0) = Real.exp a * (x 0)^2 by ring,
      show x 1 * (Real.exp (-a) * x 1) = Real.exp (-a) * (x 1)^2 by ring]
    rcases hxy with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero h)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero h))

theorem symmetricFactor_posDef (a : ℝ) : (symmetricFactor a).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symmetricFactor, Matrix.conjTranspose_apply]
  · intro x hx
    have hxy : x 0 + x 1 ≠ 0 ∨ x 0 - x 1 ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i
      · change x 0 = 0
        linarith [h.1, h.2]
      · change x 1 = 0
        linarith [h.1, h.2]
    have hquadratic : star x ⬝ᵥ (symmetricFactor a *ᵥ x) =
        (Real.exp a * (x 0 + x 1)^2 + Real.exp (-a) * (x 0 - x 1)^2)/2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symmetricFactor,
        ← Real.cosh_add_sinh]
      ring
    rw [hquadratic]
    rcases hxy with h | h
    · exact div_pos (add_pos_of_pos_of_nonneg
        (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero h)) (by positivity)) (by norm_num)
    · exact div_pos (add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero h))) (by norm_num)

theorem commutatorTransfer_det (a : ℝ) : (commutatorTransfer a).det = 1 := by
  simp [commutatorTransfer, Matrix.det_mul, diagonalFactor_det, symmetricFactor_det]

theorem commutatorTransfer_trace (a : ℝ) :
    commutatorTransfer a 0 0 + commutatorTransfer a 1 1 = 2 - 4*Real.sinh a^4 := by
  simp [commutatorTransfer, diagonalFactor, symmetricFactor, Matrix.mul_apply,
    Fin.sum_univ_two, Real.cosh_neg, Real.sinh_neg, ← Real.cosh_add_sinh]
  have h := Real.cosh_sq_sub_sinh_sq a
  linear_combination (2 * (Real.cosh a ^ 2 - Real.sinh a ^ 2 + 1)) * h

def phaseRoot (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

theorem phaseRoot_eq (θ : ℝ) : phaseRoot θ = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I]
  simp [phaseRoot]

theorem exists_positive_angle_parameter {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    ∃ a : ℝ, 0 < a ∧ 1 - 2 * Real.sinh a ^ 4 = Real.cos θ := by
  have hcos : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le hθ
  let r := (1 - Real.cos θ) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let s := Real.sqrt (Real.sqrt r)
  have hs : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 hr)
  refine ⟨Real.arsinh s, ?_, ?_⟩
  · exact Real.arsinh_pos_iff.mpr hs
  · rw [Real.sinh_arsinh]
    have hh : s ^ 4 = r := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      dsimp [s]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hr.le]
    rw [hh]
    dsimp [r]
    ring

theorem commutatorTransfer_has_phase_root {a θ : ℝ}
    (h : 1 - 2 * Real.sinh a ^ 4 = Real.cos θ) :
    ((commutatorTransfer a).map Complex.ofReal - phaseRoot θ • (1 : ComplexMatrix)).det = 0 := by
  rw [Class69.complexifiedMonodromy_det_sub, commutatorTransfer_trace,
    commutatorTransfer_det, Complex.ofReal_one]
  have ht : 2 - 4 * Real.sinh a ^ 4 = 2 * Real.cos θ := by linarith
  rw [ht]
  apply Complex.ext
  · simp [phaseRoot, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp [phaseRoot, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring

/-- A product of four positive definite symmetric factors has both prescribed
nonreal conjugate eigenvalues. Each phase in the open upper semicircle occurs. -/
theorem exists_positive_factors_with_phase_roots {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    ∃ a : ℝ, 0 < a ∧
      (diagonalFactor a).PosDef ∧ (symmetricFactor a).PosDef ∧
      (diagonalFactor (-a)).PosDef ∧ (symmetricFactor (-a)).PosDef ∧
      (commutatorTransfer a).det = 1 ∧
      ((commutatorTransfer a).map Complex.ofReal - phaseRoot θ • (1 : ComplexMatrix)).det = 0 ∧
      ((commutatorTransfer a).map Complex.ofReal - phaseRoot (-θ) • (1 : ComplexMatrix)).det = 0 := by
  obtain ⟨a, ha, h⟩ := exists_positive_angle_parameter hθ hπ
  exact ⟨a, ha, diagonalFactor_posDef a, symmetricFactor_posDef a,
    diagonalFactor_posDef (-a), symmetricFactor_posDef (-a), commutatorTransfer_det a,
    commutatorTransfer_has_phase_root h,
    commutatorTransfer_has_phase_root (by simpa using h)⟩

end

end PeriodicAcoustic.Remark106

/-! Four smooth one-periodic pulses with disjoint chronological supports. -/

open MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Remark106

noncomputable section

def quadrantBump (t : ℝ) : ℝ :=
  expNegInvGlue (Real.sin (2 * Real.pi * t)) * expNegInvGlue (Real.cos (2 * Real.pi * t))

theorem quadrantBump_contDiff : ContDiff ℝ ∞ quadrantBump := by
  unfold quadrantBump
  have h : ContDiff ℝ ∞ (fun t : ℝ => 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  exact (expNegInvGlue.contDiff.comp (Real.contDiff_sin.comp h)).mul
    (expNegInvGlue.contDiff.comp (Real.contDiff_cos.comp h))

theorem quadrantBump_periodic : Function.Periodic quadrantBump (1 : ℝ) := by
  intro t
  unfold quadrantBump
  rw [mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem quadrantBump_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1/4) : 0 < quadrantBump t := by
  have h : 2 * Real.pi * t < Real.pi/2 := by nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (2 * Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], h⟩
  exact mul_pos (expNegInvGlue.pos_of_pos hs) (expNegInvGlue.pos_of_pos hc)

theorem quadrantBump_zero_after {t : ℝ} (ht₀ : 1/4 ≤ t) (ht₁ : t ≤ 1) :
    quadrantBump t = 0 := by
  unfold quadrantBump
  by_cases ht : t ≤ 1/2
  · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le
        (x := 2 * Real.pi * t) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [expNegInvGlue.zero_of_nonpos hc, mul_zero]
  · have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * Real.pi * t - 2 * Real.pi)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_two_pi] at hs
    rw [expNegInvGlue.zero_of_nonpos hs, zero_mul]

theorem quadrantBump_zero_before {t : ℝ} (ht₀ : -(3/4) ≤ t) (ht₁ : t ≤ 0) :
    quadrantBump t = 0 := by
  rw [← quadrantBump_periodic t]
  exact quadrantBump_zero_after (by linarith) (by linarith)

def quadrantArea : ℝ := ∫ x in (0:ℝ)..(1/4), quadrantBump x

theorem quadrantArea_pos : 0 < quadrantArea :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (quadrantBump_contDiff.continuous.intervalIntegrable _ _)
    (fun _ h => quadrantBump_pos h.1 h.2) (by norm_num)

def quadrantPulse (d t : ℝ) : ℝ := quadrantBump (t - d) / quadrantArea

def quadrantPrimitive (d t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, quadrantPulse d x

theorem quadrantPulse_contDiff (d : ℝ) : ContDiff ℝ ∞ (quadrantPulse d) := by
  exact (quadrantBump_contDiff.comp (contDiff_id.sub contDiff_const :
    ContDiff ℝ ∞ fun t : ℝ => t - d)).div_const quadrantArea

theorem quadrantPulse_periodic (d : ℝ) : Function.Periodic (quadrantPulse d) (1 : ℝ) := by
  intro t
  unfold quadrantPulse
  rw [show t + 1 - d = t - d + 1 by ring, quadrantBump_periodic]

theorem quadrantPulse_zero_before {d t : ℝ} (hd : d ≤ 3/4) (ht : 0 ≤ t) (h : t ≤ d) :
    quadrantPulse d t = 0 := by
  rw [quadrantPulse, quadrantBump_zero_before (by linarith) (by linarith), zero_div]

theorem quadrantPulse_zero_after {d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ 1) (h : d + 1/4 ≤ t) :
    quadrantPulse d t = 0 := by
  rw [quadrantPulse, quadrantBump_zero_after (by linarith) (by linarith), zero_div]

theorem quadrantPrimitive_hasDerivAt (d t : ℝ) :
    HasDerivAt (quadrantPrimitive d) (quadrantPulse d t) t := by
  have h := (quadrantPulse_contDiff d).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem quadrantPrimitive_zero_before {d t : ℝ} (hd : d ≤ 3/4) (ht : 0 ≤ t) (h : t ≤ d) :
    quadrantPrimitive d t = 0 := by
  unfold quadrantPrimitive
  rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
  intro u hu
  rw [uIcc_of_le ht] at hu
  exact quadrantPulse_zero_before hd hu.1 (hu.2.trans h)

theorem quadrantPrimitive_one_after {d t : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 3/4)
    (ht : t ≤ 1) (h : d + 1/4 ≤ t) : quadrantPrimitive d t = 1 := by
  have hCont := (quadrantPulse_contDiff d).continuous
  unfold quadrantPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := d)
      (hCont.intervalIntegrable _ _) (hCont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := d) (b := d + 1/4)
      (hCont.intervalIntegrable _ _) (hCont.intervalIntegrable _ _)]
  change quadrantPrimitive d d + ((∫ x in d..d + 1/4, quadrantPulse d x) +
    ∫ x in d+1/4..t, quadrantPulse d x) = 1
  rw [quadrantPrimitive_zero_before hd₁ hd₀ le_rfl, zero_add]
  have hTail : (∫ x in d+1/4..t, quadrantPulse d x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
    intro u hu
    rw [uIcc_of_le h] at hu
    exact quadrantPulse_zero_after hd₀ (hu.2.trans ht) hu.1
  rw [hTail, add_zero]
  unfold quadrantPulse
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right,
    sub_self, add_sub_cancel_left, ← quadrantArea]
  exact div_self quadrantArea_pos.ne'

end

end PeriodicAcoustic.Remark106

/-! Realize the four normal factors by an exact smooth periodic matrix flow. -/

open Matrix NormedSpace
open scoped Matrix.Norms.Operator ContDiff

namespace PeriodicAcoustic.Remark106

noncomputable section

def normalS : RealMatrix := !![1, 0; 0, -1]
def normalT : RealMatrix := !![0, 1; 1, 0]

private def normalChange : RealMatrixˣ where
  val := !![1, 1; 1, -1]
  inv := !![1/2, 1/2; 1/2, -1/2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem exp_normalS (a : ℝ) : exp (a • normalS) = diagonalFactor a := by
  have hReal (x : ℝ) : exp x = Real.exp x := by
    let f := fun t : ℝ => exp t * Real.exp (-t)
    have hf (t : ℝ) : HasDerivAt f 0 t := by
      have h₁ : HasDerivAt (exp : ℝ → ℝ) (exp t) t := by
        simpa [smul_eq_mul] using hasDerivAt_exp_smul_const' (1 : ℝ) t
      have h₂ : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      exact (h₁.mul h₂).congr_deriv (by ring)
    have h₀ : f x = f 0 := is_const_of_deriv_eq_zero
      (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) x 0
    have h₁ : exp x * Real.exp (-x) = 1 := by simpa [f] using h₀
    have h₂ : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    exact mul_right_cancel₀ (Real.exp_pos (-x)).ne' (h₁.trans h₂.symm)
  rw [show a • normalS = Matrix.diagonal ![a, -a] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [normalS], Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalFactor, hReal]

theorem exp_normalT (a : ℝ) : exp (a • normalT) = symmetricFactor a := by
  rw [show a • normalT = (↑normalChange : RealMatrix) * (a • normalS) * ↑normalChange⁻¹ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [normalChange, normalS, normalT,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring,
    Matrix.exp_units_conj, exp_normalS]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalChange, diagonalFactor, symmetricFactor,
    Matrix.mul_apply, Fin.sum_univ_two, ← Real.cosh_add_sinh] <;> ring

private def flowFactor (d : ℝ) (A : RealMatrix) (t : ℝ) : RealMatrix :=
  exp (quadrantPrimitive d t • A)

private theorem flowFactor_hasDerivAt (d : ℝ) (A : RealMatrix) (t : ℝ) :
    HasDerivAt (flowFactor d A) ((quadrantPulse d t • A) * flowFactor d A t) t := by
  have h : HasDerivAt (flowFactor d A) (quadrantPulse d t • (A * flowFactor d A t)) t :=
    (hasDerivAt_exp_smul_const' A (quadrantPrimitive d t)).scomp t
      (quadrantPrimitive_hasDerivAt d t)
  exact h.congr_deriv (smul_mul_assoc _ _ _).symm

private theorem flowFactor_before {d t : ℝ} (A : RealMatrix) (hd : d ≤ 3/4)
    (ht : 0 ≤ t) (h : t ≤ d) : flowFactor d A t = 1 := by
  simp [flowFactor, quadrantPrimitive_zero_before hd ht h]

private theorem flowFactor_after {d t : ℝ} (A : RealMatrix) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 3/4)
    (ht : t ≤ 1) (h : d+1/4 ≤ t) : flowFactor d A t = exp A := by
  simp [flowFactor, quadrantPrimitive_one_after hd₀ hd₁ ht h]

private theorem ordered_term {d e t : ℝ} (A C : RealMatrix)
    (hd : 0 ≤ d) (he : e ≤ 3/4) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hde : d+1/4 ≤ e) :
    Commute (quadrantPulse d t • A) (flowFactor e C t) := by
  by_cases h : quadrantPulse d t = 0
  · simp [h]
  · have ht : t ≤ e := by
      by_contra! hte
      exact h (quadrantPulse_zero_after hd ht₁ (hde.trans hte.le))
    rw [flowFactor_before C he ht₀ ht]
    exact Commute.one_right _

def normalFlow (a t : ℝ) : RealMatrix :=
  flowFactor (3/4) (a • normalS) t * flowFactor (1/2) (a • normalT) t *
    flowFactor (1/4) ((-a) • normalS) t * flowFactor 0 ((-a) • normalT) t

def normalDrive (a t : ℝ) : RealMatrix :=
  quadrantPulse (3/4) t • (a • normalS) + quadrantPulse (1/2) t • (a • normalT) +
    quadrantPulse (1/4) t • ((-a) • normalS) + quadrantPulse 0 t • ((-a) • normalT)

theorem normalDrive_contDiff (a : ℝ) : ContDiff ℝ ∞ (normalDrive a) := by
  exact ((((quadrantPulse_contDiff _).smul contDiff_const).add
    ((quadrantPulse_contDiff _).smul contDiff_const)).add
    ((quadrantPulse_contDiff _).smul contDiff_const)).add
    ((quadrantPulse_contDiff _).smul contDiff_const)

theorem normalDrive_periodic (a : ℝ) : Function.Periodic (normalDrive a) (1 : ℝ) := by
  intro t
  simp only [normalDrive, quadrantPulse_periodic _ t]

theorem normalDrive_symmetric (a t : ℝ) : (normalDrive a t)ᵀ = normalDrive a t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalDrive, Matrix.transpose_apply, normalS, normalT]

theorem normalFlow_zero (a : ℝ) : normalFlow a 0 = 1 := by
  unfold normalFlow
  rw [flowFactor_before _ (by norm_num) le_rfl (by norm_num),
    flowFactor_before _ (by norm_num) le_rfl (by norm_num),
    flowFactor_before _ (by norm_num) le_rfl (by norm_num),
    flowFactor_before _ (by norm_num) le_rfl le_rfl]
  simp

theorem normalFlow_one (a : ℝ) : normalFlow a 1 = commutatorTransfer a := by
  unfold normalFlow commutatorTransfer
  rw [flowFactor_after _ (by norm_num) (by norm_num) le_rfl (by norm_num),
    flowFactor_after _ (by norm_num) (by norm_num) le_rfl (by norm_num),
    flowFactor_after _ (by norm_num) (by norm_num) le_rfl (by norm_num),
    flowFactor_after _ (by norm_num) (by norm_num) le_rfl (by norm_num),
    exp_normalS, exp_normalT, exp_normalS, exp_normalT]

theorem normalFlow_hasDerivAt (a t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasDerivAt (normalFlow a) (normalDrive a t * normalFlow a t) t := by
  have h3 := flowFactor_hasDerivAt (3/4) (a • normalS) t
  have h2 := flowFactor_hasDerivAt (1/2) (a • normalT) t
  have h1 := flowFactor_hasDerivAt (1/4) ((-a) • normalS) t
  have h0 := flowFactor_hasDerivAt 0 ((-a) • normalT) t
  apply (((h3.mul h2).mul h1).mul h0).congr_deriv
  let F3 := flowFactor (3/4) (a • normalS) t
  let F2 := flowFactor (1/2) (a • normalT) t
  let F1 := flowFactor (1/4) ((-a) • normalS) t
  let F0 := flowFactor 0 ((-a) • normalT) t
  let B3 := quadrantPulse (3/4) t • (a • normalS)
  let B2 := quadrantPulse (1/2) t • (a • normalT)
  let B1 := quadrantPulse (1/4) t • ((-a) • normalS)
  let B0 := quadrantPulse 0 t • ((-a) • normalT)
  have h23 : Commute B2 F3 := ordered_term _ _ (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)
  have h12 : Commute B1 F2 := ordered_term _ _ (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)
  have h13 : Commute B1 F3 := ordered_term _ _ (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)
  have h01 : Commute B0 F1 := ordered_term _ _ (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)
  have h02 : Commute B0 F2 := ordered_term _ _ (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)
  have h03 : Commute B0 F3 := ordered_term _ _ (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)
  change (((B3*F3)*F2 + F3*(B2*F2))*F1 + (F3*F2)*(B1*F1))*F0 +
    (F3*F2*F1)*(B0*F0) = (B3+B2+B1+B0)*(F3*F2*F1*F0)
  simp only [add_mul, ← mul_assoc]
  rw [← h23.eq, ← (h13.mul_right h12).eq, ← ((h03.mul_right h02).mul_right h01).eq]
  simp only [mul_assoc]

end

end PeriodicAcoustic.Remark106

/-! The large scalar shift produces a uniformly positive periodic potential. -/

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff

namespace PeriodicAcoustic.Remark106

noncomputable section

private theorem pulseDerivative_contDiff (d : ℝ) : ContDiff ℝ ∞ (deriv (quadrantPulse d)) := by
  have h : ContDiff ℝ (∞ + 1) (quadrantPulse d) := by simpa using quadrantPulse_contDiff d
  exact (contDiff_succ_iff_deriv.mp h).2.2

private theorem pulseDerivative_periodic (d : ℝ) : Function.Periodic (deriv (quadrantPulse d)) 1 := by
  intro t
  have hd := (quadrantPulse_contDiff d).differentiable (by simp)
  have h : HasDerivAt (quadrantPulse d ∘ (fun t : ℝ => t+1))
      (deriv (quadrantPulse d) (t+1)) t := by
    simpa only [id_eq, mul_one] using (hd (t+1)).hasDerivAt.comp t ((hasDerivAt_id t).add_const 1)
  have he : quadrantPulse d ∘ (fun t : ℝ => t+1) = quadrantPulse d :=
    funext (quadrantPulse_periodic d)
  rw [he] at h
  exact h.deriv.symm

def normalDriveDerivative (a t : ℝ) : RealMatrix :=
  deriv (quadrantPulse (3/4)) t • (a • normalS) + deriv (quadrantPulse (1/2)) t • (a • normalT) +
    deriv (quadrantPulse (1/4)) t • ((-a) • normalS) + deriv (quadrantPulse 0) t • ((-a) • normalT)

theorem normalDrive_hasDerivAt (a t : ℝ) :
    HasDerivAt (normalDrive a) (normalDriveDerivative a t) t := by
  have h (d : ℝ) := (((quadrantPulse_contDiff d).differentiable (by simp)) t).hasDerivAt
  exact ((((h _).smul_const _).add ((h _).smul_const _)).add ((h _).smul_const _)).add
    ((h _).smul_const _)

theorem normalDriveDerivative_contDiff (a : ℝ) : ContDiff ℝ ∞ (normalDriveDerivative a) := by
  exact ((((pulseDerivative_contDiff _).smul contDiff_const).add
    ((pulseDerivative_contDiff _).smul contDiff_const)).add
    ((pulseDerivative_contDiff _).smul contDiff_const)).add
    ((pulseDerivative_contDiff _).smul contDiff_const)

theorem normalDriveDerivative_periodic (a : ℝ) : Function.Periodic (normalDriveDerivative a) 1 := by
  intro t
  simp only [normalDriveDerivative, pulseDerivative_periodic _ t]

theorem normalDriveDerivative_symmetric (a t : ℝ) :
    (normalDriveDerivative a t)ᵀ = normalDriveDerivative a t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalDriveDerivative, Matrix.transpose_apply, normalS, normalT]

def normalImpedance (a L t : ℝ) : RealMatrix := L • 1 - normalDrive a t

def normalPotential (a L t : ℝ) : RealMatrix :=
  normalImpedance a L t * normalImpedance a L t + normalDriveDerivative a t

theorem normalImpedance_hasDerivAt (a L t : ℝ) :
    HasDerivAt (normalImpedance a L) (-normalDriveDerivative a t) t := by
  have h : HasDerivAt (normalImpedance a L) (0 - normalDriveDerivative a t) t :=
    (hasDerivAt_const t (L • (1 : RealMatrix))).sub (normalDrive_hasDerivAt a t)
  exact h.congr_deriv (zero_sub _)

theorem normalImpedance_contDiff (a L : ℝ) : ContDiff ℝ ∞ (normalImpedance a L) :=
  contDiff_const.sub (normalDrive_contDiff a)

theorem normalImpedance_periodic (a L : ℝ) : Function.Periodic (normalImpedance a L) 1 := by
  intro t
  simp only [normalImpedance, normalDrive_periodic a t]

theorem normalImpedance_symmetric (a L t : ℝ) :
    (normalImpedance a L t)ᵀ = normalImpedance a L t := by
  simp only [normalImpedance, transpose_sub, transpose_smul, transpose_one, normalDrive_symmetric]

theorem normalPotential_contDiff (a L : ℝ) : ContDiff ℝ ∞ (normalPotential a L) :=
  ((normalImpedance_contDiff a L).mul (normalImpedance_contDiff a L)).add
    (normalDriveDerivative_contDiff a)

theorem normalPotential_periodic (a L : ℝ) : Function.Periodic (normalPotential a L) 1 := by
  intro t
  simp only [normalPotential, normalImpedance, normalDrive_periodic a t,
    normalDriveDerivative_periodic a t]

theorem normalPotential_symmetric (a L t : ℝ) : (normalPotential a L t)ᵀ = normalPotential a L t := by
  simp only [normalPotential, transpose_add, transpose_mul, normalImpedance, transpose_sub,
    transpose_smul, transpose_one, normalDrive_symmetric, normalDriveDerivative_symmetric]

theorem normalPotential_eq_factorization (a L t : ℝ) :
    normalPotential a L t = normalImpedance a L t * normalImpedance a L t -
      (-normalDriveDerivative a t) := by rw [sub_neg_eq_add]; rfl

private theorem boundedPeriodicEntries (F : ℝ → RealMatrix)
    (hc : ∀ i j, Continuous (fun t => F t i j)) (hp : Function.Periodic F 1) :
    ∃ M > 0, ∀ t i j, |F t i j| ≤ M := by
  have h (i j : Fin 2) : ∃ M > 0, ∀ t, |F t i j| ≤ M := by
    have hpEntry : Function.Periodic (fun t => F t i j) (1 : ℝ) :=
      fun t => congrFun (congrFun (hp t) i) j
    obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp
      (hpEntry.isBounded_of_continuous one_ne_zero (hc i j))
    refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun t => ?_⟩
    have ht : F t i j ∈ Metric.closedBall 0 M := hM (mem_range_self t)
    have ht' : |F t i j| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    exact ht'.trans (le_max_left _ _)
  choose w hw hb using h
  let M := 1 + ∑ i, ∑ j, w i j
  have hM : 0 < M := by
    have hn : 0 ≤ ∑ i, ∑ j, w i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hw i j).le))
    dsimp [M]
    linarith
  refine ⟨M,hM,fun t i j => (hb i j t).trans ?_⟩
  have h1 : w i j ≤ ∑ k, w i k :=
    Finset.single_le_sum (f := w i) (fun k _ => (hw i k).le) (Finset.mem_univ j)
  have h2 : (∑ k, w i k) ≤ ∑ i, ∑ j, w i j :=
    Finset.single_le_sum (f := fun i => ∑ j, w i j)
      (fun i _ => Finset.sum_nonneg (fun j _ => (hw i j).le)) (Finset.mem_univ i)
  dsimp [M]
  linarith

private theorem normalDrive_entries_bounded (a : ℝ) :
    ∃ M > 0, (∀ t i j, |normalDrive a t i j| ≤ M) ∧
      (∀ t i j, |normalDriveDerivative a t i j| ≤ M) := by
  obtain ⟨M0,hM0,h0⟩ := boundedPeriodicEntries (normalDrive a) (by
    intro i j
    simp only [normalDrive, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h (d c : ℝ) : Continuous (fun t => quadrantPulse d t * c) :=
      (quadrantPulse_contDiff _).continuous.mul continuous_const
    exact (((h _ _).add (h _ _)).add (h _ _)).add (h _ _)) (normalDrive_periodic a)
  obtain ⟨M1,hM1,h1⟩ := boundedPeriodicEntries (normalDriveDerivative a) (by
    intro i j
    simp only [normalDriveDerivative, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h (d c : ℝ) : Continuous (fun t => deriv (quadrantPulse d) t * c) :=
      (pulseDerivative_contDiff _).continuous.mul continuous_const
    exact (((h _ _).add (h _ _)).add (h _ _)).add (h _ _)) (normalDriveDerivative_periodic a)
  exact ⟨M0+M1, add_pos hM0 hM1,
    fun t i j => (h0 t i j).trans (by linarith),
    fun t i j => (h1 t i j).trans (by linarith)⟩

private def quad (A : RealMatrix) (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

private def mass (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

private theorem quad_abs_le {A : RealMatrix} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (x : Fin 2 → ℝ) : |quad A x| ≤ 2 * M * mass x := by
  have heq : quad A x = A 0 0*x 0*x 0 + A 0 1*x 0*x 1 +
      (A 1 0*x 1*x 0 + A 1 1*x 1*x 1) := by
    simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have h (i j : Fin 2) : |A i j*x i*x j| ≤ M * |x i| * |x j| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)) (abs_nonneg _)
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  have hsq : 0 ≤ M * (|x 0| - |x 1|)^2 := mul_nonneg hM (sq_nonneg _)
  have hsq0 := sq_abs (x 0)
  have hsq1 := sq_abs (x 1)
  have hs0 := (abs_add_le (A 0 0*x 0*x 0) (A 0 1*x 0*x 1)).trans (add_le_add (h 0 0) (h 0 1))
  have hs1 := (abs_add_le (A 1 0*x 1*x 0) (A 1 1*x 1*x 1)).trans (add_le_add (h 1 0) (h 1 1))
  have h0 : M * |x 0| ^ 2 = M * x 0 ^ 2 := by rw [sq_abs]
  have h1 : M * |x 1| ^ 2 = M * x 1 ^ 2 := by rw [sq_abs]
  unfold mass
  nlinarith only [hsq, hs0, hs1, h0, h1]

private theorem mass_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < mass x := by
  have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

private theorem square_quad_nonneg {A : RealMatrix} (hA : Aᵀ = A) (x : Fin 2 → ℝ) :
    0 ≤ quad (A*A) x := by
  have h : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
  simp only [quad, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, h]
  nlinarith only [sq_nonneg (A 0 0*x 0+A 0 1*x 1), sq_nonneg (A 0 1*x 0+A 1 1*x 1)]

private theorem quad_impedance (a L t : ℝ) (x : Fin 2 → ℝ) :
    quad (normalImpedance a L t - 1) x = (L-1)*mass x - quad (normalDrive a t) x := by
  simp [normalImpedance, quad, mass, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem quad_potential (a L t : ℝ) (x : Fin 2 → ℝ) :
    quad (normalPotential a L t - 1) x = (L^2-1)*mass x - 2*L*quad (normalDrive a t) x +
      quad (normalDrive a t * normalDrive a t) x + quad (normalDriveDerivative a t) x := by
  simp [normalPotential, normalImpedance, quad, mass, Matrix.mulVec, Matrix.mul_apply,
    dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply]
  ring

theorem exists_normalImpedance_potential_uniformly_positive (a : ℝ) :
    ∃ L > 0, (∀ t, (normalImpedance a L t - 1).PosDef) ∧
      ∀ t, (normalPotential a L t - 1).PosDef := by
  obtain ⟨M,hM,hD,hD'⟩ := normalDrive_entries_bounded a
  let L := 8*M+2
  have hL : 0 < L := by dsimp [L]; positivity
  have hmargin : 0 < L^2 - 1 - 4*L*M - 2*M := by
    dsimp [L]
    nlinarith only [hM, sq_nonneg M]
  refine ⟨L,hL,fun t => Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_,
    fun t => Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · rw [isHermitian_iff_isSymm]
    change (normalImpedance a L t - 1)ᵀ = _
    rw [transpose_sub, transpose_one, normalImpedance_symmetric]
  · intro x hx
    change 0 < quad (normalImpedance a L t - 1) x
    rw [quad_impedance]
    have hq := le_trans (le_abs_self (quad (normalDrive a t) x)) (quad_abs_le hM.le (hD t) x)
    have hm : 0 < L - 1 - 2*M := by dsimp [L]; linarith
    nlinarith only [mul_pos hm (mass_pos hx), hq]
  · rw [isHermitian_iff_isSymm]
    change (normalPotential a L t - 1)ᵀ = _
    rw [transpose_sub, transpose_one, normalPotential_symmetric]
  · intro x hx
    change 0 < quad (normalPotential a L t - 1) x
    rw [quad_potential]
    have hq := le_trans (le_abs_self (quad (normalDrive a t) x)) (quad_abs_le hM.le (hD t) x)
    have hq' := le_trans (neg_le_abs (quad (normalDriveDerivative a t) x))
      (quad_abs_le hM.le (hD' t) x)
    have hLq := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * L by positivity)
    have hs := square_quad_nonneg (normalDrive_symmetric a t) x
    have hf := mul_pos hmargin (mass_pos hx)
    nlinarith only [hf,hLq,hq',hs]

theorem exists_normalPotential_uniformly_positive (a : ℝ) :
    ∃ L > 0, ∀ t, (normalPotential a L t - 1).PosDef := by
  obtain ⟨L,hL,_,hV⟩ := exists_normalImpedance_potential_uniformly_positive a
  exact ⟨L,hL,hV⟩

end

end PeriodicAcoustic.Remark106

/-! Exact solutions and their period multipliers for the uniformly positive
matrix-valued normal equation. -/

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff

namespace PeriodicAcoustic.Remark106

noncomputable section

def dampedFlow (a L t : ℝ) : RealMatrix := Real.exp (-L*t) • normalFlow a t

def dampedFlowRate (a L t : ℝ) : RealMatrix := -normalImpedance a L t * dampedFlow a L t

theorem dampedFlow_hasDerivAt (a L t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasDerivAt (dampedFlow a L) (dampedFlowRate a L t) t := by
  have h0 : HasDerivAt (fun t : ℝ => Real.exp (-L*t)) (Real.exp (-L*t) * (-L)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-L*t)).comp t ((hasDerivAt_id t).const_mul (-L))
  apply (h0.smul (normalFlow_hasDerivAt a t ht₀ ht₁)).congr_deriv
  change Real.exp (-L*t) • (normalDrive a t * normalFlow a t) +
    (Real.exp (-L*t) * (-L)) • normalFlow a t =
      -(L • (1 : RealMatrix) - normalDrive a t) * (Real.exp (-L*t) • normalFlow a t)
  rw [neg_sub, sub_mul, mul_smul_comm _ (normalDrive a t), mul_smul_comm _ (L • (1 : RealMatrix)),
    smul_mul_assoc, one_mul, smul_smul, mul_neg, neg_smul, sub_eq_add_neg]

theorem dampedFlowRate_hasDerivAt (a L t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasDerivAt (dampedFlowRate a L) (normalPotential a L t * dampedFlow a L t) t := by
  apply ((normalImpedance_hasDerivAt a L t).neg.mul (dampedFlow_hasDerivAt a L t ht₀ ht₁)).congr_deriv
  change (-(-normalDriveDerivative a t)) * dampedFlow a L t +
    (-normalImpedance a L t) * ((-normalImpedance a L t) * dampedFlow a L t) = _
  rw [neg_neg, ← mul_assoc, neg_mul_neg, normalPotential, add_mul, add_comm]

theorem dampedFlow_zero (a L : ℝ) : dampedFlow a L 0 = 1 := by
  simp [dampedFlow, normalFlow_zero]

theorem dampedFlow_one (a L : ℝ) : dampedFlow a L 1 = Real.exp (-L) • commutatorTransfer a := by
  simp [dampedFlow, normalFlow_one]

theorem dampedFlowRate_period_relation (a L : ℝ) :
    dampedFlowRate a L 1 = dampedFlowRate a L 0 * dampedFlow a L 1 := by
  have hp : normalDrive a 1 = normalDrive a 0 := by simpa using normalDrive_periodic a 0
  simp only [dampedFlowRate, normalImpedance, hp, dampedFlow_zero, mul_one]

theorem dampedFlow_has_phase_root {a θ : ℝ} (L : ℝ) (h : 1 - 2 * Real.sinh a ^ 4 = Real.cos θ) :
    ((dampedFlow a L 1).map Complex.ofReal -
      ((Real.exp (-L) : ℂ) * phaseRoot θ) • (1 : ComplexMatrix)).det = 0 := by
  rw [dampedFlow_one]
  have heq : (Real.exp (-L) • commutatorTransfer a).map Complex.ofReal -
      ((Real.exp (-L) : ℂ) * phaseRoot θ) • (1 : ComplexMatrix) =
      (Real.exp (-L) : ℂ) • ((commutatorTransfer a).map Complex.ofReal -
        phaseRoot θ • (1 : ComplexMatrix)) := by
    ext i j
    simp
    ring
  rw [heq, Matrix.det_smul, commutatorTransfer_has_phase_root h, mul_zero]

/-- The smooth positive Sturm–Liouville matrix has a first order solution graph
whose period transfer has the requested two conjugate factors. On this graph
the second derivative is the potential multiplied by the solution. -/
theorem exists_positive_normal_equation_with_prescribed_phase {θ : ℝ}
    (hθ : 0 < θ) (hπ : θ < Real.pi) :
    ∃ (L : ℝ) (R V U U' : ℝ → RealMatrix), 0 < L ∧
      ContDiff ℝ ∞ R ∧ Function.Periodic R 1 ∧ (∀ t, (R t - 1).PosDef) ∧
      (∀ t, HasDerivAt R (R t * R t - V t) t) ∧
      ContDiff ℝ ∞ V ∧ Function.Periodic V 1 ∧
      (∀ t, (V t - 1).PosDef) ∧
      (∀ t, U' t = -R t * U t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt U (U' t) t ∧ HasDerivAt U' (V t * U t) t) ∧
      U 0 = 1 ∧ U' 1 = U' 0 * U 1 ∧
      (∀ σ : Bool, ((U 1).map Complex.ofReal -
        ((Real.exp (-L) : ℂ) * Complex.exp ((if σ then θ else -θ) * Complex.I)) •
          (1 : ComplexMatrix)).det = 0) := by
  obtain ⟨a, _, ha⟩ := exists_positive_angle_parameter hθ hπ
  obtain ⟨L,hL,hR,hP⟩ := exists_normalImpedance_potential_uniformly_positive a
  refine ⟨L, normalImpedance a L, normalPotential a L, dampedFlow a L, dampedFlowRate a L, hL,
    normalImpedance_contDiff a L, normalImpedance_periodic a L, hR,
    fun t => (normalImpedance_hasDerivAt a L t).congr_deriv (by simp [normalPotential]),
    normalPotential_contDiff a L, normalPotential_periodic a L, hP, fun _ => rfl,
    fun t ht => ⟨dampedFlow_hasDerivAt a L t ht.1 ht.2, dampedFlowRate_hasDerivAt a L t ht.1 ht.2⟩,
    dampedFlow_zero a L, dampedFlowRate_period_relation a L, ?_⟩
  intro σ
  cases σ
  · simpa [phaseRoot_eq] using dampedFlow_has_phase_root (θ := -θ) L (by simpa using ha)
  · simpa [phaseRoot_eq] using dampedFlow_has_phase_root L ha

end

end PeriodicAcoustic.Remark106

/-! Nonzero complex Bloch solutions from the exact period transfer. -/

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff

namespace PeriodicAcoustic.Remark106

noncomputable section

private theorem complexMatrix_has_nonzero_kernel (B : ComplexMatrix) (h : B.det = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ B *ᵥ v = 0 := by
  by_cases h₀ : B 0 0 = 0 ∧ B 0 1 = 0
  · by_cases h₁ : B 1 0 = 0 ∧ B 1 1 = 0
    · refine ⟨![1,0], ?_, ?_⟩
      · intro hv
        have hv0 := congrFun hv 0
        norm_num at hv0
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₀.1, h₁.1]
    · refine ⟨![-B 1 1, B 1 0], ?_, ?_⟩
      · intro hv
        have hv0 := congrFun hv 0
        have hv1 := congrFun hv 1
        simp at hv0 hv1
        exact h₁ ⟨hv1,hv0⟩
      · ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₀.1, h₀.2]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
  · refine ⟨![-B 0 1,B 0 0], ?_, ?_⟩
    · intro hv
      have hv0 := congrFun hv 0
      have hv1 := congrFun hv 1
      simp at hv0 hv1
      exact h₀ ⟨hv1,hv0⟩
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [Matrix.det_fin_two] at h
        linear_combination h

private def matrixAction (v : Fin 2 → ℂ) : RealMatrix →ₗ[ℝ] (Fin 2 → ℂ) where
  toFun B := (B.map Complex.ofReal) *ᵥ v
  map_add' A B := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  map_smul' c A := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul]
    ring

private theorem complex_map_mul (A B : RealMatrix) :
    (A*B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem scaled_phase_eq_complex_bloch_multiplier (L θ : ℝ) :
    (Real.exp (-L) : ℂ) * Complex.exp (θ * Complex.I) =
      Complex.exp (((θ : ℂ) + L * Complex.I) * Complex.I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, add_mul, mul_assoc, Complex.I_mul_I]
  congr 1
  push_cast
  ring

/-- For every phase angle in the open upper semicircle, a smooth periodic
symmetric potential bounded below by the identity has nonzero solutions of
the zero-energy equation with both conjugate phase angles at a common height. -/
theorem exists_smooth_positive_normal_Bloch_solution {θ : ℝ}
    (hθ : 0 < θ) (hπ : θ < Real.pi) :
    ∃ (L : ℝ) (R V : ℝ → RealMatrix), 0 < L ∧
      ContDiff ℝ ∞ R ∧ Function.Periodic R 1 ∧ (∀ t, (R t - 1).PosDef) ∧
      (∀ t, HasDerivAt R (R t * R t - V t) t) ∧
      ContDiff ℝ ∞ V ∧ Function.Periodic V 1 ∧
      (∀ t, (V t - 1).PosDef) ∧
      ∀ σ : Bool, ∃ u u' : ℝ → Fin 2 → ℂ, u 0 ≠ 0 ∧
        (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (u' t) t ∧
          HasDerivAt u' ((V t).map Complex.ofReal *ᵥ u t) t) ∧
        u 1 = ((Real.exp (-L) : ℂ) * Complex.exp ((if σ then θ else -θ) * Complex.I)) • u 0 ∧
        u' 1 = ((Real.exp (-L) : ℂ) * Complex.exp ((if σ then θ else -θ) * Complex.I)) • u' 0 := by
  obtain ⟨L,R,V,U,U',hL,hRs,hRp,hRpos,hRV,hVs,hVp,hVpos,_,hU,hU₀,hU'₁,hdet⟩ :=
    exists_positive_normal_equation_with_prescribed_phase hθ hπ
  refine ⟨L,R,V,hL,hRs,hRp,hRpos,hRV,hVs,hVp,hVpos,?_⟩
  intro σ
  let μ := (Real.exp (-L) : ℂ) * Complex.exp ((if σ then θ else -θ) * Complex.I)
  obtain ⟨v,hv,hKv⟩ := complexMatrix_has_nonzero_kernel _ (hdet σ)
  have hv' : (U 1).map Complex.ofReal *ᵥ v = μ • v := by
    change ((U 1).map Complex.ofReal - μ • 1) *ᵥ v = 0 at hKv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hKv
    exact hKv
  let f := (matrixAction v).toContinuousLinearMap
  refine ⟨fun t => f (U t),fun t => f (U' t),?_,?_,?_,?_⟩
  · change (U 0).map Complex.ofReal *ᵥ v ≠ 0
    simpa [hU₀] using hv
  · intro t ht
    have h := hU t ht
    refine ⟨f.hasFDerivAt.comp_hasDerivAt t h.1,?_⟩
    have h' := f.hasFDerivAt.comp_hasDerivAt t h.2
    change HasDerivAt (fun t => f (U' t)) (((V t * U t).map Complex.ofReal) *ᵥ v) t at h'
    rw [complex_map_mul, ← Matrix.mulVec_mulVec] at h'
    exact h'
  · change (U 1).map Complex.ofReal *ᵥ v = μ • ((U 0).map Complex.ofReal *ᵥ v)
    simpa [hU₀] using hv'
  · change (U' 1).map Complex.ofReal *ᵥ v = μ • ((U' 0).map Complex.ofReal *ᵥ v)
    rw [hU'₁, complex_map_mul, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]

#print axioms exists_smooth_positive_normal_Bloch_solution

end

end PeriodicAcoustic.Remark106
