import PeriodicAcoustic.SmoothPeriodicScalar

/-! Decay by repeated coordinate differentiation, using the largest frequency
component. This argument also applies to each smooth derivative. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem mFourierCoeff_conj_of_real (f : Cell → ℝ) (n : Index) :
    conj (mFourierCoeff (fun x => (f x : ℂ)) n) = mFourierCoeff (fun x => (f x : ℂ)) (-n) := by
  rw [mFourierCoeff, mFourierCoeff, ← integral_conj]
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← mFourier_neg]

theorem uniform_mFourierCoeff_bound {f : Cell → ℂ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Index, ‖mFourierCoeff f n‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
  refine ⟨C, (norm_nonneg (f 0)).trans (hC (mem_range_self 0)), fun n => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure Cell))
    (f := fun x => mFourier (-n) x * f x) (C := C) (Eventually.of_forall fun x => by
      rw [norm_mul]
      have hchar := ((mFourier (-n)).norm_coe_le_norm x).trans_eq mFourier_norm
      exact (mul_le_mul_of_nonneg_right hchar (norm_nonneg _)).trans (by
        rw [one_mul]
        exact hC (mem_range_self x)))
  simpa only [mFourierCoeff, smul_eq_mul, probReal_univ, mul_one] using h

private theorem smooth_iterate_coordinateDeriv {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (j : Fin 3) (p : ℕ) : SmoothPeriodicScalar ((coordinateDeriv j)^[p] f) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact ih.coordinateDerivative j

private theorem fourier_iterate_coordinateDeriv {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (j : Fin 3) (n : Index) (p : ℕ) :
    mFourierCoeff ((coordinateDeriv j)^[p] f) n =
      ((((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) ^ p) * mFourierCoeff f n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', (smooth_iterate_coordinateDeriv hf j p).fourier_coordinateDeriv,
      ih, ← mul_assoc, pow_succ']

/-- A smooth periodic function has Fourier decay of every integer order in
the lattice supremum norm. -/
theorem SmoothPeriodicScalar.fourier_power_bound {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Index,
      ‖fun i => (n i : ℝ)‖ ^ p * ‖mFourierCoeff f n‖ ≤ C := by
  choose C hC hCb using fun j : Fin 3 =>
    uniform_mFourierCoeff_bound (smooth_iterate_coordinateDeriv hf j p).continuous
  let K := ∑ j : Fin 3, C j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => hC j
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨K / (2 * Real.pi) ^ p, div_nonneg hK (pow_nonneg hπ.le _), fun n => ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => ‖(n i : ℝ)‖)
    Finset.univ_nonempty
  have hnorm : ‖fun i => (n i : ℝ)‖ = ‖(n j : ℝ)‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ i))
    (norm_le_pi_norm (fun i : Fin 3 => (n i : ℝ)) j)
  have h := (hCb j n).trans (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j))
  rw [fourier_iterate_coordinateDeriv hf j n p, norm_mul, norm_pow, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg hπ.le, mul_pow] at h
  rw [hnorm]
  apply (le_div_iff₀ (pow_pos hπ p)).mpr
  calc
    _ = ((2 * Real.pi) ^ p * ‖(n j : ℝ)‖ ^ p) * ‖mFourierCoeff f n‖ := by ring
    _ ≤ K := h

theorem SmoothPeriodicScalar.summable_fourierCoeff_of_lattice {f : Cell → ℂ}
    (hf : SmoothPeriodicScalar f) (p : ℕ)
    (hL : Summable (fun n : Index => ‖fun i => (n i : ℝ)‖⁻¹ ^ p)) :
    Summable (fun n : Index => ‖mFourierCoeff f n‖) := by
  obtain ⟨C, _, hC⟩ := hf.fourier_power_bound p
  apply (hL.mul_left C).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0 : Index)] with n hn
  have hnrm : 0 < ‖fun i => (n i : ℝ)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply hn
    funext i
    exact Int.cast_eq_zero.mp (congrFun hz i)
  rw [Real.norm_of_nonneg (norm_nonneg _), inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hnrm p)).mpr
  rw [mul_comm]
  exact hC n

end PeriodicAcoustic
