import PeriodicAcoustic.BoundaryBilateralCollars
import PeriodicAcoustic.BoundaryBilateralCountermodel
import PeriodicAcoustic.BoundaryBilateralSingular

/-! The square-root bilateral transfer with a nonzero correction at each face. -/

noncomputable section

namespace PeriodicAcoustic.BoundaryBilateral

theorem collared_sqrtWeight_rankApproximationError (ρ : ℝ) (hρ : 0 < ρ) (T : Seq →L[ℂ] Seq)
    (hT : ∀ x n, T x n = ((sqrtWeight (n - 1) / ρ : ℝ) : ℂ) * x (n - 1)) (N : ℕ) :
    orderedSqrtWeight N / ρ ≤ rankApproximationError (collaredTransfer T) N ∧
      rankApproximationError (collaredTransfer T) N ≤ 4 * (orderedSqrtWeight N / ρ) := by
  let u (n : ℤ) := collarScale (n + 1) * collarScale n
  have hu (n : ℤ) : 1 ≤ u n ∧ u n ≤ 4 := by
    constructor
    · simpa only [one_mul] using mul_le_mul (collarScale_bounds (n + 1)).1 (collarScale_bounds n).1
        (zero_le_one : (0 : ℝ) ≤ 1) (collarScale_pos (n + 1)).le
    · calc
        u n ≤ (2 : ℝ) * 2 := mul_le_mul (collarScale_bounds (n + 1)).2 (collarScale_bounds n).2
          (collarScale_pos n).le (by norm_num)
        _ = 4 := by norm_num
  apply sqrtWeight_modified_rankApproximationError ρ hρ u 4 hu (collaredTransfer T) _ N
  intro x n
  rw [collaredTransfer_coordinate T (fun j => sqrtWeight j / ρ) hT]
  change ((collarScale n * (sqrtWeight (n - 1) / ρ) * collarScale (n - 1) : ℝ) : ℂ) * x (n - 1) =
    (((collarScale (n - 1 + 1) * collarScale (n - 1)) * (sqrtWeight (n - 1) / ρ) : ℝ) : ℂ) * x (n - 1)
  rw [sub_add_cancel]
  push_cast
  ring

/-- An injective compact bilateral transfer, with injective adjoint, and
two nonzero directional collar corrections on the same everywhere-singular pencil. -/
theorem sqrtBilateral_collared_countermodel :
    ∃ (ρ : ℝ) (T : Seq →L[ℂ] Seq),
      let C := collaredTransfer T
      0 < ρ ∧
      (∀ x n, C x n =
        ((collarScale n * (sqrtWeight (n - 1) / ρ) * collarScale (n - 1) : ℝ) : ℂ) * x (n - 1)) ∧
      IsCompactOperator C ∧ IsCompactOperator C.adjoint ∧
      Function.Injective C ∧ Function.Injective C.adjoint ∧ DenseRange C ∧ DenseRange C.adjoint ∧
      (∀ N : ℕ, Real.exp (-Real.sqrt (1 + (N : ℝ))) / ρ ≤ rankApproximationError C N ∧
        rankApproximationError C N ≤ 4 * (Real.exp (-Real.sqrt ((1 + (N : ℝ)) / 2)) / ρ)) ∧
      (∃ L R : ℝ, 0 < L ∧ 0 < R ∧
        (∀ x, ‖collarLeft x‖ ≤ L * Real.sqrt ‖C.adjoint x‖ * Real.sqrt ‖x‖) ∧
        ∀ x, ‖collarRight x‖ ≤ R * Real.sqrt ‖C x‖ * Real.sqrt ‖x‖) ∧
      ∃ U : ℂ → Seq, AnalyticOnNhd ℂ U ({0}ᶜ : Set ℂ) ∧
        ∀ z, z ≠ 0 → U z ≠ 0 ∧ collaredPencil T z (U z) = 0 := by
  obtain ⟨ρ, T, hρ, hT, hComp, hAdjComp, hInject, hAdjInject, hDense, hAdjDense, ⟨U, hU, hKer⟩, _⟩ :=
    sqrtBilateralCountermodel
  refine ⟨ρ, T, hρ, collaredTransfer_coordinate T (fun j => sqrtWeight j / ρ) hT,
    collaredTransfer_compact T hComp, ?_, collaredTransfer_injective T hInject, ?_,
    collaredTransfer_denseRange T hDense, ?_, fun N => ?_, ?_, ?_⟩
  · rw [collaredTransfer_adjoint]
    exact collaredTransfer_compact T.adjoint hAdjComp
  · rw [collaredTransfer_adjoint]
    exact collaredTransfer_injective T.adjoint hAdjInject
  · rw [collaredTransfer_adjoint]
    exact collaredTransfer_denseRange T.adjoint hAdjDense
  · have h := collared_sqrtWeight_rankApproximationError ρ hρ T hT N
    have hExp := orderedSqrtWeight_exp_bounds N
    exact ⟨(div_le_div_of_nonneg_right hExp.1 hρ.le).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hExp.2 hρ.le) (by norm_num))⟩
  · exact collaredTransfer_directional_bounds T (fun j => sqrtWeight j / ρ) hT (div_pos (sqrtWeight_pos (-1)) hρ)
      (div_pos (sqrtWeight_pos 0) hρ)
  · refine ⟨fun z => collarUnstretch (U z), ?_, fun z hz => ?_⟩
    · intro z hz
      exact (collarUnstretch.analyticAt (U z)).comp (hU z hz)
    · have h := hKer z hz
      exact collaredPencil_nonzero_kernel T z (U z) h.1 h.2

end PeriodicAcoustic.BoundaryBilateral
