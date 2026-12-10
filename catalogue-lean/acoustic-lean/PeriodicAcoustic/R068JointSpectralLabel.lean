import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! Simultaneous spectral localization from a normalized common approximate eigenvector. -/

noncomputable section

open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Remark068

/-- A bound on the sum of squared residuals forces a single simultaneous
eigenlabel, rather than one possibly different label for each operator. -/
theorem exists_joint_label_of_residuals {ι J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (u : H) (hu : ‖u‖ = 1)
    (residual : J → H) (eigenvalue : J → ι → ℝ) (target : J → ℝ)
    (hCoeff : ∀ j i, B.repr (residual j) i =
      ((eigenvalue j i - target j : ℝ) : ℂ) * B.repr u i)
    (ε : ℝ) (hε : 0 ≤ ε) (hSmall : (∑ j, ‖residual j‖^2) < ε^2) :
    ∃ i, ∀ j, |eigenvalue j i - target j| ≤ ε := by
  classical
  have hParseval (v : H) : HasSum (fun i => ‖B.repr v i‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr v)
  by_contra! h
  have hPoint (i : ι) : ε^2 * ‖B.repr u i‖^2 ≤ ∑ j, ‖B.repr (residual j) i‖^2 := by
    obtain ⟨j,hj⟩ := h i
    have hSq : ε^2 ≤ (eigenvalue j i-target j)^2 := by
      rw [← sq_abs (eigenvalue j i-target j)]
      exact (sq_le_sq₀ hε (abs_nonneg _)).mpr hj.le
    calc
      _ ≤ (eigenvalue j i-target j)^2 * ‖B.repr u i‖^2 :=
        mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
      _ = ‖B.repr (residual j) i‖^2 := by
        rw [hCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg ‖B.repr (residual j) i‖)
        (Finset.mem_univ j)
  have hSumR : Summable (fun i => ∑ j, ‖B.repr (residual j) i‖^2) :=
    summable_sum (fun j _ => (hParseval (residual j)).summable)
  have hT := ((hParseval u).summable.mul_left (ε^2)).tsum_le_tsum hPoint hSumR
  rw [tsum_mul_left, (hParseval u).tsum_eq, hu, one_pow, mul_one,
    Summable.tsum_finsetSum (fun j _ => (hParseval (residual j)).summable)] at hT
  simp_rw [(hParseval _).tsum_eq] at hT
  exact hSmall.not_ge hT


end PeriodicAcoustic.Remark068
