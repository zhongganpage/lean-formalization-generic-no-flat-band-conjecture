import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The scalar joint divisor gives the two exact coefficients in
the normal-form homological equation. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

/-- The two squared magnitudes used to divide a Fourier shift on
the real momentum space. -/
def realJointDenominator (f D : ℂ) : ℂ := f*star f+D*star D

theorem realJointDenominator_eq (f D : ℂ) :
    realJointDenominator f D = ((‖f‖^2+‖D‖^2 : ℝ) : ℂ) := by
  simp only [realJointDenominator,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_add]

/-- The real lower bound is retained on an analytic strip whenever
variation of the denominator is at most a fixed fraction of it. -/
theorem jointDenominator_norm_ge {f D δ : ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hReal : μ ≤ ‖f‖+‖D‖) (hNear : ‖δ-realJointDenominator f D‖ ≤ μ^2/4) :
    μ^2/4 ≤ ‖δ‖ := by
  have hSq : μ^2 ≤ (‖f‖+‖D‖)^2 := by nlinarith [sq_nonneg (‖f‖+‖D‖-μ)]
  have hPos : μ^2/2 ≤ ‖realJointDenominator f D‖ := by
    rw [realJointDenominator_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖f‖-‖D‖)]
  have hTri := norm_sub_norm_le (realJointDenominator f D) δ
  rw [norm_sub_rev] at hTri
  linarith

/-- Without an approximation, the reflected coefficients solve the
homological equation pointwise. -/
theorem jointDivision_identity (f D fReflect DReflect u : ℂ)
    (hNonzero : f*fReflect+D*DReflect ≠ 0) :
    D*(-u*DReflect/(f*fReflect+D*DReflect)) =
      -u+f*(u*fReflect/(f*fReflect+D*DReflect)) := by
  field_simp [hNonzero]
  ring

/-- Joint division on a complex momentum collar, from analytic
reflections and a quantitative near-real denominator bound. -/
theorem exists_analyticJointDivision {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U R : Set H} {f D fReflect DReflect u : H → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hD : AnalyticOnNhd ℂ D U)
    (hFRef : AnalyticOnNhd ℂ fReflect U) (hDRef : AnalyticOnNhd ℂ DReflect U)
    (hu : AnalyticOnNhd ℂ u U)
    {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hReal : ∀ x ∈ R, μ ≤ ‖f x‖+‖D x‖)
    (hNear : ∀ z ∈ U, ∃ x ∈ R,
      ‖f z*fReflect z+D z*DReflect z-realJointDenominator (f x) (D x)‖ ≤ μ^2/4)
    (hBound : ∀ z ∈ U, ‖fReflect z‖ ≤ M ∧ ‖DReflect z‖ ≤ M) :
    ∃ S T : H → ℂ, AnalyticOnNhd ℂ S U ∧ AnalyticOnNhd ℂ T U ∧
      ∀ z ∈ U, D z*S z = -u z+f z*T z ∧
        ‖S z‖ ≤ (4*M/μ^2)*‖u z‖ ∧ ‖T z‖ ≤ (4*M/μ^2)*‖u z‖ := by
  let den (z : H) := f z*fReflect z+D z*DReflect z
  let S (z : H) := -u z*DReflect z/den z
  let T (z : H) := u z*fReflect z/den z
  have hDen : AnalyticOnNhd ℂ den U := (hf.mul hFRef).add (hD.mul hDRef)
  have hDenNorm (z : H) (hz : z ∈ U) : μ^2/4 ≤ ‖den z‖ := by
    obtain ⟨x,hx,hClose⟩ := hNear z hz
    exact jointDenominator_norm_ge hμ (hReal x hx) hClose
  have hμ₀ : 0 < μ^2/4 := by positivity
  have hDenNe (z : H) (hz : z ∈ U) : den z ≠ 0 :=
    norm_pos_iff.mp (hμ₀.trans_le (hDenNorm z hz))
  refine ⟨S,T,(hu.neg.mul hDRef).div hDen hDenNe,(hu.mul hFRef).div hDen hDenNe,
    fun z hz => ⟨jointDivision_identity _ _ _ _ _ (hDenNe z hz), ?_, ?_⟩⟩
  · change ‖-u z*DReflect z/den z‖ ≤ _
    rw [norm_div,norm_mul,norm_neg]
    calc
      _ ≤ (‖u z‖*M)/(μ^2/4) := div_le_div₀ (mul_nonneg (norm_nonneg _) hM)
        (mul_le_mul_of_nonneg_left (hBound z hz).2 (norm_nonneg _)) hμ₀ (hDenNorm z hz)
      _ = _ := by ring
  · change ‖u z*fReflect z/den z‖ ≤ _
    rw [norm_div,norm_mul]
    calc
      _ ≤ (‖u z‖*M)/(μ^2/4) := div_le_div₀ (mul_nonneg (norm_nonneg _) hM)
        (mul_le_mul_of_nonneg_left (hBound z hz).1 (norm_nonneg _)) hμ₀ (hDenNorm z hz)
      _ = _ := by ring

end PeriodicAcoustic.Class20
