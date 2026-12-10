import Mathlib.Tactic

/-! Four sign probes at each of two levels isolate the mixed static terms. -/

noncomputable section

namespace PeriodicAcoustic.Remark098

abbrev SignSamples := Bool → Bool → ℂ

def sampleSign (b : Bool) : ℂ := if b then 1 else -1

def axialProjection (f : SignSamples) : ℂ := (f true true + f true false - f false true - f false false)/4

def transverseProjection (f : SignSamples) : ℂ := (f true true - f true false + f false true - f false false)/4

def quadraticSamples (B : Fin 6 → ℂ) (T U Z : ℂ) : SignSamples := fun s ω =>
  B 0*(sampleSign s*T)^2 + B 1*(sampleSign ω*U)^2 + B 2*Z^2 +
    2*B 3*(sampleSign s*T)*(sampleSign ω*U) +
    2*B 4*(sampleSign s*T)*Z + 2*B 5*(sampleSign ω*U)*Z

theorem axialProjection_quadratic (B : Fin 6 → ℂ) (T U Z : ℂ) :
    axialProjection (quadraticSamples B T U Z) = 2*B 4*T*Z := by
  simp only [axialProjection,quadraticSamples,sampleSign,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem transverseProjection_quadratic (B : Fin 6 → ℂ) (T U Z : ℂ) :
    transverseProjection (quadraticSamples B T U Z) = 2*B 5*U*Z := by
  simp only [transverseProjection,quadraticSamples,sampleSign,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem axialProjection_norm_le (f : SignSamples) {ε : ℝ} (h : ∀ i j, ‖f i j‖ ≤ ε) :
    ‖axialProjection f‖ ≤ ε := by
  unfold axialProjection
  rw [norm_div,show ‖(4 : ℂ)‖ = 4 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have h1 := norm_sub_le (f true true + f true false - f false true) (f false false)
  have h2 := norm_sub_le (f true true + f true false) (f false true)
  have h3 := norm_add_le (f true true) (f true false)
  linarith [h true true,h true false,h false true,h false false]

theorem transverseProjection_norm_le (f : SignSamples) {ε : ℝ} (h : ∀ i j, ‖f i j‖ ≤ ε) :
    ‖transverseProjection f‖ ≤ ε := by
  unfold transverseProjection
  rw [norm_div,show ‖(4 : ℂ)‖ = 4 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have h1 := norm_sub_le (f true true - f true false + f false true) (f false false)
  have h2 := norm_add_le (f true true - f true false) (f false true)
  have h3 := norm_sub_le (f true true) (f true false)
  linarith [h true true,h true false,h false true,h false false]

/-- The fixed normalization and two-level difference are applied after moving the probes. -/
theorem finite_probe_compensation (π : SignSamples →ₗ[ℂ] ℂ)
    (hπ : ∀ f : SignSamples, ∀ ε : ℝ, (∀ i j, ‖f i j‖ ≤ ε) → ‖π f‖ ≤ ε)
    (w₀ w₁ : ℂ) (hw : 0 < ‖w₀‖+‖w₁‖)
    (static₀ static₁ target₀ target₁ moveStatic₀ moveStatic₁ moveTarget₀ moveTarget₁ : SignSamples)
    {ε tilt M C : ℝ}
    (hzero : w₀*π static₀ = w₁*π static₁)
    (hstatic : ‖(w₀*π moveStatic₀-w₁*π moveStatic₁) - (w₀*π static₀-w₁*π static₁)‖ ≤ C*M*tilt)
    (htarget : ‖(w₀*π moveTarget₀-w₁*π moveTarget₁) - (w₀*π target₀-w₁*π target₁)‖ ≤ C*tilt)
    (herr₀ : ∀ i j, ‖moveTarget₀ i j - moveStatic₀ i j‖ ≤ ε)
    (herr₁ : ∀ i j, ‖moveTarget₁ i j - moveStatic₁ i j‖ ≤ ε) :
    ‖w₀*π target₀ - w₁*π target₁‖ / (‖w₀‖+‖w₁‖) -
      (C/(‖w₀‖+‖w₁‖))*(1+M)*tilt ≤ ε := by
  let T := w₀*π target₀ - w₁*π target₁
  let Mₜ := w₀*π moveTarget₀ - w₁*π moveTarget₁
  let Mₛ := w₀*π moveStatic₀ - w₁*π moveStatic₁
  have hMₛ : ‖Mₛ‖ ≤ C*M*tilt := by rw [hzero,sub_self,sub_zero] at hstatic; exact hstatic
  have hε₀ := hπ (moveTarget₀-moveStatic₀) ε herr₀
  have hε₁ := hπ (moveTarget₁-moveStatic₁) ε herr₁
  have hε : ‖Mₜ-Mₛ‖ ≤ (‖w₀‖+‖w₁‖)*ε := by
    dsimp only [Mₜ,Mₛ]
    rw [show w₀*π moveTarget₀-w₁*π moveTarget₁ - (w₀*π moveStatic₀-w₁*π moveStatic₁) =
      w₀*π (moveTarget₀-moveStatic₀)-w₁*π (moveTarget₁-moveStatic₁) by simp only [map_sub]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hε₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hε₁ (norm_nonneg _))
  have hbound : ‖T‖ ≤ (‖w₀‖+‖w₁‖)*ε + C*(1+M)*tilt := by
    have hA : ‖T-Mₜ‖ ≤ C*tilt := by rw [norm_sub_rev]; exact htarget
    have hB : ‖Mₜ‖ ≤ ‖Mₜ-Mₛ‖+‖Mₛ‖ := norm_le_norm_sub_add _ _
    have hD : ‖T‖ ≤ ‖T-Mₜ‖+‖Mₜ‖ := norm_le_norm_sub_add _ _
    linarith
  have hfinal := div_le_div_of_nonneg_right hbound hw.le
  rw [add_div] at hfinal
  have hr : (C*(1+M)*tilt)/(‖w₀‖+‖w₁‖) = (C/(‖w₀‖+‖w₁‖))*(1+M)*tilt := by ring
  rw [mul_comm (‖w₀‖+‖w₁‖), mul_div_cancel_right₀ _ hw.ne',hr] at hfinal
  exact sub_le_iff_le_add.mpr hfinal


end PeriodicAcoustic.Remark098
