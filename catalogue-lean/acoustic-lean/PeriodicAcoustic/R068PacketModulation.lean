import PeriodicAcoustic.R068CanonicalPoisson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Exact first and second derivative expansion of a modulated packet. -/

noncomputable section

namespace PeriodicAcoustic.Remark068

def packetPlaneWave (h : ℝ) (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ) (x : LocalPlane) : ℂ :=
  Complex.exp (((ξ (x-a) / h : ℝ) : ℂ) * Complex.I)

theorem packetPlaneWave_norm (h : ℝ) (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (x : LocalPlane) : ‖packetPlaneWave h a ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem packetPlaneWave_hasFDerivAt (h : ℝ) (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (x : LocalPlane) :
    HasFDerivAt (packetPlaneWave h a ξ)
      (packetPlaneWave h a ξ x • (Complex.I • (Complex.ofRealCLM.comp (h⁻¹ • ξ)))) x := by
  have h₁ := ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have h₂ := h₁.const_smul h⁻¹
  have h₃ := Complex.ofRealCLM.hasFDerivAt.comp x h₂
  have h₄ := (h₃.const_mul Complex.I).cexp
  have hEq : (fun y : LocalPlane => Complex.exp (Complex.I *
      Complex.ofRealCLM ((h⁻¹ • (ξ ∘ fun z => id z-a)) y))) = packetPlaneWave h a ξ := by
    funext y
    simp [packetPlaneWave,div_eq_mul_inv,mul_comm]
  change HasFDerivAt (fun y : LocalPlane => Complex.exp (Complex.I *
    Complex.ofRealCLM ((h⁻¹ • (ξ ∘ fun z => id z-a)) y))) _ x at h₄
  rw [hEq] at h₄
  have hEqx := congrFun hEq x
  change Complex.exp (Complex.I *
    Complex.ofRealCLM ((h⁻¹ • (ξ ∘ fun z => id z-a)) x)) = packetPlaneWave h a ξ x at hEqx
  change HasFDerivAt (packetPlaneWave h a ξ)
    (Complex.exp (Complex.I * Complex.ofRealCLM ((h⁻¹ • (ξ ∘ fun z => id z-a)) x)) •
      Complex.I • (Complex.ofRealCLM.comp (h⁻¹ • ξ))) x at h₄
  rwa [hEqx] at h₄

theorem packetPlaneWave_fderiv (h : ℝ) (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (x v : LocalPlane) :
    fderiv ℝ (packetPlaneWave h a ξ) x v =
      packetPlaneWave h a ξ x * Complex.I * ((ξ v / h : ℝ) : ℂ) := by
  rw [(packetPlaneWave_hasFDerivAt h a ξ x).fderiv]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    Complex.ofReal_mul,div_eq_mul_inv]
  ring

def semiclassicalMomentum (h : ℝ) (v : LocalPlane) (u : LocalPlane → ℂ) (x : LocalPlane) : ℂ :=
  (-Complex.I * (h : ℂ)) * fderiv ℝ u x v

theorem semiclassicalMomentum_modulated {h : ℝ} (hh : h ≠ 0) (a : LocalPlane)
    (ξ : LocalPlane →L[ℝ] ℝ) (v : LocalPlane) {χ : LocalPlane → ℂ} {x : LocalPlane}
    (hχ : DifferentiableAt ℝ χ x) :
    semiclassicalMomentum h v (fun y => packetPlaneWave h a ξ y * χ y) x =
      packetPlaneWave h a ξ x * ((ξ v : ℂ)*χ x + semiclassicalMomentum h v χ x) := by
  unfold semiclassicalMomentum
  rw [fderiv_fun_mul (packetPlaneWave_hasFDerivAt h a ξ x).differentiableAt hχ]
  simp only [add_apply,smul_apply,smul_eq_mul,packetPlaneWave_fderiv,Complex.ofReal_div]
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have he : (-Complex.I * (h : ℂ)) * (Complex.I * ((ξ v : ℂ)/(h : ℂ))) = (ξ v : ℂ) := by
    field_simp [hn]
    ring_nf
    rw [Complex.I_sq]
    ring
  linear_combination packetPlaneWave h a ξ x * χ x * he

/-- The leading quadratic term and the three derivative terms for a
second-order semiclassical differential expression have their exact signs. -/
theorem semiclassicalMomentum_modulated_twice {h : ℝ} (hh : h ≠ 0) (a : LocalPlane)
    (ξ : LocalPlane →L[ℝ] ℝ) (v w : LocalPlane) {χ : LocalPlane → ℂ} {x : LocalPlane}
    (hχ : Differentiable ℝ χ) (hχ' : DifferentiableAt ℝ (semiclassicalMomentum h w χ) x) :
    semiclassicalMomentum h v
      (semiclassicalMomentum h w (fun y => packetPlaneWave h a ξ y * χ y)) x =
      packetPlaneWave h a ξ x * ((ξ v : ℂ)*(ξ w : ℂ)*χ x +
        (ξ v : ℂ)*semiclassicalMomentum h w χ x +
        (ξ w : ℂ)*semiclassicalMomentum h v χ x +
        semiclassicalMomentum h v (semiclassicalMomentum h w χ) x) := by
  have hInner : semiclassicalMomentum h w (fun y => packetPlaneWave h a ξ y * χ y) =
      fun y => packetPlaneWave h a ξ y * ((ξ w : ℂ)*χ y + semiclassicalMomentum h w χ y) := by
    funext y
    exact semiclassicalMomentum_modulated hh a ξ w (hχ y)
  have hχ'' : DifferentiableAt ℝ
      (fun y => (ξ w : ℂ) * χ y + semiclassicalMomentum h w χ y) x :=
    ((hχ x).const_mul _).add hχ'
  rw [hInner,semiclassicalMomentum_modulated hh a ξ v hχ'']
  have hLin :
      semiclassicalMomentum h v (fun y => (ξ w : ℂ) * χ y + semiclassicalMomentum h w χ y) x =
        (ξ w : ℂ)*semiclassicalMomentum h v χ x +
          semiclassicalMomentum h v (semiclassicalMomentum h w χ) x := by
    change (-Complex.I*(h : ℂ)) *
        fderiv ℝ (fun y => (ξ w : ℂ)*χ y + semiclassicalMomentum h w χ y) x v =
      (ξ w : ℂ)*(( -Complex.I*(h : ℂ))*fderiv ℝ χ x v) +
        (-Complex.I*(h : ℂ))*fderiv ℝ (semiclassicalMomentum h w χ) x v
    rw [fderiv_fun_add ((hχ x).const_mul _) hχ',fderiv_const_mul (hχ x)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  rw [hLin]
  ring

end PeriodicAcoustic.Remark068
