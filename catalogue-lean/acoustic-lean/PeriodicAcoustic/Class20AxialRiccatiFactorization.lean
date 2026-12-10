import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The scalar axial Riccati equation gives the exact two-factor
identity after the periodic gauge conjugation. -/

noncomputable section

namespace PeriodicAcoustic.Class20

/-- A scalar first-order axial factor with the scaled momentum
operator `-I*h*∂ₜ`. -/
def axialFirstOrder (h : ℝ) (a u : ℝ → ℂ) (t : ℝ) : ℂ :=
  (-Complex.I*(h : ℂ))*deriv u t+a t*u t

/-- The two exact axial factors. The right coefficient is constant
and the commutator of the middle coefficient is canceled by the
axial derivative term in the Riccati equation. -/
theorem axialRiccati_factorization (h : ℝ) (α mean q : ℂ) (r u : ℝ → ℂ)
    (t : ℝ) {dr du ddu : ℂ} (hr : HasDerivAt r dr t) (hu : HasDerivAt u du t)
    (hu₂ : HasDerivAt (deriv u) ddu t) (hRic : (r t)^2-(h : ℂ)*dr = q) :
    axialFirstOrder h (fun s => α+Complex.I*(r s-mean))
      (axialFirstOrder h (fun s => α+Complex.I*(r s-mean)) u) t + q*u t =
    axialFirstOrder h (fun s => α+Complex.I*(2*r s-mean))
      (axialFirstOrder h (fun _ => α-Complex.I*mean) u) t := by
  let μ := -Complex.I*(h : ℂ)
  let a (s : ℝ) := α+Complex.I*(r s-mean)
  let aL (s : ℝ) := α+Complex.I*(2*r s-mean)
  let aR := α-Complex.I*mean
  have hA : HasDerivAt a (Complex.I*dr) t :=
    ((hr.sub_const mean).const_mul Complex.I).const_add α
  have hAu : HasDerivAt (axialFirstOrder h a u)
      (μ*ddu+Complex.I*dr*u t+a t*du) t := by
    change HasDerivAt (fun s => μ*deriv u s+a s*u s) _ t
    simpa only [add_assoc, Pi.add_def, Pi.mul_def] using (hu₂.const_mul μ).add (hA.mul hu)
  have hRu : HasDerivAt (axialFirstOrder h (fun _ => aR) u) (μ*ddu+aR*du) t := by
    change HasDerivAt (fun s => μ*deriv u s+aR*u s) _ t
    exact (hu₂.const_mul μ).add (hu.const_mul aR)
  have hCancel : μ*(Complex.I*dr) = (h : ℂ)*dr := by
    calc
      _ = -(Complex.I^2)*(h : ℂ)*dr := by dsimp [μ]; ring
      _ = _ := by rw [Complex.I_sq,neg_neg,one_mul]
  have hSum : aL t+aR = 2*a t := by dsimp [aL,aR,a]; ring
  have hProd : aL t*aR = (a t)^2+(r t)^2 := by
    calc
      _ = (a t)^2-Complex.I^2*(r t)^2 := by dsimp [aL,aR,a]; ring
      _ = _ := by rw [Complex.I_sq]; ring
  change μ*deriv (axialFirstOrder h a u) t + a t*(μ*deriv u t+a t*u t) + q*u t =
    μ*deriv (axialFirstOrder h (fun _ => aR) u) t+aL t*(μ*deriv u t+aR*u t)
  rw [hAu.deriv,hRu.deriv,hu.deriv]
  calc
    _ = μ^2*ddu+μ*(2*a t)*du+(a t^2+q+μ*(Complex.I*dr))*u t := by ring
    _ = μ^2*ddu+μ*(2*a t)*du+(a t^2+(r t)^2)*u t := by rw [← hRic,hCancel]; ring
    _ = _ := by rw [← hSum,← hProd]; ring

/-- Pointwise conjugation of one axial first-order operator by the
exponential of a scalar gauge. -/
theorem axialFirstOrder_exponential_conjugation {h : ℝ} (hh : h ≠ 0) (α : ℂ)
    (F u : ℝ → ℂ) (t : ℝ) {dF du : ℂ}
    (hF : HasDerivAt F dF t) (hu : HasDerivAt u du t) :
    axialFirstOrder h (fun _ => α) (fun s => Complex.exp (-F s/(h : ℂ))*u s) t =
      Complex.exp (-F t/(h : ℂ)) * axialFirstOrder h (fun _ => α+Complex.I*dF) u t := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  let e (s : ℝ) := Complex.exp (-F s/(h : ℂ))
  have hExp : HasDerivAt e (e t*(-dF/(h : ℂ))) t := by
    simpa only [e, Function.comp_def, Pi.neg_apply] using
      (Complex.hasDerivAt_exp (-F t/(h : ℂ))).comp t (hF.neg.div_const (h : ℂ))
  change (-Complex.I*(h : ℂ))*deriv (fun s => e s*u s) t+α*(e t*u t) =
    e t*((-Complex.I*(h : ℂ))*deriv u t+(α+Complex.I*dF)*u t)
  have hProduct : deriv (fun s => e s*u s) t = e t*(-dF/(h : ℂ))*u t+e t*du :=
    (hExp.mul hu).deriv
  rw [hProduct,hu.deriv]
  field_simp [hh']
  ring

end PeriodicAcoustic.Class20