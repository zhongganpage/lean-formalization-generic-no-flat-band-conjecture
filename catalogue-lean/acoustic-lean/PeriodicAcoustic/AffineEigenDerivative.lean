import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Derivative of a generalized eigenvalue of an affine symmetric pencil. -/

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Hellmann–Feynman for an affine form pencil with a fixed mass operator,
formulated in graph coordinates with a differentiable normalized eigenvector. -/
theorem affine_eigenvalue_derivative (K C M : H →L[ℂ] H)
    (hK : K.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) (hM : M.toLinearMap.IsSymmetric)
    {u : ℝ → H} {u' : H} {energy : ℝ → ℝ} {speed t : ℝ}
    (hu : HasDerivAt u u' t) (henergy : HasDerivAt energy speed t)
    (heq : (fun r : ℝ => K (u r) + r • C (u r)) =ᶠ[𝓝 t] (fun r => energy r • M (u r)))
    (hn : inner ℂ (u t) (M (u t)) = 1) : speed = (inner ℂ (u t) (C (u t))).re := by
  have hm (L : H →L[ℂ] H) : HasDerivAt (fun r => L (u r)) (L u') t :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hleft : HasDerivAt (fun r : ℝ => K (u r) + r • C (u r))
      (K u' + t • C u' + C (u t)) t := by
    have hd := HasDerivAt.add (hm K) ((hasDerivAt_id t).smul (hm C))
    change HasDerivAt (fun r : ℝ => K (u r) + r • C (u r)) (K u' + (t • C u' + 1 • C (u t))) t at hd
    simpa only [one_smul, add_assoc] using hd
  have hright : HasDerivAt (fun r => energy r • M (u r)) (energy t • M u' + speed • M (u t)) t :=
    henergy.smul (hm M)
  have he := congrArg (inner ℂ (u t)) (hleft.unique (heq.hasDerivAt_iff.mpr hright))
  have hKr : inner ℂ (K (u t)) u' = inner ℂ (u t) (K u') := hK (u t) u'
  have hCr : inner ℂ (C (u t)) u' = inner ℂ (u t) (C u') := hC (u t) u'
  have hMr : inner ℂ (M (u t)) u' = inner ℂ (u t) (M u') := hM (u t) u'
  have hrealL (r : ℝ) (x y : H) : inner ℂ (r • x) y = (r : ℂ) * inner ℂ x y := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
    exact congrArg (fun c : ℂ => c * inner ℂ x y) (Complex.conj_ofReal r)
  have hrealR (r : ℝ) (x y : H) : inner ℂ x (r • y) = (r : ℂ) * inner ℂ x y := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    rfl
  have hmain : inner ℂ (u t) (K u' + t • C u') = (energy t : ℂ) * inner ℂ (u t) (M u') := by
    calc
      _ = inner ℂ (K (u t) + t • C (u t)) u' := by
        rw [inner_add_right, inner_add_left, hrealR, hrealL, hKr, hCr]
      _ = _ := by rw [heq.eq_of_nhds, hrealL, hMr]
  rw [inner_add_right, hmain, inner_add_right, hrealR, hrealR, hn, mul_one] at he
  have h := congrArg Complex.re (add_left_cancel he)
  exact h.symm

end PeriodicAcoustic
