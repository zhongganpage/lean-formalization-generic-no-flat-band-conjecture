import PeriodicAcoustic.CoerciveInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed imaginary form bound removes the value-space error in a
Gårding inequality, yielding a physical graph inverse. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem bijective_of_signedGarding (T S : H →L[ℂ] H) (hS : IsSelfAdjoint S)
    (g : H → ℝ) {c D κ : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hκ : 0 < κ)
    (hRe : ∀ u, c*‖u‖^2 ≤ (inner ℂ u (T u)).re+D*g u)
    (hIm : ∀ u, κ*g u ≤ (inner ℂ (S u) (T u)).im) : Function.Bijective T := by
  let M := D/κ
  let R : H →L[ℂ] H := 1-(Complex.I*(M:ℂ)) • S
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS
  have hRot (u v : H) : (inner ℂ u (R v)).re = (inner ℂ u v).re+M*(inner ℂ (S u) v).im := by
    have hs : inner ℂ (S u) v = inner ℂ u (S v) := hSym u v
    simp only [R,sub_apply,one_apply_eq_self,smul_apply,inner_sub_right,inner_smul_right,
      Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,← hs]
    ring
  have hR : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have hs : inner ℂ (S u) u = inner ℂ u (S u) := hSym u u
    have hConj := congrArg Complex.im (inner_conj_symm (S u) u)
    have hi : (inner ℂ (S u) u).im = 0 := by
      rw [Complex.conj_im,← hs] at hConj
      linarith only [hConj]
    have h := hRot u u
    rw [hu,inner_zero_right,Complex.zero_re,hi,mul_zero,add_zero,
      ← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  have hM : 0 ≤ M := div_nonneg hD hκ.le
  have hMK : M*κ = D := div_mul_cancel₀ _ hκ.ne'
  have hCoercive : ComplexCoercive (R.comp T) c := by
    intro u
    rw [ContinuousLinearMap.comp_apply,hRot]
    have h := mul_le_mul_of_nonneg_left (hIm u) hM
    rw [← mul_assoc,hMK] at h
    linarith only [hRe u,h]
  obtain ⟨hi,hs⟩ := hCoercive.bijective hc
  refine ⟨fun u v huv => hi (congrArg R huv),?_⟩
  intro f
  obtain ⟨u,hu⟩ := hs (R f)
  exact ⟨u,hR hu⟩

end PeriodicAcoustic.Class63
