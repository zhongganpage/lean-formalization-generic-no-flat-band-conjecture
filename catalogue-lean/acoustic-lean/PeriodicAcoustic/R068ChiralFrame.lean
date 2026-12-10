import PeriodicAcoustic.R068CanonicalPoisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Exact chiral cancellation in the canonical bracket and its consequence
for the real vector frame recovered from a chiral symbol. -/

noncomputable section

namespace PeriodicAcoustic.Remark068

private theorem canonicalPoisson_sub_right {F G H : LocalPhase → ℝ} {w : LocalPhase}
    (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    canonicalPoisson F (G-H) w = canonicalPoisson F G w-canonicalPoisson F H w := by
  unfold canonicalPoisson
  rw [fderiv_sub hG hH]
  simp only [sub_apply]
  ring

private theorem canonicalPoisson_const_mul_right {F G : LocalPhase → ℝ} {w : LocalPhase}
    (c : ℝ) (hG : DifferentiableAt ℝ G w) :
    canonicalPoisson F (fun z => c*G z) w = c*canonicalPoisson F G w := by
  unfold canonicalPoisson
  rw [fderiv_const_mul hG c]
  simp only [smul_apply,smul_eq_mul]
  ring

def chiralReal (U V : LocalPhase → ℝ) (w : LocalPhase) : ℝ := U w^2 - V w^2

def chiralImag (U V : LocalPhase → ℝ) (w : LocalPhase) : ℝ := 2*U w*V w

theorem chiral_norm_sq (U V : LocalPhase → ℝ) (w : LocalPhase) :
    chiralReal U V w ^2 + chiralImag U V w ^2 = (U w^2+V w^2)^2 := by
  unfold chiralReal chiralImag
  ring

theorem chiral_frame_norm_of_calibration (U V Q : LocalPhase → ℝ) (w : LocalPhase)
    (c : ℝ) (hc : 0 ≤ c) (hQ : 0 ≤ Q w)
    (h : chiralReal U V w ^2 + chiralImag U V w ^2 = c^2 * Q w^2) :
    U w^2+V w^2 = c*Q w := by
  rw [chiral_norm_sq,← mul_pow] at h
  exact (sq_eq_sq₀ (by positivity) (mul_nonneg hc hQ)).1 h

theorem canonicalPoisson_chiralReal_right {F U V : LocalPhase → ℝ} {w : LocalPhase}
    (hU : DifferentiableAt ℝ U w) (hV : DifferentiableAt ℝ V w) :
    canonicalPoisson F (chiralReal U V) w =
      2*U w*canonicalPoisson F U w - 2*V w*canonicalPoisson F V w := by
  change canonicalPoisson F ((fun z => U z^2)-(fun z => V z^2)) w = _
  have hU' : DifferentiableAt ℝ (fun z => U z^2) w := hU.pow 2
  have hV' : DifferentiableAt ℝ (fun z => V z^2) w := hV.pow 2
  rw [canonicalPoisson_sub_right hU' hV',canonicalPoisson_sq_right hU,canonicalPoisson_sq_right hV]

theorem canonicalPoisson_chiralImag_right {F U V : LocalPhase → ℝ} {w : LocalPhase}
    (hU : DifferentiableAt ℝ U w) (hV : DifferentiableAt ℝ V w) :
    canonicalPoisson F (chiralImag U V) w =
      2*(U w*canonicalPoisson F V w + V w*canonicalPoisson F U w) := by
  have hProd : DifferentiableAt ℝ (U*V) w := hU.mul hV
  have hEq : chiralImag U V = (fun z => 2*(U*V) z) := by
    funext z
    simp [chiralImag,mul_assoc]
  rw [hEq,canonicalPoisson_const_mul_right 2 hProd,canonicalPoisson_mul_right hU hV]

/-- Both real quadratic integrals commuting with the reference symbol imply
that the two real linear momenta are themselves integrals. -/
theorem chiral_linears_commute_with_reference {Q U V : LocalPhase → ℝ} {w : LocalPhase}
    (hU : DifferentiableAt ℝ U w) (hV : DifferentiableAt ℝ V w)
    (hnz : 0 < U w^2 + V w^2)
    (hR : canonicalPoisson Q (chiralReal U V) w = 0)
    (hI : canonicalPoisson Q (chiralImag U V) w = 0) :
    canonicalPoisson Q U w = 0 ∧ canonicalPoisson Q V w = 0 := by
  rw [canonicalPoisson_chiralReal_right hU hV] at hR
  rw [canonicalPoisson_chiralImag_right hU hV] at hI
  have h₁ : (U w^2+V w^2)*canonicalPoisson Q U w = 0 := by
    linear_combination U w/2*hR+V w/2*hI
  have h₂ : (U w^2+V w^2)*canonicalPoisson Q V w = 0 := by
    linear_combination -V w/2*hR+U w/2*hI
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hnz.ne',(mul_eq_zero.mp h₂).resolve_left hnz.ne'⟩

/-- This real identity is the conjugate-square cancellation for two
commuting chiral quadratics. -/
theorem canonicalPoisson_chiral_pair {U V : LocalPhase → ℝ} {w : LocalPhase}
    (hU : DifferentiableAt ℝ U w) (hV : DifferentiableAt ℝ V w) :
    canonicalPoisson (chiralReal U V) (chiralImag U V) w =
      4*(U w^2 + V w^2)*canonicalPoisson U V w := by
  have hself (F : LocalPhase → ℝ) : canonicalPoisson F F w = 0 := by
    linarith only [canonicalPoisson_swap F F w]
  rw [canonicalPoisson_chiralImag_right hU hV]
  rw [canonicalPoisson_swap (chiralReal U V) V,
    canonicalPoisson_swap (chiralReal U V) U]
  rw [canonicalPoisson_chiralReal_right hU hV, canonicalPoisson_chiralReal_right hU hV,
    hself U,hself V,canonicalPoisson_swap V U]
  ring

theorem chiral_linears_commute {U V : LocalPhase → ℝ} {w : LocalPhase}
    (hU : DifferentiableAt ℝ U w) (hV : DifferentiableAt ℝ V w)
    (hnz : 0 < U w^2 + V w^2)
    (h : canonicalPoisson (chiralReal U V) (chiralImag U V) w = 0) :
    canonicalPoisson U V w = 0 := by
  rw [canonicalPoisson_chiral_pair hU hV] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem chiral_momentum_frame_commutes {V W : LocalPlane → LocalPlane} {x : LocalPlane}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hPos : ∀ p : LocalPlane, p ≠ 0 →
      linearMomentum V (x,p)^2 + linearMomentum W (x,p)^2 > 0)
    (hCommute : ∀ p : LocalPlane,
      canonicalPoisson (chiralReal (linearMomentum V) (linearMomentum W))
        (chiralImag (linearMomentum V) (linearMomentum W)) (x,p) = 0) :
    VectorField.lieBracket ℝ V W x = 0 := by
  apply canonicalPoisson_momentum_basis_commute hV hW
  · exact chiral_linears_commute (differentiableAt_linearMomentum (w := (x,(1,0))) hV)
      (differentiableAt_linearMomentum (w := (x,(1,0))) hW)
      (hPos (1,0) (by simp)) (hCommute (1,0))
  · exact chiral_linears_commute (differentiableAt_linearMomentum (w := (x,(0,1))) hV)
      (differentiableAt_linearMomentum (w := (x,(0,1))) hW)
      (hPos (0,1) (by simp)) (hCommute (0,1))

end PeriodicAcoustic.Remark068
