import PeriodicAcoustic.Class63FiniteLiftLower

/-! A negative free swap has a positive trial space of half the dimension.
Any strict perturbation bound preserves its quantitative positivity. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def exteriorAntiDiagonal : H →ₗ[ℂ] H × H :=
  (LinearMap.id : H →ₗ[ℂ] H).prod (-LinearMap.id)

theorem exteriorAntiDiagonal_apply (x : H) :
    exteriorAntiDiagonal x = (x,-x) := rfl

theorem exteriorAntiDiagonal_injective :
    Function.Injective (exteriorAntiDiagonal : H →ₗ[ℂ] H × H) := by
  intro x y h
  exact congrArg Prod.fst h

theorem re_inner_ge_neg_of_norm_bound (W : H →L[ℂ] H) (b : ℝ)
    (hW : ‖W‖ ≤ b) (x : H) :
    -(b*‖x‖^2) ≤ (inner ℂ x (W x)).re := by
  have h := (Complex.abs_re_le_norm (inner ℂ x (W x))).trans
    ((norm_inner_le_norm x (W x)).trans
      (mul_le_mul_of_nonneg_left ((W.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hW (norm_nonneg x))) (norm_nonneg x)))
  rw [← abs_neg] at h
  rw [show ‖x‖*(b*‖x‖) = b*‖x‖^2 by ring] at h
  exact neg_le.mp ((le_abs_self _).trans h)

/-- The diagonal perturbations are estimated as a single quadratic form,
so a uniform bound on an operator restricted to the section suffices. -/
theorem exteriorAntiDiagonal_positive_of_negative_swap
    (D : H →L[ℂ] H) (a b c : ℝ)
    (hD : ∀ x, a*‖x‖^2 ≤ (inner ℂ x (D x)).re)
    (p q : H) (hTrial : q = -p)
    (v w : H)
    (hW : -(b*(‖p‖^2+‖q‖^2)) ≤ (inner ℂ p v).re+(inner ℂ q w).re)
    (hc : c ≤ a-b) :
    c*(‖p‖^2+‖q‖^2) ≤
      (inner ℂ p (-D q+v)).re+(inner ℂ q (-D p+w)).re := by
  subst q
  simp only [norm_neg,map_neg,neg_neg,inner_add_right,inner_neg_left,inner_neg_right,
    Complex.add_re,Complex.neg_re] at hW ⊢
  have hC := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ ‖p‖^2+‖p‖^2 by positivity)
  linarith only [hW,hC,hD p]

theorem finiteDiagonal_re_inner_lower {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (a : ℝ) (hd : ∀ j, a ≤ d j) (x : EuclideanSpace ℂ ι) :
    a*‖x‖^2 ≤ (inner ℂ x (WithLp.toLp 2 fun j => (d j : ℂ)*x j)).re := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum,PiLp.inner_apply]
  simp only [RCLike.inner_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (hd j) (sq_nonneg ‖x j‖)
  have hq : ((d j : ℂ)*x j*starRingEnd ℂ (x j)).re = d j*‖x j‖^2 := by
    rw [mul_assoc,Complex.mul_conj,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq,zero_mul,sub_zero]
  simpa only [WithLp.ofLp_toLp, hq] using h

end PeriodicAcoustic.Class63

