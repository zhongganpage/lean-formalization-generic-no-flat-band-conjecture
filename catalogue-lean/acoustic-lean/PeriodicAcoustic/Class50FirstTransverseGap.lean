import PeriodicAcoustic.Class49TransverseForm

/-! The retained odd-sector potential gives the Class 50 first-transverse
gap. The two material shifts have the same first-transverse component,
so one positive Fourier weight handles both shifts on the full cell. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- The potential retained in the odd block of Class 50. -/
def oddRetainedPotential (x : Cell) : ℝ :=
  (403/220)*(1-cosine (g 0 1 0) x)+(1/5)*(1-cosine (g 0 1 1) x)

private def firstTransverseWeight (m : ℤ) : ℝ :=
  if m = -1 ∨ m = 0 then 1 else 1/7

private theorem weight_bounds (m : ℤ) :
    (1/7 : ℝ) ≤ firstTransverseWeight m ∧ firstTransverseWeight m ≤ 1 := by
  unfold firstTransverseWeight
  split <;> norm_num

private theorem weight_pos (m : ℤ) : 0 < firstTransverseWeight m :=
  (by norm_num : (0 : ℝ) < 1/7).trans_le (weight_bounds m).1

private def firstTransverseCost (m : ℤ) : ℝ :=
  firstTransverseWeight (m-1)/firstTransverseWeight m+
    firstTransverseWeight (m+1)/firstTransverseWeight m

private theorem outside_cost (m : ℤ) (hm : ¬ (m = -1 ∨ m = 0)) :
    firstTransverseCost m ≤ 8 := by
  by_cases hl : m-1 = -1 ∨ m-1 = 0 <;> by_cases hr : m+1 = -1 ∨ m+1 = 0
  · omega
  · simp only [firstTransverseCost,firstTransverseWeight,ite_eq_right hm,ite_eq_left hl,ite_eq_right hr]
    norm_num
  · simp only [firstTransverseCost,firstTransverseWeight,ite_eq_right hm,ite_eq_right hl,ite_eq_left hr]
    norm_num
  · simp only [firstTransverseCost,firstTransverseWeight,ite_eq_right hm,ite_eq_right hl,ite_eq_right hr]
    norm_num

private theorem row_lower (m : ℤ) :
    (2881/1540 : ℝ) ≤ (2*(m : ℝ)+1)^2+447/220-(447/440)*firstTransverseCost m := by
  by_cases hm : m = -1 ∨ m = 0
  · rcases hm with rfl|rfl <;> norm_num [firstTransverseCost,firstTransverseWeight]
  have hk : (9 : ℝ) ≤ (2*(m : ℝ)+1)^2 := by
    have hn : (9 : ℤ) ≤ (2*m+1)^2 := by
      rcases (show m ≤ -2 ∨ 1 ≤ m by omega) with h|h
      · nlinarith only [mul_nonneg (show 0 ≤ -(2*m+1)-3 by omega)
          (show 0 ≤ -(2*m+1)+3 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ (2*m+1)-3 by omega)
          (show 0 ≤ (2*m+1)+3 by omega)]
    exact_mod_cast hn
  linarith only [hk,outside_cost m hm]

private def endCost (f : CellL2) (r n : Index) : ℝ :=
  (firstTransverseWeight ((n+r) 1)/firstTransverseWeight (n 1))*‖mFourierCoeff f n‖^2

private theorem endCost_summable (f : CellL2) (r : Index) : Summable (endCost f r) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (div_nonneg (weight_pos _).le (weight_pos _).le) (sq_nonneg _))
    (fun n => ?_) ((Class49.Transverse.sq_sum f).summable.mul_left 7)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (div_le_iff₀ (weight_pos (n 1))).mpr
  linarith only [(weight_bounds ((n+r) 1)).2,(weight_bounds (n 1)).1]

private theorem edge_upper (f : CellL2) (r n : Index) :
    2*(conj (mFourierCoeff f n)*mFourierCoeff f (n-r)).re ≤
      endCost f (-r) n + endCost f r (n-r) := by
  have hp := weight_pos (n 1)
  have hq := weight_pos ((n-r) 1)
  have h := Complex.re_le_norm (conj (mFourierCoeff f n)*mFourierCoeff f (n-r))
  simp only [norm_mul,Complex.norm_conj] at h
  unfold endCost
  simp only [← sub_eq_add_neg,sub_add_cancel]
  field_simp [hp,hq]
  nlinarith only [sq_nonneg (firstTransverseWeight ((n-r) 1)*‖mFourierCoeff f n‖-
    firstTransverseWeight (n 1)*‖mFourierCoeff f (n-r)‖),
    mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)]

private theorem le_of_hasSum {v w : Index → ℝ} {V W : ℝ}
    (hv : HasSum v V) (hw : HasSum w W) (h : ∀ n, v n ≤ w n) : V ≤ W := by
  rw [← hv.tsum_eq,← hw.tsum_eq]
  exact hv.summable.tsum_le_tsum h hw.summable

private def rowCost (f : CellL2) (n : Index) : ℝ :=
  firstTransverseCost (n 1)*‖mFourierCoeff f n‖^2

private theorem rowCost_eq (f : CellL2) (r : Index) (hr : r 1 = 1) (n : Index) :
    rowCost f n = endCost f (-r) n + endCost f r n := by
  simp only [rowCost,firstTransverseCost,endCost,Pi.add_apply,Pi.neg_apply,hr,
    sub_eq_add_neg,add_mul]

private theorem rowCost_summable (f : CellL2) : Summable (rowCost f) := by
  exact ((endCost_summable f (-(g 0 1 0))).add (endCost_summable f (g 0 1 0))).congr
    (fun n => (rowCost_eq f (g 0 1 0) rfl n).symm)

private theorem summed_edge (f : CellL2) (r : Index) (hr : r 1 = 1) :
    2*(inner ℂ f (characterL2Mul r f)).re ≤ ∑' n, rowCost f n := by
  have hp := (endCost_summable f (-r)).hasSum
  have hq := (endCost_summable f r).hasSum
  have hq' : HasSum (fun n => endCost f r (n-r)) (∑' n, endCost f r n) := by
    simpa [sub_eq_add_neg,Function.comp_def] using ((Equiv.addRight (-r)).hasSum_iff.mpr hq)
  have hc : (∑' n, rowCost f n) = (∑' n, endCost f (-r) n)+(∑' n, endCost f r n) := by
    simp_rw [rowCost_eq f r hr]
    exact hp.summable.tsum_add hq.summable
  rw [hc]
  exact le_of_hasSum ((Class49.Transverse.cross_sum f r).mul_left 2) (hp.add hq')
    (edge_upper f r)

private theorem kinetic_sum (k : Phase) (hk : k 1 = Real.pi) (u : FormVector k) :
    HasSum (fun n => (2*(n 1 : ℝ)+1)^2*‖mFourierCoeff u.val n‖^2)
      ((1/Real.pi^2)*‖u.grad 1‖^2) := by
  apply ((Class49.Transverse.sq_sum (u.grad 1)).mul_left (1/Real.pi^2)).congr_fun
  intro n
  simp only [u.grad_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,momentum,hk]
  field_simp

private theorem retained_integral (f : CellL2) :
    (∫ x, oddRetainedPotential x*‖f x‖^2) =
      (447/220)*‖f‖^2-
        (403/220)*(inner ℂ f (characterL2Mul (g 0 1 0) f)).re-
        (1/5)*(inner ℂ f (characterL2Mul (g 0 1 1) f)).re := by
  have hI := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hC₁ := Class49.Transverse.cos_integrable (g 0 1 0) f
  have hC₂ := Class49.Transverse.cos_integrable (g 0 1 1) f
  have hmass := (mass_fourierCoeff f).symm.trans (mass_eq_norm f)
  calc
    _ = ∫ x, (447/220)*‖f x‖^2-(403/220)*(cosine (g 0 1 0) x*‖f x‖^2)-
        (1/5)*(cosine (g 0 1 1) x*‖f x‖^2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by unfold oddRetainedPotential; ring
    _ = _ := by
      have h₁ : Integrable (fun x : Cell =>
          (447/220)*‖f x‖^2-(403/220)*(cosine (g 0 1 0) x*‖f x‖^2)) :=
        (hI.const_mul _).sub (hC₁.const_mul _)
      rw [integral_sub h₁ (hC₂.const_mul _),
        integral_sub (hI.const_mul _) (hC₁.const_mul _),integral_const_mul,integral_const_mul,
        integral_const_mul,hmass,Class49.Transverse.char_inner,Class49.Transverse.char_inner]

/-- Uniform first-transverse gap with the literal retained potential.
Both other physical variables remain arbitrary in the input graph vector. -/
theorem firstTransverse_oddRetained_lower (k : Phase) (hk : k 1 = Real.pi) (u : FormVector k) :
    (2881/1540)*Real.pi^2*‖u.val‖^2 ≤
      ‖u.grad 1‖^2+Real.pi^2*(∫ x, oddRetainedPotential x*‖u.val x‖^2) := by
  let f := u.val
  have hkin := kinetic_sum k hk u
  have hmass := Class49.Transverse.sq_sum f
  have hcost := (rowCost_summable f).hasSum
  have hs := (hkin.add (hmass.mul_left (447/220 : ℝ))).sub (hcost.mul_left (447/440 : ℝ))
  have hrow := le_of_hasSum (hmass.mul_left (2881/1540 : ℝ)) hs (fun n => by
    have h := mul_le_mul_of_nonneg_right (row_lower (n 1))
      (sq_nonneg ‖mFourierCoeff f n‖)
    dsimp only [rowCost,f] at *
    nlinarith only [h])
  have h₁ := mul_le_mul_of_nonneg_left (summed_edge f (g 0 1 0) rfl)
    (by norm_num : (0 : ℝ) ≤ 403/440)
  have h₂ := mul_le_mul_of_nonneg_left (summed_edge f (g 0 1 1) rfl)
    (by norm_num : (0 : ℝ) ≤ 1/10)
  have h := show (2881/1540)*‖f‖^2 ≤ (1/Real.pi^2)*‖u.grad 1‖^2+
      (∫ x, oddRetainedPotential x*‖f x‖^2) by
    rw [retained_integral]
    linarith only [hrow,h₁,h₂]
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg Real.pi)
  field_simp [Real.pi_ne_zero] at hm
  nlinarith only [hm]

/-- The exact strict Class 50 threshold on each nonzero physical trial. -/
theorem firstTransverse_oddRetained_strict (k : Phase) (hk : k 1 = Real.pi) (u : FormVector k)
    (hu : u.val ≠ 0) :
    (187/100)*Real.pi^2*‖u.val‖^2 <
      ‖u.grad 1‖^2+Real.pi^2*(∫ x, oddRetainedPotential x*‖u.val x‖^2) := by
  refine lt_of_lt_of_le ?_ (firstTransverse_oddRetained_lower k hk u)
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (sq_pos_of_pos (norm_pos_iff.mpr hu))

end PeriodicAcoustic.Class50
