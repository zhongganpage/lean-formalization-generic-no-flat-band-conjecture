import PeriodicAcoustic.Class59RectangleTrialAction

/-! The actual sine-path Fourier vector gives a negative direction in
the retained signed matrix on the low-energy rectangle component. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class59

private theorem sum_rectangleLabels {X : Type*} [AddCommMonoid X] (f : TransverseMode → X) :
    (∑ m ∈ rectangleLabels, f m) =
      ∑ a ∈ Finset.Icc (-8 : ℤ) 8, (f (rectangleMode a 0)+f (rectangleMode a 1)) := by
  unfold rectangleLabels
  rw [Finset.sum_image]
  · calc
      _ = ∑ a ∈ Finset.Icc (-8 : ℤ) 8, ∑ b ∈ ({0,1} : Finset ℤ), f (rectangleMode a b) :=
        Finset.sum_product _ _ (fun p => f (rectangleMode p.1 p.2))
      _ = _ := Finset.sum_congr rfl (fun a _ => by simp [Finset.sum_insert])
  · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ h
    apply Prod.ext
    · simpa [rectangleMode] using congrFun h 0
    · simpa [rectangleMode] using congrFun h 1

private theorem rectangleCell_pairing (c : ℤ → ℝ)
    (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0) (a : ℤ) :
    ⟪rectangleTrial c hc (rectangleMode a 0),
        retainedFourierOperator (rectangleTrial c hc) (rectangleMode a 0)⟫_ℂ +
      ⟪rectangleTrial c hc (rectangleMode a 1),
        retainedFourierOperator (rectangleTrial c hc) (rectangleMode a 1)⟫_ℂ =
      (((353/100 : ℝ)*c a^2-(9/5)*(c a)*(c (a-1)+c (a+1)) : ℝ) : ℂ) := by
  have h₀ := retainedFourierOperator_rectangleTrial_at c hc a false
  have h₁ := retainedFourierOperator_rectangleTrial_at c hc a true
  change retainedFourierOperator (rectangleTrial c hc) (rectangleMode a 0) rectangleCenterRow = _ at h₀
  change retainedFourierOperator (rectangleTrial c hc) (rectangleMode a 1) rectangleOuterRow = _ at h₁
  simp only [rectangleTrial_apply,rectangleTrialValue_at,ite_true,one_ne_zero,ite_false,
    EuclideanSpace.inner_single_left]
  rw [h₀,h₁]
  simp only [Bool.false_eq_true,ite_false,ite_true,Complex.conj_ofReal,map_neg]
  push_cast
  ring

theorem rectangleTrial_pairing_eq (c : ℤ → ℝ) (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0) :
    (⟪rectangleTrial c hc,retainedFourierOperator (rectangleTrial c hc)⟫_ℂ).re =
      ∑ a ∈ Finset.Icc (-8 : ℤ) 8,
        ((353/100 : ℝ)*c a^2-(9/5)*(c a)*(c (a-1)+c (a+1))) := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := rectangleLabels) (fun m hm => by
    rw [rectangleTrial_zero_outside _ _ _ hm,inner_zero_left]),sum_rectangleLabels]
  simp only [Complex.re_sum,rectangleCell_pairing,Complex.ofReal_re]

/-- The sine vector may be scaled to unit transverse mass; the unscaled
quotient has the exact stated negative multiple of its horizontal mass. -/
def sineRectangleTrial : TransverseBlockL2 (EuclideanSpace ℂ RetainedRow) :=
  rectangleTrial sinePathCoefficient (fun _ h => sinePathCoefficient_zero_outside h)

theorem sineRectangleTrial_pairing_eq :
    (⟪sineRectangleTrial,retainedFourierOperator sineRectangleTrial⟫_ℂ).re =
      (-(7/100 : ℝ)+(18/5)*(1-Real.cos (Real.pi/18))) *
        ∑ a ∈ Finset.Icc (-8 : ℤ) 8, sinePathCoefficient a^2 := by
  unfold sineRectangleTrial
  rw [rectangleTrial_pairing_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sinePathCoefficient_recurrence (Finset.mem_Icc.mp ha)]
  ring

theorem sineRectangleTrial_pairing_neg :
    (⟪sineRectangleTrial,retainedFourierOperator sineRectangleTrial⟫_ℂ).re < 0 := by
  have hMass : 0 < ∑ a ∈ Finset.Icc (-8 : ℤ) 8, sinePathCoefficient a^2 := by
    have h := Finset.single_le_sum (f := fun a : ℤ => sinePathCoefficient a^2)
      (fun i _ => sq_nonneg (sinePathCoefficient i)) (show (0:ℤ) ∈ Finset.Icc (-8:ℤ) 8 by norm_num)
    rw [sinePathCoefficient_zero] at h
    nlinarith only [h]
  rw [sineRectangleTrial_pairing_eq]
  exact mul_neg_of_neg_of_pos rectangleTrialQuotient_neg hMass

theorem sineRectangleTrial_supported_component (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) (hβ : ∀ j, β j ∈ Set.Icc (0 : ℝ) 1)
    (m : TransverseMode)
    (hm : ¬ highResonantComponent β e (rectangleMode (-8) 0) m) :
    sineRectangleTrial m = 0 := by
  apply rectangleTrial_zero_outside
  intro hRect
  have h := (mem_rectangleLabels m).mp hRect
  have hMode : rectangleMode (m 0) (m 1) = m := by
    funext j
    fin_cases j <;> rfl
  apply hm
  rw [← hMode]
  exact rectangle_highResonantComponent β e he hβ _ _ ⟨h.1,h.2.1⟩ h.2.2

/-- The literal component restriction is not positive on the source's
low-energy rectangle. This is an obstruction to this signed positivity
test, within the normalized fundamental phase cell. -/
theorem exists_negative_rectangleComponent (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) (hβ : ∀ j, β j ∈ Set.Icc (0 : ℝ) 1) :
    let P := highResonantComponent β e (rectangleMode (-8) 0)
    ∃ u : TransverseBlockL2 (EuclideanSpace ℂ RetainedRow),
      (∀ m, ¬ P m → u m = 0) ∧
        (⟪u,transverseBlockRestriction P
          (retainedFourierOperator (transverseBlockRestriction P u))⟫_ℂ).re < 0 := by
  let P := highResonantComponent β e (rectangleMode (-8) 0)
  have hSupp := sineRectangleTrial_supported_component β e he hβ
  refine ⟨sineRectangleTrial,hSupp,?_⟩
  have hMask : transverseBlockRestriction P sineRectangleTrial = sineRectangleTrial := by
    apply lp.ext
    funext m
    by_cases hm : P m
    · exact transverseBlockRestriction_of_mem _ _ hm
    · rw [transverseBlockRestriction_of_not_mem _ _ hm,hSupp m hm]
  rw [hMask]
  have hPair : ⟪sineRectangleTrial,transverseBlockRestriction P (retainedFourierOperator sineRectangleTrial)⟫_ℂ =
      ⟪sineRectangleTrial,retainedFourierOperator sineRectangleTrial⟫_ℂ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro m
    by_cases hm : P m
    · rw [transverseBlockRestriction_of_mem _ _ hm]
    · rw [hSupp m hm,inner_zero_left,inner_zero_left]
  rw [hPair]
  exact sineRectangleTrial_pairing_neg

end PeriodicAcoustic.Class59
