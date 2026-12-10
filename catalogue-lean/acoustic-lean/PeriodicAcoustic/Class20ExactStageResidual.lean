import PeriodicAcoustic.Class20ExponentialSimilarityResidual

/-! The exact exponential similarity and Neumann right inverse satisfy
the physical-vector transfer identity used in the stage recurrence. -/

noncomputable section

namespace PeriodicAcoustic.Class20

def stageRightInverse {A : Type*} [NormedRing A] (T : A) : A := ∑' j : ℕ, (-T)^j

theorem one_add_mul_stageRightInverse
    {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]
    (T : A) (hT : ‖T‖ < 1) :
    (1+T)*stageRightInverse T = 1 := by
  let e (j : ℕ) := (-T)^j
  have hS : Summable e := by
    apply Summable.of_norm
    refine (summable_geometric_of_lt_one (norm_nonneg T) hT).of_nonneg_of_le (fun j => norm_nonneg _) ?_
    intro j
    simpa only [e,norm_neg] using norm_pow_le (-T) j
  have he : ∑' j : ℕ, e (j+1) = -T*stageRightInverse T := by
    simpa only [e,pow_succ',stageRightInverse] using hS.tsum_mul_left (-T)
  have hRec : stageRightInverse T = 1+(-T)*stageRightInverse T := by
    change (∑' j, e j) = _
    rw [hS.tsum_eq_zero_add,he]
    simp only [e,pow_zero]
  rw [neg_mul] at hRec
  rw [add_mul,one_mul]
  exact eq_sub_iff_add_eq.mp (by simpa only [sub_eq_add_neg] using hRec)

theorem stageRightInverse_mul_one_add
    {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]
    (T : A) (hT : ‖T‖ < 1) :
    stageRightInverse T*(1+T) = 1 := by
  let e (j : ℕ) := (-T)^j
  have hS : Summable e := by
    apply Summable.of_norm
    refine (summable_geometric_of_lt_one (norm_nonneg T) hT).of_nonneg_of_le (fun j => norm_nonneg _) ?_
    intro j
    simpa only [e,norm_neg] using norm_pow_le (-T) j
  have he : ∑' j : ℕ, e (j+1) = stageRightInverse T*(-T) := by
    simpa only [e,pow_succ,stageRightInverse] using hS.tsum_mul_right (-T)
  have hRec : stageRightInverse T = 1+stageRightInverse T*(-T) := by
    change (∑' j, e j) = _
    rw [hS.tsum_eq_zero_add,he]
    simp only [e,pow_zero]
  rw [mul_neg] at hRec
  rw [mul_add,mul_one]
  exact eq_sub_iff_add_eq.mp (by simpa only [sub_eq_add_neg] using hRec)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

def exactNormalFormStage (A S T : H →L[ℂ] H) (h : ℝ) : H →L[ℂ] H :=
  let X : H →L[ℂ] H := (h : ℂ)⁻¹ • S
  NormedSpace.exp (-X)*A*NormedSpace.exp X*stageRightInverse T

theorem exactNormalFormStage_apply_transform
    (A S T : H →L[ℂ] H) (h : ℝ) (hT : ‖T‖ < 1) (v : H) :
    let E : H →L[ℂ] H := NormedSpace.exp (-((h : ℂ)⁻¹ • S))
    exactNormalFormStage A S T h ((1+T) (E v)) = E (A v) := by
  intro E
  let X : H →L[ℂ] H := (h : ℂ)⁻¹ • S
  let F : H →L[ℂ] H := NormedSpace.exp X
  have hInv : F*E = 1 := by
    let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
    change NormedSpace.exp X*NormedSpace.exp (-X) = 1
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right,add_neg_cancel,NormedSpace.exp_zero]
  have hJ : stageRightInverse T*(1+T) = 1 := stageRightInverse_mul_one_add T hT
  have he : exactNormalFormStage A S T h*(1+T)*E = E*A := by
    change (E*A*F*stageRightInverse T)*(1+T)*E = E*A
    rw [mul_assoc (E*A*F),hJ,mul_one,mul_assoc (E*A),hInv,mul_one]
  have hApply := DFunLike.congr_fun he v
  simpa only [mul_apply_eq_comp,ContinuousLinearMap.comp_apply] using hApply

theorem relativeResidual_le_of_exactNormalFormApproximation
    (A A' S T : H →L[ℂ] H) (h ε : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hT : ‖T‖ ≤ 1/2) (hApprox : ‖A'-exactNormalFormStage A S T h‖ ≤ ε)
    (v : H) (hv : v ≠ 0) :
    let E : H →L[ℂ] H := NormedSpace.exp (-((h : ℂ)⁻¹ • S))
    let v' := (1+T) (E v)
    v' ≠ 0 ∧ ‖A' v'‖/‖v'‖ ≤ Real.exp ((2*(‖S‖+‖T‖))/h)*(‖A v‖/‖v‖)+ε := by
  apply relativeResidual_le_of_exponential_similarity A A' S T _ h ε hh hh₁ hT hApprox v hv
  intro E
  have he := exactNormalFormStage_apply_transform A S T h (hT.trans_lt (by norm_num)) v
  change exactNormalFormStage A S T h ((1+T) (E v)) = E (A v) at he
  rw [← he,sub_apply]
  abel

end PeriodicAcoustic.Class20
