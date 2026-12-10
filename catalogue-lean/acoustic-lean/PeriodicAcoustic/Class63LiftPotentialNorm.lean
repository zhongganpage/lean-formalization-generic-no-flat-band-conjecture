import PeriodicAcoustic.Class63LiftFiniteEntries
import PeriodicAcoustic.Class59FourierBlockShift
import PeriodicAcoustic.Class56BlockRowNorm

/-! The exact Hermitian lift potential as a bounded operator on eight
transverse Fourier rows, with the source's uniform norm bound. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

private theorem liftFrequencyBox_neg {q : TransverseIndex} (hq : q ∈ liftFrequencyBox) :
    -q ∈ liftFrequencyBox := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  rw [Finset.mem_range] at ha hb
  apply Finset.mem_image.mpr
  refine ⟨(8-a,4-b),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩,?_⟩
  funext d
  fin_cases d <;> simp <;> omega

private theorem liftCoefficientAbs_neg (q : TransverseIndex) (i j : LiftRow) :
    gaussianCoefficientAbsBound (liftedPotentialCoefficient (-q) i j) =
      gaussianCoefficientAbsBound (liftedPotentialCoefficient q j i) := by
  have h (z : GaussianRat) : (gaussianCoefficientAbsBound z : ℝ) =
      |z.toComplex.re|+|z.toComplex.im| := by
    simp [gaussianCoefficientAbsBound,GaussianRat.toComplex_eq]
  have he : (gaussianCoefficientAbsBound (liftedPotentialCoefficient (-q) i j) : ℝ) =
      (gaussianCoefficientAbsBound (liftedPotentialCoefficient q j i) : ℝ) := by
    rw [h,h,liftedPotentialCoefficient_neg,Complex.conj_re,Complex.conj_im,abs_neg]
  exact_mod_cast he

private def liftEntryCap (i j : LiftRow) : ℚ :=
  ∑ q ∈ liftFrequencyBox, gaussianCoefficientAbsBound (liftedPotentialCoefficient q i j)

private theorem liftEntryCap_symm (i j : LiftRow) : liftEntryCap i j = liftEntryCap j i := by
  unfold liftEntryCap
  refine Finset.sum_bij (fun q _ => -q) (fun _ hq => liftFrequencyBox_neg hq)
    (fun _ _ _ _ h => neg_injective h) ?_ (fun q _ => ?_)
  · intro q hq
    exact ⟨-q,liftFrequencyBox_neg hq,neg_neg q⟩
  · exact (liftCoefficientAbs_neg q j i).symm

private theorem liftedPotentialRowCap_le (i : LiftRow) : liftedPotentialRowCap i ≤ 1491/100 := by
  rcases i with ⟨s,i⟩
  cases s <;> fin_cases i <;> decide +kernel

abbrev LiftTransverseRows := PiLp 2 (fun _ : LiftRow => TransverseBlockL2 ℂ)

private def unitTransverseShift (q : TransverseIndex) : TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift q (fun _ => 1) 1 (fun _ => ContinuousLinearMap.norm_id_le)

private theorem unitTransverseShift_norm_le (q : TransverseIndex) : ‖unitTransverseShift q‖ ≤ 1 :=
  transverseBlockShift_opNorm_le _ _ _ _

def liftPotentialEntryOperator (i j : LiftRow) : TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  ∑ q ∈ liftFrequencyBox, (liftedPotentialCoefficient q i j).toComplex • unitTransverseShift q

private theorem liftPotentialEntryOperator_norm (i j : LiftRow) :
    ‖liftPotentialEntryOperator i j‖ ≤ (liftEntryCap i j : ℝ) := by
  rw [liftPotentialEntryOperator,liftEntryCap,Rat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q _
  rw [norm_smul]
  calc
    _ ≤ ‖(liftedPotentialCoefficient q i j).toComplex‖*1 :=
      mul_le_mul_of_nonneg_left (unitTransverseShift_norm_le q) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact gaussianCoefficient_norm_le_absBound _

/-- The bounded potential of the eight-row lift in transverse Fourier coordinates. -/
def liftPotentialOperator : LiftTransverseRows →L[ℂ] LiftTransverseRows :=
  blockRowOperator liftPotentialEntryOperator

theorem liftPotentialOperator_apply (u : LiftTransverseRows) (i : LiftRow) (m : TransverseIndex) :
    liftPotentialOperator u i m =
      ∑ j : LiftRow, ∑ q ∈ liftFrequencyBox, (liftedPotentialCoefficient q i j).toComplex*u j (m-q) := by
  simp only [liftPotentialOperator,blockRowOperator_apply,liftPotentialEntryOperator,sum_apply,
    lp.coeFn_sum,Finset.sum_apply,smul_apply,lp.coeFn_smul,Pi.smul_apply,unitTransverseShift,
    transverseBlockShift_apply,one_apply_eq_self,smul_eq_mul]

theorem liftPotentialOperator_norm_le : ‖liftPotentialOperator‖ ≤ (1491/100 : ℝ) := by
  unfold liftPotentialOperator
  apply norm_blockRowOperator_le _ (fun i j => (liftEntryCap i j : ℝ)) (by norm_num)
    liftPotentialEntryOperator_norm
  · intro i
    have h : liftedPotentialRowMass i ≤ (1491/100 : ℚ) :=
      (liftedPotentialRowMass_le_cap i).trans (liftedPotentialRowCap_le i)
    have hr : (liftedPotentialRowMass i : ℝ) ≤ ((1491/100 : ℚ) : ℝ) := by exact_mod_cast h
    simpa only [liftedPotentialRowMass,liftEntryCap,Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using hr
  · intro j
    have h : liftedPotentialRowMass j ≤ (1491/100 : ℚ) :=
      (liftedPotentialRowMass_le_cap j).trans (liftedPotentialRowCap_le j)
    have hr : (liftedPotentialRowMass j : ℝ) ≤ ((1491/100 : ℚ) : ℝ) := by exact_mod_cast h
    simp_rw [liftEntryCap_symm _ j]
    simpa only [liftedPotentialRowMass,liftEntryCap,Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using hr

theorem liftPotentialOperator_norm_lt_fifteen : ‖liftPotentialOperator‖ < (15 : ℝ) := by
  exact liftPotentialOperator_norm_le.trans_lt (by norm_num)

end PeriodicAcoustic.Class63
