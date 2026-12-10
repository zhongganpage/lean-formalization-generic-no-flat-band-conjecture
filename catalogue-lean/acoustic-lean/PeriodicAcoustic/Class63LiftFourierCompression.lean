import PeriodicAcoustic.Class63LiftPotentialNorm

/-! Entries of the lifted potential and full free-plus-potential operator
on individual Fourier modes. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class59

def liftFourierBasisVector (j : LiftRow) (n : TransverseIndex) : LiftTransverseRows :=
  WithLp.toLp 2 (fun i => if i = j then lp.single 2 n (1:ℂ) else 0)

theorem liftFourierBasisVector_apply (j i : LiftRow) (n m : TransverseIndex) :
    liftFourierBasisVector j n i m = if i = j ∧ m = n then 1 else 0 := by
  change (if i = j then lp.single (E := fun _ : TransverseIndex => ℂ) 2 n 1 else 0) m = _
  by_cases hi : i = j <;> by_cases hm : m = n <;> simp [hi,hm]

theorem liftPotentialOperator_matrixEntry (i j : LiftRow) (m n : TransverseIndex) :
    liftPotentialOperator (liftFourierBasisVector j n) i m =
      (liftedPotentialCoefficient (m-n) i j).toComplex := by
  have hq (q : TransverseIndex) : m-q = n ↔ q = m-n := by
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  simp only [liftPotentialOperator_apply,liftFourierBasisVector_apply,hq,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single j]
  · by_cases hm : m-n ∈ liftFrequencyBox
    · simp [hm,Finset.sum_ite_eq']
    · simp [hm,Finset.sum_ite_eq',liftedPotentialCoefficient_zero_outside _ _ _ hm]
  · intro k _ hk
    simp [hk]
  · simp

theorem liftedFourierEntry_eq_matrixEntry (r : WindowRow) (e : ℚ)
    (I J : LiftRow × TransverseIndex) :
    (liftedFourierEntry r e I J).toComplex = liftPotentialOperator (liftFourierBasisVector J.1 J.2) I.1 I.2+
      (((e : ℝ)-transverseEnergy r I.2 : ℝ) : ℂ)*
        liftFourierBasisVector J.1 J.2 (!I.1.1,I.1.2) I.2 := by
  rw [liftedFourierEntry,map_add,liftPotentialOperator_matrixEntry,liftFourierBasisVector_apply]
  congr 1
  have h : ((!I.1.1,I.1.2) = J.1 ∧ I.2 = J.2) ↔
      (I.2 = J.2 ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1) := by
    rcases I with ⟨⟨a,i⟩,m⟩
    rcases J with ⟨⟨b,j⟩,n⟩
    cases a <;> cases b <;> simp [and_comm]
  by_cases he : I.2 = J.2 ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1
  · rw [ite_eq_left he,ite_eq_left (h.mpr he),mul_one,GaussianRat.toComplex_real,← transverseEnergyQ_cast]
    push_cast
    rfl
  · have he' : ¬ ((!I.1.1,I.1.2) = J.1 ∧ I.2 = J.2) := mt h.mp he
    rw [ite_eq_right he,ite_eq_right he',map_zero,mul_zero]

end PeriodicAcoustic.Class63
