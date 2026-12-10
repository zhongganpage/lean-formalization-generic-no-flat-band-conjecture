import PeriodicAcoustic.Class65MiddleRotatedLift

/-! Unitary normalized Hadamard change on the two lift copies, at
each finite retained lattice label. -/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class65

def hadamardScale : ℂ := (Real.sqrt (1/2 : ℝ) : ℂ)

private theorem hadamardScale_sq : hadamardScale^2 = (1/2 : ℂ) := by
  rw [hadamardScale,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))]
  norm_num

def hadamardCopy : Matrix Bool Bool ℂ :=
  fun i j => hadamardScale*(hadamardSign i j : ℂ)

private theorem hadamardCopy_symm (i j : Bool) : conj (hadamardCopy j i) = hadamardCopy i j := by
  cases i <;> cases j <;>
    simp [hadamardCopy,hadamardScale,hadamardSign,Complex.conj_ofReal]

private theorem hadamardCopy_square : hadamardCopy*hadamardCopy = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,hadamardCopy,hadamardSign]
  all_goals linear_combination 2*hadamardScale_sq

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Copy rotation within each transverse and retained axial label. -/
def middleHadamard : Matrix (Bool × α) (Bool × α) ℂ :=
  fun i j => if i.2 = j.2 then hadamardCopy i.1 j.1 else 0

omit [Fintype α] in
theorem middleHadamard_isHermitian : (middleHadamard (α := α)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b
  · subst b
    simpa [middleHadamard] using hadamardCopy_symm i j
  · simp [middleHadamard,h,Ne.symm h]

private theorem middleHadamard_mul_apply (A : Matrix (Bool × α) (Bool × α) ℂ)
    (i j : Bool × α) :
    (middleHadamard (α := α)*A) i j = ∑ a : Bool, hadamardCopy i.1 a*A (a,i.2) j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [middleHadamard,ite_mul]

theorem middleHadamard_square : middleHadamard (α := α)*middleHadamard = 1 := by
  ext i j
  rw [middleHadamard_mul_apply]
  by_cases h : i.2 = j.2
  · have hEq : i = j ↔ i.1 = j.1 := ⟨fun he => congrArg Prod.fst he, fun he => Prod.ext he h⟩
    simp only [middleHadamard,h,ite_true,← Matrix.mul_apply,hadamardCopy_square,
      Matrix.one_apply,hEq]
  · have hNe : i ≠ j := fun he => h (congrArg Prod.snd he)
    simp [middleHadamard,h,hNe]

/-- The rotated finite matrix agrees entry by entry with the unnormalized
two-sign sum and its source factor 1/2. -/
theorem middleHadamard_congruence_entry
    (A : Matrix (Bool × α) (Bool × α) ℂ) (i j : Bool × α) :
    (middleHadamard (α := α)*A*middleHadamard (α := α)) i j =
      (1/2 : ℂ)*∑ a : Bool, ∑ b : Bool,
        (hadamardSign i.1 a*hadamardSign b j.1 : ℚ)*A (a,i.2) (b,j.2) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp_rw [middleHadamard_mul_apply]
  have hB (b : Bool) :
      (∑ x : α, (∑ a : Bool, hadamardCopy i.1 a * A (a,i.2) (b,x)) *
          middleHadamard (b,x) j) =
        (∑ a : Bool, hadamardCopy i.1 a * A (a,i.2) (b,j.2))*hadamardCopy b j.1 := by
    simp [middleHadamard,mul_ite]
  simp_rw [hB,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  push_cast
  simp only [hadamardCopy]
  linear_combination
    ((hadamardSign i.1 a : ℂ)*(hadamardSign b j.1 : ℂ)*A (a,i.2) (b,j.2))*hadamardScale_sq

end PeriodicAcoustic.Class65
