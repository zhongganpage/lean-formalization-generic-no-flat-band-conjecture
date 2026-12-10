import PeriodicAcoustic.Class63LiftFiniteEntries

/-! Exact copy rotation of the Class 63 lift used by the archived
Class 65 inertia comparison. The real Hadamard factors multiply to 1/2. -/

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65

open Class63 Class59

def hadamardSign (i j : Bool) : ℚ := if i && j then -1 else 1

def hadamardEntry (A : LiftRow → LiftRow → GaussianRat) (i j : LiftRow) : GaussianRat :=
  QuadraticAlgebra.C (1/2 : ℚ) *
    ∑ a : Bool, ∑ b : Bool, QuadraticAlgebra.C (hadamardSign i.1 a * hadamardSign b j.1) *
      A (a,i.2) (b,j.2)

theorem hadamardEntry_add (A B : LiftRow → LiftRow → GaussianRat) (i j : LiftRow) :
    hadamardEntry (fun a b => A a b+B a b) i j =
      hadamardEntry A i j+hadamardEntry B i j := by
  simp only [hadamardEntry,mul_add,Finset.sum_add_distrib]

def rotatedLiftPotential (q : TransverseIndex) (i j : LiftRow) : GaussianRat :=
  hadamardEntry (liftedPotentialCoefficient q) i j

theorem rotatedLiftPotential_zero_outside (q : TransverseIndex) (i j : LiftRow)
    (hq : q ∉ liftFrequencyBox) : rotatedLiftPotential q i j = 0 := by
  simp only [rotatedLiftPotential,hadamardEntry,liftedPotentialCoefficient_zero_outside _ _ _ hq,
    mul_zero,Finset.sum_const_zero]

theorem rotatedLiftPotential_neg (q : TransverseIndex) (i j : LiftRow) :
    (rotatedLiftPotential (-q) j i).toComplex = conj (rotatedLiftPotential q i j).toComplex := by
  have hReal (r : ℚ) : conj (r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_ratCast,Complex.conj_ofReal]
  have hSign (a b : Bool) : hadamardSign a b = hadamardSign b a := by
    cases a <;> cases b <;> rfl
  simp only [rotatedLiftPotential,hadamardEntry,map_mul,map_sum,GaussianRat.toComplex_real,
    liftedPotentialCoefficient_neg,hReal]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hSign j.1 b,hSign a i.1,mul_comm (hadamardSign b j.1)]

/-- The two copies have opposite free signs in the rotated lift. -/
def rotatedLiftFreeSign (i : LiftRow) : ℚ := if i.1 then 1 else -1

def rotatedLiftFourierEntry (r : WindowRow) (e : ℚ)
    (I J : LiftRow × TransverseIndex) : GaussianRat :=
  hadamardEntry (fun i j => liftedFourierEntry r e (i,I.2) (j,J.2)) I.1 J.1

theorem rotatedLiftFourierEntry_eq (r : WindowRow) (e : ℚ)
    (I J : LiftRow × TransverseIndex) :
    rotatedLiftFourierEntry r e I J =
      rotatedLiftPotential (I.2-J.2) I.1 J.1 +
      if I = J then QuadraticAlgebra.C
        (rotatedLiftFreeSign I.1*(transverseEnergyQ r I.2-e)) else 0 := by
  rcases I with ⟨⟨a,i⟩,m⟩
  rcases J with ⟨⟨b,j⟩,n⟩
  unfold rotatedLiftFourierEntry
  simp only [liftedFourierEntry,hadamardEntry_add,rotatedLiftPotential]
  congr 1
  by_cases hm : m = n
  · subst n
    by_cases hi : i = j
    · subst j
      have hTwo : (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) ((2 : ℚ)⁻¹)*2 = 1 := by decide +kernel
      cases a <;> cases b <;>
        simp [hadamardEntry,hadamardSign,rotatedLiftFreeSign]
      all_goals
        first
        | linear_combination ((algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) e-
            (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) (transverseEnergyQ r m))*hTwo
        | linear_combination ((algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) (transverseEnergyQ r m)-
            (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) e)*hTwo
    · cases a <;> cases b <;>
        simp [hadamardEntry,hadamardSign,hi]
  · simp [hadamardEntry,hm]

end PeriodicAcoustic.Class65
