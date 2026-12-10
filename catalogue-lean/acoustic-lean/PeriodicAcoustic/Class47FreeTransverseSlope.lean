import PeriodicAcoustic.Class47StationarySimpleOmission

/-! The free transverse crossing has a nonzero directional derivative
in its Fourier momentum direction at every positive crossing energy. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class47

noncomputable section

def freeTransverseMomentum (m : Fin 2 → ℤ) (b : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  2*Real.pi*(m i : ℝ)+b i

def freeTransverseEnergy (C : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℤ) (b : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * (freeTransverseMomentum m b i * freeTransverseMomentum m b j)

theorem freeTransverseEnergy_along_momentum
    (C : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℤ) (b : Fin 2 → ℝ) (t : ℝ) :
    freeTransverseEnergy C m (b+t • freeTransverseMomentum m b) =
      (1+t)^2 * freeTransverseEnergy C m b := by
  have h (i : Fin 2) :
      freeTransverseMomentum m (b+t • freeTransverseMomentum m b) i =
        (1+t)*freeTransverseMomentum m b i := by
    simp [freeTransverseMomentum,smul_eq_mul]
    ring
  unfold freeTransverseEnergy
  simp only [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- In the constant transverse tensor case the free eigenvalue derivative
in the momentum direction is exactly twice the crossing energy. -/
theorem hasDerivAt_freeTransverseEnergy_along_momentum
    (C : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℤ) (b : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => freeTransverseEnergy C m (b+t • freeTransverseMomentum m b))
      (2*freeTransverseEnergy C m b) 0 := by
  rw [funext (freeTransverseEnergy_along_momentum C m b)]
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).pow 2).mul_const
    (freeTransverseEnergy C m b)
  simpa using h

theorem exists_freeTransverseEnergy_nonzero_derivative
    (C : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℤ) (b : Fin 2 → ℝ)
    (hPositive : 0 < freeTransverseEnergy C m b) :
    ∃ (direction : Fin 2 → ℝ) (speed : ℝ), speed ≠ 0 ∧
      HasDerivAt (fun t : ℝ => freeTransverseEnergy C m (b+t • direction)) speed 0 :=
  ⟨freeTransverseMomentum m b,2*freeTransverseEnergy C m b,
    ne_of_gt (mul_pos (by norm_num) hPositive),hasDerivAt_freeTransverseEnergy_along_momentum C m b⟩

end

end PeriodicAcoustic.Class47
