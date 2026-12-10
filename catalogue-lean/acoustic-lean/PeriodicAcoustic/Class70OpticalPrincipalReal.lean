import PeriodicAcoustic.Class70OpticalPrincipalFourier
import PeriodicAcoustic.Class70IndependentOpticalPerturbation
import PeriodicAcoustic.Class70GaugeRealRestriction

/-! The analytic perturbation agrees with the actual normalized
perturbation at every real torus point. -/

noncomputable section

open UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class70

theorem complexAngularLift_agrees_real
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j)) (x : Phase) :
    complexAngularLift (fun j => (E j).inverse) (complexPhasePoint x) =
      complexPhasePoint (displacementLift D.inverse x) := by
  rw [D.inverse_lift]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (E j).inverse_real (x j.succ)

theorem independentOpticalPrincipalError_agrees_real
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j (t : ℝ), A j t = (J j t : ℂ))
    (α : (Fin 3 → ℂ) → ℂ) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (αreal : Cell → ℝ) (Rreal : Field)
    (hα : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hR : ∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ))
    (x : Phase) (i j : Fin 3) :
    independentOpticalPrincipalError α R A (fun j => (E j).inverse) (complexPhasePoint x) i j =
      (normalizedAngularPrincipalError D αreal Rreal (torusProjection x) i j : ℂ) := by
  let y := displacementLift D.inverse x
  let q : Fin 3 → ℝ := Fin.cases 1 (fun j => J j (y j.succ))
  have hP : Matrix.of (displacementMatrix D.forward (torusProjection y)) = Matrix.diagonal q :=
    D.matrix_lift y
  have hJ (k : Fin 3) :
      complexAngularJacobianEntries A (fun j => (E j).inverse) (complexPhasePoint x) k =
        (q k : ℂ) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [complexAngularJacobianEntries,q,Fin.cases_zero,Complex.ofReal_one]
    · change A l ((E l).inverse (x l.succ : ℂ)) = (J l (y l.succ) : ℂ)
      rw [(E l).inverse_real,hA]
      have hy : y l.succ = (C l).map.symm (x l.succ) := by
        simp only [y,D.inverse_lift,angularCoordinateLift,Fin.cases_succ]
      rw [hy]
  have hyC : torusProjection y = displacementMap D.inverse (torusProjection x) :=
    displacementLift_descends D.inverse x
  unfold independentOpticalPrincipalError normalizedAngularPrincipalError
  rw [complexAngularLift_agrees_real D E x,hJ i,hJ j,hR,hα,← hyC,hP,
    Matrix.diagonal_transpose,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul]
  push_cast
  rw [div_eq_mul_inv,mul_comm _ ((αreal (torusProjection y) : ℂ)⁻¹)]
  rfl

end PeriodicAcoustic.Class70

