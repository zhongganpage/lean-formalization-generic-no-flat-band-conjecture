import PeriodicAcoustic.Class70IndependentOpticalChart
import PeriodicAcoustic.CoordinateScalarConductivity

/-! The actual independent-profile conductivity carried by the two
angular Liouville charts, with its transformed mass and principal tensor. -/

noncomputable section

open Function UnitAddTorus
open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Class70

def independentProfileField (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ)
    (N : ℕ) : Field :=
  fun x => Matrix.diagonal (fun i : Fin 3 => Fin.cases (α x)
    (fun j => α x*b j (N • x 0)*u j (x j.succ)) i)

def independentOpticalLength (u : Fin 2 → UnitAddCircle → ℝ) (j : Fin 2) : ℝ :=
  opticalLength (fun z : ℝ => u j z) (fun _ => 1)

def independentOpticalJacobian (u : Fin 2 → UnitAddCircle → ℝ) (j : Fin 2) : ℝ → ℝ :=
  opticalJacobian (fun z : ℝ => u j z) (fun _ => 1)

theorem independentOpticalJacobian_pos (u : Fin 2 → UnitAddCircle → ℝ)
    (hu : ∀ j, Continuous (fun z : ℝ => u j z)) (hPos : ∀ j z, 0 < u j z)
    (j : Fin 2) (z : ℝ) : 0 < independentOpticalJacobian u j z :=
  opticalJacobian_pos _ _ (hu j) continuous_const (fun z => hPos j z) (fun _ => zero_lt_one) z

theorem independentOpticalJacobian_balance (u : Fin 2 → UnitAddCircle → ℝ)
    (hPos : ∀ j z, 0 < u j z) (j : Fin 2) (z : ℝ) :
    u j z * independentOpticalJacobian u j z ^ 2 = 1 / independentOpticalLength u j ^ 2 :=
  opticalJacobian_balance (fun t : ℝ => u j t) (fun _ => 1) z (hPos j z) zero_lt_one

def independentOpticalChart (u : Fin 2 → UnitAddCircle → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (fun z : ℝ => u j z)) (hPos : ∀ j z, 0 < u j z)
    (j : Fin 2) : AxialOpticalChart (independentOpticalJacobian u j) :=
  axialOpticalChart _ _ (hu j) contDiff_const (fun z => hPos j z) (fun _ => zero_lt_one)
    (fun z => by
      rw [AddCircle.coe_add,AddCircle.coe_period,add_zero])
    (fun _ => rfl)

def independentOpticalReference (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ) : Field :=
  fun x => Matrix.diagonal (fun i : Fin 3 => Fin.cases 1
    (fun j => b j (N • x 0) / independentOpticalLength u j ^ 2) i)

namespace AngularOpticalDisplacement

variable {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
variable (D : AngularOpticalDisplacement C)

def pushedField (A : Field) : Field :=
  fun x =>
    let y := displacementMap D.inverse x
    let P := Matrix.of (displacementMatrix D.forward y)
    displacementJacobian D.inverse x • (P*Matrix.of (A y)*Pᵀ)

theorem pushedField_present_iff_weighted (A : Field) :
    ∃ hρ : BoundedPotential (displacementJacobian D.inverse), ∀ E k,
      Present A k E ↔ PresentWithPotential (D.pushedField A)
        (-(E : ℂ) • potentialOperator (displacementJacobian D.inverse) hρ) k 0 := by
  apply smooth_displacement_present_iff_weighted D.forward D.inverse
    D.smooth_forward D.smooth_inverse D.left D.right A (D.pushedField A)
  intro x i j
  have hJac := inverse_displacement_jacobian D.smooth_forward D.smooth_inverse D.left x
  simp only [pushedField,D.map_left x,Matrix.smul_apply,smul_eq_mul,← mul_assoc,hJac,one_mul,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

end AngularOpticalDisplacement

theorem independentProfile_pushed_angularPrincipal
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hPos : ∀ j z, 0 < u j z)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C) (x : Cell) :
    D.pushedField (independentProfileField α b u N) x =
      (α (displacementMap D.inverse x)*displacementJacobian D.inverse x) •
        independentOpticalReference b u N x := by
  let y := displacementMap D.inverse x
  obtain ⟨z,hz⟩ := torusProjection_quotient.surjective y
  have hP := D.matrix_lift z
  rw [hz] at hP
  have hAx : y 0 = x 0 := D.map_inverse_axial x
  have hu (j : Fin 2) : u j (y j.succ) = u j (z j.succ : ℝ) := by
    rw [← hz]
    rfl
  let q (i : Fin 3) : ℝ := Fin.cases 1 (fun j => independentOpticalJacobian u j (z j.succ)) i
  let a (i : Fin 3) : ℝ := Fin.cases (α y) (fun j => α y*b j (N • y 0)*u j (y j.succ)) i
  let r (i : Fin 3) : ℝ := Fin.cases 1 (fun j => b j (N • x 0) / independentOpticalLength u j ^ 2) i
  have hT : (Matrix.diagonal q)ᵀ = Matrix.diagonal q := by
    ext i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [Matrix.transpose_apply,h,Ne.symm h]
  change displacementJacobian D.inverse x •
    ((Matrix.of (displacementMatrix D.forward y))*Matrix.diagonal a*
      (Matrix.of (displacementMatrix D.forward y))ᵀ) =
      (α y*displacementJacobian D.inverse x) • Matrix.diagonal r
  rw [show Matrix.of (displacementMatrix D.forward y) = Matrix.diagonal q from hP,
    hT,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [q,a,r,Fin.cases_zero,one_mul,mul_comm]
    · simp only [q,a,r,Fin.cases_succ,hAx,hu]
      rw [show independentOpticalJacobian u j (z j.succ) *
            (α y*b j (N • x 0)*u j (z j.succ : ℝ)) * independentOpticalJacobian u j (z j.succ) =
          (α y*b j (N • x 0)) * (u j (z j.succ : ℝ)*independentOpticalJacobian u j (z j.succ)^2) by ring,
        independentOpticalJacobian_balance u hPos]
      ring
  · simp only [Matrix.smul_apply,Matrix.diagonal_apply_ne _ hij,smul_zero]

end PeriodicAcoustic.Class70
