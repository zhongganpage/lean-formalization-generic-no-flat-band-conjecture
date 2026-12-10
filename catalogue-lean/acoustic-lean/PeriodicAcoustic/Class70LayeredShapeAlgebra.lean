import PeriodicAcoustic.Class60AnisotropicShell
import PeriodicAcoustic.Class66MatchedHeight

/-! Exact block identities for the weak transverse scale and the
fast primitive-cell matching in Class 70. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class60

/-- A layered matrix represented using the actual axial index. -/
def layeredBlock (a : ℝ) (v : Fin 2 → ℝ) (G : Fin 2 → Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Fin.cases (Fin.cases a v) (fun i => Fin.cases (v i) (G i)) i j

def layeredShearMatrix (s : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases (s i) (fun j => if i = j then 1 else 0)) i j

def transverseSchurShape (a : ℝ) (v : Fin 2 → ℝ) (G : Fin 2 → Fin 2 → ℝ) :
    Fin 2 → Fin 2 → ℝ :=
  fun i j => (G i j-v i*v j/a)/a

theorem layeredShear_congruence (a : ℝ) (v s : Fin 2 → ℝ) (G : Fin 2 → Fin 2 → ℝ) :
    layeredShearMatrix s * layeredBlock a v G * (layeredShearMatrix s).transpose =
      layeredBlock a (fun i => s i*a+v i)
        (fun i j => G i j+s i*v j+v i*s j+a*s i*s j) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  all_goals
    simp [Matrix.mul_apply, Fin.sum_univ_succ, layeredShearMatrix, layeredBlock]
    <;> ring

/-- In stretched coordinates the periodic shear with derivative
c-v/a leaves the constant slope c and the Schur transverse shape. -/
theorem layeredShear_normalized_congruence
    (a : ℝ) (v c : Fin 2 → ℝ) (G : Fin 2 → Fin 2 → ℝ) (ha : a ≠ 0) :
    let J := layeredShearMatrix (fun i => c i-v i/a)
    a⁻¹ • (J * layeredBlock a v G * J.transpose) =
      layeredBlock 1 c (fun i j => transverseSchurShape a v G i j+c i*c j) := by
  intro J
  change a⁻¹ • (layeredShearMatrix (fun i => c i-v i/a) * layeredBlock a v G *
    (layeredShearMatrix (fun i => c i-v i/a)).transpose) = _
  rw [layeredShear_congruence]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  all_goals simp [layeredBlock,transverseSchurShape]
  all_goals field_simp [ha]
  all_goals ring

def stretchedLayeredMatchedField (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (d ν : ℝ) (R : Field) : Field :=
  fun x i j =>
    let S : Fin 3 → ℝ := Fin.cases 1 (fun _ : Fin 2 => d)
    S i * (((α x+ν)/a (x 0))*layeredBlock (a (x 0)) (v (x 0)) (G (x 0)) i j -
      (if i = 0 ∧ j = 0 then ν else 0)+R x i j) * S j

theorem stretchedLayeredMatchedField_axial
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (d ν : ℝ) (R : Field) (ha : ∀ t, a t ≠ 0) (x : Cell) :
    stretchedLayeredMatchedField α a v G d ν R x 0 0 = α x+R x 0 0 := by
  simp [stretchedLayeredMatchedField,layeredBlock,div_mul_cancel₀ _ (ha (x 0))]

/-- The primitive rescaling multiplies the axial coefficient by N².
Dividing by the common scalar factor gives the small exact remainder. -/
theorem primitive_matched_axial_eq (N : ℕ) (α : ℝ) (hα : 0 < α) :
    (N : ℝ)^2*α/(1+(N : ℝ)^2*α) = 1-(1+(N : ℝ)^2*α)⁻¹ := by
  have h : 0 < 1+(N : ℝ)^2*α := by positivity
  field_simp [h.ne']
  ring

end PeriodicAcoustic.Class70
