import PeriodicAcoustic.CoordinateScalarConductivity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! An explicit Class 04 family: p adj(DF) B adj(DF)ᵀ. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Conductivity in the source coordinates formed from the Jacobian adjugate.
For trigonometric p and χ, these operations preserve finite Fourier support. -/
def adjugateConductivity (χ : Fin 3 → Cell → ℝ) (p : Cell → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    Field := fun x => p x • (Matrix.adjugate (displacementMatrix χ x) * B *
      (Matrix.adjugate (displacementMatrix χ x))ᵀ)

theorem displacementJacobian_pos_of_inverse {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) :
    0 < displacementJacobian χ x := by
  have h : displacementJacobian χ x ≠ 0 := by
    intro hz
    have he := inverse_displacement_jacobian hχ hψ hl x
    rw [hz, zero_mul] at he
    exact zero_ne_one he
  exact lt_of_le_of_ne (abs_nonneg _) h.symm

theorem SmoothDisplacement.jacobian_smooth_of_inverse {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) :
    ContDiff ℝ ∞ (displacementJacobian χ ∘ torusProjection) := by
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (fun y => displacementMatrix χ (torusProjection y) i j) := by
    have hc := (hχ.complex_coord i).coordinateDerivative j
    rw [coordinateDeriv_ofReal _ (hχ.complex_coord i)] at hc
    exact contDiff_const.add (Complex.reCLM.contDiff.comp hc)
  let D (y : Phase) : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ (torusProjection y)
  have hm' (i j : Fin 3) : ContDiff ℝ ∞ (fun y => D y i j) := hm i j
  have hdet : ContDiff ℝ ∞ (fun y => (D y).det) := by
    simp only [Matrix.det_fin_three]
    fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro y
  apply hdet.contDiffAt.abs
  exact abs_pos.mp (displacementJacobian_pos_of_inverse hχ hψ hl _)

private theorem adjugate_matrix_identity (D B : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ) :
    D * ((p • (D.adjugate * B * D.adjugateᵀ)) * Dᵀ) = (p*D.det^2) • B := by
  calc
    _ = p • ((D * D.adjugate) * B * (D * D.adjugate)ᵀ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_adjugate]
      simp [smul_smul, pow_two]

/-- The transformed scalar is evaluated in target coordinates. -/
def transportedAdjugateScalar (χ ψ : Fin 3 → Cell → ℝ) (p : Cell → ℝ) (y : Cell) : ℝ :=
  Real.sqrt ((p (displacementMap ψ y)) * displacementJacobian χ (displacementMap ψ y))

theorem transportedAdjugateScalar_smooth {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (p : Cell → ℝ) (hp : ContDiff ℝ ∞ (p ∘ torusProjection)) (hpos : ∀ x, 0 < p x) :
    ContDiff ℝ ∞ (transportedAdjugateScalar χ ψ p ∘ torusProjection) := by
  have he : transportedAdjugateScalar χ ψ p ∘ torusProjection =
      fun y => Real.sqrt ((p ∘ torusProjection) (displacementLift ψ y) *
        (displacementJacobian χ ∘ torusProjection) (displacementLift ψ y)) := by
    funext y
    simp only [Function.comp_apply, displacementLift_descends, transportedAdjugateScalar]
  rw [he]
  apply ((hp.comp hψ.lift).mul ((hχ.jacobian_smooth_of_inverse hψ hl).comp hψ.lift)).sqrt
  intro y
  exact (mul_pos (hpos _) (displacementJacobian_pos_of_inverse hχ hψ hl _)).ne'

/-- The adjugate conductivity has omitting phases in every nonempty open
region, at arbitrary energy and without a small-amplitude assumption. -/
theorem adjugateConductivity_omitted_in_open (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a)
    (p : Cell → ℝ) (hp : ContDiff ℝ ∞ (p ∘ torusProjection)) (hpos : ∀ x, 0 < p x)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present (adjugateConductivity χ p B) k E := by
  let f := transportedAdjugateScalar χ ψ p
  have hj := displacementJacobian_pos_of_inverse hχ hψ hl
  have hf (y : Cell) : 0 < f y := Real.sqrt_pos.mpr (mul_pos (hpos _) (hj _))
  apply scalar_in_smooth_coordinates_omitted_in_open χ ψ hχ hψ hl hr B hB a ha hell f
    (transportedAdjugateScalar_smooth hχ hψ hl p hp hpos) hf _ _ E U ho hne
  intro x i j
  have hback : displacementMap ψ (displacementMap χ x) = x := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends, ← displacementLift_descends, hl]
  have hf2 : f (displacementMap χ x)^2 = p x * displacementJacobian χ x := by
    change Real.sqrt _ ^ 2 = _
    rw [hback, Real.sq_sqrt (mul_pos (hpos _) (hj _)).le]
  rw [hf2]
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix χ x
  have hid := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (adjugate_matrix_identity D B (p x))
  let C : Matrix (Fin 3) (Fin 3) ℝ := adjugateConductivity χ p B x
  have hexp : (D * (C * Dᵀ)) i j =
      ∑ l, ∑ r, D i l * C l r * D j r := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  change (D * (C * Dᵀ)) i j = (p x * D.det ^ 2) * B i j at hid
  rw [hexp] at hid
  change |D.det| * (B i j * (p x * |D.det|)) = _
  calc
    _ = (p x * |D.det|^2) * B i j := by ring
    _ = _ := by rw [sq_abs]; exact hid.symm

end PeriodicAcoustic
