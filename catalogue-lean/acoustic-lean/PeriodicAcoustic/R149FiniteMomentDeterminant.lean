import PeriodicAcoustic.R149BlockMomentDeterminant
import PeriodicAcoustic.R149CyclicMoments
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The finite signed-moment criterion for the Hermitian compressed pencil. -/

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark149

private abbrev EigenCoordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def columnVector {n : ℕ} (X : Col n) : EigenCoordinates n :=
  WithLp.toLp 2 (Xᵀ 0)

private theorem columnVector_mul {n : ℕ} (A : Square n) (X : Col n) :
    columnVector (A*X) = Matrix.toEuclideanLin A (columnVector X) := by
  rw [columnVector, Matrix.toLpLin_apply]
  rfl

private theorem columnVector_inner {n : ℕ} (X Y : Col n) :
    inner ℂ (columnVector X) (columnVector Y) = (Xᴴ*Y) 0 0 :=
  inner_matrix_col_col X Y 0 0

private theorem cyclicMoment_eq_matrix {n : ℕ} (J S : Square n) (X : Col n) (j : ℕ) :
    cyclicMoment (Matrix.toEuclideanLin J) (Matrix.toEuclideanLin S) (columnVector X) j =
      rowContraction (Xᴴ*J) X (S^j) := by
  unfold cyclicMoment cyclicOrbit
  rw [← Matrix.toLpLin_pow 2, ← columnVector_mul, ← columnVector_mul, columnVector_inner,
    rowContraction_apply]
  simp only [Matrix.mul_assoc]

private theorem signed_shift_inner {n : ℕ} (J S : Square n) (hJS : Sᴴ*J = J*S) :
    ∀ v w : EigenCoordinates n,
      inner ℂ (Matrix.toEuclideanLin S v) (Matrix.toEuclideanLin J w) =
        inner ℂ v (Matrix.toEuclideanLin J (Matrix.toEuclideanLin S w)) := by
  intro v w
  let V : Col n := Matrix.of (fun i _ => v i)
  let W : Col n := Matrix.of (fun i _ => w i)
  change inner ℂ (Matrix.toEuclideanLin S (columnVector V))
    (Matrix.toEuclideanLin J (columnVector W)) =
    inner ℂ (columnVector V)
      (Matrix.toEuclideanLin J (Matrix.toEuclideanLin S (columnVector W)))
  simp only [← columnVector_mul, columnVector_inner, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Sᴴ J W, hJS, Matrix.mul_assoc J S W]

def hermitianCompressedPencil {n : ℕ} (J T : Square n) (h : Col n) (c : ℂ) (r : ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (Matrix.of (fun _ _ => c)) hᴴ h ((r : ℂ) • J + T)

private theorem signed_shift_of_hermitian {n : ℕ} (J T : Square n)
    (hJ : Matrix.IsHermitian J) (hT : Matrix.IsHermitian T) (hU : IsUnit J) :
    (J⁻¹*T)ᴴ*J = J*(J⁻¹*T) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det J).mp hU
  rw [conjTranspose_mul, hT.eq, hJ.inv.eq, Matrix.mul_nonsing_inv_cancel_left J T hdet,
    Matrix.mul_assoc T J⁻¹ J, Matrix.nonsing_inv_mul J hdet, Matrix.mul_one]

/-- For an invertible signed lower velocity, test the scalar entry and the
first 2 min(p,q) + 1 signed moments. The coordinates encode its inertia. -/
theorem hermitianCompressedPencil_det_identically_zero_iff {n p q : ℕ}
    (J T : Square n) (h : Col n) (c : ℂ) (hJ : Matrix.IsHermitian J)
    (hT : Matrix.IsHermitian T) (hU : IsUnit J)
    (P : EigenCoordinates n →ₗ[ℂ] (Fin p → ℂ))
    (N : EigenCoordinates n →ₗ[ℂ] (Fin q → ℂ))
    (hcoord : ∀ x, (inner ℂ x (Matrix.toEuclideanLin J x)).re =
      (∑ i, ‖P x i‖ ^ 2) - ∑ i, ‖N x i‖ ^ 2)
    (hjoint : ∀ x, P x = 0 → N x = 0 → x = 0) :
    (∀ r : ℝ, (hermitianCompressedPencil J T h c r).det = 0) ↔
      c = 0 ∧ ∀ j ≤ 2*min p q, rowContraction hᴴ (J⁻¹*h) ((J⁻¹*T)^j) = 0 := by
  let S := J⁻¹*T
  let X := J⁻¹*h
  have hdet := (Matrix.isUnit_iff_isUnit_det J).mp hU
  have hX : J*X = h := Matrix.mul_nonsing_inv_cancel_left J h hdet
  have hS : J*S = T := Matrix.mul_nonsing_inv_cancel_left J T hdet
  have hRow : hᴴ = Xᴴ*J := by
    rw [← conjugate_row_of_column J hJ, hX]
  have hPencil : ∀ r, momentPencil J S hᴴ X c r = hermitianCompressedPencil J T h c r := by
    intro r
    change Matrix.fromBlocks (Matrix.of (fun _ _ => c)) hᴴ (J*X) ((r : ℂ) • J + J*S) = _
    rw [hX, hS]
    rfl
  simp only [← hPencil]
  rw [momentPencil_det_identically_zero_iff J S hᴴ X c hU]
  change _ ↔ c = 0 ∧ ∀ j ≤ 2*min p q, rowContraction hᴴ X (S^j) = 0
  constructor
  · rintro ⟨hc, hz⟩
    exact ⟨hc, fun j _ => hz j⟩
  · rintro ⟨hc, hz⟩
    refine ⟨hc, ?_⟩
    rw [hRow] at hz ⊢
    simp only [← cyclicMoment_eq_matrix] at hz ⊢
    exact all_moments_zero_of_signed_coordinates _ _ _
      (signed_shift_inner J S (signed_shift_of_hermitian J T hJ hT hU))
      P N hcoord hjoint hz

end PeriodicAcoustic.Remark149
