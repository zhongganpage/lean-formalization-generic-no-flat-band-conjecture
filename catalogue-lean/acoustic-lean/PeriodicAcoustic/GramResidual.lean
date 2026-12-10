import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! A positive-diagonal residual check for finite Hermitian Gram certificates. -/

namespace PeriodicAcoustic

open Matrix
open scoped Matrix BigOperators ComplexOrder

theorem hermitian_posDef_of_strict_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hRow : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) < (A i i).re) :
    A.PosDef := by
  apply hA.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hEig : Module.End.HasEigenvalue A.toLin' (hA.eigenvalues i : ℂ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact spectrum.of_algebraMap_mem ℂ (hA.eigenvalues_mem_spectrum_real i)
  obtain ⟨j,hj⟩ := eigenvalue_mem_ball hEig
  rw [mem_closedBall_iff_norm'] at hj
  have h := (Complex.abs_re_le_norm (A j j - (hA.eigenvalues i : ℂ))).trans hj
  rw [Complex.sub_re, Complex.ofReal_re] at h
  linarith [le_abs_self ((A j j).re - hA.eigenvalues i), hRow j]

theorem hermitian_posDef_of_gram_residual {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (L : Matrix ι κ ℂ) (d : ℝ)
    (hRow : ∀ i : ι, (∑ j, ‖(A - L * Lᴴ - Matrix.diagonal (fun _ : ι => (d : ℂ))) i j‖) < d) :
    A.PosDef := by
  classical
  let B := A - L * Lᴴ
  let E := B - Matrix.diagonal (fun _ : ι => (d : ℂ))
  have hB : B.IsHermitian := hA.sub (Matrix.isHermitian_mul_conjTranspose_self L)
  have hPos : B.PosDef := by
    apply hermitian_posDef_of_strict_row_bound hB
    intro i
    have hOff : (∑ j ∈ Finset.univ.erase i, ‖B i j‖) =
        ∑ j ∈ Finset.univ.erase i, ‖E i j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [E, Matrix.diagonal_apply_ne _ hne]
    have hSum := Finset.sum_erase_add Finset.univ (fun j => ‖E i j‖) (Finset.mem_univ i)
    have hDiag : -‖E i i‖ ≤ (B i i).re - d := by
      have h := (neg_abs_le (E i i).re).trans' (neg_le_neg (Complex.abs_re_le_norm (E i i)))
      simpa [E, Complex.sub_re] using h
    have hBound : (∑ j, ‖E i j‖) < d := hRow i
    linarith
  have h := hPos.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  simpa [B] using h

end PeriodicAcoustic
