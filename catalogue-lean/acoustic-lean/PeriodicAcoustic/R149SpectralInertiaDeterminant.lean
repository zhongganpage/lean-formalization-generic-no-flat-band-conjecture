import PeriodicAcoustic.R149FiniteMomentDeterminant
import Mathlib.Analysis.Matrix.Spectrum

/-! The determinant cutoff with the positive and negative eigenvalue counts. -/

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark149

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)

abbrev positiveEigenvalueCount {n : ℕ} {J : Square n} (hJ : Matrix.IsHermitian J) : ℕ :=
  Fintype.card {i : Fin n // 0 < hJ.eigenvalues i}

abbrev negativeEigenvalueCount {n : ℕ} {J : Square n} (hJ : Matrix.IsHermitian J) : ℕ :=
  Fintype.card {i : Fin n // hJ.eigenvalues i < 0}

private theorem nonzero_eigenvalue_of_isUnit {n : ℕ} {J : Square n}
    (hJ : Matrix.IsHermitian J) (hU : IsUnit J) (i : Fin n) : hJ.eigenvalues i ≠ 0 := by
  have h := ((Matrix.isUnit_iff_isUnit_det J).mp hU).ne_zero
  rw [hJ.det_eq_prod_eigenvalues] at h
  exact Complex.ofReal_ne_zero.mp (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))

private theorem inertia_quadratic {n : ℕ} {J : Square n} (hJ : Matrix.IsHermitian J)
    (x : Coordinates n) :
    (inner ℂ x (Matrix.toEuclideanLin J x)).re =
      ∑ i, hJ.eigenvalues i * ‖hJ.eigenvectorBasis.repr x i‖^2 := by
  let b := hJ.eigenvectorBasis
  let A := Matrix.toEuclideanLin J
  have hSym : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hJ
  have hEig (i : Fin n) : A (b i) = (hJ.eigenvalues i : ℂ) • b i := by
    apply WithLp.ofLp_injective
    rw [Matrix.toLpLin_apply]
    exact hJ.mulVec_eigenvectorBasis i
  have hCoord (i : Fin n) : b.repr (A x) i = (hJ.eigenvalues i : ℂ) * b.repr x i := by
    rw [b.repr_apply_apply, b.repr_apply_apply, ← hSym (b i) x, hEig, inner_smul_left]
    simp
  change (inner ℂ x (A x)).re = ∑ i, hJ.eigenvalues i * ‖b.repr x i‖^2
  rw [← b.repr.inner_map_map, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hCoord, RCLike.inner_apply, mul_assoc, ← RCLike.inner_apply, inner_self_eq_norm_sq_to_K]
  change ((hJ.eigenvalues i : ℂ) * (‖b.repr x i‖ : ℂ)^2).re =
    hJ.eigenvalues i * ‖b.repr x i‖^2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private def weightedCoordinates {n k : ℕ} {J : Square n} (hJ : Matrix.IsHermitian J)
    (index : Fin k → Fin n) (weight : Fin k → ℝ) : Coordinates n →ₗ[ℂ] (Fin k → ℂ) :=
  LinearMap.pi fun i => (Real.sqrt (weight i) : ℂ) •
    ((PiLp.projₗ 2 (fun _ : Fin n => ℂ) (index i)).comp hJ.eigenvectorBasis.repr.toLinearEquiv.toLinearMap)

private theorem weightedCoordinates_norm_sq {n k : ℕ} {J : Square n}
    (hJ : Matrix.IsHermitian J) (index : Fin k → Fin n) (weight : Fin k → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (x : Coordinates n) (i : Fin k) :
    ‖weightedCoordinates hJ index weight x i‖^2 =
      weight i * ‖hJ.eigenvectorBasis.repr x (index i)‖^2 := by
  change ‖(Real.sqrt (weight i) : ℂ) * hJ.eigenvectorBasis.repr x (index i)‖^2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hweight i)]

private theorem eligible_coordinates {n : ℕ} {J : Square n} (hJ : Matrix.IsHermitian J)
    (hU : IsUnit J) :
    ∃ (P : Coordinates n →ₗ[ℂ] (Fin (positiveEigenvalueCount hJ) → ℂ))
      (N : Coordinates n →ₗ[ℂ] (Fin (negativeEigenvalueCount hJ) → ℂ)),
      (∀ x, (inner ℂ x (Matrix.toEuclideanLin J x)).re =
        (∑ i, ‖P x i‖ ^ 2) - ∑ i, ‖N x i‖ ^ 2) ∧
      (∀ x, P x = 0 → N x = 0 → x = 0) := by
  let p := Fintype.equivFin {i : Fin n // 0 < hJ.eigenvalues i}
  let q := Fintype.equivFin {i : Fin n // hJ.eigenvalues i < 0}
  let P := weightedCoordinates hJ (fun i => (p.symm i).val) (fun i => hJ.eigenvalues (p.symm i))
  let N := weightedCoordinates hJ (fun i => (q.symm i).val) (fun i => -hJ.eigenvalues (q.symm i))
  have hP (x : Coordinates n) (i : Fin (positiveEigenvalueCount hJ)) :
      ‖P x i‖^2 = hJ.eigenvalues (p.symm i) * ‖hJ.eigenvectorBasis.repr x (p.symm i)‖^2 :=
    weightedCoordinates_norm_sq hJ _ _ (fun j => (p.symm j).property.le) x i
  have hN (x : Coordinates n) (i : Fin (negativeEigenvalueCount hJ)) :
      ‖N x i‖^2 = (-hJ.eigenvalues (q.symm i)) * ‖hJ.eigenvectorBasis.repr x (q.symm i)‖^2 :=
    weightedCoordinates_norm_sq hJ _ _ (fun j => neg_nonneg.mpr (q.symm j).property.le) x i
  refine ⟨P, N, ?_, ?_⟩
  · intro x
    rw [inertia_quadratic hJ]
    simp_rw [hP, hN, neg_mul]
    rw [Finset.sum_neg_distrib, sub_neg_eq_add]
    let f (i : Fin n) := hJ.eigenvalues i * ‖hJ.eigenvectorBasis.repr x i‖^2
    change ∑ i, f i = (∑ i, f (p.symm i)) + ∑ i, f (q.symm i)
    rw [Fintype.sum_equiv p.symm _ (fun i => f i) (fun _ => rfl),
      Fintype.sum_equiv q.symm _ (fun i => f i) (fun _ => rfl)]
    have hfilter :
        Finset.univ.filter (fun i : Fin n => ¬0 < hJ.eigenvalues i) =
          Finset.univ.filter (fun i : Fin n => hJ.eigenvalues i < 0) := by
      ext i
      have hne := nonzero_eigenvalue_of_isUnit hJ hU i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hne, fun h => not_lt_of_ge h.le⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => 0 < hJ.eigenvalues i) f,
      hfilter]
    rw [← Finset.sum_subtype_eq_sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    simp
  · intro x hPx hNx
    apply hJ.eigenvectorBasis.repr.injective
    ext i
    have hne := nonzero_eigenvalue_of_isUnit hJ hU i
    have hz : hJ.eigenvectorBasis.repr x i = 0 := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h := hN x (q ⟨i, hneg⟩)
        rw [hNx] at h
        simp at h
        exact h.resolve_left hne
      · have h := hP x (p ⟨i, hpos⟩)
        rw [hPx] at h
        simp at h
        exact h.resolve_left hne
    simpa using hz

theorem hermitianCompressedPencil_det_identically_zero_iff_inertia {n : ℕ}
    (J T : Square n) (h : Col n) (c : ℂ) (hJ : Matrix.IsHermitian J)
    (hT : Matrix.IsHermitian T) (hU : IsUnit J) :
    (∀ r : ℝ, (hermitianCompressedPencil J T h c r).det = 0) ↔
      c = 0 ∧ ∀ j ≤ 2*min (positiveEigenvalueCount hJ) (negativeEigenvalueCount hJ),
        rowContraction hᴴ (J⁻¹*h) ((J⁻¹*T)^j) = 0 := by
  obtain ⟨P, N, hExpr, hInj⟩ := eligible_coordinates hJ hU
  exact hermitianCompressedPencil_det_identically_zero_iff J T h c hJ hT hU P N hExpr hInj

end PeriodicAcoustic.Remark149
