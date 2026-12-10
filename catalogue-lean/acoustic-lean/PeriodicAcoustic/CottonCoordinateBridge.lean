import PeriodicAcoustic.FourierCottonTest
import PeriodicAcoustic.MarkedCoordinates

/-! From the cited conformal flat marking to the verified scalar
conductivity in flat-period coordinates. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Cotton

local notation "Mat" => Matrix Coordinate Coordinate ℝ

def jacobianMatrix (F : Phase → Phase) (y : Phase) : Mat :=
  (fderiv ℝ F y).toLinearMap.toMatrix'

/-- The global geometric input in Class 12. The conformal factor is
written on the original lift of the torus. -/
structure FlatConformalMarking (A : Field) where
  M : Mat
  period_det_ne_zero : M.det ≠ 0
  F : Phase → Phase
  G : Phase → Phase
  F_smooth : ContDiff ℝ ∞ F
  G_smooth : ContDiff ℝ ∞ G
  leftInverse : Function.LeftInverse G F
  rightInverse : Function.RightInverse G F
  equivariant : ∀ n y, F (latticeEmbedding n+y) = M *ᵥ latticeEmbedding n + F y
  χ : Phase → ℝ
  χ_smooth : ContDiff ℝ ∞ χ
  χ_positive : ∀ y, 0 < χ y
  χ_periodic : ∀ n y, χ (latticeEmbedding n+y) = χ y
  inverseMetric : ∀ y,
    let J := jacobianMatrix F y
    let C : Mat := A (torusProjection y)
    C⁻¹ = χ y • (Jᵀ*J)

private theorem jacobian_det_ne_zero {A : Field} (m : FlatConformalMarking A) (y : Phase) :
    (jacobianMatrix m.F y).det ≠ 0 := by
  have h := fderiv_comp y (m.G_smooth.differentiable (by simp) (m.F y))
    (m.F_smooth.differentiable (by simp) y)
  rw [show m.G ∘ m.F = id from funext m.leftInverse, fderiv_id] at h
  have hJ : jacobianMatrix m.G (m.F y) * jacobianMatrix m.F y = 1 := by
    rw [jacobianMatrix, jacobianMatrix, ← LinearMap.toMatrix'_comp]
    change ((fderiv ℝ m.G (m.F y)).comp (fderiv ℝ m.F y)).toLinearMap.toMatrix' = _
    rw [← h]
    exact LinearMap.toMatrix'_id
  exact (Matrix.isUnit_det_of_left_inverse hJ).ne_zero

private theorem jacobian_periodic {A : Field} (m : FlatConformalMarking A)
    (n : Index) (y : Phase) :
    jacobianMatrix m.F (latticeEmbedding n+y) = jacobianMatrix m.F y := by
  have hid : HasFDerivAt (id : Phase → Phase) (ContinuousLinearMap.id ℝ Phase) y :=
    hasFDerivAt_id y
  have hp : HasFDerivAt (fun z : Phase => latticeEmbedding n + z) (ContinuousLinearMap.id ℝ Phase) y :=
    hid.const_add (latticeEmbedding n)
  have hF := (m.F_smooth.differentiable (by simp) (latticeEmbedding n+y)).hasFDerivAt
  have hl : HasFDerivAt (fun z => m.F (latticeEmbedding n+z))
      (fderiv ℝ m.F (latticeEmbedding n+y)) y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hF.comp y hp
  rw [show (fun z => m.F (latticeEmbedding n+z)) =
    (fun z => m.M *ᵥ latticeEmbedding n+m.F z) from funext (m.equivariant n)] at hl
  have hr : HasFDerivAt (fun z => m.M *ᵥ latticeEmbedding n+m.F z) (fderiv ℝ m.F y) y :=
    (m.F_smooth.differentiable (by simp) y).hasFDerivAt.const_add _
  unfold jacobianMatrix
  rw [hl.unique hr]

private theorem jacobian_det_smooth (F : Phase → Phase) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun y => (jacobianMatrix F y).det) := by
  have hf := (contDiff_infty_iff_fderiv.mp hF).2
  have hj (i j : Coordinate) : ContDiff ℝ ∞ (fun y => jacobianMatrix F y i j) := by
    simpa only [jacobianMatrix, LinearMap.toMatrix'_apply, Function.comp_def,
      ContinuousLinearMap.coe_coe] using
      (contDiff_apply ℝ ℝ i).comp (hf.clm_apply (contDiff_const (c := Pi.single j (1 : ℝ))))
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hj (σ i) i)

private theorem inverse_conformal (C J : Mat) (χ : ℝ) (hχ : χ ≠ 0)
    (hC : IsUnit C.det) (hJ : IsUnit J.det) (hg : C⁻¹ = χ • (Jᵀ*J)) :
    J*C*Jᵀ = χ⁻¹ • (1 : Mat) := by
  have hScale : χ • (J*C*Jᵀ) = J*C*(χ • (Jᵀ*J))*J⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, J.mul_nonsing_inv hJ, Matrix.mul_one]
  have hOne : χ • (J*C*Jᵀ) = 1 := by
    rw [hScale, ← hg, Matrix.mul_assoc J C, C.mul_nonsing_inv hC, Matrix.mul_one,
      J.mul_nonsing_inv hJ]
  have h := congrArg (fun X : Mat => χ⁻¹ • X) hOne
  simpa only [smul_smul, inv_mul_cancel₀ hχ, one_smul] using h

theorem flat_conformal_marking_omits_in_open (A : Field) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A a) (hSym : ∀ x i j, A x i j = A x j i)
    (m : FlatConformalMarking A)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E := by
  let p (z : Phase) := (m.χ (m.G z) * |(jacobianMatrix m.F (m.G z)).det|)⁻¹
  have hdist (y : Phase) : 0 < |(jacobianMatrix m.F y).det| :=
    abs_pos.mpr (jacobian_det_ne_zero m y)
  have hAbs : ContDiff ℝ ∞ (fun y => |(jacobianMatrix m.F y).det|) := by
    simpa only [Real.sqrt_sq_eq_abs] using
      ((jacobian_det_smooth m.F m.F_smooth).pow 2).sqrt
        (fun y => pow_ne_zero 2 (jacobian_det_ne_zero m y))
  have hp : ContDiff ℝ ∞ p := ((m.χ_smooth.comp m.G_smooth).mul (hAbs.comp m.G_smooth)).inv
    (fun z => mul_ne_zero (m.χ_positive (m.G z)).ne' (hdist (m.G z)).ne')
  have hp0 (z : Phase) : 0 < p z :=
    inv_pos.mpr (mul_pos (m.χ_positive (m.G z)) (hdist (m.G z)))
  have hGper (n : Index) (z : Phase) :
      m.G (m.M *ᵥ latticeEmbedding n+z) = latticeEmbedding n+m.G z := by
    have h := congrArg m.G (m.equivariant n (m.G z))
    rw [m.leftInverse, m.rightInverse] at h
    exact h.symm
  have hper (n : Index) (z : Phase) : p (m.M *ᵥ latticeEmbedding n+z) = p z := by
    simp only [p, hGper, m.χ_periodic, jacobian_periodic]
  have hBsymm (i j : Coordinate) : (1 : Mat) i j = (1 : Mat) j i := by
    simp only [Matrix.one_apply, eq_comm]
  have hBell : RealElliptic (constantTensor (1 : Mat) hBsymm).field 1 := by
    intro x v
    have hfield (i j : Coordinate) :
        (constantTensor (1 : Mat) hBsymm).field x i j = (1 : Mat) i j :=
      constantTensor_field _ hBsymm x i j
    simp_rw [hfield]
    rw [one_mul]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  apply scalar_in_euclidean_coordinates_omitted_in_open m.M (1 : Mat) m.period_det_ne_zero
    hBsymm 1 zero_lt_one hBell m.F m.G m.F_smooth m.G_smooth m.leftInverse m.rightInverse
    m.equivariant p hp hp0 hper A ?_ E U ho hne
  intro y
  let J := jacobianMatrix m.F y
  let C : Mat := A (torusProjection y)
  have h := inverse_conformal C J (m.χ y) (m.χ_positive y).ne'
    (isUnit_iff_ne_zero.mpr (symmetric_elliptic_det_ne_zero A ha hA hSym (torusProjection y)))
    (isUnit_iff_ne_zero.mpr (jacobian_det_ne_zero m y)) (m.inverseMetric y)
  change |J.det| • (p (m.F y) • (1 : Mat)) = J*C*Jᵀ
  rw [h, smul_smul]
  have he : |J.det| * p (m.F y) = (m.χ y)⁻¹ := by
    have hGF : m.G (m.F y) = y := m.leftInverse y
    simp only [p, hGF, J]
    field_simp [(hdist y).ne', (m.χ_positive y).ne']
  rw [he]

/-- Class 12 with its cited geometric implication as an explicit
input. The conclusion uses the proved periodic coordinate transfer. -/
theorem omitted_in_open_of_vanishing_cotton (A : Field) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A a) (hSym : ∀ x i j, A x i j = A x j i)
    (hSmooth : ∀ i j, SmoothPeriodicScalar (fun x => (A x i j : ℂ)))
    (geometry : (∀ i j k, smoothFieldCotton A hSmooth i j k = 0) → Nonempty (FlatConformalMarking A))
    (hCotton : ∀ i j k, smoothFieldCotton A hSmooth i j k = 0)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨m⟩ := geometry hCotton
  exact flat_conformal_marking_omits_in_open A ha hA hSym m E U ho hne

end PeriodicAcoustic.Cotton
