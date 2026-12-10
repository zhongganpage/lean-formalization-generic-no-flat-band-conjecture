import PeriodicAcoustic.Class53ResolventSelfAdjoint
import PeriodicAcoustic.PhysicalResolventSpectrum

/-! The matrix-square form yields the original real physical fibre
resolvent when its coefficient field is exactly the real material. -/

noncomputable section

open UnitAddTorus Matrix
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

private theorem symmetricOperators_eq_of_real_diagonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T U : H →L[ℂ] H) (hT : T.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (h : ∀ u, (inner ℂ u (T u)).re = (inner ℂ u (U u)).re) : T = U := by
  have hDiag (x : H) : inner ℂ (T x) x = inner ℂ (U x) x := by
    apply Complex.ext
    · rw [hT.apply_clm, hU.apply_clm]
      exact h x
    · exact (hT.im_inner_apply_self x).trans (hU.im_inner_apply_self x).symm
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  change inner ℂ (T.toLinearMap x) y = inner ℂ (U.toLinearMap x) y
  rw [hT.inner_map_polarization, hU.inner_map_polarization]
  simp only [ContinuousLinearMap.coe_coe, hDiag]

/-- In the graph at phase zero, pullback of the shifted square form along
the phase shear is the physical pencil at the negative shift. -/
theorem matrixGraphOperator_shear_eq_formPencil {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (hField : ∀ x, D.field x = Matrix.of (fun i j => (A x i j : ℂ)))
    (k : Phase) (s : ℝ) :
    let Q := (formGraphShift 0 k).toContinuousLinearMap
    Q.adjoint.comp ((matrixGraphOperator D k s).comp Q) = formPencil A hA (-s) k := by
  let Q := (formGraphShift 0 k).toContinuousLinearMap
  let T := matrixGraphOperator D k s
  have hT := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (matrixGraphOperator_isSelfAdjoint D hHerm k s))
  have hQ : (Q.adjoint.comp (T.comp Q)).toLinearMap.IsSymmetric := by
    intro u v
    change inner ℂ (Q.adjoint (T (Q u))) v = inner ℂ u (Q.adjoint (T (Q v)))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hT (Q u) (Q v)
  change Q.adjoint.comp (T.comp Q) = formPencil A hA (-s) k
  apply symmetricOperators_eq_of_real_diagonal _ _ hQ (Inertia.formPencil_symmetric A hA hs (-s) k)
  intro u
  change (inner ℂ u (Q.adjoint (T (Q u)))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change (inner ℂ (Q u) (matrixGraphOperator D k s (Q u))).re = _
  rw [matrixGraphOperator_quadratic, funext hField, matrixWeakEnergy_of_real A hA,
    show formGraphValue k (Q u) = formGraphValue 0 u from formGraphValue_shift 0 k u,
    inner_formPencil_physical]
  have hMass : (inner ℂ (formGraphValue 0 u) (formGraphValue 0 u)).re =
      ‖formGraphValue 0 u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  change (weakForm A (formGraphEquiv k (Q u)) (formGraphEquiv k (Q u))).re +
    s*‖formGraphValue 0 u‖^2 =
      (weakForm A (formGraphEquiv k (Q u)) (formGraphEquiv k (Q u)) -
        ((-s : ℝ) : ℂ)*inner ℂ (formGraphValue 0 u) (formGraphValue 0 u)).re
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hMass, neg_mul, sub_neg_eq_add]

set_option maxHeartbeats 600000 in
/-- The complete matrix-square resolvent agrees on physical L² with the
original real reference resolvent at shift +1. -/
theorem matrixResolvent_eq_fibreResolvent {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (hField : ∀ x, D.field x = Matrix.of (fun i j => (A x i j : ℂ)))
    (k : Phase) {a b : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hell : RealElliptic A b) :
    matrixResolvent D k ha hC 1 ha1 = fibreResolvent A hA b hb hell k := by
  ext f : 1
  let Q := (formGraphShift 0 k).toContinuousLinearMap
  let V := formGraphValue k
  let V₀ := formGraphValue 0
  let T := matrixGraphOperator D k 1
  let J := (matrixGraphOperator_coercive D a hC k 1 ha1).equiv ha
  let z := referenceFibreInverse A hA b hb hell k (V₀.adjoint f)
  have hP : Q.adjoint.comp (T.comp Q) = formPencil A hA (-1) k :=
    matrixGraphOperator_shear_eq_formPencil D hHerm A hA hs hField k 1
  have hz : Q.adjoint (T (Q z)) = V₀.adjoint f :=
    (congrArg (fun P : formGraph 0 →L[ℂ] formGraph 0 => P z) hP).trans
      (referenceFibreInverse_right A hA b hb hell k _)
  have hSol : T (Q z) = V.adjoint f := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨u, rfl⟩ := (formGraphShift 0 k).surjective v
    change inner ℂ (Q u) (T (Q z)) = inner ℂ (Q u) (V.adjoint f)
    calc
      _ = inner ℂ u (Q.adjoint (T (Q z))) :=
        (ContinuousLinearMap.adjoint_inner_right Q u (T (Q z))).symm
      _ = inner ℂ u (V₀.adjoint f) := congrArg (inner ℂ u) hz
      _ = inner ℂ (V₀ u) f := ContinuousLinearMap.adjoint_inner_right V₀ u f
      _ = inner ℂ (V (Q u)) f :=
        congrArg (fun g : CellL2 => inner ℂ g f) (formGraphValue_shift 0 k u).symm
      _ = _ := (ContinuousLinearMap.adjoint_inner_right V (Q u) f).symm
  have hInv : J.symm (V.adjoint f) = Q z := by
    apply J.injective
    exact (J.apply_symm_apply _).trans hSol.symm
  change V (J.symm (V.adjoint f)) = V₀ z
  rw [hInv]
  exact formGraphValue_shift 0 k z

/-- The resolvent threshold corresponding to an omitted nonnegative real
energy lies in the resolvent set of the exact matrix-square operator. -/
theorem matrixResolvent_inv_add_one_not_mem_spectrum_of_omitted {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (hField : ∀ x, D.field x = Matrix.of (fun i j => (A x i j : ℂ)))
    (k : Phase) {a b : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hell : RealElliptic A b) (E : ℝ) (hE : 0 ≤ E) (hGap : ¬ Present A k E) :
    (E+1)⁻¹ ∉ spectrum ℝ (matrixResolvent D k ha hC 1 ha1) := by
  rw [matrixResolvent_eq_fibreResolvent D hHerm A hA hs hField k ha hC ha1 hb hell]
  have h := mem_fibreResolvent_spectrum_iff_present A hA b hb hell k
    (r := (E+1)⁻¹) (inv_ne_zero (show E+1 ≠ 0 by positivity))
  rw [inv_inv, add_sub_cancel_right] at h
  exact fun hMem => hGap (h.mp hMem)

end PeriodicAcoustic.Class53
