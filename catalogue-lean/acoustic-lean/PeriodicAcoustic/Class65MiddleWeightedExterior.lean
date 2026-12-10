import PeriodicAcoustic.Class63FullBoundarySchur

/-! Signed weighted exterior coercivity bounds the inverse between
the two square-root weights. The resulting comparison has the diagonal
reciprocal Gram correction used by the middle annulus. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class65

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem norm_weightedExteriorSolve_le (D W : Y ≃L[ℂ] Y)
    (S : Y →ₗᵢ[ℂ] Y) (hW : IsSelfAdjoint W.toContinuousLinearMap)
    (hComm : ∀ x, W (S x) = S (W x))
    (hCoercive : ∀ x, ‖W x‖^2 ≤ (inner ℂ (S x) (D x)).re) (f : Y) :
    ‖W (D.symm (W f))‖ ≤ ‖f‖ := by
  let x := D.symm (W f)
  have hD : D x = W f := D.apply_symm_apply _
  have hW' (u v : Y) : inner ℂ (W u) v = inner ℂ u (W v) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hW u v
  have hPair : inner ℂ (S x) (D x) = inner ℂ (S (W x)) f := by
    rw [hD,← hW',hComm]
  have h := (hCoercive x).trans (show _ ≤ ‖W x‖*‖f‖ from by
    rw [hPair,← S.norm_map (W x)]
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _))
  change ‖W x‖ ≤ ‖f‖
  rcases eq_or_lt_of_le (norm_nonneg (W x)) with hx|hx
  · rw [← hx]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) hx

/-- The Schur loss at the core is bounded by the norm of the exterior
forcing in the reciprocal weight. -/
theorem weightedExteriorSchurCorrection_le (C : Y →L[ℂ] X) (D W : Y ≃L[ℂ] Y)
    (S : Y →ₗᵢ[ℂ] Y) (hW : IsSelfAdjoint W.toContinuousLinearMap)
    (hComm : ∀ x, W (S x) = S (W x))
    (hCoercive : ∀ x, ‖W x‖^2 ≤ (inner ℂ (S x) (D x)).re) (u : X) :
    (inner ℂ u (C (D.symm (C.adjoint u)))).re ≤ ‖W.symm (C.adjoint u)‖^2 := by
  let f := W.symm (C.adjoint u)
  have hf : W f = C.adjoint u := W.apply_symm_apply _
  have hW' (v z : Y) : inner ℂ (W v) z = inner ℂ v (W z) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hW v z
  have hPair : inner ℂ u (C (D.symm (C.adjoint u))) =
      inner ℂ f (W (D.symm (W f))) := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← hf,hW']
  rw [hPair,pow_two]
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_weightedExteriorSolve_le D W S hW hComm hCoercive f)
        (norm_nonneg _)))

/-- The midpoint variation and the weighted exterior loss give the
closed-row lower Schur comparison. -/
theorem weightedExteriorSchur_lower (Z Z₀ : X →L[ℂ] X)
    (C : Y →L[ℂ] X) (D W : Y ≃L[ℂ] Y)
    (S : Y →ₗᵢ[ℂ] Y) (hW : IsSelfAdjoint W.toContinuousLinearMap)
    (hComm : ∀ x, W (S x) = S (W x))
    (hCoercive : ∀ x, ‖W x‖^2 ≤ (inner ℂ (S x) (D x)).re)
    {r : ℝ} (hRadius : ‖Z-Z₀‖ ≤ r) (u : X) :
    (inner ℂ u (Z₀ u)).re-r*‖u‖^2-‖W.symm (C.adjoint u)‖^2 ≤
      (inner ℂ u (Z u-C (D.symm (C.adjoint u)))).re := by
  have hChange : |(inner ℂ u (Z u-Z₀ u)).re| ≤ r*‖u‖^2 := by
    calc
      _ ≤ ‖inner ℂ u (Z u-Z₀ u)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖*‖Z u-Z₀ u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖*(r*‖u‖) := mul_le_mul_of_nonneg_left
        (((Z-Z₀).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hRadius (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hChangeLower := (abs_le.mp hChange).1
  have hExterior := weightedExteriorSchurCorrection_le C D W S hW hComm hCoercive u
  simp only [inner_sub_right,Complex.sub_re] at hChangeLower ⊢
  linarith only [hChangeLower,hExterior]

end PeriodicAcoustic.Class65
