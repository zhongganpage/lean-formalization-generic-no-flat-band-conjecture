import PeriodicAcoustic.Class65MiddleCrossNorm
import PeriodicAcoustic.Class65MiddleExteriorPositive
import PeriodicAcoustic.Class65MiddleLiteralSchur
import PeriodicAcoustic.Class63FiniteLiftSchurSection

/-! A positive half-dimensional subspace of the archive lower matrix
gives a uniform positive trial of half the total finite block dimension. -/

noncomputable section

open scoped InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

theorem exteriorOperator_isSelfAdjoint (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) : IsSelfAdjoint (r.exteriorOperator e T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hLin : (r.exteriorOperator e T).toLinearMap = (r.exteriorMatrix e T).toEuclideanLin := rfl
  have hAdj : (r.exteriorOperator e T).adjoint.toLinearMap =
      ((r.exteriorMatrix e T)ᴴ).toEuclideanLin := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,← hLin,ContinuousLinearMap.adjoint_toLinearMap]
  apply ContinuousLinearMap.ext
  intro x
  change (r.exteriorOperator e T).adjoint.toLinearMap x = (r.exteriorOperator e T).toLinearMap x
  rw [hAdj,(r.exteriorMatrix_isHermitian e T).eq,hLin]

set_option maxRecDepth 4096 in
theorem exists_literalAnnulus_positiveBlock (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false) (e : ℝ)
    (T : Finset TransverseIndex) (hDisj : Disjoint r.literalMiddleAnnulusCore T)
    (he : e ∈ r.energies)
    (P₀ : Submodule ℂ (ExteriorSpace r.literalMiddleAnnulusCore))
    (hDim : Module.finrank ℂ P₀ = 4*r.literalMiddleAnnulusCore.card)
    (δ : ℝ) (hδ : 0 < δ) (hPad : δ ≤ (r.pad : ℝ))
    (hCore : ∀ u : P₀, δ*‖u.val‖^2 ≤
      (inner ℂ u.val ((r.annulusLowerMatrix r.literalMiddleAnnulusCore).toEuclideanLin u.val)).re) :
    let F := r.literalMiddleAnnulusCore
    let C := annulusExteriorCross F T
    ∃ P : Submodule ℂ (ExteriorSpace F × ExteriorSpace T),
      Module.finrank ℂ P = 4*F.card+4*T.card ∧
      ∀ w : P, liftSchurUniformGap δ (14 / (r.pad : ℝ))*(‖w.val.1‖^2+‖w.val.2‖^2) ≤
        (inner ℂ w.val.1 (r.exteriorOperator e F w.val.1+C w.val.2)).re +
        (inner ℂ w.val.2 (C.adjoint w.val.1+r.exteriorOperator e T w.val.2)).re := by
  intro F C
  obtain ⟨D,hD,hInv,hSchur⟩ := r.exists_literalExteriorEquiv_and_lowerSchur hr hInertia e T hDisj he
  let Q := D.symm.toContinuousLinearMap.comp C.adjoint
  have hDQ : (r.exteriorOperator e T).comp Q = C.adjoint := by
    rw [← hD]
    apply ContinuousLinearMap.ext
    intro x
    exact D.apply_symm_apply (C.adjoint x)
  have hQ : ‖Q‖ ≤ 14/(r.pad : ℝ) := by
    calc
      _ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖C.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (r.pad : ℝ)⁻¹*14 := by
        change ‖D.symm.toContinuousLinearMap‖ * ‖(annulusExteriorCross F T).adjoint‖ ≤ _
        rw [annulusExteriorCross_adjoint_eq_swap]
        exact mul_le_mul hInv (norm_annulusExteriorCross_le_fourteen T F) (norm_nonneg _)
          (inv_nonneg.mpr ((le_of_lt hδ).trans hPad))
      _ = _ := by rw [div_eq_mul_inv,mul_comm]
  let J := P₀.subtype
  let K := r.positiveExteriorInsert T
  let I := liftSchurTrial J K Q
  have hI : Function.Injective I :=
    liftSchurTrial_injective J K Q Subtype.val_injective (r.positiveExteriorInsert_injective T)
  have hDimK : Module.finrank ℂ (EuclideanSpace ℂ (r.PositiveExteriorIndex T)) = 4*T.card := by
    rw [finrank_euclideanSpace]
    exact r.positiveAnnulusRows_card T
  refine ⟨I.range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hI,Module.finrank_prod,hDim,hDimK]
  intro w
  obtain ⟨⟨u,v⟩,hw⟩ := LinearMap.mem_range.mp w.prop
  rw [← hw]
  have hP (u : P₀) : δ*‖J u‖^2 ≤
      (inner ℂ (J u) (r.exteriorOperator e F (J u)-C (Q (J u)))).re :=
    (hCore u).trans (hSchur (J u))
  have hExt (v : EuclideanSpace ℂ (r.PositiveExteriorIndex T)) :
      δ*‖K v‖^2 ≤ (inner ℂ (K v) (r.exteriorOperator e T (K v))).re :=
    (mul_le_mul_of_nonneg_right hPad (sq_nonneg _)).trans
      (r.literalExterior_positiveExteriorInsert hr hInertia e T hDisj he v)
  have hQsq := pow_le_pow_left₀ (norm_nonneg Q) hQ 2
  have hGap : liftSchurUniformGap δ (14/(r.pad : ℝ)) ≤ δ/(2*(1+‖Q‖^2)) := by
    apply div_le_div_of_nonneg_left hδ.le (by positivity)
    linarith only [hQsq]
  exact (mul_le_mul_of_nonneg_right hGap (by positivity)).trans
    (liftSchurTrial_gap (r.exteriorOperator e F) C (r.exteriorOperator e T) Q
      (r.exteriorOperator_isSelfAdjoint e T) hDQ J K δ hδ.le hP hExt (u,v))

end PeriodicAcoustic.Class65.MiddleWindowRow
