import PeriodicAcoustic.Class52FiniteMatrix
import PeriodicAcoustic.Class52ExteriorDiagonal
import PeriodicAcoustic.Class52FiniteInertia
import PeriodicAcoustic.Class52MeanZeroGraph
import PeriodicAcoustic.ComplexFourierBandwidth

/-! The two exact finite comparisons and the whole positive exterior
exclude the closed energy window on the physical mean-zero graph. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

private def finiteTrial (F : Finset Index) (hF : ∀ r ∈ F, r 0 ≠ 0) :
    (F → ℂ) →ₗ[ℂ] meanZeroGraph :=
  let J := (lowGraph 0 F).subtype.comp (lowGraphCoordinateEquiv 0 F).symm.toLinearEquiv.toLinearMap
  J.codRestrict meanZeroGraph (fun z => (mem_meanZeroGraph_iff _).mpr (fun r hr =>
    (fourierGraphSupported_iff_mem_lowGraph F _).mpr
      ((lowGraphCoordinateEquiv 0 F).symm z).property r (fun h => hF r h hr)))

private theorem finiteTrial_coefficient (F : Finset Index) (hF : ∀ r ∈ F, r 0 ≠ 0)
    (z : F → ℂ) (r : F) :
    mFourierCoeff (formGraphValue 0 (finiteTrial F hF z).1) r = z r := by
  have he := congrFun ((lowGraphCoordinateEquiv 0 F).apply_symm_apply z) r
  change lowGraphCoordinates 0 F ((lowGraphCoordinateEquiv 0 F).symm z) r = z r at he
  rw [← he]
  exact (graphCoefficients_apply 0 F (finiteTrial F hF z).1 r).symm

private theorem finiteTrial_support (F : Finset Index) (hF : ∀ r ∈ F, r 0 ≠ 0)
    (z : F → ℂ) :
    ∀ r ∉ F, mFourierCoeff (formGraphValue 0 (finiteTrial F hF z).1) r = 0 :=
  (fourierGraphSupported_iff_mem_lowGraph F _).mpr ((lowGraphCoordinateEquiv 0 F).symm z).property

/-- The exact finite lower comparison includes the entire shifted
exterior, for arbitrary vectors in the physical form domain. -/
theorem finiteStencilForm_add_exterior_le (k : Phase) (γ₁ γ₂ e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) (F : Finset Index) (O : Fin 5 → Finset Index)
    (hO : ∀ j l, l ∈ O j → retainStencilOutput (squareStencil j) F l) :
    Real.pi^2*finiteStencilForm γ₁ γ₂ e F O (fun r => mFourierCoeff u.val r) +
      physicalStencilExterior γ₁ γ₂ e F u.val ≤
        (weakForm tensor.field u u).re-(Real.pi^2*e)*‖u.val‖^2 := by
  have h := weakForm_sub_energy_retained_split k γ₁ γ₂ e hk₀ hk₁ hk₂ u F O hO
  rw [mul_comm e (Real.pi^2)] at h
  convert h using 2
  unfold finiteStencilForm shiftedPhysicalStencilDiagonalTerm
  rw [Finset.sum_coe_sort F (fun r : Index =>
    (physicalStencilDiagonal γ₁ γ₂ r-e)*‖mFourierCoeff u.val r‖^2)]
  simp only [mul_add,Finset.mul_sum,finiteStencilRow_eq_restricted]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Matching endpoint inertia excludes every nonzero mean-zero weak
fibre eigenvector throughout the closed interval. The lower matrix
must have no zero eigenvalue. The exterior test uses all Fourier labels. -/
theorem not_exists_meanZero_weakFibre_of_endpoint_inertia
    (k : Phase) (γ₁ γ₂ l u e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (he : e ∈ Set.Icc l u)
    (F : Finset Index) (hF₀ : ∀ r ∈ F, r 0 ≠ 0)
    (hF₁ : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ u → r ∈ F)
    (O : Fin 5 → Finset Index)
    (hO : ∀ j s, s ∈ O j → retainStencilOutput (squareStencil j) F s)
    (hcount :
      {i | (finiteStencilMatrix_isHermitian γ₁ γ₂ l F
        (fun j => reachedStencilOutputs (squareStencil j) F)).eigenvalues i < 0}.ncard =
      {i | (finiteStencilMatrix_isHermitian γ₁ γ₂ u F O).eigenvalues i < 0}.ncard)
    (hLnonzero : ∀ i, (finiteStencilMatrix_isHermitian γ₁ γ₂ u F O).eigenvalues i ≠ 0) :
    ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val := by
  classical
  let OUpper := fun j => reachedStencilOutputs (squareStencil j) F
  obtain ⟨J,L,hNeg,hPos⟩ := Inertia.exists_matrix_inertia_comparisons
    (finiteStencilMatrix_isHermitian γ₁ γ₂ l F OUpper)
    (finiteStencilMatrix_isHermitian γ₁ γ₂ u F O) hcount hLnonzero
  let T := formPencil tensor.field tensor.boundedField (Real.pi^2*e) k
  let P := meanZeroCompression T
  have hs : T.toLinearMap.IsSymmetric :=
    Inertia.formPencil_symmetric _ _ tensor.field_symmetric _ _
  have hP : ∀ a b : meanZeroGraph, inner ℂ (P a) b = inner ℂ a (P b) := by
    intro a b
    change inner ℂ (meanZeroCompression T a) b = inner ℂ a (meanZeroCompression T b)
    rw [← inner_conj_symm, meanZeroCompression_inner, meanZeroCompression_inner,
      inner_conj_symm]
    exact hs a.1 b.1
  let JGraph := (finiteTrial F hF₀).comp J
  let C := (graphCoefficients 0 F).toLinearMap.comp meanZeroGraph.subtype
  let OGraph := L.comp C
  have hJ z (hz : z ≠ 0) : (inner ℂ (JGraph z) (P (JGraph z))).re < 0 := by
    let w := JGraph z
    let f := fibreChart k w.1
    have hCoeffs : (fun r : F => mFourierCoeff f.val r) = J z := by
      funext r
      rw [chart_value]
      exact finiteTrial_coefficient F hF₀ (J z) r
    have hSupport (r : Index) (hr : r ∉ F) : mFourierCoeff f.val r = 0 := by
      rw [chart_value]
      exact finiteTrial_support F hF₀ (J z) r hr
    have hEq := weakForm_sub_energy_eq_finiteStencilForm_of_supported
      k γ₁ γ₂ l hk₀ hk₁ hk₂ f F hSupport
    rw [hCoeffs,← finiteStencilMatrix_quadratic] at hEq
    have hShift := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.1 (sq_nonneg Real.pi))
      (sq_nonneg ‖f.val‖)
    have hStrict := mul_neg_of_pos_of_neg (sq_pos_of_pos Real.pi_pos) (hNeg z hz)
    rw [meanZeroCompression_inner,shiftedPencil_quadratic]
    change (weakForm tensor.field f f).re-(Real.pi^2*e)*‖f.val‖^2 < 0
    linarith only [hEq,hShift,hStrict]
  have hOPos w (hw : w ≠ 0) (hwO : OGraph w = 0) : 0 < (inner ℂ w (P w)).re := by
    let f := fibreChart k w.1
    have hMean : ZeroAxialMean f.val := by
      rw [chart_value]
      exact (mem_meanZeroGraph_iff _).mp w.property
    have hCoeff : (fun r : F => mFourierCoeff f.val r) = C w := by
      funext r
      rw [chart_value]
      exact (graphCoefficients_apply 0 F w.1 r).symm
    have hLower := finiteStencilForm_add_exterior_le k γ₁ γ₂ u hk₀ hk₁ hk₂ f F O hO
    rw [hCoeff,← finiteStencilMatrix_quadratic] at hLower
    have hShift := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.2 (sq_nonneg Real.pi))
      (sq_nonneg ‖f.val‖)
    rw [meanZeroCompression_inner,shiftedPencil_quadratic]
    change 0 < (weakForm tensor.field f f).re-(Real.pi^2*e)*‖f.val‖^2
    by_cases hC : C w = 0
    · have hOutside : ∃ r ∉ F, mFourierCoeff f.val r ≠ 0 := by
        by_contra! h
        apply hw
        apply Subtype.ext
        apply formGraph_zero_of_value_zero
        rw [← chart_value k w.1]
        apply value_eq_zero_of_coefficients
        intro r
        by_cases hr : r ∈ F
        · have h0 := congrFun hCoeff (⟨r,hr⟩ : F)
          simpa only [hC,Pi.zero_apply] using h0
        · exact h r hr
      have hExt := physicalStencilExterior_pos k γ₁ γ₂ u u hk₀ hk₁ hk₂ f F hMean le_rfl hF₁ hOutside
      simp only [hC,Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re] at hLower
      linarith only [hLower,hShift,hExt]
    · have hExt := physicalStencilExterior_nonneg γ₁ γ₂ u u F f.val hMean le_rfl hF₁
      have hz := mul_pos (sq_pos_of_pos Real.pi_pos) (hPos (C w) hC hwO)
      linarith only [hLower,hShift,hExt,hz]
  rintro ⟨f,hf,hfMean,hfWeak⟩
  let a : formGraph 0 := (fibreChart k).symm f
  have ha : fibreChart k a = f := (fibreChart k).apply_symm_apply _
  have hav : formGraphValue 0 a = f.val := (chart_value k a).symm.trans (congrArg FormVector.val ha)
  let v : meanZeroGraph := ⟨a, (mem_meanZeroGraph_iff a).mpr (hav ▸ hfMean)⟩
  have haT : T a = 0 := by
    apply ext_inner_left ℂ
    intro b
    rw [show T = formPencil tensor.field tensor.boundedField (Real.pi^2*e) k from rfl,
      inner_formPencil_physical,← chart_apply,← chart_apply,ha,← chart_value k b,hav,
      hfWeak,sub_self,inner_zero_right]
  have hvP : P v = 0 := by
    change meanZeroGraph.orthogonalProjectionOnto (T a) = 0
    rw [haT,map_zero]
  let PLinear : (↥meanZeroGraph) →ₗ[ℂ] (↥meanZeroGraph) := P.toLinearMap
  have hPLinear : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥meanZeroGraph) PLinear := by
    intro a b
    exact hP a b
  have hv : v = 0 := Inertia.kernel_zero_of_comparison (H := ↥meanZeroGraph)
    PLinear hPLinear JGraph OGraph hJ hOPos v hvP
  apply hf
  rw [← hav,show a = 0 from congrArg Subtype.val hv,map_zero]

end PeriodicAcoustic.Class52
