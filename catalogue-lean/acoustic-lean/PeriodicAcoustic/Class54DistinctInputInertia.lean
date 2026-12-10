import PeriodicAcoustic.Class52InertiaTail

/-! The two finite comparisons can use different input sets. This
allows the lower comparison to retain additional exterior stencil rows. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Inertia

private theorem set_ncard_eq_card {α : Type*} (s : Set α) [Fintype s] :
    s.ncard = Fintype.card s := by
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]

/-- Match trial coordinates against negative observations even when the
two Hermitian matrices act on coordinate spaces of different sizes. -/
theorem exists_matrix_inertia_comparisons_between {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {U : Matrix ι ι ℂ} {L : Matrix κ κ ℂ} (hU : U.IsHermitian) (hL : L.IsHermitian)
    (hcount : {i | hU.eigenvalues i < 0}.ncard = {i | hL.eigenvalues i < 0}.ncard)
    (hUzero : ∀ i, hU.eigenvalues i ≠ 0) (hLzero : ∀ i, hL.eigenvalues i ≠ 0) :
    ∃ (J : ({i // hU.eigenvalues i < 0} → ℂ) →ₗ[ℂ] (ι → ℂ))
      (O : (κ → ℂ) →ₗ[ℂ] ({i // hU.eigenvalues i < 0} → ℂ)),
      (∀ z, z ≠ 0 → (star (J z) ⬝ᵥ U *ᵥ J z).re < 0) ∧
      (∀ x, x ≠ 0 → O x = 0 → 0 < (star x ⬝ᵥ L *ᵥ x).re) := by
  classical
  obtain ⟨J,_,hJ,_⟩ := exists_matrix_inertia_comparisons hU hU rfl hUzero
  obtain ⟨_,O,_,hO⟩ := exists_matrix_inertia_comparisons hL hL rfl hLzero
  let p : {i // hU.eigenvalues i < 0} ≃ {i // hL.eigenvalues i < 0} :=
    Fintype.equivOfCardEq ((set_ncard_eq_card {i : ι | hU.eigenvalues i < 0}).symm.trans
      (hcount.trans (set_ncard_eq_card {i : κ | hL.eigenvalues i < 0})))
  let pull : ({i // hL.eigenvalues i < 0} → ℂ) →ₗ[ℂ] ({i // hU.eigenvalues i < 0} → ℂ) :=
    {toFun := fun y i => y (p i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  refine ⟨J,pull.comp O,hJ,?_⟩
  intro x hx hxO
  apply hO x hx
  funext i
  have hi := congrFun hxO (p.symm i)
  change O x (p (p.symm i)) = 0 at hi
  simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using hi

end PeriodicAcoustic.Inertia

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

private def trialIntoMeanZeroGraph (F : Finset Index) (hF : ∀ r ∈ F, r 0 ≠ 0) :
    (F → ℂ) →ₗ[ℂ] meanZeroGraph :=
  let J := (lowGraph 0 F).subtype.comp (lowGraphCoordinateEquiv 0 F).symm.toLinearEquiv.toLinearMap
  J.codRestrict meanZeroGraph (fun z => (mem_meanZeroGraph_iff _).mpr (fun r hr =>
    (fourierGraphSupported_iff_mem_lowGraph F _).mpr
      ((lowGraphCoordinateEquiv 0 F).symm z).property r (fun h => hF r h hr)))

private theorem trialIntoMeanZeroGraph_coefficients (k : Phase) (F : Finset Index)
    (hF : ∀ r ∈ F, r 0 ≠ 0) (z : F → ℂ) :
    let f := fibreChart k (trialIntoMeanZeroGraph F hF z).1
    (∀ r ∉ F, mFourierCoeff f.val r = 0) ∧ (fun r : F => mFourierCoeff f.val r) = z := by
  dsimp only
  constructor
  · intro r hr
    rw [chart_value]
    exact (fourierGraphSupported_iff_mem_lowGraph F _).mpr
      ((lowGraphCoordinateEquiv 0 F).symm z).property r hr
  · funext r
    rw [chart_value]
    have he := congrFun ((lowGraphCoordinateEquiv 0 F).apply_symm_apply z) r
    change lowGraphCoordinates 0 F ((lowGraphCoordinateEquiv 0 F).symm z) r = z r at he
    rw [← he]
    exact (graphCoefficients_apply 0 F (trialIntoMeanZeroGraph F hF z).1 r).symm

/-- A positive finite lower value for every nonzero observed coefficient
vector gives strict physical positivity on the corresponding observed
complement. A state with no observed coefficients is controlled by the
positive exterior diagonal. -/
theorem weakForm_sub_energy_pos_of_retained_comparison (k : Phase) (γ₁ γ₂ u e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (he : e ≤ u) (f : FormVector k) (hf : f.val ≠ 0) (hMean : ZeroAxialMean f.val)
    (F : Finset Index)
    (hF : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ u → r ∈ F)
    (O : Fin 5 → Finset Index) (hO : ∀ j s, s ∈ O j → retainStencilOutput (squareStencil j) F s)
    (hPos : let z : F → ℂ := fun r => mFourierCoeff f.val r
      z ≠ 0 → 0 < finiteStencilForm γ₁ γ₂ u F O z) :
    0 < (weakForm tensor.field f f).re - (Real.pi^2*e)*‖f.val‖^2 := by
  classical
  let z : F → ℂ := fun r => mFourierCoeff f.val r
  have hLower := finiteStencilForm_add_exterior_le k γ₁ γ₂ u hk₀ hk₁ hk₂ f F O hO
  change Real.pi^2*finiteStencilForm γ₁ γ₂ u F O z + _ ≤ _ at hLower
  have hShift := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg Real.pi))
    (sq_nonneg ‖f.val‖)
  by_cases hz : z = 0
  · have hOut : ∃ r ∉ F, mFourierCoeff f.val r ≠ 0 := by
      by_contra! hAll
      apply hf
      apply value_eq_zero_of_coefficients
      intro r
      by_cases hr : r ∈ F
      · exact congrFun hz ⟨r,hr⟩
      · exact hAll r hr
    have hExt := physicalStencilExterior_pos k γ₁ γ₂ u u hk₀ hk₁ hk₂ f F hMean le_rfl hF hOut
    rw [hz,← finiteStencilMatrix_quadratic] at hLower
    simp only [Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re] at hLower
    linarith only [hLower,hShift,hExt]
  · have hExt := physicalStencilExterior_nonneg γ₁ γ₂ u u F f.val hMean le_rfl hF
    have hStrict := mul_pos (sq_pos_of_pos Real.pi_pos) (hPos hz)
    linarith only [hLower,hShift,hExt,hStrict]

/-- The Class 54 and Class 55 bracket, with independent upper and lower
forward Fourier sets. The entire exterior remains controlled by the
lower retained diagonal. -/
theorem not_exists_meanZero_weakFibre_of_distinct_endpoint_inertia
    (k : Phase) (γ₁ γ₂ l u e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (he : e ∈ Set.Icc l u)
    (FU FL : Finset Index) (hFU : ∀ r ∈ FU, r 0 ≠ 0)
    (hFL : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ u → r ∈ FL)
    (O : Fin 5 → Finset Index)
    (hO : ∀ j s, s ∈ O j → retainStencilOutput (squareStencil j) FL s)
    (hcount :
      {i | (finiteStencilMatrix_isHermitian γ₁ γ₂ l FU
        (fun j => reachedStencilOutputs (squareStencil j) FU)).eigenvalues i < 0}.ncard =
      {i | (finiteStencilMatrix_isHermitian γ₁ γ₂ u FL O).eigenvalues i < 0}.ncard)
    (hUnonzero : ∀ i, (finiteStencilMatrix_isHermitian γ₁ γ₂ l FU
        (fun j => reachedStencilOutputs (squareStencil j) FU)).eigenvalues i ≠ 0)
    (hLnonzero : ∀ i, (finiteStencilMatrix_isHermitian γ₁ γ₂ u FL O).eigenvalues i ≠ 0) :
    ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val := by
  classical
  let OUpper := fun j => reachedStencilOutputs (squareStencil j) FU
  obtain ⟨J,L,hNeg,hPos⟩ := Inertia.exists_matrix_inertia_comparisons_between
    (finiteStencilMatrix_isHermitian γ₁ γ₂ l FU OUpper)
    (finiteStencilMatrix_isHermitian γ₁ γ₂ u FL O) hcount hUnonzero hLnonzero
  let T := formPencil tensor.field tensor.boundedField (Real.pi^2*e) k
  let P := meanZeroCompression T
  let PLinear : (↥meanZeroGraph) →ₗ[ℂ] (↥meanZeroGraph) := P.toLinearMap
  have hs : T.toLinearMap.IsSymmetric :=
    Inertia.formPencil_symmetric _ _ tensor.field_symmetric _ _
  have hP : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥meanZeroGraph) PLinear := by
    intro a b
    change inner ℂ (meanZeroCompression T a) b = inner ℂ a (meanZeroCompression T b)
    rw [← inner_conj_symm, meanZeroCompression_inner, meanZeroCompression_inner,
      inner_conj_symm]
    exact hs a.1 b.1
  let JGraph := (trialIntoMeanZeroGraph FU hFU).comp J
  let C := (graphCoefficients 0 FL).toLinearMap.comp meanZeroGraph.subtype
  let OGraph := L.comp C
  have hJ z (hz : z ≠ 0) : (inner ℂ (JGraph z) (P (JGraph z))).re < 0 := by
    let f := fibreChart k (JGraph z).1
    have ⟨hSupport,hCoeffs⟩ := trialIntoMeanZeroGraph_coefficients k FU hFU (J z)
    change (fun r : FU => mFourierCoeff f.val r) = J z at hCoeffs
    have hEq := weakForm_sub_energy_eq_finiteStencilForm_of_supported
      k γ₁ γ₂ l hk₀ hk₁ hk₂ f FU hSupport
    rw [hCoeffs,← finiteStencilMatrix_quadratic] at hEq
    have hShift := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.1 (sq_nonneg Real.pi))
      (sq_nonneg ‖f.val‖)
    have hStrict := mul_neg_of_pos_of_neg (sq_pos_of_pos Real.pi_pos) (hNeg z hz)
    rw [meanZeroCompression_inner,shiftedPencil_quadratic]
    change (weakForm tensor.field f f).re-(Real.pi^2*e)*‖f.val‖^2 < 0
    linarith only [hEq,hShift,hStrict]
  have hOPos w (hw : w ≠ 0) (hwO : OGraph w = 0) : 0 < (inner ℂ w (P w)).re := by
    let f := fibreChart k w.1
    have hfv : f.val ≠ 0 := by
      intro h
      apply hw
      apply Subtype.ext
      exact formGraph_zero_of_value_zero 0 w.1 ((chart_value k w.1).symm.trans h)
    have hMean : ZeroAxialMean f.val := by
      rw [chart_value]
      exact (mem_meanZeroGraph_iff _).mp w.property
    have hCoeff : (fun r : FL => mFourierCoeff f.val r) = C w := by
      funext r
      rw [chart_value]
      exact (graphCoefficients_apply 0 FL w.1 r).symm
    rw [meanZeroCompression_inner,shiftedPencil_quadratic]
    apply weakForm_sub_energy_pos_of_retained_comparison k γ₁ γ₂ u e hk₀ hk₁ hk₂ he.2
      f hfv hMean FL hFL O hO
    change (fun r : FL => mFourierCoeff f.val r) ≠ 0 →
      0 < finiteStencilForm γ₁ γ₂ u FL O (fun r : FL => mFourierCoeff f.val r)
    rw [hCoeff,← finiteStencilMatrix_quadratic]
    exact fun hC => hPos (C w) hC hwO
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
  have hv : v = 0 := Inertia.kernel_zero_of_comparison (H := ↥meanZeroGraph)
    PLinear hP JGraph OGraph hJ hOPos v hvP
  apply hf
  rw [← hav,show a = 0 from congrArg Subtype.val hv,map_zero]

end PeriodicAcoustic.Class52
