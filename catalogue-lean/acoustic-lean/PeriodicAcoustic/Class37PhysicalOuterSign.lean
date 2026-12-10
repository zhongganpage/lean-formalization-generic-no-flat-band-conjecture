import PeriodicAcoustic.Class37OuterAxialGap
import PeriodicAcoustic.Class35AxialSectors

/-! The physical outer sign test acts isometrically on the exterior and
reduces the linked weak form to its two one-sign diagonal blocks. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43

attribute [local instance] circleHaarMeasureSpace

abbrev positiveAxialPart := axialSectorGraphProjection 0 1
abbrev negativeAxialPart := axialSectorGraphProjection 0 (-1)

def outerAxialSign (u : formGraph 0) : formGraph 0 :=
  positiveAxialPart u-negativeAxialPart u

private theorem outer_axial_coeff_zero {N : ℕ} {u : formGraph 0}
    (hu : axialBandGraphProjection N u = 0) {n : Index} (hn : |n 0| ≤ (N : ℤ)) :
    mFourierCoeff (formGraphValue 0 u) n = 0 := by
  have he := axialBandGraphProjection_value_coeff N u n
  rw [hu,map_zero,← coefficientCLM_apply,map_zero,ite_eq_left hn] at he
  exact he.symm

theorem positiveAxialPart_outerSupport {N : ℕ} {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 (positiveAxialPart u)) := by
  intro n hn
  simp only [axialSectorGraphProjection_value_coeff,axialSectorLabel_eq_pos_iff]
  by_cases hp : 0 < n 0
  · rw [ite_eq_left hp,outer_axial_coeff_zero hu]
    rw [abs_of_pos hp]
    exact le_of_not_gt hn
  · rw [ite_eq_right hp]

theorem negativeAxialPart_outerSupport {N : ℕ} {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    AxialL2SupportedOn (Iio (-(N : ℤ))) (formGraphValue 0 (negativeAxialPart u)) := by
  intro n hn
  simp only [axialSectorGraphProjection_value_coeff,axialSectorLabel_eq_neg_iff]
  by_cases hp : n 0 < 0
  · rw [ite_eq_left hp,outer_axial_coeff_zero hu]
    rw [abs_of_neg hp,neg_le]
    exact le_of_not_gt hn
  · rw [ite_eq_right hp]

private theorem graph_eq_of_value_coeff {u v : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n = mFourierCoeff (formGraphValue 0 v) n) : u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem positive_negative_axialParts_sum {N : ℕ} {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    positiveAxialPart u+negativeAxialPart u = u := by
  apply graph_eq_of_value_coeff
  intro n
  simp_rw [← coefficientCLM_apply n]
  simp only [map_add,coefficientCLM_apply,axialSectorGraphProjection_value_coeff,
    axialSectorLabel_eq_pos_iff,axialSectorLabel_eq_neg_iff]
  rcases lt_trichotomy (n 0) 0 with h | h | h
  · simp [h,not_lt_of_gt h]
  · simp only [h,lt_self_iff_false,ite_false,add_zero]
    exact (outer_axial_coeff_zero hu (by simp [h])).symm
  · simp [h,not_lt_of_gt h]

theorem outerAxialSign_preserves_outer {N : ℕ} {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    axialBandGraphProjection N (outerAxialSign u) = 0 := by
  apply graph_eq_of_value_coeff
  intro n
  rw [axialBandGraphProjection_value_coeff,map_zero,← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · rw [ite_eq_left hn,outerAxialSign,map_sub,← coefficientCLM_apply,map_sub]
    simp only [coefficientCLM_apply,axialSectorGraphProjection_value_coeff,outer_axial_coeff_zero hu hn,ite_self,sub_zero]
  · rw [ite_eq_right hn]

theorem outerAxialSign_value_norm {N : ℕ} {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    ‖formGraphValue 0 (outerAxialSign u)‖ = ‖formGraphValue 0 u‖ := by
  let f := formGraphValue 0 (positiveAxialPart u)
  let g := formGraphValue 0 (negativeAxialPart u)
  have hsep : Disjoint (Ioi (N : ℤ)) (Iio (-(N : ℤ))) := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    change (N : ℤ) < i at hi
    change i < -(N : ℤ) at hj
    omega
  have hfg : inner ℂ f g = 0 := inner_eq_zero_of_disjoint_axialSupport hsep
    (positiveAxialPart_outerSupport hu) (negativeAxialPart_outerSupport hu)
  have hgf : inner ℂ g f = 0 := by rw [← inner_conj_symm, hfg,map_zero]
  have he : f+g = formGraphValue 0 u := by
    simpa only [f,g,map_add] using congrArg (formGraphValue 0) (positive_negative_axialParts_sum hu)
  rw [← he]
  change ‖formGraphValue 0 (positiveAxialPart u-negativeAxialPart u)‖ = _
  rw [map_sub]
  change ‖f-g‖ = ‖f+g‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ),inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    hfg,hgf,sub_zero,add_zero,zero_sub,sub_neg_eq_add,zero_add]

/-- All exterior signed estimates reduce to the difference of the two
diagonal imaginary parts once opposite Fourier signs decouple. -/
theorem stationaryField_outerSign_pairing
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    inner ℂ (outerAxialSign u) (P u) =
      inner ℂ (positiveAxialPart u) (P (positiveAxialPart u)) -
      inner ℂ (negativeAxialPart u) (P (negativeAxialPart u)) := by
  let P := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
  have hcross := stationaryField_linkedPencil_opposite_outer_zero α hα G hG b c hA hB E s hdegree hMN
    (negativeAxialPart_outerSupport hu) (positiveAxialPart_outerSupport hu)
  change inner ℂ (outerAxialSign u) (P u) = _
  calc
    _ = inner ℂ (outerAxialSign u) (P (positiveAxialPart u+negativeAxialPart u)) := by
      rw [positive_negative_axialParts_sum hu]
    _ = _ := by
      have hn : inner ℂ (negativeAxialPart u) (P (positiveAxialPart u)) = 0 := hcross.1
      have hp : inner ℂ (positiveAxialPart u) (P (negativeAxialPart u)) = 0 := hcross.2
      simp only [outerAxialSign,map_add,inner_sub_left,inner_add_right,hn,hp,sub_zero,zero_sub,
        ← sub_eq_add_neg]
      rfl

private theorem real_axial_multiplier_inner_swap (α : Cell → ℝ) (hα : Continuous α) (f g : CellL2) :
    inner ℂ (axialProfileMultiplier α hα f) g = inner ℂ f (axialProfileMultiplier α hα g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g] with x hf hg
  change inner ℂ ((axialProfileMultiplier α hα f) x) (g x) = inner ℂ (f x) ((axialProfileMultiplier α hα g) x)
  change (axialProfileMultiplier α hα f) x = (α x : ℂ)*f x at hf
  change (axialProfileMultiplier α hα g) x = (α x : ℂ)*g x at hg
  rw [hf,hg]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- At pure imaginary linked height, the diagonal imaginary value is
exactly the physical (D₀α+αD₀) anticommutator. -/
theorem stationaryField_linkedPencil_im_diagonal
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E τ : ℝ) (u : formGraph 0) :
    (inner ℂ u (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)) u)).im =
      τ*((inner ℂ (formGraphGrad 0 0 u) (axialProfileMultiplier α hα (formGraphValue 0 u))).re +
        (inner ℂ (formGraphValue 0 u) (axialProfileMultiplier α hα (formGraphGrad 0 0 u))).re) := by
  let H := formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0)
  have hH : (inner ℂ u (H u)).im = 0 := by
    have hs := Inertia.formPencil_symmetric (stationaryField 0 G c) hB
      (stationaryField_symmetric 0 G c hG) E (linkedPhase b c 0) u u
    change inner ℂ (H u) u = inner ℂ u (H u) at hs
    have h := congrArg Complex.im ((inner_conj_symm (H u) u).trans hs)
    simp only [Complex.conj_im] at h
    linarith
  let M := axialProfileMultiplier α hα
  have hM (f : CellL2) : (inner ℂ f (M f)).im = 0 := by
    have h := congrArg Complex.im ((inner_conj_symm (M f) f).trans (real_axial_multiplier_inner_swap α hα f f))
    simp only [Complex.conj_im] at h
    linarith
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E _ u u]
  change (inner ℂ u (H u) +
    inner ℂ (axialShiftedMomentum (conj ((τ : ℂ)*Complex.I)) u) (M (axialShiftedMomentum ((τ : ℂ)*Complex.I) u))).im =
      τ*((inner ℂ (formGraphGrad 0 0 u) (M (formGraphValue 0 u))).re +
        (inner ℂ (formGraphValue 0 u) (M (formGraphGrad 0 0 u))).re)
  simp only [axialShiftedMomentum,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_conj,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,hH,hM]
  ring

end PeriodicAcoustic.Class37
