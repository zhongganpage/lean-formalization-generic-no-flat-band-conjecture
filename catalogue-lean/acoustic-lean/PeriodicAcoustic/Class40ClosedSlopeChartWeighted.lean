import PeriodicAcoustic.Class40ClosedSlopeChart

/-! Exact divergence-form transport for a marked chart preserving the
closed form's periods. The inverse Jacobian weights both mass and form. -/

noncomputable section

open Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem shiftedProduct_matrix_succ (η : Fin 2 → TransverseCell → ℝ)
    (σ : Cell → ℝ) (x : Cell) (i : Fin 2) (j : Fin 3) :
    displacementMatrix (axialShiftedProductDisplacement η σ) x i.succ j =
      paddedTransverseMatrix 1 (transverseDisplacementMatrix η (transversePoint x)) i.succ j := by
  have he := congrFun (congrFun (transverseProductDisplacement_matrix η x) i.succ) j
  exact he

private theorem shiftedProduct_matrix_zero_zero (η : Fin 2 → TransverseCell → ℝ)
    {σ : Cell → ℝ} (hσ : TransverseFunction σ) (x : Cell) :
    displacementMatrix (axialShiftedProductDisplacement η σ) x 0 0 = 1 := by
  change (if (0 : Fin 3) = 0 then 1 else 0)+realCoordinateDeriv 0 σ x = 1
  simp only [ite_true,transverse_firstDerivative hσ,add_zero]

private theorem shiftedProduct_matrix_col_zero (η : Fin 2 → TransverseCell → ℝ)
    {σ : Cell → ℝ} (hσ : TransverseFunction σ) (x : Cell) (i : Fin 3) :
    displacementMatrix (axialShiftedProductDisplacement η σ) x i 0 =
      if i = 0 then 1 else 0 := by
  refine Fin.cases (by simpa only [ite_true] using shiftedProduct_matrix_zero_zero η hσ x)
    (fun j => ?_) i
  rw [shiftedProduct_matrix_succ,paddedTransverseMatrix_succ_zero,ite_eq_right (Fin.succ_ne_zero j)]

/-- An axial shift depending only on transverse variables does not
change the volume weight of the transverse product chart. -/
theorem axialShiftedProductDisplacement_jacobian (η : Fin 2 → TransverseCell → ℝ)
    {σ : Cell → ℝ} (hσ : TransverseFunction σ) (x : Cell) :
    displacementJacobian (axialShiftedProductDisplacement η σ) x =
      displacementJacobian (transverseProductDisplacement η) x := by
  rw [transverseProductDisplacement_jacobian]
  let M := transverseDisplacementMatrix η (transversePoint x)
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix (axialShiftedProductDisplacement η σ) x
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have h00 : D 0 0 = 1 := shiftedProduct_matrix_zero_zero η hσ x
  have hbot (i : Fin 2) (j : Fin 3) : D i.succ j = paddedTransverseMatrix 1 M i.succ j :=
    shiftedProduct_matrix_succ η σ x i j
  change |D.det| = |M.det|
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [h1,h2,hbot,h00,paddedTransverseMatrix_succ_zero,paddedTransverseMatrix_succ_succ,
    mul_zero,zero_mul,one_mul,sub_zero,add_zero]

private theorem real_coordinate_hasDerivAt_translate {u : Cell → ℝ}
    (hu : ContDiff ℝ ∞ (u ∘ torusProjection)) (x : Cell) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => u (x+coordinateShift j t)) (realCoordinateDeriv j u x) 0 := by
  have hs : SmoothPeriodicScalar (fun x => (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  have h := hs.hasDerivAt_translate x j 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hs j] at h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hr

private theorem closedChartForward_col_zero (η : Fin 2 → TransverseCell → ℝ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (c : TransversePhase) (x : Cell) (i : Fin 3) :
    displacementMatrix (closedChartForward η ψ c) x i 0 = if i = 0 then 1 else 0 := by
  apply shiftedProduct_matrix_col_zero
  intro x y h
  have he : transversePoint x = transversePoint y := funext fun j => h j.succ (Fin.succ_ne_zero j)
  dsimp only
  rw [hp x y h,he]

/-- The axial component of a pushed-forward horizontal direction is
(c) acting on the new transverse direction. The source's exact part
cancels the derivative of the axial shift. -/
theorem closedChartForward_horizontal_axial (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    {ψ : Cell → ℝ} (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (c : TransversePhase)
    (x : Cell) (j : Fin 2) :
    displacementMatrix (closedChartForward η ψ c) x 0 j.succ +
        (c j+realCoordinateDeriv j.succ ψ x) =
      ∑ m, c m*transverseDisplacementMatrix η (transversePoint x) m j := by
  let a (m : Fin 2) (z : Cell) := η m (transversePoint z)
  let σ (z : Cell) := -ψ z+∑ m, c m*a m z
  have hη' (m : Fin 2) : ContDiff ℝ ∞ (a m ∘ torusProjection) :=
    transverseProductDisplacement_smooth η hη m.succ
  have hD (m : Fin 2) :
      realCoordinateDeriv j.succ (a m) x =
        transverseDisplacementMatrix η (transversePoint x) m j - if m = j then 1 else 0 := by
    have he := shiftedProduct_matrix_succ η σ x m j.succ
    rw [paddedTransverseMatrix_succ_succ] at he
    change (if m.succ = j.succ then 1 else 0) + realCoordinateDeriv j.succ (a m) x = _ at he
    simpa only [Fin.succ_inj] using (eq_sub_of_add_eq' he)
  have hs : HasDerivAt (fun t : ℝ => ∑ m, c m*a m (x+coordinateShift j.succ t))
      (∑ m, c m*realCoordinateDeriv j.succ (a m) x) 0 :=
    HasDerivAt.fun_sum (fun m _ => (real_coordinate_hasDerivAt_translate (hη' m) x j.succ).const_mul (c m))
  have hσ := ((real_coordinate_hasDerivAt_translate hψ x j.succ).neg.add hs).deriv
  change realCoordinateDeriv j.succ σ x = _ at hσ
  change (if (0 : Fin 3) = j.succ then 1 else 0) + realCoordinateDeriv j.succ σ x +
      (c j+realCoordinateDeriv j.succ ψ x) = _
  rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero j)),zero_add,hσ]
  simp_rw [hD,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,mul_one]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j)]
  ring

private def chartHorizontalFrame (c : TransversePhase) : Matrix (Fin 3) (Fin 2) ℝ :=
  fun i j => horizontalLift c j i

private theorem chartFrame_matrix (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (c : TransversePhase) (x : Cell) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix (closedChartForward η ψ c) x
    let θ : TransversePhase := fun j => c j+realCoordinateDeriv j.succ ψ x
    D*chartHorizontalFrame θ =
      chartHorizontalFrame c*transverseDisplacementMatrix η (transversePoint x) := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix (closedChartForward η ψ c) x
  let θ : TransversePhase := fun j => c j+realCoordinateDeriv j.succ ψ x
  let M := transverseDisplacementMatrix η (transversePoint x)
  change D*chartHorizontalFrame θ = chartHorizontalFrame c*M
  ext i j
  have hLeft (i : Fin 3) : (D*chartHorizontalFrame θ) i j = D i 0*θ j+D i j.succ := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [chartHorizontalFrame,horizontalLift,Fin.cases_zero,Fin.cases_succ,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hcol (i : Fin 3) : D i 0 = if i = 0 then 1 else 0 := closedChartForward_col_zero η hp c x i
  rw [hLeft]
  refine Fin.cases ?_ (fun l => ?_) i
  · rw [hcol,ite_eq_left rfl,one_mul,add_comm,Matrix.mul_apply]
    exact closedChartForward_horizontal_axial η hη hψ c x j
  · rw [hcol,ite_eq_right (Fin.succ_ne_zero l),zero_mul,zero_add,Matrix.mul_apply]
    have hBot : D l.succ j.succ = M l j := by
      change displacementMatrix (closedChartForward η ψ c) x l.succ j.succ = M l j
      rw [closedChartForward,shiftedProduct_matrix_succ,paddedTransverseMatrix_succ_succ]
    rw [hBot]
    simp only [chartHorizontalFrame,horizontalLift,Fin.cases_succ,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private def chartAxialMatrix (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then a else 0

private theorem closed_tensor_matrix_eq (α : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (θ : TransversePhase) (i j : Fin 3) :
    (if i = 0 ∧ j = 0 then α else 0) +
      ∑ l, ∑ m, horizontalLift θ l i*G l m*horizontalLift θ m j =
      (chartAxialMatrix α + (chartHorizontalFrame θ*G)*(chartHorizontalFrame θ)ᵀ) i j := by
  simp only [Matrix.add_apply,chartAxialMatrix,Matrix.mul_apply,Matrix.transpose_apply,
    chartHorizontalFrame,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun m l => horizontalLift θ l i * G l m * horizontalLift θ m j)]

private theorem chartAxialMatrix_push (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (hD : ∀ i, D i 0 = if i = 0 then 1 else 0) :
    (D*chartAxialMatrix a)*Dᵀ = chartAxialMatrix a := by
  ext i j
  have hLeft (p : Fin 3) : (D*chartAxialMatrix a) i p = if p = 0 then D i 0*a else 0 := by
    rw [Matrix.mul_apply]
    by_cases hp : p = 0
    · subst p
      simp only [chartAxialMatrix,and_true,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    · simp [chartAxialMatrix,hp]
  rw [Matrix.mul_apply]
  simp_rw [hLeft,Matrix.transpose_apply,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ 0),hD i,hD j]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [chartAxialMatrix,hi,hj]

set_option maxHeartbeats 1000000 in
/-- The principal coefficient identity holds at every point, including
all mixed entries and the generally variable axial coefficient. -/
theorem closedChartForward_matrix_congruence (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (α : Cell → ℝ) (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (x : Cell) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix (closedChartForward η ψ c) x
    (D * Matrix.of (closedSlopeField α G c ψ x)) * Dᵀ =
      Matrix.of (stationaryField (fun _ => α x) (fun _ => C) c x) := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix (closedChartForward η ψ c) x
  let M := transverseDisplacementMatrix η (transversePoint x)
  let θ : TransversePhase := fun j => c j+realCoordinateDeriv j.succ ψ x
  let H := chartHorizontalFrame θ
  let K := chartHorizontalFrame c
  have hSource : Matrix.of (closedSlopeField α G c ψ x) =
      chartAxialMatrix (α x) + (H*G (transversePoint x))*Hᵀ := by
    ext i j
    exact closed_tensor_matrix_eq (α x) (G (transversePoint x)) θ i j
  have hTarget : Matrix.of (stationaryField (fun _ => α x) (fun _ => C) c x) =
      chartAxialMatrix (α x) + (K*C)*Kᵀ := by
    ext i j
    exact closed_tensor_matrix_eq (α x) C c i j
  have hM : (M*G (transversePoint x))*Mᵀ = C := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact hG (transversePoint x) i j
  have hDH : D*H = K*M := chartFrame_matrix η hη hp hψ c x
  have hAx := chartAxialMatrix_push D (α x) (closedChartForward_col_zero η hp c x)
  change (D*Matrix.of (closedSlopeField α G c ψ x))*Dᵀ = _
  rw [hSource,hTarget,Matrix.mul_add,Matrix.add_mul,hAx]
  congr 1
  calc
    _ = ((D*H)*G (transversePoint x))*(D*H)ᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = (K*C)*Kᵀ := by
      rw [hDH,← hM]
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]

/-- Transport of the complete closed-slope weak fibre through the
marked chart, with the same phase and one common weighted energy. -/
theorem closedSlopeTransverseChart_present_iff_weighted
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (α : Cell → ℝ) (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    let ρ := displacementJacobian (transverseProductDisplacement ζ)
    let a := closedChartTransportedProfile ζ ψ c α
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      Present (closedSlopeField α G c ψ) k E ↔
        PresentWithPotential (fun x i j => ρ x*stationaryField a (fun _ => C) c x i j)
          (-(E : ℂ) • potentialOperator ρ hρ) k 0 := by
  let F := closedChartForward η ψ c
  let I := closedChartInverse ζ ψ c
  let a := closedChartTransportedProfile ζ ψ c α
  let ρ := displacementJacobian I
  let B : Field := fun x i j => ρ x*stationaryField a (fun _ => C) c x i j
  have hF := closedChartForward_smooth η hη hψ c
  have hI := closedChartInverse_smooth ζ hζ hψ c
  obtain ⟨hlift,hrlift⟩ := closedChart_lifts_inverse η ζ c hp hl hr
  have hρ : ρ = displacementJacobian (transverseProductDisplacement ζ) := by
    funext x
    exact axialShiftedProductDisplacement_jacobian ζ (closedChartExactPart_transverse ζ ψ c hp) x
  change ∃ hR : BoundedPotential (displacementJacobian (transverseProductDisplacement ζ)), _
  rw [← hρ]
  apply smooth_displacement_present_iff_weighted F I hF hI hlift hrlift (closedSlopeField α G c ψ) B
  intro x i j
  have hx : displacementMap I (displacementMap F x) = x := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,← displacementLift_descends,hlift]
  have ha : a (displacementMap F x) = α x := congrArg α hx
  change displacementJacobian F x * (ρ (displacementMap F x)*
    stationaryField a (fun _ => C) c (displacementMap F x) i j) = _
  rw [← mul_assoc,inverse_displacement_jacobian hF hI hlift,one_mul]
  let D : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix F x
  have h := congrFun (congrFun (closedChartForward_matrix_congruence η hη α G C hG c hp hψ x) i) j
  change ((D*Matrix.of (closedSlopeField α G c ψ x))*Dᵀ) i j =
    stationaryField (fun _ => α x) (fun _ => C) c x i j at h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  have he : stationaryField a (fun _ => C) c (displacementMap F x) i j =
      stationaryField (fun _ => α x) (fun _ => C) c x i j := by simp only [stationaryField,ha]
  exact he.trans h.symm

end PeriodicAcoustic.Class40

