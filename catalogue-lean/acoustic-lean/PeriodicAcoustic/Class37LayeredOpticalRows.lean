import PeriodicAcoustic.Class37LayeredOpticalChart
import PeriodicAcoustic.VariableScalarConductivity

/-! Exact Fourier rows of the physical padded layered optical fibre. The
nonconstant coefficient multiplies the square of the first transverse
momentum and acts only by ordinary last-coordinate multiplication. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace Matrix

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

theorem layeredOpticalLastScalar_smooth (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle))) :
    SmoothPeriodicScalar (fun x : Cell => (a (x 2) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (ha.comp (contDiff_apply ℝ ℝ (2 : Fin 3)))

theorem layeredOpticalLastScalar_continuous (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle))) :
    Continuous (fun x : Cell => a (x 2)) :=
  Complex.continuous_re.comp (layeredOpticalLastScalar_smooth a ha).continuous

/-- Physical multiplication by the last-coordinate profile. -/
def layeredOpticalLastMultiplier (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle))) : CellL2 →L[ℂ] CellL2 :=
  potentialOperator (fun x : Cell => a (x 2)) (continuous_boundedPotential (layeredOpticalLastScalar_continuous a ha))

private def layeredOpticalConstantMatrix (d m σ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  !![d,0,0; 0,σ*m^2,σ*m; 0,σ*m,σ]

private theorem layeredOpticalConstantMatrix_symm (d m σ : ℝ) (i j : Fin 3) :
    layeredOpticalConstantMatrix d m σ i j = layeredOpticalConstantMatrix d m σ j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem layeredOptical_field_split (a : UnitAddCircle → ℝ) (d m σ : ℝ) :
    stationaryField (fun _ => d) (layeredOpticalMatrix a m σ) 0 =
      affineField (constantTensor (layeredOpticalConstantMatrix d m σ) (layeredOpticalConstantMatrix_symm d m σ)).field
        (fun x i j => if i = 1 ∧ j = 1 then a (x 2) else 0) 1 := by
  funext x i j
  change paddedTransverseMatrix d (layeredOpticalMatrix a m σ (transversePoint x)) i j = _
  rw [affineField,constantTensor_field,one_mul]
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [paddedTransverseMatrix_zero_zero]
      simp [layeredOpticalConstantMatrix]
    · rw [paddedTransverseMatrix_zero_succ]
      fin_cases j <;> simp [layeredOpticalConstantMatrix]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [paddedTransverseMatrix_succ_zero]
      fin_cases i <;> simp [layeredOpticalConstantMatrix]
    · rw [paddedTransverseMatrix_succ_succ]
      fin_cases i <;> fin_cases j <;> simp [layeredOpticalConstantMatrix,layeredOpticalMatrix,transversePoint,add_comm]

private theorem layeredOpticalConstantMatrix_energy (d m σ : ℝ) (k : Phase) (n : Index) :
    constantModeEnergy (layeredOpticalConstantMatrix d m σ) k n =
      d*(momentum k n 0)^2+σ*(m*momentum k n 1+momentum k n 2)^2 := by
  simp [constantModeEnergy,layeredOpticalConstantMatrix,Fin.sum_univ_three]
  ring

private theorem lastMultiplier_commutes_firstTransverseMomentum
    (a : UnitAddCircle → ℝ) (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle)))
    (k : Phase) (u : FormVector k) (n : Index) :
    mFourierCoeff (layeredOpticalLastMultiplier a ha (u.grad 1)) n =
      (momentum k n 1 : ℂ)*mFourierCoeff (layeredOpticalLastMultiplier a ha u.val) n := by
  let f : Cell → ℂ := fun x => (a (x 2) : ℂ)
  let T := layeredOpticalLastMultiplier a ha
  have hf : SmoothPeriodicScalar f := layeredOpticalLastScalar_smooth a ha
  have hzero : scalarMomentum 1 f = 0 := by
    funext x
    have hp : (fun t : ℝ => f (x+coordinateShift 1 t)) = fun _ => f x := by
      funext t
      simp [f,coordinateShift]
    simp [scalarMomentum,coordinateDeriv,hp]
  have hT : smoothL2Mul f hf = T := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [continuousScalarL2Mul_ae ⟨f,hf.continuous⟩ v,
      potentialOperator_ae (fun x : Cell => a (x 2)) (continuous_boundedPotential (layeredOpticalLastScalar_continuous a ha)) v]
      with x h₁ h₂
    exact h₁.trans h₂.symm
  have hDz (v : CellL2) : smoothL2Mul (scalarMomentum 1 f) (smooth_scalarMomentum hf 1) v = 0 := by
    apply Lp.ext
    filter_upwards [continuousScalarL2Mul_ae ⟨scalarMomentum 1 f,(smooth_scalarMomentum hf 1).continuous⟩ v,
      Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx h0
    change smoothL2Mul (scalarMomentum 1 f) (smooth_scalarMomentum hf 1) v x = scalarMomentum 1 f x*v x at hx
    rw [hx,hzero,Pi.zero_apply,zero_mul,h0,Pi.zero_apply]
  obtain ⟨G,hG⟩ := exists_smoothGraphMultiplier k f hf
  let p := (formGraphEquiv k).symm u
  have hv := hG.value p
  have hd := hG.grad p 1
  have he := (mem_formGraph k _).mp (G p).property 1 n
  change mFourierCoeff (formGraphGrad k 1 (G p)) n =
    (momentum k n 1 : ℂ)*mFourierCoeff (formGraphValue k (G p)) n at he
  rw [hv,hd,hDz,add_zero,hT] at he
  exact he

private theorem weakForm_lastMultiplier (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle))) {k : Phase} (v u : FormVector k) :
    weakForm (fun x i j => if i = 1 ∧ j = 1 then a (x 2) else 0) v u =
      inner ℂ (v.grad 1) (layeredOpticalLastMultiplier a ha (u.grad 1)) := by
  let A : Field := fun x i j => if i = 1 ∧ j = 1 then a (x 2) else 0
  let T := layeredOpticalLastMultiplier a ha
  have hA : BoundedField A := continuous_boundedField fun i j => by
    change Continuous (fun x : Cell => if i = 1 ∧ j = 1 then a (x 2) else 0)
    split_ifs
    · exact layeredOpticalLastScalar_continuous a ha
    · exact continuous_const
  have hOp (i j : Fin 3) (w : CellL2) : fieldEntryCLM A hA i j w = if i = 1 ∧ j = 1 then T w else 0 := by
    by_cases h : i = 1 ∧ j = 1
    · rw [ite_eq_left h]
      apply Lp.ext
      filter_upwards [fieldEntryCLM_ae A hA i j w,
        potentialOperator_ae (fun x : Cell => a (x 2)) (continuous_boundedPotential (layeredOpticalLastScalar_continuous a ha)) w]
        with x h₁ h₂
      have hAe : A x i j = a (x 2) := ite_eq_left h
      rw [hAe] at h₁
      exact h₁.trans h₂.symm
    · rw [ite_eq_right h]
      apply Lp.ext
      filter_upwards [fieldEntryCLM_ae A hA i j w,Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x h₁ h₂
      simp only [h₁,h₂,A,h,ite_false,Complex.ofReal_zero,zero_mul,Pi.zero_apply]
  change weakForm A v u = _
  rw [weakForm_eq_fieldEntryCLM A hA]
  simp [hOp,Fin.sum_univ_three,T]

/-- Mode testing the padded layered optical principal form leaves the
constant directional square and the exact scalar multiplier coefficient. -/
theorem layeredOpticalPadded_weakForm_mode (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle))) (d m σ : ℝ)
    (k : Phase) (u : FormVector k) (n : Index) :
    weakForm (stationaryField (fun _ => d) (layeredOpticalMatrix a m σ) 0) (modeVector k n) u =
      ((d*(momentum k n 0)^2+σ*(m*momentum k n 1+momentum k n 2)^2 : ℝ) : ℂ)*mFourierCoeff u.val n +
        ((momentum k n 1)^2 : ℂ)*mFourierCoeff (layeredOpticalLastMultiplier a ha u.val) n := by
  let A : Field := fun x i j => if i = 1 ∧ j = 1 then a (x 2) else 0
  let B := constantTensor (layeredOpticalConstantMatrix d m σ) (layeredOpticalConstantMatrix_symm d m σ)
  have hA : BoundedField A := continuous_boundedField fun i j => by
    change Continuous (fun x : Cell => if i = 1 ∧ j = 1 then a (x 2) else 0)
    split_ifs
    · exact layeredOpticalLastScalar_continuous a ha
    · exact continuous_const
  have he : stationaryField (fun _ => d) (layeredOpticalMatrix a m σ) 0 = affineField B.field A 1 :=
    layeredOptical_field_split a d m σ
  rw [he,affineField_weakForm _ _ B.boundedField hA,Complex.ofReal_one,one_mul,
    constantTensor_mode_test,layeredOpticalConstantMatrix_energy,weakForm_lastMultiplier a ha]
  change _*inner ℂ (mFourierBasis n) u.val +
    inner ℂ ((momentum k n 1 : ℂ) • mFourierBasis n) (layeredOpticalLastMultiplier a ha (u.grad 1)) = _
  rw [inner_smul_left,Complex.conj_ofReal,← HilbertBasis.repr_apply_apply,← HilbertBasis.repr_apply_apply,
    mFourierBasis_repr,mFourierBasis_repr,lastMultiplier_commutes_firstTransverseMomentum a ha]
  push_cast
  ring

/-- The exact infinite physical Fourier row for the padded optical
operator, at every mode and for any bounded zeroth-order operator. -/
theorem layeredOpticalPadded_weak_row (a : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle))) (d m σ : ℝ) (k : Phase)
    (V : CellL2 →L[ℂ] CellL2) (E : ℝ) (u : FormVector k)
    (heq : ∀ v : FormVector k,
      weakForm (stationaryField (fun _ => d) (layeredOpticalMatrix a m σ) 0) v u + inner ℂ v.val (V u.val) =
        (E : ℂ)*inner ℂ v.val u.val) (n : Index) :
    ((d*(momentum k n 0)^2+σ*(m*momentum k n 1+momentum k n 2)^2-E : ℝ) : ℂ)*mFourierCoeff u.val n +
      ((momentum k n 1)^2 : ℂ)*mFourierCoeff (layeredOpticalLastMultiplier a ha u.val) n +
      mFourierCoeff (V u.val) n = 0 := by
  have h := heq (modeVector k n)
  rw [layeredOpticalPadded_weakForm_mode a ha] at h
  change _ + inner ℂ (mFourierBasis n) (V u.val) = (E : ℂ)*inner ℂ (mFourierBasis n) u.val at h
  rw [← HilbertBasis.repr_apply_apply,← HilbertBasis.repr_apply_apply,mFourierBasis_repr,mFourierBasis_repr] at h
  push_cast at h ⊢
  linear_combination h

end PeriodicAcoustic.Class37
