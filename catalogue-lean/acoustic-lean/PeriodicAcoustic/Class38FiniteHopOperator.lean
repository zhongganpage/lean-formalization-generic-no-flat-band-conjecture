import PeriodicAcoustic.Class38LayeredPhysicalGeneralHop
import PeriodicAcoustic.Class38BridgeNorm

/-! Bounded physical operators for a finite set of axial hops. Each
operator retains exactly the indicated input and output axial rows. -/

noncomputable section

open Set UnitAddTorus MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The product of the two shifted axial momenta on a physical hop. -/
def axialHopMomentum (s : ℂ) (r m : ℤ) : ℂ :=
  (((2*Real.pi*(r : ℝ) : ℝ) : ℂ)+s)*(((2*Real.pi*(m : ℝ) : ℝ) : ℂ)+s)

/-- The ordered hop from input row `m` to output row `r`. -/
def finiteAxialHop (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  axialHopMomentum s r m •
    (axialL2Projection r).comp ((axialProfileMultiplier α hα).comp (axialL2Projection m))

/-- The sum is indexed by pairs `(source,target)`. -/
def finiteAxialBridge (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (D : Finset (ℤ × ℤ)) :
    CellL2 →L[ℂ] CellL2 := ∑ e ∈ D, finiteAxialHop α hα s e.2 e.1

theorem axialL2Projection_opNorm_le (r : ℤ) : ‖axialL2Projection r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact axialL2Projection_norm_le r f

theorem axialHopMomentum_norm_le {J : ℕ} (s : ℂ) (r m : ℤ)
    (hr : |r| ≤ (J : ℤ)) (hm : |m| ≤ (J : ℤ)) :
    ‖axialHopMomentum s r m‖ ≤ (2*Real.pi*J+‖s‖)^2 := by
  have h (v : ℤ) (hv : |v| ≤ (J : ℤ)) : ‖((2*Real.pi*(v : ℝ) : ℝ) : ℂ)+s‖ ≤ 2*Real.pi*J+‖s‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),← Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity)
  rw [axialHopMomentum,norm_mul,pow_two]
  exact mul_le_mul (h r hr) (h m hm) (norm_nonneg _) (by positivity)

theorem finiteAxialHop_opNorm_le (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (r m : ℤ) :
    ‖finiteAxialHop α hα s r m‖ ≤ ‖axialHopMomentum s r m‖*‖axialProfileMultiplier α hα‖ := by
  rw [finiteAxialHop,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let T := axialProfileMultiplier α hα
  calc
    _ ≤ ‖axialL2Projection r‖*‖T.comp (axialL2Projection m)‖ :=
      (axialL2Projection r).opNorm_comp_le _
    _ ≤ 1*(‖T‖*1) := mul_le_mul (axialL2Projection_opNorm_le r)
      ((T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (axialL2Projection_opNorm_le m) (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    _ = _ := by rw [mul_one,one_mul]

theorem finiteAxialBridge_opNorm_le (α : Cell → ℝ) (hα : Continuous α) (s : ℂ)
    (D : Finset (ℤ × ℤ)) {J : ℕ} (hD : ∀ e ∈ D, |e.1| ≤ (J : ℤ) ∧ |e.2| ≤ (J : ℤ))
    {A : ℝ} (_hA : 0 ≤ A) (hcap : ‖axialProfileMultiplier α hα‖ ≤ A) :
    ‖finiteAxialBridge α hα s D‖ ≤ (D.card : ℝ)*((2*Real.pi*J+‖s‖)^2*A) := by
  unfold finiteAxialBridge
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  exact (finiteAxialHop_opNorm_le α hα s e.2 e.1).trans
    (mul_le_mul (axialHopMomentum_norm_le s e.2 e.1 (hD e he).2 (hD e he).1)
      hcap (norm_nonneg _) (by positivity))

theorem finiteAxialHop_localized (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (r m : ℤ)
    (P : CellL2 →L[ℂ] CellL2) (hr : P.comp (axialL2Projection r) = axialL2Projection r)
    (hm : (axialL2Projection m).comp P = axialL2Projection m) :
    P.comp ((finiteAxialHop α hα s r m).comp P) = finiteAxialHop α hα s r m := by
  ext f : 1
  have hrf (v : CellL2) : P (axialL2Projection r v) = axialL2Projection r v := congrArg (fun L => L v) hr
  have hmf : axialL2Projection m (P f) = axialL2Projection m f := congrArg (fun L => L f) hm
  simp only [finiteAxialHop,ContinuousLinearMap.comp_apply,smul_apply,map_smul,hrf,hmf]

theorem finiteAxialBridge_localized (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (D : Finset (ℤ × ℤ))
    (P : CellL2 →L[ℂ] CellL2) (hD : ∀ e ∈ D,
      P.comp (axialL2Projection e.2) = axialL2Projection e.2 ∧
      (axialL2Projection e.1).comp P = axialL2Projection e.1) :
    P.comp ((finiteAxialBridge α hα s D).comp P) = finiteAxialBridge α hα s D := by
  ext f : 1
  simp only [finiteAxialBridge,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact congrArg (fun L => L f) <|
    finiteAxialHop_localized α hα s e.2 e.1 P (hD e he).1 (hD e he).2

private theorem axialL2Projection_supported_singleton (r : ℤ) (u : CellL2) :
    AxialL2SupportedOn ({r} : Set ℤ) (axialL2Projection r u) := by
  intro n hn
  rw [axialL2Projection_coeff,ite_eq_right (show n 0 ≠ r from hn)]

theorem finiteAxialHop_pair_eq_slice (α : Cell → ℝ) (hα : Continuous α) (s : ℂ)
    (r m : ℤ) (f g : CellL2) :
    inner ℂ f (finiteAxialHop α hα s r m g) = axialHopMomentum s r m *
      ∫ y : TransverseCell, axialSliceFourierCoeff α y (r-m)*
        (conj (transverseSectorForcing r f y)*transverseSectorForcing m g y) := by
  rw [finiteAxialHop,smul_apply,inner_smul_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← axialL2Projection_inner,
    axialProfileMultiplier_pair_eq_slice α hα (axialL2Projection_supported_singleton r f)
      (axialL2Projection_supported_singleton m g)]
  simp only [transverseSectorForcing,axialL2Projection_idempotent]

/-- For distinct labels, the bounded hop reproduces the entire linked
weak pairing, since the transverse part preserves each axial row. -/
theorem stationaryField_linkedPencil_pair_eq_finiteAxialHop
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {r m : ℤ} (hrm : r ≠ m) (v u : formGraph 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    inner ℂ (axialProjection r v) (T (axialProjection m u)) =
      inner ℂ (formGraphValue 0 v) (finiteAxialHop α hα s r m (formGraphValue 0 u)) := by
  dsimp only
  rw [stationaryField_linkedPencil_projected_hop α hα G hG b c hA hB E s hrm,
    finiteAxialHop_pair_eq_slice]
  rfl

end PeriodicAcoustic.Class38
