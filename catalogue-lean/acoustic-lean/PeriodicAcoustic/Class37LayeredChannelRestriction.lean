import PeriodicAcoustic.Class37LayeredCoefficientModel
import PeriodicAcoustic.PassiveSliceFubini
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Last-coordinate Fourier sections of the actual three-dimensional
value space. Multiplication by a last-coordinate potential restricts to
the same circle operator in every section. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace
local instance layeredChannelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev LayeredCircleL2 := Lp ℂ 2 (volume : Measure UnitAddCircle)

private theorem lastCoordinate_preserving :
    MeasurePreserving (fun x : Cell => x 2) (volume : Measure Cell) (volume : Measure UnitAddCircle) := by
  simpa only [volume_pi] using
    (measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure UnitAddCircle)) 2)

private def lastCircleLift : LayeredCircleL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Cell => x 2) lastCoordinate_preserving

private theorem lastCircleLift_ae (u : LayeredCircleL2) :
    ∀ᵐ x ∂(volume : Measure Cell), lastCircleLift u x = u (x 2) :=
  Lp.coeFn_compMeasurePreserving u lastCoordinate_preserving

private theorem channelIndex_add (r j l m : ℤ) :
    (![r,j,l] : Index)+(![0,0,m] : Index) = ![r,j,l+m] := by
  funext i
  fin_cases i <;> simp

private theorem lastCircleLift_basis (m : ℤ) :
    lastCircleLift (fourierBasis m) = mFourierBasis (![0,0,m] : Index) := by
  apply Lp.ext
  filter_upwards [lastCircleLift_ae (fourierBasis m),
    lastCoordinate_preserving.quasiMeasurePreserving.ae (coeFn_fourierLp (T := 1) 2 m),
    coeFn_mFourierLp (d := Fin 3) 2 (![0,0,m] : Index)] with x hx hcircle hcell
  rw [hx,coe_fourierBasis,hcircle,coe_mFourierBasis,hcell]
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, fourier_zero, one_mul]
  rfl

private def channelLift (r j l : ℤ) : LayeredCircleL2 →L[ℂ] CellL2 :=
  (characterL2Mul ![r,j,l]).comp lastCircleLift.toContinuousLinearMap

private theorem channelLift_basis (r j l m : ℤ) :
    channelLift r j l (fourierBasis m) = mFourierBasis (![r,j,l+m] : Index) := by
  change characterL2Mul ![r,j,l] (lastCircleLift (fourierBasis m)) = _
  rw [lastCircleLift_basis]
  apply Lp.ext
  filter_upwards [characterL2Mul_ae ![r,j,l] (mFourierBasis (![0,0,m] : Index)),
    coeFn_mFourierLp (d := Fin 3) 2 (![0,0,m] : Index),
    coeFn_mFourierLp (d := Fin 3) 2 (![r,j,l+m] : Index)] with x hx hv hw
  rw [hx,coe_mFourierBasis,hv,hw,← mFourier_add,channelIndex_add]

/-- Restrict to the Fourier channel with first two labels r and j,
and index its last coordinate from the integer l. -/
def layeredChannelRestriction (r j l : ℤ) : CellL2 →L[ℂ] LayeredCircleL2 :=
  (channelLift r j l).adjoint

theorem layeredChannelRestriction_coeff (r j l m : ℤ) (u : CellL2) :
    fourierBasis.repr (layeredChannelRestriction r j l u) m =
      mFourierCoeff u (![r,j,l+m] : Index) := by
  rw [HilbertBasis.repr_apply_apply,layeredChannelRestriction,
    ContinuousLinearMap.adjoint_inner_right,channelLift_basis,← HilbertBasis.repr_apply_apply,mFourierBasis_repr]

/-- The actual periodic circle multiplication, represented by
compression through the measure-preserving lift. -/
def layeredCirclePotential (V : UnitAddCircle → ℝ) (hV : Continuous V) :
    LayeredCircleL2 →L[ℂ] LayeredCircleL2 :=
  lastCircleLift.toContinuousLinearMap.adjoint.comp
    ((potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))).comp
      lastCircleLift.toContinuousLinearMap)

theorem layeredCirclePotential_symmetric (V : UnitAddCircle → ℝ) (hV : Continuous V) :
    (layeredCirclePotential V hV).toLinearMap.IsSymmetric := by
  intro u v
  let W := potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
  change inner ℂ (lastCircleLift.toContinuousLinearMap.adjoint (W (lastCircleLift u))) v =
    inner ℂ u (lastCircleLift.toContinuousLinearMap.adjoint (W (lastCircleLift v)))
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (potentialOperator_isSelfAdjoint _ _)) _ _

theorem layeredCirclePotential_inner_bounds (V : UnitAddCircle → ℝ) (hV : Continuous V)
    {a c : ℝ} (hlo : ∀ t, a ≤ V t) (hhi : ∀ t, V t ≤ c) (u : LayeredCircleL2) :
    a*‖u‖^2 ≤ (inner ℂ u (layeredCirclePotential V hV u)).re ∧
      (inner ℂ u (layeredCirclePotential V hV u)).re ≤ c*‖u‖^2 := by
  let f := lastCircleLift u
  let V' := fun x : Cell => V (x 2)
  let hV' := continuous_boundedPotential (hV.comp (continuous_apply 2))
  change a*‖u‖^2 ≤ (inner ℂ u (lastCircleLift.toContinuousLinearMap.adjoint (potentialOperator V' hV' f))).re ∧ _
  have he : (inner ℂ u (layeredCirclePotential V hV u)).re = ∫ x, V' x*‖f x‖^2 := by
    change (inner ℂ u (lastCircleLift.toContinuousLinearMap.adjoint (potentialOperator V' hV' f))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (potentialOperator_re_eq_weighted_integral V' hV' f).2
  have hnorm : (∫ x, ‖f x‖^2) = ‖u‖^2 := by
    rw [← mass_fourierCoeff, mass_eq_norm,lastCircleLift.norm_map]
  change a*‖u‖^2 ≤ (inner ℂ u (layeredCirclePotential V hV u)).re ∧
    (inner ℂ u (layeredCirclePotential V hV u)).re ≤ c*‖u‖^2
  rw [he,← hnorm,← integral_const_mul,← integral_const_mul]
  have hf := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hI := (potentialOperator_re_eq_weighted_integral V' hV' f).1
  exact ⟨integral_mono (hf.const_mul a) hI (fun x => mul_le_mul_of_nonneg_right (hlo (x 2)) (sq_nonneg _)),
    integral_mono hI (hf.const_mul c) (fun x => mul_le_mul_of_nonneg_right (hhi (x 2)) (sq_nonneg _))⟩

private theorem potentialOperator_lastLift (V : UnitAddCircle → ℝ) (hV : Continuous V)
    (u : LayeredCircleL2) :
    potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
      (lastCircleLift u) = lastCircleLift (layeredCirclePotential V hV u) := by
  let W := potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
  let f : C(UnitAddCircle,ℝ) := ⟨V,hV⟩
  have hp : MemLp (fun t => (V t : ℂ)*u t) 2 (volume : Measure UnitAddCircle) := by
    apply (Lp.memLp u).of_le_mul ((Complex.continuous_ofReal.comp hV).aestronglyMeasurable.mul
      (Lp.memLp u).1) (c := ‖f‖)
    exact Eventually.of_forall fun t => by
      change ‖(V t : ℂ)*u t‖ ≤ ‖f‖*‖u t‖
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)
  let v := hp.toLp _
  have hv : W (lastCircleLift u) = lastCircleLift v := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae (fun x : Cell => V (x 2)) _ (lastCircleLift u),
      lastCircleLift_ae u,lastCircleLift_ae v,
      lastCoordinate_preserving.quasiMeasurePreserving.ae hp.coeFn_toLp] with x hx hu hv hprod
    rw [hx,hu,hv,hprod]
  change W (lastCircleLift u) = _
  rw [hv]
  congr 1
  change v = lastCircleLift.toContinuousLinearMap.adjoint (W (lastCircleLift u))
  rw [hv]
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (lastCircleLift.inner_map_map w v).symm

private theorem potentialOperator_channelLift (V : UnitAddCircle → ℝ) (hV : Continuous V)
    (r j l : ℤ) (u : LayeredCircleL2) :
    potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
      (channelLift r j l u) = channelLift r j l (layeredCirclePotential V hV u) := by
  let W := potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
  let C := characterL2Mul (![r,j,l] : Index)
  have hcomm (f : CellL2) : W (C f) = C (W f) := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae _ _ (C f),potentialOperator_ae _ _ f,
      characterL2Mul_ae ![r,j,l] f,characterL2Mul_ae ![r,j,l] (W f)] with x h₁ h₂ h₃ h₄
    change W (C f) x = (V (x 2) : ℂ)*C f x at h₁
    change W f x = (V (x 2) : ℂ)*f x at h₂
    change C f x = _ at h₃
    change C (W f) x = _ at h₄
    rw [h₁,h₄,h₂,h₃]
    ring
  change W (C (lastCircleLift u)) = C (lastCircleLift (layeredCirclePotential V hV u))
  rw [hcomm,potentialOperator_lastLift V hV]

/-- Every fixed channel sees the same circle multiplier, including
channels whose last Fourier labels are shifted by an integer. -/
theorem layeredChannelRestriction_potential (V : UnitAddCircle → ℝ) (hV : Continuous V)
    (r j l : ℤ) (u : CellL2) :
    layeredChannelRestriction r j l
      (potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2))) u) =
        layeredCirclePotential V hV (layeredChannelRestriction r j l u) := by
  apply ext_inner_left ℂ
  intro v
  let W := potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
  let J := channelLift r j l
  let T := layeredCirclePotential V hV
  change inner ℂ v (J.adjoint (W u)) = inner ℂ v (T (J.adjoint u))
  have hsym : W.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (potentialOperator_isSelfAdjoint (fun x : Cell => V (x 2))
      (continuous_boundedPotential (hV.comp (continuous_apply 2))))
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    _ = inner ℂ (W (J v)) u := (hsym (J v) u).symm
    _ = inner ℂ (J (T v)) u := congrArg (fun z : CellL2 => inner ℂ z u)
      (potentialOperator_channelLift V hV r j l v)
    _ = inner ℂ (T v) (J.adjoint u) := (ContinuousLinearMap.adjoint_inner_right J (T v) u).symm
    _ = _ := layeredCirclePotential_symmetric V hV v (J.adjoint u)

end PeriodicAcoustic.Class37
