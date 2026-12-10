import PeriodicAcoustic.Class41ShiftedCircleGraph

/-! The shifted circle form has an exact integral representation, used
to compare it with cellwise constant potentials. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem circleFourierLp_norm_sq_eq_integral {T : ℝ} [hT : Fact (0 < T)]
    (u : Lp ℂ 2 (@AddCircle.haarAddCircle T hT)) :
    ‖u‖^2 = ∫ z, ‖u z‖^2 ∂(@AddCircle.haarAddCircle T hT) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm

theorem layeredCirclePotential_re_eq_integral (W : UnitAddCircle → ℝ) (hW : Continuous W)
    (f : LayeredCircleL2) :
    (inner ℂ f (layeredCirclePotential W hW f)).re = ∫ t, W t * ‖f t‖^2 := by
  let p (x : Cell) := x 2
  have hp : MeasurePreserving p (volume : Measure Cell) (volume : Measure UnitAddCircle) := by
    simpa only [volume_pi] using
      (measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure UnitAddCircle)) 2)
  let L : LayeredCircleL2 →ₗᵢ[ℂ] CellL2 := Lp.compMeasurePreservingₗᵢ ℂ p hp
  let W₃ (x : Cell) := W (p x)
  let hW₃ : BoundedPotential W₃ := continuous_boundedPotential (hW.comp (continuous_apply 2))
  change (inner ℂ f (L.toContinuousLinearMap.adjoint (potentialOperator W₃ hW₃ (L f)))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change (inner ℂ (L f) (potentialOperator W₃ hW₃ (L f))).re = _
  rw [(potentialOperator_re_eq_weighted_integral W₃ hW₃ (L f)).2]
  let H (t : UnitAddCircle) := W t * ‖f t‖^2
  have hH : AEStronglyMeasurable H (volume : Measure UnitAddCircle) :=
    hW.aestronglyMeasurable.mul ((Lp.memLp f).1.norm.pow 2)
  have hInt : (∫ x : Cell, H (p x)) = ∫ t, H t := by
    have hMap : AEStronglyMeasurable H (Measure.map p (volume : Measure Cell)) := by rwa [hp.map_eq]
    rw [← integral_map hp.measurable.aemeasurable hMap, hp.map_eq]
  refine (integral_congr_ae ?_).trans hInt
  filter_upwards [Lp.coeFn_compMeasurePreserving f hp] with x hx
  rw [show L f x = f (p x) from hx]

theorem shiftedCircleQuadratic_eq_kinetic_add_integral {β : ℝ} (κ t : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) (u : ShiftedCircleGraph β) :
    shiftedCircleQuadratic κ t V B hV hB u =
      κ * ‖shiftedCircleMomentum β u‖^2 +
        ∫ z, (V z + t * B z) * ‖shiftedCircleValue β u z‖^2 := by
  let f := shiftedCircleValue β u
  let g := shiftedCircleMomentum β u
  let Vc : C(UnitAddCircle,ℝ) := ⟨V,hV⟩
  let Bc : C(UnitAddCircle,ℝ) := ⟨B,hB⟩
  have hf := (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hVI : Integrable (fun z => V z * ‖f z‖^2) :=
    hf.bdd_mul hV.aestronglyMeasurable (Eventually.of_forall fun z => Vc.norm_coe_le_norm z)
  have hBI : Integrable (fun z => B z * ‖f z‖^2) :=
    hf.bdd_mul hB.aestronglyMeasurable (Eventually.of_forall fun z => Bc.norm_coe_le_norm z)
  simp only [shiftedCircleQuadratic, shiftedCircleWeakForm, Complex.add_re, Complex.re_ofReal_mul,
    layeredCirclePotential_re_eq_integral]
  have hgn : (inner ℂ g g).re = ‖g‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [show (inner ℂ (shiftedCircleMomentum β u) (shiftedCircleMomentum β u)).re = ‖g‖^2 from hgn]
  change κ * ‖g‖^2 + (∫ z, V z * ‖f z‖^2) + t * (∫ z, B z * ‖f z‖^2) = _
  simp_rw [add_mul, mul_assoc]
  rw [integral_add hVI (hBI.const_mul t), integral_const_mul, add_assoc]

end PeriodicAcoustic.Class41

