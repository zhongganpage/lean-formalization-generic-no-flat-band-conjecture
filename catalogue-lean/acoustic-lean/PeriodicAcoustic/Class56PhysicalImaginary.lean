import PeriodicAcoustic.Class56LiteralMultiplierPairing
import PeriodicAcoustic.Class56DominantRowSigns
import PeriodicAcoustic.Class49RawSignPhysical
import PeriodicAcoustic.Class39HalfShiftSign
import PeriodicAcoustic.Class39OpticalFamilyCriterion

/-! The exact signed-imaginary pairing of the normalized physical pencil
in terms of the five literal squares. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class31 Class37 Class39 Class43 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

private def transverseIdentity (_ : TransverseCell) : Fin 2 → Fin 2 → ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

private theorem transverseIdentity_symmetric (x : TransverseCell) (i j : Fin 2) :
    transverseIdentity x i j = transverseIdentity x j i := by
  simp only [transverseIdentity,Matrix.one_apply,eq_comm (a := i) (b := j)]

private theorem comparisonPhase_eq_halfShiftPhase (β : TransversePhase) :
    comparisonPhase β = halfShiftPhase (fun j => 2*Real.pi*β j) Real.pi := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [comparisonPhase,halfShiftPhase,alignedShift,linkedPhase,linkedDirection]
  · have h (i : Fin 2) : comparisonPhase β i.succ = ((2*Real.pi*β i : ℝ) : ℂ) := by
      fin_cases i <;> rfl
    rw [h]
    simp [halfShiftPhase,alignedShift,linkedPhase,linkedDirection]

private theorem complexPencil_field_congr {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ) :
    complexFormPencil A hA E z = complexFormPencil B hB E z := by
  subst B
  rfl

private theorem physicalPencil_eq_stationary (e : ℝ) (β : TransversePhase)
    (hA : BoundedField (stationaryField alpha transverseIdentity 0)) :
    complexFormPencil tensor.field tensor.boundedField (physicalScale*e) (comparisonPhase β) =
      complexFormPencil (stationaryField alpha transverseIdentity 0) hA (physicalScale*e)
        (halfShiftPhase (fun j => 2*Real.pi*β j) Real.pi) := by
  rw [comparisonPhase_eq_halfShiftPhase]
  exact complexPencil_field_congr rawSign_tensor_stationary tensor.boundedField hA _ _

/-- The weak physical pencil's diagonal imaginary part, in units of
4π², is the literal half-shifted axial anticommutator. -/
theorem normalizedPencil_im_eq_normalized_momentum (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) :
    (inner ℂ u (normalizedPencil e β u)).im =
      (inner ℂ (formGraphValue 0 u)
        (axialProfileMultiplier alpha rawSign_alpha_continuous (halfShiftGraphMomentum u))).re := by
  let hA : BoundedField (stationaryField alpha transverseIdentity 0) :=
    rawSign_tensor_stationary ▸ tensor.boundedField
  let hB : BoundedField (stationaryField 0 transverseIdentity 0) :=
    continuous_boundedField (stationaryField_continuous 0 transverseIdentity 0
      continuous_const (fun _ _ => continuous_const))
  let b : TransversePhase := fun j => 2*Real.pi*β j
  let f := formGraphValue 0 u
  let g := formGraphGrad 0 0 u
  let M := axialProfileMultiplier alpha rawSign_alpha_continuous
  have hs : M.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (axialProfileMultiplier_isSelfAdjoint alpha rawSign_alpha_continuous)
  have hSwap : (inner ℂ g (M f)).re = (inner ℂ f (M g)).re := by
    have h := congrArg Complex.re ((inner_conj_symm (M g) f).trans (hs g f))
    change (conj (inner ℂ f (M g))).re = (inner ℂ g (M f)).re at h
    simpa only [Complex.conj_re] using h.symm
  have h := halfShiftPencil_im_diagonal alpha rawSign_alpha_continuous transverseIdentity
    transverseIdentity_symmetric b hA hB (physicalScale*e) Real.pi 0 (by simp) u
  rw [inner_complexPencilWithPotential,zero_apply,inner_zero_right,add_zero] at h
  rw [normalizedPencil,physicalPencil_eq_stationary e β hA,smul_apply]
  let w := complexFormPencil (stationaryField alpha transverseIdentity 0) hA
    (physicalScale*e) (halfShiftPhase b Real.pi) u
  have hScale :
      inner ℂ u (((physicalScale:ℂ)⁻¹) • w) =
        ((physicalScale:ℂ)⁻¹)*inner ℂ u w := by
    change inner ℂ u.1 (((physicalScale:ℂ)⁻¹) • w.1) =
      ((physicalScale:ℂ)⁻¹)*inner ℂ u.1 w.1
    rw [inner_smul_right]
  change (inner ℂ u (((physicalScale:ℂ)⁻¹) • w)).im =
    (inner ℂ f (M (halfShiftGraphMomentum u))).re
  rw [hScale,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change (inner ℂ u w).im = _ at h
  rw [h]
  change physicalScale⁻¹*(Real.pi*(axialAnticommutatorValue M u+
    2*Real.pi*(inner ℂ f (M f)).re)) =
    (inner ℂ f (M (halfShiftGraphMomentum u))).re
  unfold axialAnticommutatorValue
  change physicalScale⁻¹*(Real.pi*((inner ℂ g (M f)).re+(inner ℂ f (M g)).re+
    2*Real.pi*(inner ℂ f (M f)).re)) =
    (inner ℂ f (M (halfShiftGraphMomentum u))).re
  rw [hSwap]
  simp only [halfShiftGraphMomentum,add_apply,smul_apply,map_add,map_smul,inner_add_right,
    inner_smul_right,← Complex.ofReal_inv,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.div_re,Complex.div_im,Complex.one_re,Complex.one_im]
  norm_num [Complex.normSq_apply,physicalScale]
  dsimp only [f,g]
  field_simp [Real.pi_ne_zero]
  ring

/-- The floor and five stencil terms give an exact scalar identity in
normalized units on the full physical graph. -/
theorem normalizedPencil_im_eq_stencil_squares (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) :
    (inner ℂ u (normalizedPencil e β u)).im =
      (1/50:ℝ)*(inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re+
      ∑ j : Fin 5, (squareWeightNumerator j:ℝ)/200*
        (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
          (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re := by
  rw [normalizedPencil_im_eq_normalized_momentum,inner_literalAxialMultiplier_eq_stencils]
  simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  norm_num [Complex.div_re,Complex.div_im]

end PeriodicAcoustic.Class56
