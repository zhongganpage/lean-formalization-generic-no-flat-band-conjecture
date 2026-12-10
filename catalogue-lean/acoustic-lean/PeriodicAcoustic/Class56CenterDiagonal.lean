import PeriodicAcoustic.Class56PhysicalImaginary
import PeriodicAcoustic.Class56LiteralHarmonics

/-! The center diagonal retains the axial-average floor on the actual
single physical row, including at label zero. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class35 Class37 Class39 Class43 Class49

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def liftedAxialAverage (x : Cell) : ℝ := axialAverage (transversePoint x)

private theorem liftedAxialAverage_continuous : Continuous liftedAxialAverage := by
  have h0 : Continuous (fun x : Cell => fourier 1 (x 1)) :=
    (fourier 1).continuous.comp (continuous_apply 1)
  have h1 : Continuous (fun x : Cell => fourier 1 (x 2)) :=
    (fourier 1).continuous.comp (continuous_apply 2)
  have hRe0 := Complex.continuous_re.comp h0
  have hRe01 := Complex.continuous_re.comp (h0.mul h1)
  change Continuous (fun x : Cell => 1+(3/5)*(1-(fourier 1 (x 1)).re)+
    (1/20)*(1-(fourier 1 (x 1)*fourier 1 (x 2)).re))
  exact (continuous_const.add (continuous_const.mul (continuous_const.sub hRe0))).add
    (continuous_const.mul (continuous_const.sub hRe01))

private theorem liftedAxialAverage_zeroCoeff (y : TransverseCell) :
    axialSliceFourierCoeff liftedAxialAverage y 0 = (axialAverage y:ℂ) := by
  have h (t : UnitAddCircle) : transversePoint (axialCirclePoint t y) = y := by
    funext j
    rfl
  simp only [axialSliceFourierCoeff,liftedAxialAverage,h,fourierCoeff,neg_zero,fourier_zero,
    one_smul,integral_const,probReal_univ]

theorem axialMultiplier_diagonal_axialAverage_pairing {r : ℤ} {f g : CellL2}
    (hf : AxialL2SupportedOn ({r}:Set ℤ) f) (hg : AxialL2SupportedOn ({r}:Set ℤ) g) :
    inner ℂ f (axialProfileMultiplier alpha rawSign_alpha_continuous g) =
      inner ℂ f (axialProfileMultiplier liftedAxialAverage liftedAxialAverage_continuous g) := by
  rw [axialProfileMultiplier_pair_eq_slice alpha rawSign_alpha_continuous hf hg,
    axialProfileMultiplier_pair_eq_slice liftedAxialAverage liftedAxialAverage_continuous hf hg]
  simp only [sub_self,liftedAxialAverage_zeroCoeff,axialSliceFourierCoeff_alpha_explicit,
    ite_true,zero_ne_one,ite_false,add_zero]
  norm_num

theorem halfShiftGraphMomentum_of_axialRow (r : ℤ) (u : formGraph 0)
    (hu : axialProjection r u = u) :
    halfShiftGraphMomentum u = ((r:ℂ)+1/2) • formGraphValue 0 u := by
  have hg := axialProjection_first_grad 0 r u
  rw [hu] at hg
  simp only [Pi.zero_apply,add_zero] at hg
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [halfShiftGraphMomentum,add_apply,smul_apply,hg,smul_smul,← add_smul]
  congr 1
  push_cast
  field_simp [hπ]

/-- Each central diagonal contributes at least half its mass to the
signed imaginary form in the normalized units. -/
theorem normalizedPencil_centerRow_signed (e : ℝ) (β : TransversePhase)
    (r : ℤ) (hr : r = -1 ∨ r = 0) (u : formGraph 0) (hu : axialProjection r u = u) :
    (1/2:ℝ)*‖formGraphValue 0 u‖^2 ≤ halfShiftSign r*(inner ℂ u (normalizedPencil e β u)).im := by
  let f := formGraphValue 0 u
  have hf : AxialL2SupportedOn ({r}:Set ℤ) f := by
    intro n hn
    have hne : n 0 ≠ r := hn
    change mFourierCoeff (formGraphValue 0 u) n = 0
    rw [← hu,axialProjection_value_coeff,ite_eq_right hne]
  have hfloor := axialProfileMultiplier_floor_of_pointwise liftedAxialAverage_continuous
    (fun x => (axialAverage_bounds (transversePoint x)).1) f
  rw [normalizedPencil_im_eq_normalized_momentum,halfShiftGraphMomentum_of_axialRow r u hu,
    map_smul,inner_smul_right,axialMultiplier_diagonal_axialAverage_pairing hf hf]
  change (1/2:ℝ)*‖f‖^2 ≤ halfShiftSign r*
    ((((r:ℂ)+1/2)*inner ℂ f (axialProfileMultiplier liftedAxialAverage liftedAxialAverage_continuous f)).re)
  rcases hr with rfl | rfl <;>
    norm_num [halfShiftSign,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im] <;>
    linarith only [hfloor]

end PeriodicAcoustic.Class56
