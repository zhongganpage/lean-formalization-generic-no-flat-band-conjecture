import PeriodicAcoustic.Class52PhysicalSquares
import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.AxialProjection

/-! The closed physical graph with zero axial average and its compressed weak pencil. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- The zero-axial Fourier projection vanishes on this closed graph. -/
def meanZeroGraph : Submodule ℂ (formGraph 0) := (axialProjection 0).ker

instance : CompleteSpace meanZeroGraph := (axialProjection 0).isClosed_ker.completeSpace_coe

theorem value_eq_zero_of_coefficients (f : CellL2)
    (hf : ∀ r, mFourierCoeff f r = 0) : f = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext r
  rw [mFourierBasis_repr,mFourierBasis_repr,hf,← coefficientCLM_apply r (0 : CellL2),map_zero]

theorem mem_meanZeroGraph_iff (u : formGraph 0) :
    u ∈ meanZeroGraph ↔ ZeroAxialMean (formGraphValue 0 u) := by
  change axialProjection 0 u = 0 ↔ _
  constructor
  · intro hu r hr
    have h := axialProjection_value_coeff 0 0 u r
    simp only [hu,hr,ite_true,map_zero,← coefficientCLM_apply r (0 : CellL2)] at h
    exact h.symm
  · intro hu
    apply formGraph_zero_of_value_zero
    apply value_eq_zero_of_coefficients
    intro r
    by_cases hr : r 0 = 0
    · simpa only [axialProjection_value_coeff,hr,ite_true] using hu r hr
    · simp [axialProjection_value_coeff,hr]

/-- Orthogonal compression of a physical graph operator to the mean-zero graph. -/
def meanZeroCompression (T : formGraph 0 →L[ℂ] formGraph 0) :
    meanZeroGraph →L[ℂ] meanZeroGraph :=
  meanZeroGraph.orthogonalProjectionOnto.comp (T.comp meanZeroGraph.subtypeL)

theorem meanZeroCompression_inner (T : formGraph 0 →L[ℂ] formGraph 0)
    (v u : meanZeroGraph) :
    inner ℂ v (meanZeroCompression T u) = inner ℂ v.1 (T u.1) :=
  meanZeroGraph.inner_orthogonalProjectionOnto_eq_of_mem_left v _

theorem shiftedPencil_quadratic (k : Phase) (E : ℝ) (u : formGraph 0) :
    (inner ℂ u (formPencil tensor.field tensor.boundedField E k u)).re =
      (weakForm tensor.field (fibreChart k u) (fibreChart k u)).re -
        E*‖(fibreChart k u).val‖^2 := by
  rw [inner_formPencil_physical,← chart_apply,← chart_value k u]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]

end PeriodicAcoustic.Class52
