import PeriodicAcoustic.Class47AxialBoundaryTrace
import PeriodicAcoustic.FirstShellQuantitative

/-! The zero-degree axial boundary trace has no entries, even at a
nontrivial mean-zero eigenvalue of the free fibre. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class37

attribute [local instance] circleHaarMeasureSpace

/-- The positive-degree hypothesis in the boundary-trace theorem cannot
be removed, even at the free unit tensor and zero phase. -/
theorem not_injOn_axialBoundaryTrace_zero_freeKernel :
    ¬ InjOn (axialBoundaryTrace 0)
      {u : formGraph 0 |
        formPencil identityField identityField_bounded (modeWeight 0 (Pi.single 0 1)) 0 u = 0 ∧
        axialL2Projection 0 (formGraphValue 0 u) = 0} := by
  let n : Index := Pi.single 0 1
  let u := (fibreChart 0).symm (modeVector 0 n)
  have huChart : fibreChart 0 u = modeVector 0 n := (fibreChart 0).apply_symm_apply _
  have huVal : formGraphValue 0 u = mFourierBasis n := by
    rw [← chart_value 0 u, huChart]
    rfl
  have huNe : u ≠ 0 := by
    intro h
    rw [h,map_zero] at huVal
    exact mFourierBasis.orthonormal.ne_zero n huVal.symm
  have huKer : formPencil identityField identityField_bounded (modeWeight 0 n) 0 u = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right, inner_formPencil_physical, ← chart_apply, ← chart_apply,
      ← chart_value 0 v, ← chart_value 0 u, huChart, weakForm_mode_right, sub_self]
  have huMean : axialL2Projection 0 (formGraphValue 0 u) = 0 := by
    rw [huVal]
    apply mFourierBasis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext m
    simp only [mFourierBasis_repr, axialL2Projection_coeff, lp.coeFn_zero, Pi.zero_apply]
    by_cases hm : m 0 = 0
    · have hmn : m ≠ n := by
        intro h
        rw [h] at hm
        simp [n] at hm
      rw [ite_eq_left hm, ← mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_eq_of_ne hmn]
    · rw [ite_eq_right hm]
  intro h
  apply huNe
  apply h (show _ from ⟨huKer,huMean⟩) (by simp)
  funext j
  exact (j.property.1 (abs_eq_zero.mp (le_antisymm j.property.2 (abs_nonneg _)))).elim

end PeriodicAcoustic.Class47
