import PeriodicAcoustic.FourierChartPullback

/-! Finite Fourier-support vectors form a dense core in the full weak
gradient graph at each real phase. -/

noncomputable section

open UnitAddTorus Filter Set
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

def finiteMatrixGraphCore (k : Phase) : Set (formGraph k) :=
  {u | ∃ P : Finset Index, ∀ r ∉ P, mFourierCoeff (formGraphValue k u) r = 0}

private theorem phaseGraphMode_value_coeff (k : Phase) (m r : Index) :
    mFourierCoeff (formGraphValue k (phaseGraphMode k m)) r = if r = m then 1 else 0 := by
  rw [phaseGraphMode_value,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply]

private theorem finitePhaseGraphSum_supported (k : Phase) (P : Finset Index) (c : Index → ℂ)
    (r : Index) (hr : r ∉ P) :
    mFourierCoeff (formGraphValue k (∑ m ∈ P, c m • phaseGraphMode k m)) r = 0 := by
  rw [← coefficientCLM_apply]
  simp only [map_sum,map_smul,coefficientCLM_apply,phaseGraphMode_value_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  have h : r ≠ m := fun he => hr (he ▸ hm)
  rw [ite_eq_right h,smul_zero]

theorem dense_finiteMatrixGraphCore (k : Phase) : Dense (finiteMatrixGraphCore k) := by
  intro u
  have h : Tendsto (fun P : Finset Index =>
      ∑ n ∈ P, mFourierCoeff (formGraphValue k u) n • phaseGraphMode k n) atTop (𝓝 u) :=
    hasSum_phaseGraphMode k u
  apply mem_closure_of_tendsto h
  exact Eventually.of_forall fun P =>
    ⟨P,fun r hr => finitePhaseGraphSum_supported k P (mFourierCoeff (formGraphValue k u)) r hr⟩

end PeriodicAcoustic.Class53
