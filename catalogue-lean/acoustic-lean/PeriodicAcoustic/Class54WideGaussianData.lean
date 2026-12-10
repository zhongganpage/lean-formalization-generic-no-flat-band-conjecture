import PeriodicAcoustic.Class54WideWindowData
import PeriodicAcoustic.Class55GaussianEntries

/-! Executable entries of the literal wide comparisons, in their
50-scaled units. These are the exact inputs to the fill and LDL order. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52.WideWindowRow

def scaledUpperEntry (w : WideWindowRow) (r s : Index) : ℚ × ℚ :=
  scaledGaussianMatrixEntry w.gamma1 w.gamma2 w.lower w.upperIndices false r s

def scaledLowerEntry (w : WideWindowRow) (r s : Index) : ℚ × ℚ :=
  if w.dominantOnlyLower then
    scaledGaussianHybridEntry w.gamma1 w.gamma2 w.upper w.upperIndices w.lowerIndices r s
  else scaledGaussianMatrixEntry w.gamma1 w.gamma2 w.upper w.lowerIndices true r s

theorem scaledUpperEntry_cast (w : WideWindowRow) (r s : w.upperIndices) :
    let a := w.scaledUpperEntry r s
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = (50:ℂ)*(w.upperMatrix r s) := by
  unfold scaledUpperEntry upperMatrix upperOutputs
  have h : gaussianMatrixOutputs w.upperIndices false =
      fun j => reachedStencilOutputs (squareStencil j) w.upperIndices :=
    funext (gaussianMatrixOutputs_upper_eq _)
  rw [← h]
  exact scaledGaussianMatrixEntry_cast w.gamma1 w.gamma2 w.lower w.upperIndices false r s

theorem scaledLowerEntry_cast (w : WideWindowRow) (r s : w.lowerIndices) :
    let a := w.scaledLowerEntry r s
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = (50:ℂ)*(w.lowerMatrix r s) := by
  unfold scaledLowerEntry lowerMatrix lowerOutputs
  by_cases h : w.dominantOnlyLower = true
  · simp only [h,ite_true]
    exact scaledGaussianHybridEntry_cast w.gamma1 w.gamma2 w.upper w.upperIndices w.lowerIndices
      r s (widePadded_nonzero_axial _ _ _ _ _ r.property)
  · simp only [h]
    exact scaledGaussianMatrixEntry_cast w.gamma1 w.gamma2 w.upper w.lowerIndices true r s

theorem scaledUpperEntry_eq_zero_of_not_difference (w : WideWindowRow) (r s : Index)
    (hne : r ≠ s) (hd : s-r ∉ class52StencilDifferences) :
    w.scaledUpperEntry r s = (0,0) :=
  scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd

theorem scaledLowerEntry_eq_zero_of_not_difference (w : WideWindowRow) (r s : Index)
    (hne : r ≠ s) (hd : s-r ∉ class52StencilDifferences) :
    w.scaledLowerEntry r s = (0,0) := by
  unfold scaledLowerEntry
  by_cases h : w.dominantOnlyLower = true
  · simp only [h,ite_true]
    exact scaledGaussianHybridEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd
  · simp only [h]
    exact scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd

end PeriodicAcoustic.Class52.WideWindowRow
