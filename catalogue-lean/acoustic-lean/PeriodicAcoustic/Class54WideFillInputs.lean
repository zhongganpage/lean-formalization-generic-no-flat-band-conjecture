import PeriodicAcoustic.Class54WideGaussianData
import PeriodicAcoustic.Class54SparseFill

/-! Realize the source minimum-degree order on the exact initial
wide-window matrices and retain an executable forward initializer. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

private def orderedArrayLabel (γ₁ γ₂ : ℚ) (F : Finset Index) : Fin F.card → Index :=
  let L := (class52OrderedLabels γ₁ γ₂ F).toArray
  have h : L.size = F.card := by
    simpa only [L,List.size_toArray] using class52OrderedLabels_length γ₁ γ₂ F
  fun i => L[i.val]'(by simpa only [h] using i.isLt)

private theorem orderedArrayLabel_eq (γ₁ γ₂ : ℚ) (F : Finset Index) (i : Fin F.card) :
    orderedArrayLabel γ₁ γ₂ F i = class52OrderedLabel γ₁ γ₂ F i := by
  simp [orderedArrayLabel,class52OrderedLabel]

private theorem rationalEntry_zero_iff (a : ℚ × ℚ) :
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = 0 ↔ a = (0,0) := by
  constructor
  · intro h
    apply Prod.ext
    · have he := congrArg Complex.re h
      change (a.1 : ℝ) = 0 at he
      change a.1 = 0
      exact_mod_cast he
    · have he := congrArg Complex.im h
      change (a.2 : ℝ) = 0 at he
      change a.2 = 0
      exact_mod_cast he
  · rintro rfl
    exact Complex.ext (by simp) (by simp)

namespace WideWindowRow

private def upperInitLookup (w : WideWindowRow) : Index → Index → ℚ × ℚ :=
  let F := w.upperIndices
  fun r s => scaledGaussianMatrixEntry w.gamma1 w.gamma2 w.lower F false r s

private def lowerInitLookup (w : WideWindowRow) : Index → Index → ℚ × ℚ :=
  let F := w.upperIndices
  let G := w.lowerIndices
  fun r s => if w.dominantOnlyLower then
    scaledGaussianHybridEntry w.gamma1 w.gamma2 w.upper F G r s
  else scaledGaussianMatrixEntry w.gamma1 w.gamma2 w.upper G true r s

private theorem upperInitLookup_eq (w : WideWindowRow) (r s : Index) :
    upperInitLookup w r s = w.scaledUpperEntry r s := rfl

private theorem lowerInitLookup_eq (w : WideWindowRow) (r s : Index) :
    lowerInitLookup w r s = w.scaledLowerEntry r s := rfl

/-- The off-diagonal nonzero pattern of the exact upper matrix. -/
def upperInitialEdge (w : WideWindowRow) : Fin w.upperIndices.card → Fin w.upperIndices.card → Bool :=
  let label := orderedArrayLabel w.gamma1 w.gamma2 w.upperIndices
  let entry := upperInitLookup w
  fun i j => decide (i ≠ j ∧ entry (label i) (label j) ≠ (0,0))

/-- The off-diagonal nonzero pattern of the exact lower matrix. -/
def lowerInitialEdge (w : WideWindowRow) : Fin w.lowerIndices.card → Fin w.lowerIndices.card → Bool :=
  let label := orderedArrayLabel w.gamma1 w.gamma2 w.lowerIndices
  let entry := lowerInitLookup w
  fun i j => decide (i ≠ j ∧ entry (label i) (label j) ≠ (0,0))

theorem upperInitialEdge_iff (w : WideWindowRow) (i j : Fin w.upperIndices.card) :
    w.upperInitialEdge i j = true ↔ i ≠ j ∧
      w.upperMatrix (class52OrderedLabel w.gamma1 w.gamma2 w.upperIndices i)
        (class52OrderedLabel w.gamma1 w.gamma2 w.upperIndices j) ≠ 0 := by
  let r := class52OrderedLabel w.gamma1 w.gamma2 w.upperIndices i
  let s := class52OrderedLabel w.gamma1 w.gamma2 w.upperIndices j
  have h := w.scaledUpperEntry_cast r s
  dsimp only at h
  have he : w.scaledUpperEntry r s = (0,0) ↔ w.upperMatrix r s = 0 :=
    (rationalEntry_zero_iff _).symm.trans (by
      rw [h,mul_eq_zero]
      norm_num)
  simp only [upperInitialEdge,upperInitLookup_eq,orderedArrayLabel_eq,decide_eq_true_eq]
  exact and_congr Iff.rfl (not_congr he)

theorem lowerInitialEdge_iff (w : WideWindowRow) (i j : Fin w.lowerIndices.card) :
    w.lowerInitialEdge i j = true ↔ i ≠ j ∧
      w.lowerMatrix (class52OrderedLabel w.gamma1 w.gamma2 w.lowerIndices i)
        (class52OrderedLabel w.gamma1 w.gamma2 w.lowerIndices j) ≠ 0 := by
  let r := class52OrderedLabel w.gamma1 w.gamma2 w.lowerIndices i
  let s := class52OrderedLabel w.gamma1 w.gamma2 w.lowerIndices j
  have h := w.scaledLowerEntry_cast r s
  dsimp only at h
  have he : w.scaledLowerEntry r s = (0,0) ↔ w.lowerMatrix r s = 0 :=
    (rationalEntry_zero_iff _).symm.trans (by
      rw [h,mul_eq_zero]
      norm_num)
  simp only [lowerInitialEdge,lowerInitLookup_eq,orderedArrayLabel_eq,decide_eq_true_eq]
  exact and_congr Iff.rfl (not_congr he)

noncomputable def upperFillEquiv (w : WideWindowRow) : Fin w.upperIndices.card ≃ ↥w.upperIndices :=
  (SparseFill.finOrderEquiv _ w.upperInitialEdge).trans
    (class52PivotIndexEquiv w.gamma1 w.gamma2 w.upperIndices)

noncomputable def lowerFillEquiv (w : WideWindowRow) : Fin w.lowerIndices.card ≃ ↥w.lowerIndices :=
  (SparseFill.finOrderEquiv _ w.lowerInitialEdge).trans
    (class52PivotIndexEquiv w.gamma1 w.gamma2 w.lowerIndices)

/-- The upper initializer after the exact symbolic fill order. -/
def upperFillEntry (w : WideWindowRow) : Fin w.upperIndices.card → Fin w.upperIndices.card → ℚ × ℚ :=
  let order := SparseFill.finOrder _ w.upperInitialEdge
  let label := orderedArrayLabel w.gamma1 w.gamma2 w.upperIndices
  let orderedLabel (i : Fin w.upperIndices.card) :=
    label (order.get (i.cast (SparseFill.finOrder_length _ w.upperInitialEdge).symm))
  let entry := upperInitLookup w
  fun i j => entry (orderedLabel i) (orderedLabel j)

/-- The lower initializer after the exact symbolic fill order. -/
def lowerFillEntry (w : WideWindowRow) : Fin w.lowerIndices.card → Fin w.lowerIndices.card → ℚ × ℚ :=
  let order := SparseFill.finOrder _ w.lowerInitialEdge
  let label := orderedArrayLabel w.gamma1 w.gamma2 w.lowerIndices
  let orderedLabel (i : Fin w.lowerIndices.card) :=
    label (order.get (i.cast (SparseFill.finOrder_length _ w.lowerInitialEdge).symm))
  let entry := lowerInitLookup w
  fun i j => entry (orderedLabel i) (orderedLabel j)

theorem upperFillEntry_cast (w : WideWindowRow) (i j : Fin w.upperIndices.card) :
    let a := w.upperFillEntry i j
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = (50:ℂ)*(w.upperMatrix (w.upperFillEquiv i) (w.upperFillEquiv j)) := by
  simp only [upperFillEntry,upperInitLookup_eq,orderedArrayLabel_eq]
  exact w.scaledUpperEntry_cast (w.upperFillEquiv i) (w.upperFillEquiv j)

theorem lowerFillEntry_cast (w : WideWindowRow) (i j : Fin w.lowerIndices.card) :
    let a := w.lowerFillEntry i j
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = (50:ℂ)*(w.lowerMatrix (w.lowerFillEquiv i) (w.lowerFillEquiv j)) := by
  simp only [lowerFillEntry,lowerInitLookup_eq,orderedArrayLabel_eq]
  exact w.scaledLowerEntry_cast (w.lowerFillEquiv i) (w.lowerFillEquiv j)

end WideWindowRow
end PeriodicAcoustic.Class52
