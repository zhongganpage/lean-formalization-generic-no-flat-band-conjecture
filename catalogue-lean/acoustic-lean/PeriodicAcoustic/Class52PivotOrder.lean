import PeriodicAcoustic.Class52IndexGeometry
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

/-! The exact elimination order for Class 52: decreasing diagonal,
with ascending lexicographic order on the three labels in a tie. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

private abbrev PivotKey := ℚ ×ₗ (ℤ ×ₗ (ℤ ×ₗ ℤ))

private def pivotKey (γ₁ γ₂ : ℚ) (r : Index) : PivotKey :=
  toLex (-rationalStencilDiagonal γ₁ γ₂ r,toLex (r 0,toLex (r 1,r 2)))

private theorem pivotKey_injective (γ₁ γ₂ : ℚ) : Function.Injective (pivotKey γ₁ γ₂) := by
  intro r s h
  have h₀ := congrArg (fun p : PivotKey => (ofLex (ofLex p).2).1) h
  have h₁ := congrArg (fun p : PivotKey => (ofLex (ofLex (ofLex p).2).2).1) h
  have h₂ := congrArg (fun p : PivotKey => (ofLex (ofLex (ofLex p).2).2).2) h
  change r 0 = s 0 at h₀
  change r 1 = s 1 at h₁
  change r 2 = s 2 at h₂
  funext i
  fin_cases i <;> assumption

/-- Non-strict lexicographic comparison in axial, then transverse order. -/
def class52IndexLexLE (r s : Index) : Prop :=
  r 0 < s 0 ∨ r 0 = s 0 ∧ (r 1 < s 1 ∨ r 1 = s 1 ∧ r 2 ≤ s 2)

def class52PivotLE (γ₁ γ₂ : ℚ) (r s : Index) : Prop :=
  pivotKey γ₁ γ₂ r ≤ pivotKey γ₁ γ₂ s

instance (γ₁ γ₂ : ℚ) : DecidableRel (class52PivotLE γ₁ γ₂) := fun r s =>
  inferInstanceAs (Decidable (pivotKey γ₁ γ₂ r ≤ pivotKey γ₁ γ₂ s))

instance (γ₁ γ₂ : ℚ) : IsTrans Index (class52PivotLE γ₁ γ₂) where
  trans _ _ _ := le_trans

instance (γ₁ γ₂ : ℚ) : Std.Antisymm (class52PivotLE γ₁ γ₂) where
  antisymm _ _ h₁ h₂ := pivotKey_injective γ₁ γ₂ (le_antisymm h₁ h₂)

instance (γ₁ γ₂ : ℚ) : Std.Total (class52PivotLE γ₁ γ₂) where
  total r s := le_total (pivotKey γ₁ γ₂ r) (pivotKey γ₁ γ₂ s)

theorem class52PivotLE_iff (γ₁ γ₂ : ℚ) (r s : Index) :
    class52PivotLE γ₁ γ₂ r s ↔ rationalStencilDiagonal γ₁ γ₂ s < rationalStencilDiagonal γ₁ γ₂ r ∨
      rationalStencilDiagonal γ₁ γ₂ r = rationalStencilDiagonal γ₁ γ₂ s ∧ class52IndexLexLE r s := by
  simp only [class52PivotLE,pivotKey,Prod.Lex.toLex_le_toLex,neg_lt_neg_iff,neg_inj,class52IndexLexLE]

/-- A duplicate-free list of the exact finite support in source order. -/
def class52OrderedLabels (γ₁ γ₂ : ℚ) (F : Finset Index) : List Index :=
  F.sort (class52PivotLE γ₁ γ₂)

theorem class52OrderedLabels_pairwise (γ₁ γ₂ : ℚ) (F : Finset Index) :
    (class52OrderedLabels γ₁ γ₂ F).Pairwise (fun r s =>
      rationalStencilDiagonal γ₁ γ₂ s < rationalStencilDiagonal γ₁ γ₂ r ∨
        rationalStencilDiagonal γ₁ γ₂ r = rationalStencilDiagonal γ₁ γ₂ s ∧ class52IndexLexLE r s) :=
  (Finset.pairwise_sort F (class52PivotLE γ₁ γ₂)).imp fun h =>
    (class52PivotLE_iff γ₁ γ₂ _ _).mp h

theorem mem_class52OrderedLabels (γ₁ γ₂ : ℚ) (F : Finset Index) (r : Index) :
    r ∈ class52OrderedLabels γ₁ γ₂ F ↔ r ∈ F :=
  Finset.mem_sort (class52PivotLE γ₁ γ₂)

theorem class52OrderedLabels_nodup (γ₁ γ₂ : ℚ) (F : Finset Index) :
    (class52OrderedLabels γ₁ γ₂ F).Nodup :=
  Finset.sort_nodup F (class52PivotLE γ₁ γ₂)

theorem class52OrderedLabels_length (γ₁ γ₂ : ℚ) (F : Finset Index) :
    (class52OrderedLabels γ₁ γ₂ F).length = F.card :=
  Finset.length_sort (s := F) (class52PivotLE γ₁ γ₂)

/-- Read the Fourier label at a finite pivot slot. -/
def class52OrderedLabel (γ₁ γ₂ : ℚ) (F : Finset Index) (i : Fin F.card) : ↥F :=
  let i' := i.cast (class52OrderedLabels_length γ₁ γ₂ F).symm
  ⟨(class52OrderedLabels γ₁ γ₂ F).get i',
    (mem_class52OrderedLabels γ₁ γ₂ F _).mp (List.get_mem _ i')⟩

private theorem class52OrderedLabel_injective (γ₁ γ₂ : ℚ) (F : Finset Index) :
    Function.Injective (class52OrderedLabel γ₁ γ₂ F) := by
  intro i j h
  have hi := (class52OrderedLabels_nodup γ₁ γ₂ F).injective_get (congrArg Subtype.val h)
  have hval := congrArg (fun q : Fin (class52OrderedLabels γ₁ γ₂ F).length => q.val) hi
  exact Fin.ext hval

private theorem class52OrderedLabel_surjective (γ₁ γ₂ : ℚ) (F : Finset Index) :
    Function.Surjective (class52OrderedLabel γ₁ γ₂ F) := by
  intro r
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_class52OrderedLabels γ₁ γ₂ F r).mpr r.property)
  refine ⟨i.cast (class52OrderedLabels_length γ₁ γ₂ F),Subtype.ext ?_⟩
  simpa [class52OrderedLabel] using hi

/-- Reindex a matrix on the Fourier set by its exact elimination order. -/
noncomputable def class52PivotIndexEquiv (γ₁ γ₂ : ℚ) (F : Finset Index) : Fin F.card ≃ ↥F :=
  Equiv.ofBijective _ ⟨class52OrderedLabel_injective γ₁ γ₂ F,class52OrderedLabel_surjective γ₁ γ₂ F⟩

@[simp] theorem class52PivotIndexEquiv_apply (γ₁ γ₂ : ℚ) (F : Finset Index) (i : Fin F.card) :
    class52PivotIndexEquiv γ₁ γ₂ F i = class52OrderedLabel γ₁ γ₂ F i := rfl

end PeriodicAcoustic.Class52
