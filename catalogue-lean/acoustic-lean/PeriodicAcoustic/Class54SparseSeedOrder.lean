import PeriodicAcoustic.Class54SparseFill
import PeriodicAcoustic.Class52PivotOrder
import Std.Data.HashSet.Lemmas

/-! Initialize the exact minimum-degree graph by visiting only the
stencil neighbors of each Fourier label. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52.SparseReplay

abbrev LabelKey := ℤ × ℤ × ℤ

def labelKey (r : Index) : LabelKey := (r 0, r 1, r 2)

theorem labelKey_injective : Function.Injective labelKey := by
  intro r s h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun q : LabelKey => q.2.1) h
  · exact congrArg (fun q : LabelKey => q.2.2) h

private def supportKeys (labels : List Index) : Std.HashSet LabelKey :=
  Std.HashSet.ofList (labels.map labelKey)

private theorem supportKeys_contains (labels : List Index) (r : Index) :
    (supportKeys labels).contains (labelKey r) = true ↔ r ∈ labels := by
  rw [supportKeys, Std.HashSet.contains_ofList, List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := List.mem_map.mp h
    exact (labelKey_injective he) ▸ hs
  · intro h
    exact List.mem_map.mpr ⟨r, h, rfl⟩

private def seedNeighbors (keys : Std.HashSet LabelKey) (entry : Index → Index → ℚ × ℚ)
    (r : Index) : Finset Index :=
  (class52StencilDifferences.image (fun d => r + d)).filter (fun s =>
    keys.contains (labelKey s) = true ∧ r ≠ s ∧ entry r s ≠ (0, 0))

/-- Initial adjacency constructed by exact nonzero entries at the
potential stencil offsets. The label list supplies stable tie breaks. -/
def sparseSeedRows (labels : List Index) (entry : Index → Index → ℚ × ℚ) :
    List (SparseFill.Row Index) :=
  let keys := supportKeys labels
  labels.map (fun r => ⟨r, seedNeighbors keys entry r⟩)

set_option maxHeartbeats 500000 in
theorem sparseSeedRows_eq_ofAdjacency (labels : List Index) (entry : Index → Index → ℚ × ℚ)
    (hz : ∀ r s, r ≠ s → s - r ∉ class52StencilDifferences → entry r s = (0, 0)) :
    sparseSeedRows labels entry =
      SparseFill.ofAdjacency labels (fun r s => decide (entry r s ≠ (0, 0))) := by
  unfold sparseSeedRows SparseFill.ofAdjacency
  apply congrArg (fun f : Index → SparseFill.Row Index => labels.map f)
  funext r
  apply congrArg (SparseFill.Row.mk r)
  ext s
  have himage : s ∈ class52StencilDifferences.image (fun d => r + d) ↔
      s - r ∈ class52StencilDifferences := by
    constructor
    · intro hs
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
      simpa only [add_comm r, add_sub_cancel_right] using hd
    · intro hs
      exact Finset.mem_image.mpr ⟨s - r, hs, by rw [add_comm r, sub_add_cancel]⟩
  simp only [seedNeighbors, Finset.mem_filter, himage, supportKeys_contains, List.mem_toFinset,
    List.mem_filter, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hs, hne, hval⟩
    exact ⟨hs, hne, hval⟩
  · rintro ⟨hs, hne, hval⟩
    have hd : s - r ∈ class52StencilDifferences := by
      by_contra h
      exact hval (hz r s hne h)
    exact ⟨hd, hs, hne, hval⟩

/-- Stable minimum-current-degree pivots started in the literal Class 52
order. Its initial graph is constructed from the sparse stencil. -/
def minimumDegreeLabels (γ₁ γ₂ : ℚ) (F : Finset Index) (entry : Index → Index → ℚ × ℚ) :
    List Index :=
  SparseFill.order (sparseSeedRows (class52OrderedLabels γ₁ γ₂ F) entry)

theorem minimumDegreeLabels_eq_source (γ₁ γ₂ : ℚ) (F : Finset Index) (entry : Index → Index → ℚ × ℚ)
    (hz : ∀ r s, r ≠ s → s - r ∉ class52StencilDifferences → entry r s = (0, 0)) :
    minimumDegreeLabels γ₁ γ₂ F entry =
      SparseFill.order (SparseFill.ofAdjacency (class52OrderedLabels γ₁ γ₂ F)
        (fun r s => decide (entry r s ≠ (0, 0)))) := by
  rw [minimumDegreeLabels, sparseSeedRows_eq_ofAdjacency _ _ hz]

theorem minimumDegreeLabels_perm (γ₁ γ₂ : ℚ) (F : Finset Index) (entry : Index → Index → ℚ × ℚ) :
    (minimumDegreeLabels γ₁ γ₂ F entry).Perm (class52OrderedLabels γ₁ γ₂ F) := by
  have h (L : List Index) : (sparseSeedRows L entry).map SparseFill.Row.vertex = L := by
    rw [sparseSeedRows, List.map_map]
    exact List.map_id L
  have hp := SparseFill.order_perm (sparseSeedRows (class52OrderedLabels γ₁ γ₂ F) entry) (by
    rw [h]
    exact class52OrderedLabels_nodup γ₁ γ₂ F)
  simpa only [h, minimumDegreeLabels] using hp

end PeriodicAcoustic.Class52.SparseReplay
