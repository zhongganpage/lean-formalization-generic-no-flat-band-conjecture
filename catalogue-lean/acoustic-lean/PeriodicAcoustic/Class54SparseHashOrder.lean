import PeriodicAcoustic.Class54SparseSeedOrder
import PeriodicAcoustic.Class54HashFill

/-! The sparse Fourier initializer and hash-based symbolic fill use
exactly the same pivot labels as the source minimum-degree order. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52.SparseReplay

local instance : Hashable Index where
  hash r := hash (labelKey r)

local instance : LawfulHashable Index where
  hash_eq _ _ h := congrArg hash (eq_of_beq h)

private def toHashRow (r : SparseFill.Row Index) : SparseFill.HashRow Index :=
  ⟨r.vertex, Std.HashSet.ofList (r.neighbors.sort (class52PivotLE 0 0))⟩

private theorem toHashRow_toRow (r : SparseFill.Row Index) :
    (toHashRow r).toRow = r := by
  cases r with
  | mk vertex neighbors =>
    apply congrArg (SparseFill.Row.mk vertex)
    ext s
    simp only [toHashRow, List.mem_toFinset, Std.HashSet.mem_toList,
      Std.HashSet.mem_ofList, List.contains_iff_mem, Finset.mem_sort]

/-- The source stable tie break can be calculated with constant-time
adjacency cardinalities and hash-based union. -/
def fastMinimumDegreeLabels (γ₁ γ₂ : ℚ) (F : Finset Index)
    (entry : Index → Index → ℚ × ℚ) : List Index :=
  SparseFill.hashOrder ((sparseSeedRows (class52OrderedLabels γ₁ γ₂ F) entry).map toHashRow)

theorem fastMinimumDegreeLabels_eq (γ₁ γ₂ : ℚ) (F : Finset Index)
    (entry : Index → Index → ℚ × ℚ) :
    fastMinimumDegreeLabels γ₁ γ₂ F entry = minimumDegreeLabels γ₁ γ₂ F entry := by
  simp only [fastMinimumDegreeLabels, minimumDegreeLabels, SparseFill.hashOrder_eq_order,
    List.map_map, Function.comp_def, toHashRow_toRow]
  exact congrArg SparseFill.order (List.map_id _)

end PeriodicAcoustic.Class52.SparseReplay
