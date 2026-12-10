import PeriodicAcoustic.Class55GaussianEntries
import PeriodicAcoustic.Class54SparseSeedOrder

/-! Cached finite membership for exact hybrid Gaussian matrix entries. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

open SparseReplay

private def cachedSupport (F : Finset Index) : Std.HashSet LabelKey :=
  Std.HashSet.ofList ((class52OrderedLabels 0 0 F).map labelKey)

private theorem cachedSupport_contains (F : Finset Index) (r : Index) :
    (cachedSupport F).contains (labelKey r) = true ↔ r ∈ F := by
  rw [cachedSupport, Std.HashSet.contains_ofList, List.contains_iff_mem,
    ← mem_class52OrderedLabels 0 0 F r]
  constructor
  · intro h
    obtain ⟨s, hs, hsr⟩ := List.mem_map.mp h
    exact (labelKey_injective hsr) ▸ hs
  · intro h
    exact List.mem_map.mpr ⟨r, h, rfl⟩

private def cachedRetained (L : List (Index × (ℤ × ℤ))) (keys : Std.HashSet LabelKey)
    (l : Index) : Bool :=
  L.all fun p => decide ((l - p.1) 0 = 0) || keys.contains (labelKey (l - p.1))

private theorem cachedRetained_eq (L : List (Index × (ℤ × ℤ))) (F : Finset Index) (l : Index) :
    cachedRetained L (cachedSupport F) l = gaussianRetained L F l := by
  unfold cachedRetained gaussianRetained
  apply congrArg (fun f : Index × (ℤ × ℤ) → Bool => L.all f)
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, cachedSupport_contains]

private def hybridEntryWith (γ₁ γ₂ e : ℚ) (keep : Fin 5 → Index → Bool)
    (r s : Index) : ℚ × ℚ :=
  let outputs (j : Fin 5) :=
    let L := gaussianSquareStencil j
    (gaussianOutputsFrom L r ∩ gaussianOutputsFrom L s).filter fun l => keep j l = true
  ((if r = s then 50 * (rationalStencilDiagonal γ₁ γ₂ r - e) else 0) +
    ((∑ j : Fin 5, ∑ l ∈ outputs j, (scaledGaussianOutputEntry j r s l).1 : ℤ) : ℚ),
    ((∑ j : Fin 5, ∑ l ∈ outputs j, (scaledGaussianOutputEntry j r s l).2 : ℤ) : ℚ))

/-- Both input membership caches are constructed once, outside the two
entry-index arguments. -/
def cachedGaussianHybridEntry (γ₁ γ₂ e : ℚ) (F G : Finset Index) : Index → Index → ℚ × ℚ :=
  let keysF := cachedSupport F
  let keysG := cachedSupport G
  hybridEntryWith γ₁ γ₂ e (fun j => cachedRetained (gaussianSquareStencil j)
    (if j = 0 then keysG else keysF))

theorem cachedGaussianHybridEntry_eq (γ₁ γ₂ e : ℚ) (F G : Finset Index) :
    cachedGaussianHybridEntry γ₁ γ₂ e F G = scaledGaussianHybridEntry γ₁ γ₂ e F G := by
  have h : (fun j => cachedRetained (gaussianSquareStencil j)
      (if j = 0 then cachedSupport G else cachedSupport F)) =
      (fun j l => gaussianRetained (gaussianSquareStencil j) (if j = 0 then G else F) l) := by
    funext j l
    by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false, cachedRetained_eq]
  dsimp only [cachedGaussianHybridEntry]
  rw [h]
  rfl

end PeriodicAcoustic.Class52
