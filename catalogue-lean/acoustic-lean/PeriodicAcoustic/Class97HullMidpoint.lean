import PeriodicAcoustic.Class97HullReflection
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-! A finite characterization of the six hull edges that is preserved by
any injective linear permutation of the eight literal corners. -/

open Matrix
open scoped Matrix

namespace PeriodicAcoustic.Class97

/-- The eight vertices of the source parallelepiped in Fourier indices. -/
def class97HullCorners : Finset HullVector :=
  { ![-1, -6, -2], ![-1, -6, 2], ![-1, 5, -2], ![-1, 5, 2],
    ![1, -5, -2], ![1, -5, 2], ![1, 6, -2], ![1, 6, 2] }

/-- A corner midpoint usually has several decompositions. Uniqueness for
a distinct corner pair detects adjacency, without computing real faces. -/
def class97UniqueMidpoint (p q : HullVector) : Prop :=
  ∀ a ∈ class97HullCorners, ∀ b ∈ class97HullCorners, a + b = p + q →
    (a = p ∧ b = q) ∨ (a = q ∧ b = p)

private local instance (v : HullVector) : Decidable (IsClass97HullEdge v) := by
  unfold IsClass97HullEdge
  infer_instance

private local instance (p q : HullVector) : Decidable (class97UniqueMidpoint p q) := by
  unfold class97UniqueMidpoint
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Check the midpoint characterization entirely by ordinary kernel
reduction on the eight explicitly displayed integer corners. -/
theorem class97Hull_edge_iff_unique_midpoint :
    ∀ p ∈ class97HullCorners, ∀ q ∈ class97HullCorners, p ≠ q →
      (IsClass97HullEdge (q - p) ↔ class97UniqueMidpoint p q) := by
  decide

private theorem class97Hull_edge_corner_pair (v : HullVector) (hv : IsClass97HullEdge v) :
    ∃ p ∈ class97HullCorners, ∃ q ∈ class97HullCorners, p ≠ q ∧ v = q - p := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨![-1,-6,-2], by decide, ![1,-5,-2], by decide, by decide, by decide⟩
  · exact ⟨![1,-5,-2], by decide, ![-1,-6,-2], by decide, by decide, by decide⟩
  · exact ⟨![-1,-6,-2], by decide, ![-1,5,-2], by decide, by decide, by decide⟩
  · exact ⟨![-1,5,-2], by decide, ![-1,-6,-2], by decide, by decide, by decide⟩
  · exact ⟨![-1,-6,-2], by decide, ![-1,-6,2], by decide, by decide, by decide⟩
  · exact ⟨![-1,-6,2], by decide, ![-1,-6,-2], by decide, by decide, by decide⟩

/-- Permuting the corners leaves adjacency and hence all oriented edge
vectors invariant. It suffices to map the corners into themselves since
the integral action is invertible. -/
theorem class97Hull_edges_preserved_of_corners (S T : HullMatrix) (hInv : S * T = 1)
    (hCorners : ∀ v ∈ class97HullCorners, T *ᵥ v ∈ class97HullCorners) :
    ∀ v, IsClass97HullEdge v → IsClass97HullEdge (T *ᵥ v) := by
  let e : HullVector ↪ HullVector :=
    ⟨fun v => T *ᵥ v, fun p q hpq => by
      have h := congrArg (fun x : HullVector => S *ᵥ x) hpq
      simpa only [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] using h⟩
  have hMap : class97HullCorners.map e = class97HullCorners := by
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact hCorners w hw
  intro v hv
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := class97Hull_edge_corner_pair v hv
  have hu := (class97Hull_edge_iff_unique_midpoint p hp q hq hpq).mp hv
  have hu' : class97UniqueMidpoint (e p) (e q) := by
    intro a ha b hb hab
    rw [← hMap] at ha hb
    obtain ⟨x, hx, hxa⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, hyb⟩ := Finset.mem_map.mp hb
    have hxy : x + y = p + q := e.injective (by
      rw [← hxa, ← hyb] at hab
      change T *ᵥ x + T *ᵥ y = T *ᵥ p + T *ᵥ q at hab
      change T *ᵥ (x + y) = T *ᵥ (p + q)
      simpa only [Matrix.mulVec_add] using hab)
    rcases hu x hx y hy hxy with h | h
    · exact Or.inl ⟨hxa.symm.trans (congrArg e h.1), hyb.symm.trans (congrArg e h.2)⟩
    · exact Or.inr ⟨hxa.symm.trans (congrArg e h.1), hyb.symm.trans (congrArg e h.2)⟩
  rw [Matrix.mulVec_sub]
  exact (class97Hull_edge_iff_unique_midpoint (e p) (hCorners p hp) (e q) (hCorners q hq)
    (fun h => hpq (e.injective h))).mpr hu'

/-- The three classified lattice matrices are the only affinely relevant
label changes preserving the literal corner set. -/
theorem class97Hull_reflection_candidates_of_corners (S T : HullMatrix) (hInv : S * T = 1)
    (hCorners : ∀ v ∈ class97HullCorners, T *ᵥ v ∈ class97HullCorners)
    (hDet : T.det = -1) (hNotInversion : T ≠ -1) :
    T = class97HullLabelReflectU ∨ T = class97HullLabelReflectV ∨ T = class97HullLabelReflectW :=
  class97Hull_reflection_candidates S T hInv (class97Hull_edges_preserved_of_corners S T hInv hCorners)
    hDet hNotInversion

end PeriodicAcoustic.Class97
