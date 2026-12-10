import PeriodicAcoustic.Class52IntervalKernelReplay
import PeriodicAcoustic.Class52IntervalPanelLookup
import Mathlib.Data.Nat.Pairing

/-! A kernel-reducible sparse initializer for the actual Class 52 panels.
It uses the same exact Gaussian matrix entries and visits the same
structurally nonzero positions as the source stencil construction. -/

namespace PeriodicAcoustic.Class52
namespace IntervalReplay.Kernel

open Class49

private def packedInt : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

private theorem packedInt_injective : Function.Injective packedInt := by
  intro a b h
  cases a <;> cases b <;> simp only [packedInt] at h
  · exact congrArg Int.ofNat (by omega)
  · omega
  · omega
  · exact congrArg Int.negSucc (by omega)

private def labelKey (q : Index) : ℕ :=
  Nat.pair (packedInt (q 0)) (Nat.pair (packedInt (q 1)) (packedInt (q 2)))

private theorem labelKey_injective : Function.Injective labelKey := by
  intro a b h
  simp only [labelKey, Nat.pair_eq_pair] at h
  funext i
  fin_cases i
  · exact packedInt_injective h.1
  · exact packedInt_injective h.2.1
  · exact packedInt_injective h.2.2

private theorem panelLabel_injective (r : WindowRow) {i j : ℕ}
    (hi : i < r.indices.card) (hj : j < r.indices.card)
    (h : panelLabel r i = panelLabel r j) : i = j := by
  let e := class52PivotIndexEquiv r.gamma1 r.gamma2 r.indices
  have he : e ⟨i, hi⟩ = e ⟨j, hj⟩ := Subtype.ext
    (by simpa only [e, class52PivotIndexEquiv_apply, ← panelLabel_eq] using h)
  exact congrArg Fin.val (e.injective he)

private def labelAt (labels : Array Index) (i : ℕ) : Index :=
  (labels[i]?).getD 0

private def slotEntries (labels : Array Index) : List (ℕ × ℕ) :=
  (List.range labels.size).map (fun i => (labelKey (labelAt labels i), i))

private def slots (labels : Array Index) : Std.TreeMap ℕ ℕ :=
  Std.TreeMap.ofList (slotEntries labels)

private theorem slotEntries_distinct (r : WindowRow) :
    (slotEntries (panelLabels r)).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  have hno : ((slotEntries (panelLabels r)).map Prod.fst).Nodup := by
    simp only [slotEntries, List.map_map, panelLabels_size]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    exact panelLabel_injective r (List.mem_range.mp hi) (List.mem_range.mp hj)
      (labelKey_injective h)
  change ((slotEntries (panelLabels r)).map Prod.fst).Pairwise (· ≠ ·) at hno
  rw [List.pairwise_map] at hno
  exact hno.imp (fun h => by simpa using h)

private theorem slots_lookup (r : WindowRow) {i : ℕ} (hi : i < r.indices.card) :
    (slots (panelLabels r))[labelKey (panelLabel r i)]? = some i := by
  apply Std.TreeMap.getElem?_ofList_of_mem (Nat.compare_eq_eq.mpr rfl) (slotEntries_distinct r)
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range.mpr (by rw [panelLabels_size]; exact hi), rfl⟩

private def candidateColumns (labels : Array Index) (inverse : Std.TreeMap ℕ ℕ)
    (offsets : List Index) (i : ℕ) : List ℕ :=
  let q := labelAt labels i
  i :: offsets.filterMap (fun d => inverse[labelKey (q + d)]?)

private def differences : List Index :=
  class52StencilDifferences.sort (class52PivotLE 0 0)

private theorem mem_candidateColumns (r : WindowRow) {i j : ℕ}
    (hi : i < r.indices.card) (hj : j < r.indices.card)
    (h : panelLabel r i = panelLabel r j ∨
      panelLabel r j - panelLabel r i ∈ class52StencilDifferences) :
    j ∈ candidateColumns (panelLabels r) (slots (panelLabels r)) differences i := by
  by_cases hij : i = j
  · subst j
    exact List.mem_cons_self
  have hdiff := h.resolve_left (fun heq => hij (panelLabel_injective r hi hj heq))
  apply List.mem_cons.mpr
  right
  refine List.mem_filterMap.mpr ⟨panelLabel r j - panelLabel r i,
    (Finset.mem_sort _).mpr hdiff, ?_⟩
  change (slots (panelLabels r))[
    labelKey (panelLabel r i + (panelLabel r j - panelLabel r i))]? = some j
  rw [add_comm (panelLabel r i), sub_add_cancel]
  exact slots_lookup r hj

private def entryAt (γ₁ γ₂ e : ℚ) (F : Finset Index) (wholeOnly : Bool)
    (labels : Array Index) (i j : ℕ) : ℚ × ℚ :=
  let q := labelAt labels i
  let p := labelAt labels j
  if q = p ∨ p - q ∈ class52StencilDifferences then
    scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly q p
  else (0, 0)

private theorem entryAt_eq_panelEntry (r : WindowRow) (wholeOnly : Bool) (i j : ℕ) :
    entryAt r.gamma1 r.gamma2 (if wholeOnly then r.upper else r.lower)
      r.indices wholeOnly (panelLabels r) i j = panelEntry r wholeOnly i j := rfl

private def panelSupport (r : WindowRow) : Finset Index :=
  class52Padded r.gamma1 r.gamma2 r.upper r.padding

def panelTriangle (r : WindowRow) (wholeOnly : Bool) : Triangle :=
  let F := panelSupport r
  let γ₁ := r.gamma1
  let γ₂ := r.gamma2
  let labels := (class52OrderedLabels γ₁ γ₂ F).toArray
  let inverse := slots labels
  let entry := entryAt γ₁ γ₂ (if wholeOnly then r.upper else r.lower) F wholeOnly labels
  initialTriangle F.card (candidateColumns labels inverse differences)
    (fun i j => encloseGaussian (entry i j))

theorem lookup_panelTriangle (r : WindowRow) (wholeOnly : Bool)
    {i j : ℕ} (hji : j ≤ i) (hi : i < r.indices.card) :
    lookup (panelTriangle r wholeOnly) i j = encloseGaussian (panelEntry r wholeOnly i j) := by
  change lookup (initialTriangle r.indices.card
    (candidateColumns (panelLabels r) (slots (panelLabels r)) differences)
    (fun i j => encloseGaussian
      (entryAt r.gamma1 r.gamma2 (if wholeOnly then r.upper else r.lower)
        r.indices wholeOnly (panelLabels r) i j))) i j = _
  rw [lookup_initialize _ _ _ hji hi, entryAt_eq_panelEntry]
  by_cases h : j ∈ candidateColumns (panelLabels r) (slots (panelLabels r)) differences i
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    have he := fun he => h (mem_candidateColumns r hi (lt_of_le_of_lt hji hi) he)
    rw [← entryAt_eq_panelEntry]
    change zeroRect = encloseGaussian (if panelLabel r i = panelLabel r j ∨
      panelLabel r j - panelLabel r i ∈ class52StencilDifferences then
      scaledGaussianMatrixEntry r.gamma1 r.gamma2 (if wholeOnly then r.upper else r.lower)
        r.indices wholeOnly (panelLabel r i) (panelLabel r j) else (0, 0))
    rw [ite_eq_right he]
    rfl

theorem agrees_panelTriangle (r : WindowRow) (wholeOnly : Bool) :
    Agrees r.indices.card 0 (panelTriangle r wholeOnly) (panelInitialTriangle r wholeOnly) := by
  intro i j _ hji hi
  rw [lookup_panelTriangle r wholeOnly hji hi, panelInitialTriangle_lookup_eq_enclose r wholeOnly hji hi]

def replayPanel (r : WindowRow) (wholeOnly : Bool) : Except ℕ (List DyadicInterval) :=
  replay (panelSupport r).card (panelTriangle r wholeOnly)

theorem replayPanel_eq (r : WindowRow) (wholeOnly : Bool) :
    replayPanel r wholeOnly = IntervalReplay.replayPanel r wholeOnly :=
  replay_eq (agrees_panelTriangle r wholeOnly)

def panelAccepted (r : WindowRow) (wholeOnly : Bool) : Bool :=
  match replayPanel r wholeOnly with
  | .error _ => false
  | .ok pivots => checkPanelReport r wholeOnly (panelReport pivots)

theorem panelAccepted_eq (r : WindowRow) (wholeOnly : Bool) :
    panelAccepted r wholeOnly = IntervalReplay.panelAccepted r wholeOnly := by
  rw [panelAccepted, replayPanel_eq]
  unfold IntervalReplay.panelAccepted replayPanelReport
  cases IntervalReplay.replayPanel r wholeOnly <;> rfl

end IntervalReplay.Kernel
end PeriodicAcoustic.Class52
