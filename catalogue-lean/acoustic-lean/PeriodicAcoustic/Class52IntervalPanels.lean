import PeriodicAcoustic.Class52IntervalReplay
import PeriodicAcoustic.Class52GaussianEntries
import PeriodicAcoustic.Class52PivotOrder
import PeriodicAcoustic.Class52WindowFiniteData

/-! Replay on the literal Class 52 source matrices, initialized from
their exact Gaussian rational entries in the proved pivot order. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

namespace IntervalReplay

def encloseRat (q : ℚ) : DyadicInterval := DyadicInterval.ofFraction q.num (q.den : ℤ)

theorem contains_encloseRat (q : ℚ) : (encloseRat q).Contains (q : ℝ) := by
  have hden : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  simpa only [encloseRat, Rat.cast_def, Int.cast_natCast] using
    DyadicInterval.contains_ofFraction q.num (q.den : ℤ) hden

def encloseGaussian (a : ℚ × ℚ) : DyadicComplexRect :=
  ⟨encloseRat a.1, encloseRat a.2⟩

theorem contains_encloseGaussian (a : ℚ × ℚ) :
    (encloseGaussian a).Contains (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) :=
  ⟨contains_encloseRat a.1, contains_encloseRat a.2⟩

private def executableSupport (r : WindowRow) : Finset Index :=
  class52Padded r.gamma1 r.gamma2 r.upper r.padding

private theorem executableSupport_eq (r : WindowRow) : executableSupport r = r.indices := rfl

def panelLabels (r : WindowRow) : Array Index :=
  (class52OrderedLabels r.gamma1 r.gamma2 (executableSupport r)).toArray

theorem panelLabels_size (r : WindowRow) : (panelLabels r).size = r.indices.card := by
  simpa only [panelLabels, executableSupport_eq, List.size_toArray] using
    class52OrderedLabels_length r.gamma1 r.gamma2 r.indices

def panelLabel (r : WindowRow) (i : ℕ) : Index :=
  ((panelLabels r)[i]?).getD 0

theorem panelLabel_eq (r : WindowRow) (i : Fin r.indices.card) :
    panelLabel r i = class52OrderedLabel r.gamma1 r.gamma2 r.indices i := by
  have h : (i : ℕ) < (class52OrderedLabels r.gamma1 r.gamma2 r.indices).length :=
    by rw [class52OrderedLabels_length]; exact i.isLt
  simp only [panelLabel, panelLabels, executableSupport_eq, List.getElem?_toArray,
    List.getElem?_eq_getElem h,
    Option.getD_some, class52OrderedLabel, List.get_eq_getElem, Fin.val_cast]

private theorem panelLabel_inj (r : WindowRow) {i j : ℕ}
    (hi : i < r.indices.card) (hj : j < r.indices.card)
    (h : panelLabel r i = panelLabel r j) : i = j := by
  let e := class52PivotIndexEquiv r.gamma1 r.gamma2 r.indices
  have he : e ⟨i, hi⟩ = e ⟨j, hj⟩ := Subtype.ext
    (by simpa only [e, class52PivotIndexEquiv_apply, ← panelLabel_eq] using h)
  exact congrArg Fin.val (e.injective he)

private abbrev LabelKey := ℤ × ℤ × ℤ

private def labelKey (x : Index) : LabelKey := (x 0, x 1, x 2)

private theorem labelKey_injective : Function.Injective labelKey := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun q : LabelKey => q.2.1) h
  · exact congrArg (fun q : LabelKey => q.2.2) h

private def slotEntriesFrom (labels : Array Index) : List (LabelKey × ℕ) :=
  (List.range labels.size).map fun i => (labelKey ((labels[i]?).getD 0), i)

private def slotEntries (r : WindowRow) : List (LabelKey × ℕ) :=
  slotEntriesFrom (panelLabels r)

private theorem slotEntries_distinct (r : WindowRow) :
    (slotEntries r).Pairwise (fun a b => (a.1 == b.1) = false) := by
  have hno : ((slotEntries r).map Prod.fst).Nodup := by
    simp only [slotEntries, slotEntriesFrom, List.map_map, panelLabels_size]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    exact panelLabel_inj r (List.mem_range.mp hi) (List.mem_range.mp hj) (labelKey_injective h)
  change ((slotEntries r).map Prod.fst).Pairwise (· ≠ ·) at hno
  rw [List.pairwise_map] at hno
  exact hno.imp (fun h => beq_eq_false_iff_ne.mpr h)

private theorem slotEntries_lookup (r : WindowRow) {i : ℕ} (hi : i < r.indices.card) :
    (Std.HashMap.ofList (slotEntries r))[labelKey (panelLabel r i)]? = some i := by
  apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _) (slotEntries_distinct r)
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range.mpr (by rw [panelLabels_size]; exact hi), rfl⟩

private def candidateColumnsFrom (labels : Array Index) (slots : Std.HashMap LabelKey ℕ)
    (differences : List Index) (i : ℕ) : List ℕ :=
  let q := (labels[i]?).getD 0
  i :: differences.filterMap (fun d => slots[labelKey (q + d)]?)

/-- The diagonal and the source stencil neighbors are the only
initial entries visited in each pivot row. -/
def panelCandidateColumns (r : WindowRow) : ℕ → List ℕ :=
  candidateColumnsFrom (panelLabels r) (Std.HashMap.ofList (slotEntries r))
    (class52StencilDifferences.sort (class52PivotLE 0 0))

private theorem mem_panelCandidateColumns (r : WindowRow) {i j : ℕ}
    (hi : i < r.indices.card) (hj : j < r.indices.card)
    (h : panelLabel r i = panelLabel r j ∨
      panelLabel r j - panelLabel r i ∈ class52StencilDifferences) :
    j ∈ panelCandidateColumns r i := by
  by_cases hij : i = j
  · subst j
    exact List.mem_cons_self
  have hdiff := h.resolve_left (fun heq => hij (panelLabel_inj r hi hj heq))
  unfold panelCandidateColumns candidateColumnsFrom
  apply List.mem_cons.mpr
  right
  refine List.mem_filterMap.mpr ⟨panelLabel r j - panelLabel r i,
    (Finset.mem_sort _).mpr hdiff, ?_⟩
  change (Std.HashMap.ofList (slotEntries r))[
    labelKey (panelLabel r i + (panelLabel r j - panelLabel r i))]? = some j
  rw [add_comm (panelLabel r i), sub_add_cancel]
  exact slotEntries_lookup r hj

private def sparseGaussianEntry (γ₁ γ₂ e : ℚ) (F : Finset Index) (wholeOnly : Bool)
    (r s : Index) : ℚ × ℚ :=
  if r = s ∨ s - r ∈ class52StencilDifferences then
    scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly r s
  else (0, 0)

private theorem sparseGaussianEntry_eq (γ₁ γ₂ e : ℚ) (F : Finset Index) (wholeOnly : Bool)
    (r s : Index) :
    sparseGaussianEntry γ₁ γ₂ e F wholeOnly r s = scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly r s := by
  unfold sparseGaussianEntry
  split
  · rfl
  · rename_i hn
    exact (scaledGaussianMatrixEntry_eq_zero_of_not_difference γ₁ γ₂ e F wholeOnly r s
      (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))).symm

private def orderedEntry (γ₁ γ₂ e : ℚ) (F : Finset Index) (wholeOnly : Bool)
    (labels : Array Index) (i j : ℕ) : ℚ × ℚ :=
  sparseGaussianEntry γ₁ γ₂ e F wholeOnly ((labels[i]?).getD 0) ((labels[j]?).getD 0)

/-- Exact source entries in pivot order, with the source factor 50 already
included. `wholeOnly = true` uses the lower matrix at the upper endpoint. -/
def panelEntry (r : WindowRow) (wholeOnly : Bool) : ℕ → ℕ → ℚ × ℚ :=
  orderedEntry r.gamma1 r.gamma2 (if wholeOnly then r.upper else r.lower)
    (executableSupport r) wholeOnly (panelLabels r)

noncomputable def exactPanelEntry (r : WindowRow) (wholeOnly : Bool) (i j : ℕ) : ℂ :=
  let a := panelEntry r wholeOnly i j
  ⟨(a.1 : ℝ), (a.2 : ℝ)⟩

def panelInitialTriangle (r : WindowRow) (wholeOnly : Bool) : LowerTriangle :=
  let F := executableSupport r
  let γ₁ := r.gamma1
  let γ₂ := r.gamma2
  let labels := (class52OrderedLabels γ₁ γ₂ F).toArray
  let slots := Std.HashMap.ofList (slotEntriesFrom labels)
  let differences := class52StencilDifferences.sort (class52PivotLE 0 0)
  let entry := orderedEntry γ₁ γ₂ (if wholeOnly then r.upper else r.lower) F wholeOnly labels
  initializeLowerCandidates F.card (candidateColumnsFrom labels slots differences)
    (fun i j => encloseGaussian (entry i j))

/-- The computational certificate for a selected source row and endpoint. -/
def replayPanel (r : WindowRow) (wholeOnly : Bool) : Except ℕ (List DyadicInterval) :=
  replay (executableSupport r).card (panelInitialTriangle r wholeOnly)

theorem panelInitialTriangle_encloses (r : WindowRow) (wholeOnly : Bool) :
    Encloses r.indices.card 0 (panelInitialTriangle r wholeOnly) (exactPanelEntry r wholeOnly) := by
  intro i j _ hji hi
  have hi' : i < (executableSupport r).card := by simpa only [executableSupport_eq] using hi
  change (lookup (initializeLowerCandidates (executableSupport r).card (panelCandidateColumns r)
    (fun i j => encloseGaussian (panelEntry r wholeOnly i j))) i j).Contains _
  rw [lookup_initializeLowerCandidates _ _ _ hji hi']
  by_cases hc : j ∈ panelCandidateColumns r i
  · rw [ite_eq_left hc]
    exact contains_encloseGaussian (panelEntry r wholeOnly i j)
  · have hnot := fun h => hc (mem_panelCandidateColumns r hi (lt_of_le_of_lt hji hi) h)
    have hzero : panelEntry r wholeOnly i j = (0, 0) := by
      exact ite_eq_right hnot
    rw [ite_eq_right hc, exactPanelEntry, hzero]
    exact contains_encloseGaussian (0, 0)

private theorem scaledGaussianDiagonal_im (γ₁ γ₂ e : ℚ) (F : Finset Index)
    (wholeOnly : Bool) (r : Index) :
    (scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly r r).2 = 0 := by
  have h : ∀ j l, (scaledGaussianOutputEntry j r r l).2 = 0 := by
    intro j l
    simp [scaledGaussianOutputEntry, gaussianConjProduct, mul_comm]
  simp [scaledGaussianMatrixEntry, h]

theorem exactPanelEntry_diagonal_im (r : WindowRow) (wholeOnly : Bool) (i : ℕ) :
    (exactPanelEntry r wholeOnly i i).im = 0 := by
  simp [exactPanelEntry, panelEntry, orderedEntry, sparseGaussianEntry_eq, scaledGaussianDiagonal_im]

theorem replayPanel_sound (r : WindowRow) (wholeOnly : Bool) {pivots : List DyadicInterval}
    (h : replayPanel r wholeOnly = .ok pivots) :
    ExactReplay r.indices.card 0 (exactPanelEntry r wholeOnly) pivots :=
  replay_sound (panelInitialTriangle_encloses r wholeOnly)
    (fun i _ => exactPanelEntry_diagonal_im r wholeOnly i) h

private theorem gaussianMatrixOutputs_lower (r : WindowRow) (j : Fin 5) :
    gaussianMatrixOutputs r.indices true j = r.lowerOutputs j := by
  ext t
  simp only [mem_gaussianMatrixOutputs_lower_iff, WindowRow.mem_lowerOutputs_iff,
    WindowRow.upperOutputs]

/-- The unscaled comparison selected in the source table. -/
noncomputable def panelPhysicalMatrix (r : WindowRow) (wholeOnly : Bool) :
    Matrix r.indices r.indices ℂ :=
  if wholeOnly then r.lowerMatrix else r.upperMatrix

/-- The real/imaginary entry bridge to the physical comparison, with
both row labels given by the exact pivot ordering. -/
theorem exactPanelEntry_eq_physical (r : WindowRow) (wholeOnly : Bool)
    (i j : Fin r.indices.card) :
    exactPanelEntry r wholeOnly i j =
      (50 : ℂ) * panelPhysicalMatrix r wholeOnly
        (class52OrderedLabel r.gamma1 r.gamma2 r.indices i)
        (class52OrderedLabel r.gamma1 r.gamma2 r.indices j) := by
  change (⟨((panelEntry r wholeOnly i j).1 : ℝ),
    ((panelEntry r wholeOnly i j).2 : ℝ)⟩ : ℂ) = _
  have he :
      panelEntry r wholeOnly i j =
        scaledGaussianMatrixEntry r.gamma1 r.gamma2 (if wholeOnly then r.upper else r.lower)
          r.indices wholeOnly
          (class52OrderedLabel r.gamma1 r.gamma2 r.indices i)
          (class52OrderedLabel r.gamma1 r.gamma2 r.indices j) := by
    dsimp only [panelEntry, orderedEntry]
    rw [← panelLabel_eq r i, ← panelLabel_eq r j]
    exact sparseGaussianEntry_eq _ _ _ _ _ _ _
  rw [he, scaledGaussianMatrixEntry_cast]
  cases wholeOnly
  · have hup : gaussianMatrixOutputs r.indices false = r.upperOutputs :=
      funext (gaussianMatrixOutputs_upper_eq r.indices)
    simp [panelPhysicalMatrix, WindowRow.upperMatrix, hup]
  · have hlo : gaussianMatrixOutputs r.indices true = r.lowerOutputs :=
      funext (gaussianMatrixOutputs_lower r)
    simp [panelPhysicalMatrix, WindowRow.lowerMatrix, hlo]

/-- Numerical summary of a successful replay, using exact integer
ticks for the least certified absolute pivot. -/
structure PanelReport where
  size : ℕ
  negatives : ℕ
  minAbsTicks : Option ℤ
  deriving DecidableEq, Repr

def panelReport (pivots : List DyadicInterval) : PanelReport :=
  ⟨pivots.length, negativeCount pivots, (pivots.map absPivotLowerTicks).min?⟩

def replayPanelReport (r : WindowRow) (wholeOnly : Bool) : Except ℕ PanelReport :=
  (replayPanel r wholeOnly).map panelReport

/-- The recorded matrix size, sign count and strictly positive scaled
pivot margin all agree with the source row. -/
def checkPanelReport (r : WindowRow) (wholeOnly : Bool) (s : PanelReport) : Bool :=
  let m := if wholeOnly then r.lowerPivotMilli else r.upperPivotMilli
  s.size == r.matrixSize && s.negatives == r.negativeCount &&
    (s.minAbsTicks.elim false fun t => decide ((50 : ℤ) * m * DyadicInterval.scale < 1000 * t))

/-- A replay is accepted only when its live pivots succeed and its
source count and pivot bound are verified. -/
def panelAccepted (r : WindowRow) (wholeOnly : Bool) : Bool :=
  match replayPanelReport r wholeOnly with
  | .error _ => false
  | .ok s => checkPanelReport r wholeOnly s

theorem panelAccepted_replay {r : WindowRow} {wholeOnly : Bool}
    (h : panelAccepted r wholeOnly = true) :
    ∃ pivots, replayPanel r wholeOnly = .ok pivots ∧ negativeCount pivots = r.negativeCount := by
  cases hr : replayPanel r wholeOnly with
  | error j => simp [panelAccepted, replayPanelReport, Except.map, hr] at h
  | ok pivots =>
    refine ⟨pivots, rfl, ?_⟩
    simp only [panelAccepted, replayPanelReport, Except.map, hr, checkPanelReport, panelReport,
      Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2

theorem exactReplay_of_panelAccepted {r : WindowRow} {wholeOnly : Bool}
    (h : panelAccepted r wholeOnly = true) :
    ∃ pivots, ExactReplay r.indices.card 0 (exactPanelEntry r wholeOnly) pivots ∧
      negativeCount pivots = r.negativeCount := by
  obtain ⟨pivots, hp, hcount⟩ := panelAccepted_replay h
  exact ⟨pivots, replayPanel_sound r wholeOnly hp, hcount⟩

end IntervalReplay

end PeriodicAcoustic.Class52
