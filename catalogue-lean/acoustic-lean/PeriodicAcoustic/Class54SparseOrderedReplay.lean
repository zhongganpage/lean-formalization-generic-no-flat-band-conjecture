import PeriodicAcoustic.Class54SparseSeedOrder
import PeriodicAcoustic.Class52IntervalPanelInertia

/-! Sparse certified LDL replay in the exact stable minimum-degree
order of a finite stencil endpoint. -/

open UnitAddTorus Matrix

namespace PeriodicAcoustic.Class52.SparseReplay

open IntervalReplay

structure Endpoint where
  support : Finset Index
  gamma1 : ℚ
  gamma2 : ℚ
  scaledEntry : Index → Index → ℚ × ℚ

def Endpoint.pivotLabels (p : Endpoint) : List Index :=
  minimumDegreeLabels p.gamma1 p.gamma2 p.support p.scaledEntry

private theorem Endpoint.pivotLabels_nodup (p : Endpoint) : p.pivotLabels.Nodup :=
  (minimumDegreeLabels_perm p.gamma1 p.gamma2 p.support p.scaledEntry).nodup_iff.mpr
    (class52OrderedLabels_nodup p.gamma1 p.gamma2 p.support)

private theorem Endpoint.pivotLabels_length (p : Endpoint) : p.pivotLabels.length = p.support.card :=
  (minimumDegreeLabels_perm p.gamma1 p.gamma2 p.support p.scaledEntry).length_eq.trans
    (class52OrderedLabels_length p.gamma1 p.gamma2 p.support)

private theorem Endpoint.mem_pivotLabels (p : Endpoint) (r : Index) :
    r ∈ p.pivotLabels ↔ r ∈ p.support :=
  ((minimumDegreeLabels_perm p.gamma1 p.gamma2 p.support p.scaledEntry).mem_iff).trans
    (mem_class52OrderedLabels p.gamma1 p.gamma2 p.support r)

def Endpoint.pivotLabel (p : Endpoint) (i : Fin p.support.card) : p.support :=
  let j := i.cast p.pivotLabels_length.symm
  ⟨p.pivotLabels.get j, (p.mem_pivotLabels _).mp (List.get_mem _ _)⟩

noncomputable def Endpoint.pivotEquiv (p : Endpoint) : Fin p.support.card ≃ p.support :=
  Equiv.ofBijective p.pivotLabel
    ⟨fun i j h => by
      have he := p.pivotLabels_nodup.injective_get (congrArg Subtype.val h)
      exact Fin.ext (congrArg (fun k : Fin p.pivotLabels.length => k.val) he),
      fun r => by
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((p.mem_pivotLabels r).mpr r.property)
        refine ⟨j.cast p.pivotLabels_length, Subtype.ext ?_⟩
        simpa only [Endpoint.pivotLabel, Fin.cast_cast, Fin.cast_eq_self] using hj⟩

private def arrayLabel (a : Array Index) (i : ℕ) : Index := (a[i]?).getD 0

private theorem Endpoint.arrayLabel_eq (p : Endpoint) (i : Fin p.support.card) :
    arrayLabel p.pivotLabels.toArray i.val = (p.pivotLabel i).val := by
  have hi : i.val < p.pivotLabels.toArray.size := by simpa only [List.size_toArray, p.pivotLabels_length]
    using i.isLt
  simp only [arrayLabel, Array.getElem?_eq_getElem hi, Option.getD_some, List.getElem_toArray,
    Endpoint.pivotLabel, List.get_eq_getElem, Fin.val_cast]

private def indexSlots (a : Array Index) : List (LabelKey × ℕ) :=
  (List.range a.size).map fun i => (labelKey (arrayLabel a i), i)

private theorem Endpoint.indexSlots_distinct (p : Endpoint) :
    (indexSlots p.pivotLabels.toArray).Pairwise (fun a b => (a.1 == b.1) = false) := by
  have h : ((indexSlots p.pivotLabels.toArray).map Prod.fst).Nodup := by
    simp only [indexSlots, List.map_map, List.size_toArray, p.pivotLabels_length]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    have hfi : i < p.support.card := List.mem_range.mp hi
    have hfj : j < p.support.card := List.mem_range.mp hj
    have he : (p.pivotLabel ⟨i, hfi⟩).val = (p.pivotLabel ⟨j, hfj⟩).val := by
      rw [← p.arrayLabel_eq ⟨i, hfi⟩, ← p.arrayLabel_eq ⟨j, hfj⟩]
      exact labelKey_injective h
    exact congrArg Fin.val (p.pivotEquiv.injective (Subtype.ext he))
  change ((indexSlots p.pivotLabels.toArray).map Prod.fst).Pairwise (· ≠ ·) at h
  rw [List.pairwise_map] at h
  exact h.imp (fun hne => beq_eq_false_iff_ne.mpr hne)

private theorem Endpoint.indexSlots_lookup (p : Endpoint) (i : Fin p.support.card) :
    (Std.HashMap.ofList (indexSlots p.pivotLabels.toArray))[labelKey (p.pivotLabel i)]? =
      some i.val := by
  apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _) p.indexSlots_distinct
  apply List.mem_map.mpr
  refine ⟨i.val, List.mem_range.mpr (by rw [List.size_toArray, p.pivotLabels_length]; exact i.isLt), ?_⟩
  rw [p.arrayLabel_eq i]

private def candidateSlots (a : Array Index) (keys : Std.HashMap LabelKey ℕ)
    (offsets : List Index) (i : ℕ) : List ℕ :=
  let q := arrayLabel a i
  i :: offsets.filterMap (fun d => keys[labelKey (q + d)]?)

private def Endpoint.candidateColumns (p : Endpoint) : ℕ → List ℕ :=
  candidateSlots p.pivotLabels.toArray (Std.HashMap.ofList (indexSlots p.pivotLabels.toArray))
    (class52StencilDifferences.sort (class52PivotLE 0 0))

private theorem Endpoint.mem_candidateColumns (p : Endpoint) (i j : Fin p.support.card)
    (h : p.pivotLabel i = p.pivotLabel j ∨
      (p.pivotLabel j).val - (p.pivotLabel i).val ∈ class52StencilDifferences) :
    j.val ∈ p.candidateColumns i.val := by
  by_cases hij : i = j
  · subst j
    exact List.mem_cons_self
  have hd := h.resolve_left (fun he => hij (p.pivotEquiv.injective he))
  unfold Endpoint.candidateColumns candidateSlots
  apply List.mem_cons.mpr
  right
  refine List.mem_filterMap.mpr ⟨(p.pivotLabel j).val - (p.pivotLabel i).val,
    (Finset.mem_sort _).mpr hd, ?_⟩
  rw [p.arrayLabel_eq i, add_comm (p.pivotLabel i).val, sub_add_cancel]
  exact p.indexSlots_lookup j

private def Endpoint.orderedEntry (p : Endpoint) : ℕ → ℕ → ℚ × ℚ :=
  let a := p.pivotLabels.toArray
  fun i j => p.scaledEntry (arrayLabel a i) (arrayLabel a j)

noncomputable def Endpoint.exactEntry (p : Endpoint) (i j : ℕ) : ℂ :=
  let q := p.orderedEntry i j
  ⟨(q.1 : ℝ), (q.2 : ℝ)⟩

def Endpoint.initialTriangle (p : Endpoint) : LowerTriangle :=
  let a := p.pivotLabels.toArray
  let keys := Std.HashMap.ofList (indexSlots a)
  let d := class52StencilDifferences.sort (class52PivotLE 0 0)
  initializeLowerCandidates p.support.card (candidateSlots a keys d)
    (fun i j => encloseGaussian (p.scaledEntry (arrayLabel a i) (arrayLabel a j)))

theorem Endpoint.initialTriangle_encloses (p : Endpoint)
    (hz : ∀ r s, r ≠ s → s - r ∉ class52StencilDifferences → p.scaledEntry r s = (0, 0)) :
    Encloses p.support.card 0 p.initialTriangle p.exactEntry := by
  intro i j _ hji hi
  let I : Fin p.support.card := ⟨i, hi⟩
  let J : Fin p.support.card := ⟨j, hji.trans_lt hi⟩
  change (lookup (initializeLowerCandidates p.support.card p.candidateColumns
    (fun i j => encloseGaussian (p.orderedEntry i j))) i j).Contains _
  rw [lookup_initializeLowerCandidates _ _ _ hji hi]
  by_cases h : j ∈ p.candidateColumns i
  · rw [ite_eq_left h]
    exact contains_encloseGaussian (p.orderedEntry i j)
  · have hn : ¬ (p.pivotLabel I = p.pivotLabel J ∨
        (p.pivotLabel J).val - (p.pivotLabel I).val ∈ class52StencilDifferences) :=
      fun hc => h (p.mem_candidateColumns I J hc)
    have ho : p.orderedEntry i j = (0, 0) := by
      change p.scaledEntry (arrayLabel p.pivotLabels.toArray I.val)
        (arrayLabel p.pivotLabels.toArray J.val) = _
      rw [p.arrayLabel_eq I, p.arrayLabel_eq J]
      exact hz _ _ (fun he => hn (Or.inl (Subtype.ext he))) (fun hm => hn (Or.inr hm))
    rw [ite_eq_right h, Endpoint.exactEntry, ho]
    exact contains_encloseGaussian (0, 0)

def Endpoint.run (p : Endpoint) : Except ℕ (List DyadicInterval) :=
  replay p.support.card p.initialTriangle

def Endpoint.runReport (p : Endpoint) : Except ℕ PanelReport :=
  p.run.map panelReport

def Endpoint.accepts (p : Endpoint) (size count marginMilli : ℕ) : Bool :=
  match p.runReport with
  | .error _ => false
  | .ok r => r.size == size && r.negatives == count &&
      r.minAbsTicks.elim false (fun t =>
        decide ((50 : ℤ) * marginMilli * DyadicInterval.scale < 1000 * t))

theorem Endpoint.inertia_of_accepts (p : Endpoint) {M : Matrix p.support p.support ℂ}
    (hM : M.IsHermitian)
    (hz : ∀ r s, r ≠ s → s - r ∉ class52StencilDifferences → p.scaledEntry r s = (0, 0))
    (hcast : ∀ r s : p.support,
      let q := p.scaledEntry r s
      (⟨(q.1 : ℝ), (q.2 : ℝ)⟩ : ℂ) = (50 : ℂ) * M r s)
    {size count marginMilli : ℕ} (h : p.accepts size count marginMilli = true) :
    {i | hM.eigenvalues i < 0}.ncard = count ∧ ∀ i, hM.eigenvalues i ≠ 0 := by
  cases hRun : p.run with
  | error j => simp [Endpoint.accepts, Endpoint.runReport, Except.map, hRun] at h
  | ok pivots =>
    have hcount : negativeCount pivots = count := by
      simp only [Endpoint.accepts, Endpoint.runReport, Except.map, hRun, panelReport,
        Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    let hS := hM.smul (Complex.conj_ofReal (50 : ℝ))
    have he (i j : Fin p.support.card) :
        p.exactEntry i.val j.val = (((50 : ℝ) : ℂ) • M) (p.pivotEquiv i) (p.pivotEquiv j) := by
      simp only [Endpoint.exactEntry, Endpoint.orderedEntry, p.arrayLabel_eq, Endpoint.pivotEquiv,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_ofNat]
      exact hcast (p.pivotLabel i) (p.pivotLabel j)
    have hscaled := replay_inertia_of_reindex hS p.pivotEquiv he (p.initialTriangle_encloses hz) hRun
    have hs := hermitian_positiveScale_inertia hM (by norm_num : 0 < (50 : ℝ))
    exact ⟨hs.1.symm.trans (hscaled.1.trans hcount), hs.2.mp hscaled.2⟩

end PeriodicAcoustic.Class52.SparseReplay
