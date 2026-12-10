import PeriodicAcoustic.EtaExteriorRowsCode

/-! The deterministic output order of the coded exterior rows gives a
legitimate finite index order for the physical residual matrices. -/

namespace PeriodicAcoustic.Inertia.R159

private def orderedModeLabels (S : Finset Index) : List Index :=
  List.ofFn (fun i => ((Encodable.fintypeEquivFin (α := S)).symm i).val)

private theorem orderedModeLabels_toFinset (S : Finset Index) : (orderedModeLabels S).toFinset = S := by
  let e := (Encodable.fintypeEquivFin (α := S)).symm
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hn)
    exact hi ▸ (e i).property
  · intro hn
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr
      ⟨e.symm ⟨n,hn⟩,congrArg Subtype.val (e.apply_symm_apply ⟨n,hn⟩)⟩)

private theorem trialModeCodes_eq_map (S : Finset Index) :
    trialModeCodes (orderedTrialLabels S) = (orderedModeLabels S).map encodeMode := by
  simp [trialModeCodes_orderedLabels,orderedModeLabels,encodeModes,Function.comp_def]

def etaOrderedExteriorRows (S F : Finset Index) : List ModeCode :=
  etaExteriorRowsCode (trialModeCodes (orderedTrialLabels S)) (trialModeCodes (orderedTrialLabels F))

theorem etaOrderedExteriorRows_mem_iff (η : ℚ) (S F : Finset Index) (x : ModeCode) :
    x ∈ etaOrderedExteriorRows S F ↔
      ∃ n ∈ (etaRationalTensor η).schurExteriorRows S F, encodeMode n = x := by
  rw [etaOrderedExteriorRows,trialModeCodes_eq_map,trialModeCodes_eq_map,etaExteriorRowsCode_mem_iff,
    orderedModeLabels_toFinset,orderedModeLabels_toFinset]

private theorem exists_etaExteriorRowsOrder (η : ℚ) (S F : Finset Index) :
    ∃ e : Fin (etaOrderedExteriorRows S F).length ≃ (etaRationalTensor η).schurExteriorRows S F,
      ∀ i, encodeMode (e i).val = (etaOrderedExteriorRows S F)[i.val] := by
  let L := etaOrderedExteriorRows S F
  let G := (etaRationalTensor η).schurExteriorRows S F
  have hn : L.Nodup := etaExteriorRowsCode_nodup _ _
  have hr (i : Fin L.length) : ∃ n ∈ G, encodeMode n = L[i.val] :=
    (etaOrderedExteriorRows_mem_iff η S F _).mp (List.getElem_mem i.isLt)
  choose n hnG hcode using hr
  let f : Fin L.length → G := fun i => ⟨n i,hnG i⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply (hn.get_inj_iff (i := i) (j := j)).mp
    change L[i.val] = L[j.val]
    exact (hcode i).symm.trans ((congrArg (fun g : G => encodeMode g.val) h).trans (hcode j))
  have hsurj : Function.Surjective f := by
    intro m
    have hm : encodeMode m.val ∈ L := (etaOrderedExteriorRows_mem_iff η S F _).mpr ⟨m.val,m.property,rfl⟩
    obtain ⟨i,hi,hm⟩ := List.mem_iff_getElem.mp hm
    refine ⟨⟨i,hi⟩,Subtype.ext (encodeMode_injective ?_)⟩
    exact (hcode ⟨i,hi⟩).trans hm
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hcode⟩

/-- Index the actual exterior row set in the order of its coded list. -/
noncomputable def etaExteriorRowsOrder (η : ℚ) (S F : Finset Index) :
    Fin (etaOrderedExteriorRows S F).length ≃ (etaRationalTensor η).schurExteriorRows S F :=
  (exists_etaExteriorRowsOrder η S F).choose

theorem etaOrderedExteriorRows_encodeModes (η : ℚ) (S F : Finset Index) :
    etaOrderedExteriorRows S F = encodeModes (fun i => (etaExteriorRowsOrder η S F i).val) := by
  apply List.ext_getElem (by simp [encodeModes])
  intro i hi hj
  have h := (exists_etaExteriorRowsOrder η S F).choose_spec ⟨i,hi⟩
  simpa only [encodeModes,List.getElem_ofFn,etaExteriorRowsOrder] using h.symm

end PeriodicAcoustic.Inertia.R159
