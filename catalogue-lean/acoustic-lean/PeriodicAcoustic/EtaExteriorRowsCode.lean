import PeriodicAcoustic.EtaTrialPencilDecoder

/-! Enumerate the finite exterior rows reached by the fixed literal
Fourier stencil of the rational amplitude family. -/

namespace PeriodicAcoustic.Inertia.R159

private def addModeCode (n m : ModeCode) : ModeCode :=
  subModeCode n (subModeCode (encodeMode 0) m)

private theorem primrec_addModeCode : Primrec₂ addModeCode :=
  (primrec_subModeCode.comp Primrec.fst
    (primrec_subModeCode.comp (Primrec.const _) Primrec.snd)).to₂

private theorem addModeCode_encode (n m : Index) : addModeCode (encodeMode n) (encodeMode m) =
    encodeMode (n+m) := by
  rw [addModeCode,subModeCode_encode,subModeCode_encode,zero_sub,sub_neg_eq_add]

private def shiftModes : List Index :=
  0 :: (List.ofFn Class49.freq ++ List.ofFn (fun j => -Class49.freq j))

private def shiftCodes : List ModeCode := shiftModes.map encodeMode

private def exteriorCandidatesCode (S F : List ModeCode) : List ModeCode :=
  (S ++ F).flatMap (fun n => shiftCodes.map (fun g => addModeCode g n))

private theorem primrec_exteriorCandidatesCode : Primrec₂ exteriorCandidatesCode := by
  let X := List ModeCode × List ModeCode
  have hm : Primrec₂ (fun (x : X × ModeCode) (g : ModeCode) => addModeCode g x.2) :=
    primrec_addModeCode.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left)
  exact (Primrec.list_flatMap Primrec.list_append
    (Primrec.list_map (Primrec.const _) hm).to₂).to₂

private def excludeAndDeduplicate (S R : List ModeCode) : List ModeCode :=
  R.foldr (fun n acc => if n ∈ S ∨ n ∈ acc then acc else n :: acc) []

theorem primrec_mem_modeList : PrimrecRel (fun (n : ModeCode) (l : List ModeCode) => n ∈ l) := by
  let X := ModeCode × List ModeCode
  have ht : PrimrecPred (fun y : X × ModeCode => y.2 = y.1.1) :=
    Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hh : Primrec (fun x : X => x.2.any (fun n => decide (n = x.1))) :=
    primrec_listAny Primrec.snd ht.decide.to₂
  apply Primrec₂.primrecRel
  exact hh.to₂.of_eq fun n l => by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]

private theorem primrec_excludeAndDeduplicate : Primrec₂ excludeAndDeduplicate := by
  let X := List ModeCode × List ModeCode
  let Y := ModeCode × List ModeCode
  have hn : Primrec (fun p : X × Y => p.2.1) := Primrec.fst.comp Primrec.snd
  have hS : Primrec (fun p : X × Y => p.1.1) := Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun p : X × Y => p.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec₂ (fun (x : X) (y : Y) =>
      if y.1 ∈ x.1 ∨ y.1 ∈ y.2 then y.2 else y.1 :: y.2) :=
    (Primrec.ite ((primrec_mem_modeList.comp hn hS).or (primrec_mem_modeList.comp hn hacc)) hacc
      (Primrec.list_cons.comp hn hacc)).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const []) hstep).to₂

private theorem mem_excludeAndDeduplicate (S R : List ModeCode) (n : ModeCode) :
    n ∈ excludeAndDeduplicate S R ↔ n ∈ R ∧ n ∉ S := by
  induction R with
  | nil => simp [excludeAndDeduplicate]
  | cons m R ih =>
      change (n ∈ if m ∈ S ∨ m ∈ excludeAndDeduplicate S R then excludeAndDeduplicate S R
        else m :: excludeAndDeduplicate S R) ↔ _
      split
      · rename_i h
        rw [ih,List.mem_cons]
        constructor
        · rintro ⟨hn,hS⟩
          exact ⟨Or.inr hn,hS⟩
        · rintro ⟨hm | hR,hn⟩
          · subst m
            exact h.elim (fun hS => (hn hS).elim) ih.mp
          · exact ⟨hR,hn⟩
      · rename_i h
        rw [List.mem_cons,ih,List.mem_cons]
        constructor
        · rintro (hEq | ⟨hR,hS⟩)
          · subst m
            exact ⟨Or.inl rfl,fun hn => h (Or.inl hn)⟩
          · exact ⟨Or.inr hR,hS⟩
        · rintro ⟨hEq | hR,hS⟩
          · exact Or.inl hEq
          · exact Or.inr ⟨hR,hS⟩

private theorem excludeAndDeduplicate_nodup (S R : List ModeCode) : (excludeAndDeduplicate S R).Nodup := by
  induction R with
  | nil => simp [excludeAndDeduplicate]
  | cons m R ih =>
      change (if m ∈ S ∨ m ∈ excludeAndDeduplicate S R then excludeAndDeduplicate S R
        else m :: excludeAndDeduplicate S R).Nodup
      split <;> simp_all

/-- Reachable exterior rows in a duplicate-free deterministic order.
The same order supplies residual target weights. -/
def etaExteriorRowsCode (S F : List ModeCode) : List ModeCode :=
  excludeAndDeduplicate S (exteriorCandidatesCode S F)

theorem primrec_etaExteriorRowsCode : Primrec₂ etaExteriorRowsCode :=
  (primrec_excludeAndDeduplicate.comp Primrec.fst primrec_exteriorCandidatesCode).to₂

theorem etaExteriorRowsCode_nodup (S F : List ModeCode) : (etaExteriorRowsCode S F).Nodup :=
  excludeAndDeduplicate_nodup _ _

private theorem shiftModes_mem (η : ℚ) (g : Index) :
    g ∈ shiftModes ↔ g = 0 ∨ g ∈ (etaRationalTensor η).frequencies ∨
      ∃ h ∈ (etaRationalTensor η).frequencies, -h = g := by
  change (_ ↔ g = 0 ∨ g ∈ Finset.univ.image Class49.freq ∨
    ∃ h ∈ Finset.univ.image Class49.freq, -h = g)
  simp only [shiftModes,List.mem_cons,List.mem_append,List.mem_ofFn,Finset.mem_image,
    Finset.mem_univ,true_and]
  aesop

theorem mem_etaExteriorRowsCode_encode (η : ℚ) (S F : List Index) (n : Index) :
    encodeMode n ∈ etaExteriorRowsCode (S.map encodeMode) (F.map encodeMode) ↔
      n ∈ (etaRationalTensor η).schurExteriorRows S.toFinset F.toFinset := by
  simp only [etaExteriorRowsCode,mem_excludeAndDeduplicate,exteriorCandidatesCode,List.mem_flatMap,
    List.mem_append,List.mem_map,encodeMode_injective.eq_iff,exists_eq_right,
    RationalTrigTensor.schurExteriorRows,Finset.mem_sdiff,List.mem_toFinset]
  constructor
  · rintro ⟨⟨q,hq,g,hg,he⟩,hn⟩
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    obtain ⟨m,hm,rfl⟩ : ∃ m, (m ∈ S ∨ m ∈ F) ∧ encodeMode m = q := by
      rcases hq with hq | hq
      · obtain ⟨m,hm,rfl⟩ := hq
        exact ⟨m,Or.inl hm,rfl⟩
      · obtain ⟨m,hm,rfl⟩ := hq
        exact ⟨m,Or.inr hm,rfl⟩
    have heq : h+m = n := encodeMode_injective ((addModeCode_encode h m).symm.trans he)
    refine ⟨Finset.mem_biUnion.mpr ⟨m,by simpa using hm,?_⟩,hn⟩
    rcases (shiftModes_mem η h).mp hh with h₀ | hpos | ⟨p,hp,he'⟩
    · rw [h₀,zero_add] at heq
      exact Finset.mem_insert.mpr (Or.inl heq.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h,hpos,heq⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p,hp,by simpa only [he'] using heq⟩))
  · rintro ⟨hm,hn⟩
    obtain ⟨m,hm,hrow⟩ := Finset.mem_biUnion.mp hm
    have hq : (∃ x ∈ S, encodeMode x = encodeMode m) ∨ (∃ x ∈ F, encodeMode x = encodeMode m) := by
      rcases Finset.mem_union.mp hm with hS | hF
      · exact Or.inl ⟨m,List.mem_toFinset.mp hS,rfl⟩
      · exact Or.inr ⟨m,List.mem_toFinset.mp hF,rfl⟩
    refine ⟨⟨encodeMode m,hq,?_⟩,hn⟩
    have hit (h : Index) (hg : h ∈ shiftModes) (he : h+m = n) :
        ∃ g ∈ shiftCodes, addModeCode g (encodeMode m) = encodeMode n :=
      ⟨encodeMode h,List.mem_map.mpr ⟨h,hg,rfl⟩,by rw [addModeCode_encode,he]⟩
    rcases Finset.mem_insert.mp hrow with rfl | hrow
    · exact hit 0 (by simp [shiftModes]) (zero_add _)
    · rcases Finset.mem_union.mp hrow with hpos | hneg
      · obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hpos
        exact hit g ((shiftModes_mem η g).mpr (Or.inr (Or.inl hg))) he
      · obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hneg
        exact hit (-g) ((shiftModes_mem η (-g)).mpr (Or.inr (Or.inr ⟨g,hg,rfl⟩))) he

/-- On valid tracked labels every emitted entry comes from a literal
exterior row, in addition to the reverse membership implication. -/
theorem etaExteriorRowsCode_mem_iff (η : ℚ) (S F : List Index) (c : ModeCode) :
    c ∈ etaExteriorRowsCode (S.map encodeMode) (F.map encodeMode) ↔
      ∃ n ∈ (etaRationalTensor η).schurExteriorRows S.toFinset F.toFinset, encodeMode n = c := by
  constructor
  · intro h
    have hraw := (mem_excludeAndDeduplicate _ _ _).mp h
    obtain ⟨m,hm,hr⟩ := List.mem_flatMap.mp hraw.1
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    rw [← List.map_append] at hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    rw [addModeCode_encode] at he
    exact ⟨j+i,(mem_etaExteriorRowsCode_encode η S F _).mp (he.symm ▸ h),he⟩
  · rintro ⟨n,hn,rfl⟩
    exact (mem_etaExteriorRowsCode_encode η S F n).mpr hn

end PeriodicAcoustic.Inertia.R159
