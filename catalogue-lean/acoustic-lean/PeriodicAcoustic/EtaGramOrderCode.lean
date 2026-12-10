import PeriodicAcoustic.EtaGramWitnessPayloadCode

/-! The realification matrix is built in two blocks. The standard
encoding orders the sum index by alternating its two copies instead. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable Matrix Inertia.RationalFactor

private def canonicalAt (I : Type*) [Fintype I] [Encodable I] (i : Fin (Fintype.card I)) : I :=
  (Encodable.fintypeEquivFin (α := I)).symm i

private theorem canonicalAt_getElem (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I)) :
    canonicalAt I i = (Encodable.sortedUniv I)[i.val]'(by simp) := by
  unfold canonicalAt Encodable.fintypeEquivFin
  simp only [Equiv.symm_trans,Equiv.symm_symm,Equiv.trans_apply,
    List.Nodup.getEquivOfForallMemList_apply,List.get_eq_getElem]
  have hcast {m n : ℕ} (h : m = n) (j : Fin n) : ((Equiv.cast (congrArg Fin h)).symm j).val = j.val := by
    subst n
    rfl
  congr 1
  exact hcast (Encodable.length_sortedUniv I) i

private theorem canonicalAt_strict (I : Type*) [Fintype I] [Encodable I] :
    StrictMono (fun i : Fin (Fintype.card I) => encode (canonicalAt I i)) := by
  intro i j hij
  let _ : Std.Antisymm (fun a b : I => encode a ≤ encode b) :=
    ⟨fun _ _ h₁ h₂ => encode_injective (le_antisymm h₁ h₂)⟩
  have hs : (Encodable.sortedUniv I).Pairwise (fun a b => encode a ≤ encode b) :=
    Finset.pairwise_sort _ _
  have hle := List.pairwise_iff_getElem.mp hs i.val j.val
    (by simp) (by simp) hij
  rw [← canonicalAt_getElem I i,← canonicalAt_getElem I j] at hle
  apply lt_of_le_of_ne hle
  intro he
  exact hij.ne ((Encodable.fintypeEquivFin (α := I)).symm.injective (encode_injective he))

private def interleavedAt (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I + Fintype.card I)) : I ⊕ I :=
  let u : Fin (Fintype.card I) := ⟨i.val/2,by have := i.isLt; omega⟩
  if i.val % 2 = 0 then Sum.inl (canonicalAt I u) else Sum.inr (canonicalAt I u)

private theorem interleavedAt_even (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I)) :
    interleavedAt I ⟨2*i.val,by have := i.isLt; omega⟩ = Sum.inl (canonicalAt I i) := by
  unfold interleavedAt
  have hi : 2*i.val % 2 = 0 := by omega
  have hdiv : 2*i.val / 2 = i.val := by omega
  rw [ite_eq_left hi]
  congr 2
  exact Fin.ext hdiv

private theorem interleavedAt_odd (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I)) :
    interleavedAt I ⟨2*i.val+1,by have := i.isLt; omega⟩ = Sum.inr (canonicalAt I i) := by
  unfold interleavedAt
  have hi : (2*i.val+1) % 2 ≠ 0 := by omega
  have hdiv : (2*i.val+1) / 2 = i.val := by omega
  rw [ite_eq_right hi]
  congr 2
  exact Fin.ext hdiv

private theorem interleavedAt_strict (I : Type*) [Fintype I] [Encodable I] :
    StrictMono (fun i : Fin (Fintype.card I + Fintype.card I) => encode (interleavedAt I i)) := by
  intro i j hij
  let x : Fin (Fintype.card I) := ⟨i.val/2,by have := i.isLt; omega⟩
  let y : Fin (Fintype.card I) := ⟨j.val/2,by have := j.isLt; omega⟩
  have hlt : i.val < j.val := hij
  change encode (if i.val % 2 = 0 then Sum.inl (canonicalAt I x) else Sum.inr (canonicalAt I x) : I ⊕ I) <
    encode (if j.val % 2 = 0 then Sum.inl (canonicalAt I y) else Sum.inr (canonicalAt I y) : I ⊕ I)
  have hle : x ≤ y := by change i.val/2 ≤ j.val/2; omega
  rcases eq_or_lt_of_le hle with he | hxy
  · have hh : i.val/2 = j.val/2 := congrArg Fin.val he
    have hi : i.val % 2 = 0 := by omega
    have hj : j.val % 2 ≠ 0 := by omega
    simp [hi,hj,he,encode_inl,encode_inr]
  · have henc : encode (canonicalAt I x) < encode (canonicalAt I y) := canonicalAt_strict I hxy
    split <;> split <;> simp only [encode_inl,encode_inr] <;> omega

private theorem interleavedAt_surjective (I : Type*) [Fintype I] [Encodable I] :
    Function.Surjective (interleavedAt I) := by
  intro z
  cases z with
  | inl a =>
      let j := Encodable.fintypeEquivFin (α := I) a
      exact ⟨⟨2*j.val,by have := j.isLt; omega⟩,by rw [interleavedAt_even]; simp [canonicalAt,j]⟩
  | inr a =>
      let j := Encodable.fintypeEquivFin (α := I) a
      exact ⟨⟨2*j.val+1,by have := j.isLt; omega⟩,by rw [interleavedAt_odd]; simp [canonicalAt,j]⟩

private theorem sortedUniv_sum_eq (I : Type*) [Fintype I] [Encodable I] :
    Encodable.sortedUniv (I ⊕ I) = List.ofFn (interleavedAt I) := by
  classical
  let r := fun a b : I ⊕ I => encode a ≤ encode b
  let _ : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => encode_injective (le_antisymm h₁ h₂)⟩
  have h₁ : (Encodable.sortedUniv (I ⊕ I)).Pairwise r := Finset.pairwise_sort _ _
  have hi : Function.Injective (interleavedAt I) := by
    intro i j h
    exact (interleavedAt_strict I).injective (congrArg encode h)
  have h₂ : (List.ofFn (interleavedAt I)).Pairwise r :=
    List.pairwise_ofFn.mpr fun _ _ h => (interleavedAt_strict I h).le
  have hp : (Encodable.sortedUniv (I ⊕ I)).Perm (List.ofFn (interleavedAt I)) := by
    apply (List.perm_ext_iff_of_nodup (Encodable.sortedUniv_nodup _) (List.nodup_ofFn.mpr hi)).mpr
    intro z
    simp [List.mem_ofFn,interleavedAt_surjective I z]
  exact hp.eq_of_pairwise' h₁ h₂

private theorem canonicalAt_sum (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I + Fintype.card I)) :
    canonicalAt (I ⊕ I) (Fin.cast (Fintype.card_sum (α := I) (β := I)).symm i) = interleavedAt I i := by
  have hu : i.val < (Encodable.sortedUniv (I ⊕ I)).length := by
    rw [Encodable.length_sortedUniv,Fintype.card_sum]
    exact i.isLt
  have hv : i.val < (List.ofFn (interleavedAt I)).length := by simp
  apply Option.some.inj
  calc
    _ = (Encodable.sortedUniv (I ⊕ I))[i.val]? := by
      simp only [canonicalAt_getElem,List.getElem?_eq_getElem hu,Fin.val_cast]
    _ = (List.ofFn (interleavedAt I))[i.val]? := by rw [sortedUniv_sum_eq]
    _ = _ := by rw [List.getElem?_eq_getElem hv,List.getElem_ofFn]

/-- The block order used by the weighted Gram construction. -/
def blockGramIndex (I : Type*) [Fintype I] [Encodable I] :
    Fin (Fintype.card I + Fintype.card I) ≃ I ⊕ I :=
  (sumIndex (Fintype.card I)).trans
    (Equiv.sumCongr (Encodable.fintypeEquivFin (α := I)).symm (Encodable.fintypeEquivFin (α := I)).symm)

/-- Position of a block-ordered entry in the canonically encoded witness. -/
def blockGramPosition (n i : ℕ) : ℕ := if i < n then 2*i else 2*(i-n)+1

theorem primrec_blockGramPosition : Primrec₂ blockGramPosition :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst)) (Primrec.const 1))).to₂

private theorem blockGramPosition_lt {n i : ℕ} (hi : i < n+n) : blockGramPosition n i < n+n := by
  unfold blockGramPosition
  split <;> omega

private theorem blockGramIndex_eq_canonicalAt (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I+Fintype.card I)) : blockGramIndex I i =
      canonicalAt (I ⊕ I) (Fin.cast (Fintype.card_sum (α := I) (β := I)).symm
        ⟨blockGramPosition (Fintype.card I) i,blockGramPosition_lt i.isLt⟩) := by
  rw [canonicalAt_sum]
  let n := Fintype.card I
  have hi : i.val < n+n := i.isLt
  cases h : sumIndex n i with
  | inl j =>
      have he : i = Fin.castAdd n j := by
        apply (sumIndex n).injective
        rw [h,sumIndex,finSumFinEquiv_symm_apply_castAdd]
      subst i
      have hblock : blockGramIndex I (Fin.castAdd n j) = Sum.inl (canonicalAt I j) := by
        change Sum.map _ _ (sumIndex n (Fin.castAdd n j)) = _
        rw [h]
        rfl
      rw [hblock,← interleavedAt_even I j]
      congr 1
      apply Fin.ext
      change 2*j.val = blockGramPosition n (Fin.castAdd n j).val
      simp [blockGramPosition,j.isLt]
  | inr j =>
      have he : i = Fin.natAdd n j := by
        apply (sumIndex n).injective
        rw [h,sumIndex,finSumFinEquiv_symm_apply_natAdd]
      subst i
      have hblock : blockGramIndex I (Fin.natAdd n j) = Sum.inr (canonicalAt I j) := by
        change Sum.map _ _ (sumIndex n (Fin.natAdd n j)) = _
        rw [h]
        rfl
      rw [hblock,← interleavedAt_odd I j]
      congr 1
      apply Fin.ext
      change 2*j.val+1 = blockGramPosition n (Fin.natAdd n j).val
      simp [blockGramPosition]

private def reindexGramMatrix (n : ℕ) (M : MatrixCode) : MatrixCode :=
  (List.range (n+n)).map (fun i =>
    (List.range (n+n)).map (fun j => entryCode M (blockGramPosition n i) (blockGramPosition n j)))

private theorem primrec_reindexGramMatrix : Primrec₂ reindexGramMatrix := by
  let X := ℕ × MatrixCode
  let Y := X × ℕ
  let Z := Y × ℕ
  have hn : Primrec (fun x : X => x.1) := Primrec.fst
  have hr := Primrec.list_range.comp (Primrec.nat_add.comp hn hn)
  have hn' : Primrec (fun x : Z => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun x : Z => blockGramPosition x.1.1.1 x.1.2) :=
    primrec_blockGramPosition.comp hn' (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun x : Z => blockGramPosition x.1.1.1 x.2) :=
    primrec_blockGramPosition.comp hn' Primrec.snd
  have hM : Primrec (fun x : Z => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hrow : Primrec (fun x : Z => x.1.1.2.getD (blockGramPosition x.1.1.1 x.1.2) []) :=
    (Primrec.list_getD []).comp hM hi
  have he : Primrec₂ (fun (x : Y) (j : ℕ) => entryCode x.1.2
      (blockGramPosition x.1.1 x.2) (blockGramPosition x.1.1 j)) :=
    ((Primrec.list_getD (encode (0 : ℚ))).comp hrow hj).to₂
  exact (Primrec.list_map hr (Primrec.list_map (hr.comp (Primrec.fst : Primrec (Prod.fst : Y → X)))
    he).to₂).to₂

private def reindexGramVector (n : ℕ) (v : List ℕ) : List ℕ :=
  (List.range (n+n)).map (fun i => v.getD (blockGramPosition n i) (encode (0 : ℚ)))

private theorem primrec_reindexGramVector : Primrec₂ reindexGramVector := by
  let X := ℕ × List ℕ
  let Y := X × ℕ
  have hn : Primrec (fun x : X => x.1) := Primrec.fst
  have hi : Primrec (fun y : Y => blockGramPosition y.1.1 y.2) :=
    primrec_blockGramPosition.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h : Primrec₂ (fun (x : X) i => x.2.getD (blockGramPosition x.1 i) (encode (0 : ℚ))) :=
    ((Primrec.list_getD _).comp (Primrec.snd.comp Primrec.fst) hi).to₂
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp hn hn)) h).to₂

/-- Reorder the matrices and pivots of a decoded Gram witness into the
two-block order required by the weighted Gram computation. -/
def blockOrderGramPayload (n : ℕ) (c : GaussianGramPayloadCode) : GaussianGramPayloadCode :=
  (c.1,reindexGramMatrix n c.2.1,reindexGramMatrix n c.2.2.1,reindexGramVector n c.2.2.2)

theorem primrec_blockOrderGramPayload : Primrec₂ blockOrderGramPayload := by
  let X := ℕ × GaussianGramPayloadCode
  have hn : Primrec (fun x : X => x.1) := Primrec.fst
  have hc : Primrec (fun x : X => x.2) := Primrec.snd
  have hb := Primrec.fst.comp hc
  have hf := Primrec.snd.comp hc
  have hT := Primrec.fst.comp hf
  have hU := Primrec.fst.comp (Primrec.snd.comp hf)
  have hp := Primrec.snd.comp (Primrec.snd.comp hf)
  exact (hb.pair ((primrec_reindexGramMatrix.comp hn hT).pair
    ((primrec_reindexGramMatrix.comp hn hU).pair (primrec_reindexGramVector.comp hn hp)))).to₂

private theorem ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.1) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

private def canonicalBlockPosition (I : Type*) [Fintype I] [Encodable I]
    (i : Fin (Fintype.card I+Fintype.card I)) : Fin (Fintype.card (I ⊕ I)) :=
  Fin.cast (Fintype.card_sum (α := I) (β := I)).symm
    ⟨blockGramPosition (Fintype.card I) i,blockGramPosition_lt i.isLt⟩

private theorem reindexGramMatrix_encode (I : Type*) [Fintype I] [Encodable I] (M : Matrix (I ⊕ I) (I ⊕ I) ℚ) :
    reindexGramMatrix (Fintype.card I)
      (encodeMatrix (M.submatrix (canonicalAt (I ⊕ I)) (canonicalAt (I ⊕ I)))) =
      encodeMatrix (M.submatrix (blockGramIndex I) (blockGramIndex I)) := by
  simp only [reindexGramMatrix,← ofFn_val_eq_range,List.map_ofFn]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  change List.ofFn _ = List.ofFn _
  congr 1
  funext j
  change entryCode _ (canonicalBlockPosition I i).val (canonicalBlockPosition I j).val = _
  rw [entryCode_encode]
  simp only [submatrix_apply,blockGramIndex_eq_canonicalAt]
  rfl

private theorem reindexGramVector_encode (I : Type*) [Fintype I] [Encodable I] (v : I ⊕ I → ℚ) :
    reindexGramVector (Fintype.card I) (List.ofFn (fun i => encode (v (canonicalAt (I ⊕ I) i)))) =
      List.ofFn (fun i => encode (v (blockGramIndex I i))) := by
  simp only [reindexGramVector,← ofFn_val_eq_range,List.map_ofFn]
  congr 1
  funext i
  let j := canonicalBlockPosition I i
  change (List.ofFn _).getD j.val _ = _
  have hj : j.val < (List.ofFn (fun i => encode (v (canonicalAt (I ⊕ I) i)))).length := by
    simpa only [List.length_ofFn] using j.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,
    List.getElem_ofFn,blockGramIndex_eq_canonicalAt]
  exact congrArg (fun p => encode (v (canonicalAt (I ⊕ I) p))) (Fin.ext rfl)

theorem blockOrderGramPayload_encode {I : Type*} [Fintype I] [Encodable I] (c : GaussianGramWitness I) :
    blockOrderGramPayload (Fintype.card I) (encodedOrderedGram c) =
      (encode c.bound,encodeMatrix (c.factor.transform.submatrix (blockGramIndex I) (blockGramIndex I)),
        encodeMatrix (c.factor.leftInverse.submatrix (blockGramIndex I) (blockGramIndex I)),
        List.ofFn (fun i => encode (c.factor.pivots (blockGramIndex I i)))) := by
  change (encode c.bound,reindexGramMatrix _ (encodeMatrix (c.factor.transform.submatrix
      (canonicalAt (I ⊕ I)) (canonicalAt (I ⊕ I)))),reindexGramMatrix _ (encodeMatrix
      (c.factor.leftInverse.submatrix (canonicalAt (I ⊕ I)) (canonicalAt (I ⊕ I)))),
      reindexGramVector _ (List.ofFn (fun i => encode (c.factor.pivots (canonicalAt (I ⊕ I) i))))) = _
  rw [reindexGramMatrix_encode,reindexGramMatrix_encode,reindexGramVector_encode]

end PeriodicAcoustic.Inertia.R159
