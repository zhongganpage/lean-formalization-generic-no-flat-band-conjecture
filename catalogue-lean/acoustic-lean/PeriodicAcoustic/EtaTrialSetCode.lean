import PeriodicAcoustic.FourierGap
import PeriodicAcoustic.RationalIntervalCoverCode

/-! The natural encoding of a trial Fourier index and the finite sets
that index the dependent matrices of the exact rectangle certificate. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable

private def rawList (c : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) c

private theorem primrec_rawList : Primrec rawList := Primrec.ofNat (List ℕ)

private theorem encode_map_encode {α : Type*} [Encodable α] (xs : List α) :
    encode (xs.map (fun x => encode x)) = encode xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem rawList_encode {α : Type*} [Encodable α] (xs : List α) :
    rawList (encode xs) = xs.map (fun x => encode x) := by
  rw [← encode_map_encode xs]
  exact Denumerable.ofNat_encode _

private theorem decodeRawList {α : Type*} [Encodable α] (xs : List ℕ) :
    decode (α := List α) (encode xs) = xs.mapM (decode (α := α)) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    rw [encode_list_cons,decode_list_succ,Nat.unpair_pair,ih]
    change (· :: ·) <$> decode (α := α) c <*> xs.mapM (decode (α := α)) = _
    cases hc : decode (α := α) c <;> cases hx : xs.mapM (decode (α := α)) <;>
      simp [hc,hx,List.mapM_cons] <;> rfl

private def CanonicalDecoding (α : Type*) [Encodable α] : Prop :=
  ∀ (c : ℕ) (a : α), decode c = some a → encode a = c

private theorem canonical_ofEquiv {α β : Type*} [Encodable α] (e : β ≃ α)
    (h : CanonicalDecoding α) : @CanonicalDecoding β (Encodable.ofEquiv α e) := by
  intro c a ha
  rw [decode_ofEquiv] at ha
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  change encode (e (e.symm b)) = c
  rw [e.apply_symm_apply,h c b hb]

private theorem canonical_subtype {α : Type*} [Encodable α] {p : α → Prop} [DecidablePred p]
    (h : CanonicalDecoding α) : CanonicalDecoding (Subtype p) := by
  intro c a ha
  change decodeSubtype c = some a at ha
  unfold decodeSubtype at ha
  cases hd : decode (α := α) c with
  | none => simp [hd] at ha
  | some b =>
    rw [hd,Option.bind_some] at ha
    split at ha
    · have hb : b = a.1 := congrArg Subtype.val (Option.some.inj ha)
      rw [Subtype.encode_eq,← hb,h c b hd]
    · simp at ha

private theorem decodeList_map_encode {α : Type*} [Encodable α] (h : CanonicalDecoding α)
    (xs : List ℕ) {as : List α} (ha : decode (α := List α) (encode xs) = some as) :
    as.map (fun a => encode a) = xs := by
  induction xs generalizing as with
  | nil =>
    rw [encode_list_nil,decode_list_zero] at ha
    have he : [] = as := Option.some.inj ha
    rw [← he]
    rfl
  | cons c xs ih =>
    rw [encode_list_cons,decode_list_succ,Nat.unpair_pair] at ha
    change (· :: ·) <$> decode (α := α) c <*> decode (α := List α) (encode xs) = some as at ha
    cases hc : decode (α := α) c with
    | none =>
      rw [hc] at ha
      change none = some as at ha
      contradiction
    | some a =>
      cases hx : decode (α := List α) (encode xs) with
      | none =>
        rw [hc,hx] at ha
        change none = some as at ha
        contradiction
      | some bs =>
        have he : a :: bs = as := by simpa [hc,hx] using ha
        rw [← he,List.map_cons,h c a hc,ih hx]

private theorem canonical_list {α : Type*} [Encodable α] (h : CanonicalDecoding α) :
    CanonicalDecoding (List α) := by
  intro c as ha
  have he : encode (rawList c) = c := Denumerable.encode_ofNat _
  have hm := decodeList_map_encode h (rawList c) (by rwa [he])
  rw [← encode_map_encode as,hm,he]

private theorem canonical_sigma {α : Type*} [Encodable α] {β : α → Type*} [∀ a, Encodable (β a)]
    (ha : CanonicalDecoding α) (hb : ∀ a, CanonicalDecoding (β a)) : CanonicalDecoding (Sigma β) := by
  intro c a h
  rw [decode_sigma_val] at h
  cases hl : decode (α := α) c.unpair.1 with
  | none => simp [hl] at h
  | some l =>
    rw [hl,Option.bind_some] at h
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [encode_sigma_val,ha _ _ hl,hb l _ _ hr,Nat.pair_unpair]

private theorem canonical_fin (n : ℕ) : CanonicalDecoding (Fin n) := by
  apply canonical_ofEquiv Fin.equivSubtype
  apply canonical_subtype
  intro c a ha
  rw [decode_nat] at ha
  obtain rfl := Option.some.inj ha
  rfl

private theorem canonical_finArrow {α : Type*} [Encodable α] {n : ℕ} (h : CanonicalDecoding α) :
    @CanonicalDecoding (Fin n → α) (@Encodable.finArrow α _ n) := by
  exact canonical_ofEquiv (Equiv.vectorEquivFin α n).symm (canonical_subtype (canonical_list h))

private theorem canonical_finPi {n : ℕ} {π : Fin n → Type*} [∀ i, Encodable (π i)]
    (h : ∀ i, CanonicalDecoding (π i)) : @CanonicalDecoding (∀ i, π i) (Encodable.finPi n π) := by
  let _ : Encodable (Fin n → Sigma π) := Encodable.finArrow
  exact canonical_ofEquiv (Equiv.piEquivSubtypeSigma (Fin n) π)
    (canonical_subtype (canonical_finArrow (canonical_sigma (canonical_fin n) h)))

private theorem canonical_int : CanonicalDecoding ℤ := by
  intro c a h
  rw [Denumerable.decode_eq_ofNat ℤ] at h
  rw [← Option.some.inj h,Denumerable.encode_ofNat]

private theorem canonical_index : CanonicalDecoding Index := canonical_finPi (fun _ => canonical_int)

abbrev FourierIndexFields := ℕ × ℕ × ℕ

/-- The integer codes of the three components of a Fourier index. -/
def encodeIndexFields (q : Index) : FourierIndexFields := (encode (q 0),encode (q 1),encode (q 2))

private theorem rawList_encodeIndex (q : Index) :
    rawList (encode q) = [Nat.pair 0 (encode (q 0)),Nat.pair 1 (encode (q 1)),Nat.pair 2 (encode (q 2))] := by
  change rawList (encode (List.ofFn (fun i : Fin 3 => (⟨i,q i⟩ : Σ _ : Fin 3, ℤ)))) = _
  rw [rawList_encode,List.map_ofFn]
  rfl

private def indexWordsValid (a : List ℕ) : Bool :=
  (a.length == 3) && ((a.getD 0 0).unpair.1 == 0) && ((a.getD 1 0).unpair.1 == 1) &&
    ((a.getD 2 0).unpair.1 == 2)

private def indexWordsFields (a : List ℕ) : FourierIndexFields :=
  ((a.getD 0 0).unpair.2,(a.getD 1 0).unpair.2,(a.getD 2 0).unpair.2)

/-- Validate the three coordinate tags in the literal `Fin 3 → ℤ` code
and recover the three integer codes. -/
def decodeIndexFields (c : ℕ) : Option FourierIndexFields :=
  let a := rawList c
  bif indexWordsValid a then some (indexWordsFields a) else none

private theorem primrec_indexWord (i : ℕ) : Primrec (fun a : List ℕ => (a.getD i 0).unpair) :=
  Primrec.unpair.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.const i))

theorem primrec_decodeIndexFields : Primrec decodeIndexFields := by
  have htag (i : ℕ) := Primrec.beq.comp (Primrec.fst.comp (primrec_indexWord i)) (Primrec.const i)
  have hvalid := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.beq.comp Primrec.list_length (Primrec.const 3)) (htag 0)) (htag 1)) (htag 2)
  have hfields (i : ℕ) := Primrec.snd.comp (primrec_indexWord i)
  have hc : Primrec (fun a : List ℕ => bif indexWordsValid a then some (indexWordsFields a) else none) :=
    Primrec.cond hvalid (Primrec.option_some_iff.mpr ((hfields 0).pair ((hfields 1).pair (hfields 2))))
      (Primrec.const none)
  exact hc.comp primrec_rawList

theorem decodeIndexFields_encode (q : Index) : decodeIndexFields (encode q) = some (encodeIndexFields q) := by
  simp [decodeIndexFields,indexWordsValid,indexWordsFields,encodeIndexFields,rawList_encodeIndex]

private theorem exists_index_of_valid_words {c : ℕ} (h : indexWordsValid (rawList c) = true) :
    ∃ q : Index, encode q = c := by
  let a := rawList c
  have hv : a.length = 3 ∧ (a.getD 0 0).unpair.1 = 0 ∧ (a.getD 1 0).unpair.1 = 1 ∧
      (a.getD 2 0).unpair.1 = 2 := by
    simpa only [indexWordsValid,Bool.and_eq_true,beq_iff_eq,and_assoc] using h
  let q (i : Fin 3) : ℤ := Denumerable.ofNat ℤ (a.getD i.1 0).unpair.2
  have hq : ∀ i : Fin 3, Nat.pair i.1 (encode (q i)) = a.getD i.1 0 := by
    intro i
    have hi : (a.getD i.1 0).unpair.1 = i.1 := by
      fin_cases i <;> first | exact hv.2.1 | exact hv.2.2.1 | exact hv.2.2.2
    rw [show encode (q i) = (a.getD i.1 0).unpair.2 from Denumerable.encode_ofNat _]
    exact (congrArg (fun k => Nat.pair k (a.getD i.1 0).unpair.2) hi.symm).trans (Nat.pair_unpair _)
  refine ⟨q,?_⟩
  have hr : rawList (encode q) = rawList c := by
    rw [rawList_encodeIndex,show Nat.pair 0 (encode (q 0)) = a.getD 0 0 from hq 0,
      show Nat.pair 1 (encode (q 1)) = a.getD 1 0 from hq 1,
      show Nat.pair 2 (encode (q 2)) = a.getD 2 0 from hq 2]
    change [a.getD 0 0,a.getD 1 0,a.getD 2 0] = a
    apply List.ext_getElem (by simp [hv.1])
    intro j hj hj'
    have hj3 : j < 3 := by simpa using hj
    interval_cases j <;> simp [a,List.getD_eq_getElem?_getD,hj']
  have hl : encode (rawList (encode q)) = encode q := Denumerable.encode_ofNat _
  rw [hr,show encode (rawList c) = c from Denumerable.encode_ofNat _] at hl
  exact hl.symm

theorem decodeIndexFields_eq_decode (c : ℕ) : decodeIndexFields c = (decode (α := Index) c).map encodeIndexFields := by
  cases hd : decode (α := Index) c with
  | none =>
    have hv : indexWordsValid (rawList c) = false := by
      by_contra h
      have ht : indexWordsValid (rawList c) = true := Bool.eq_true_of_not_eq_false h
      obtain ⟨q,hq⟩ := exists_index_of_valid_words ht
      rw [← hq,encodek] at hd
      contradiction
    simp [decodeIndexFields,hv]
  | some q => rw [← canonical_index c q hd,decodeIndexFields_encode,Option.map_some]

private def rawDistinct (l : List ℕ) : Bool :=
  l.recOn true (fun a tail ih => !(tail.any fun b => a == b) && ih)

private theorem rawDistinct_iff (l : List ℕ) : rawDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [rawDistinct]
  | cons a l ih =>
    change ((!(l.any fun b => a == b) && rawDistinct l) = true) ↔ (a :: l).Nodup
    rw [Bool.and_eq_true,ih,List.nodup_cons]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h ha
      have ht : (l.any fun b => a == b) = true := List.any_eq_true.mpr ⟨a,ha,beq_self_eq_true a⟩
      simp [ht] at h
    · intro ha
      cases ht : (l.any fun b => a == b) with
      | false => rfl
      | true =>
        obtain ⟨b,hb,hab⟩ := List.any_eq_true.mp ht
        obtain rfl := beq_iff_eq.mp hab
        exact (ha hb).elim

private theorem primrec_rawDistinct : Primrec rawDistinct := by
  let X := ℕ × List ℕ × Bool
  have hcontains : Primrec (fun p : X => p.2.1.any (fun b => p.1 == b)) :=
    primrec_listAny (Primrec.fst.comp Primrec.snd)
      (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : X) => !(p.2.1.any (fun b => p.1 == b)) && p.2.2) :=
    ((Primrec.and.comp (Primrec.not.comp hcontains) (Primrec.snd.comp Primrec.snd)).comp Primrec.snd).to₂
  exact Primrec.list_rec Primrec.id (Primrec.const true) hstep

private theorem orderedInsert_takeDrop (a : ℕ) (l : List ℕ) :
    let i := l.findIdx (fun b => decide (a ≤ b))
    List.orderedInsert (· ≤ ·) a l = l.take i ++ a :: l.drop i := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a ≤ b
    · simp [List.orderedInsert,List.findIdx_cons,h]
    · simp [List.orderedInsert,List.findIdx_cons,h,ih]

private theorem primrec_orderedInsert : Primrec₂ (List.orderedInsert ((· ≤ ·) : ℕ → ℕ → Prop)) := by
  let X := ℕ × List ℕ
  have ht : Primrec₂ (fun (x : X) (b : ℕ) => decide (x.1 ≤ b)) :=
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide.to₂
  have hi := Primrec.list_findIdx (Primrec.snd : Primrec (Prod.snd : X → List ℕ)) ht
  have htake := Primrec.list_take.comp hi Primrec.snd
  have hdrop := Primrec.list_drop.comp hi Primrec.snd
  exact (Primrec.list_append.comp htake (Primrec.list_cons.comp Primrec.fst hdrop)).to₂.of_eq
    (fun a l => (orderedInsert_takeDrop a l).symm)

theorem primrec_sortNat : Primrec (List.insertionSort ((· ≤ ·) : ℕ → ℕ → Prop)) := by
  have hinsert : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ) => List.orderedInsert (· ≤ ·) p.1 p.2) :=
    (primrec_orderedInsert.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) hinsert).of_eq (fun l => ?_)
  induction l <;> simp [List.insertionSort, *]

/-- Return the accepted labels in the numeric encoding order, as used by
`Encodable.fintypeEquivFin` for the dependent trial matrices. -/
def decodeTrialSetCode (c : ℕ) : Option (List ℕ) :=
  let l := rawList c
  bif l.all (fun x => (decodeIndexFields x).isSome) && rawDistinct l then
    some (List.insertionSort (· ≤ ·) l)
  else none

theorem primrec_decodeTrialSetCode : Primrec decodeTrialSetCode := by
  have he : Primrec (fun x => (decodeIndexFields x).isSome) := Primrec.option_isSome.comp primrec_decodeIndexFields
  have ha := primrec_listAll Primrec.id (he.comp Primrec.snd).to₂
  have hc : Primrec (fun l : List ℕ => bif l.all (fun x => (decodeIndexFields x).isSome) && rawDistinct l then
    some (List.insertionSort (· ≤ ·) l) else none) :=
    Primrec.cond (Primrec.and.comp ha primrec_rawDistinct) (Primrec.option_some_iff.mpr primrec_sortNat) (Primrec.const none)
  exact hc.comp primrec_rawList

/-- The index labels in the exact order used by the encoded finite domain. -/
def orderedTrialLabels (S : Finset Index) : List ℕ :=
  (Encodable.sortedUniv S).map (fun i : S => encode i.1)

private theorem encodedList_labels_valid (l : List ℕ) :
    l.all (fun x => (decodeIndexFields x).isSome) = (decode (α := List Index) (encode l)).isSome := by
  rw [decodeRawList]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons,ih,decodeIndexFields_eq_decode,Option.isSome_map,List.mapM_cons]
    cases ha : decode (α := Index) a <;> cases hl : l.mapM (decode (α := Index)) <;> rfl

private theorem decode_finset_of_list (c : ℕ) :
    (decode (α := Finset Index) c) = (decode (α := List Index) c).bind fun l =>
      if h : l.Nodup then some (⟨(l : Multiset Index),h⟩ : Finset Index) else none := by
  classical
  let _ : DecidableEq Index := Encodable.decidableEqOfEncodable Index
  rw [decode_ofEquiv]
  change (decodeSubtype (P := fun l : Multiset Index => l.Nodup) c).map _ = _
  unfold decodeSubtype
  change ((decodeMultiset c).bind _).map _ = _
  rw [decodeMultiset]
  cases hl : decode (α := List Index) c with
  | none => rfl
  | some l =>
    change Option.map _ ((some (l : Multiset Index)).bind _) = (some l).bind _
    rw [Option.bind_some,Option.bind_some]
    by_cases h : l.Nodup
    · rw [dite_eq_left h]
      have hm : (l : Multiset Index).Nodup := h
      rw [dite_eq_left hm]
      rfl
    · rw [dite_eq_right h]
      have hm : ¬ (l : Multiset Index).Nodup := h
      rw [dite_eq_right hm]
      rfl

private theorem orderedTrialLabels_of_list (l : List Index) (h : l.Nodup) :
    orderedTrialLabels ⟨(l : Multiset Index),h⟩ = List.insertionSort (· ≤ ·) (l.map (fun i => encode i)) := by
  let S : Finset Index := ⟨(l : Multiset Index),h⟩
  have hsort : (orderedTrialLabels S).SortedLE := by
    apply List.sortedLE_iff_pairwise.mpr
    have hs : List.Pairwise (encode' S ⁻¹'o (· ≤ ·)) (Encodable.sortedUniv S) := by
      exact Finset.pairwise_sort _ _
    exact List.Pairwise.map (fun i : S => encode i.1) (fun {_ _} h => h) hs
  have hnd : (orderedTrialLabels S).Nodup := (Encodable.sortedUniv_nodup S).map
    (fun a b h => Subtype.ext (Encodable.encode_injective h))
  have hperm : (orderedTrialLabels S).Perm (l.map (fun i => encode i)) := by
    apply (List.perm_ext_iff_of_nodup hnd (h.map Encodable.encode_injective)).mpr
    intro x
    simp only [orderedTrialLabels,List.mem_map,Encodable.mem_sortedUniv,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.1,i.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  exact List.Perm.eq_of_sortedLE hsort List.sortedLE_insertionSort (hperm.trans (List.perm_insertionSort _ _).symm)

/-- The raw decoder matches the real `Finset Index` decoder on every code,
including unsorted valid lists and duplicate or malformed rejected lists. -/
theorem decodeTrialSetCode_eq_decode (c : ℕ) :
    decodeTrialSetCode c = (decode (α := Finset Index) c).map orderedTrialLabels := by
  have he : encode (rawList c) = c := Denumerable.encode_ofNat _
  have hv := encodedList_labels_valid (rawList c)
  rw [he] at hv
  rw [decodeTrialSetCode,decode_finset_of_list,hv]
  cases hd : decode (α := List Index) c with
  | none => rfl
  | some l =>
    have hm := decodeList_map_encode canonical_index (rawList c) (by rwa [he])
    rw [← hm]
    by_cases h : l.Nodup
    · have hd' := (rawDistinct_iff _).mpr (h.map Encodable.encode_injective)
      simp only [hd',Option.isSome_some,Bool.and_self,Bool.cond_true,Option.bind_some,dite_eq_left h,Option.map_some,
        orderedTrialLabels_of_list]
    · have hraw : rawDistinct (l.map (fun i => encode i)) = false := by
        by_contra hne
        have htrue := Bool.eq_true_of_not_eq_false hne
        exact h ((rawDistinct_iff _).mp htrue).of_map
      simp only [hraw,Option.isSome_some,Bool.and_false,Bool.cond_false,Option.bind_some,dite_eq_right h,Option.map_none]

theorem orderedTrialLabels_getElem? (S : Finset Index) (i : Fin (Fintype.card S)) :
    (orderedTrialLabels S)[i.1]? = some (encode ((Encodable.fintypeEquivFin (α := S)).symm i).1) := by
  have hi : i.1 < (Encodable.sortedUniv S).length := by simpa using i.2
  simp [orderedTrialLabels,List.getElem?_eq_getElem hi,Encodable.fintypeEquivFin,
    List.Nodup.getEquivOfForallMemList]
  have hcast {m n : ℕ} (h : m = n) (j : Fin n) : ((Equiv.cast (congrArg Fin h)).symm j).1 = j.1 := by
    subst n
    rfl
  exact (hcast (Encodable.length_sortedUniv S) i).symm

/-- Read one index in the exact row order of a decoded trial set. -/
def decodeTrialSetIndexAt (c i : ℕ) : Option FourierIndexFields :=
  (decodeTrialSetCode c).bind fun l => l[i]?.bind decodeIndexFields

theorem primrec_decodeTrialSetIndexAt : Primrec₂ decodeTrialSetIndexAt := by
  let X := ℕ × ℕ
  have hget : Primrec (fun p : X × List ℕ => p.2[p.1.2]?) :=
    Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hl := primrec_decodeTrialSetCode.comp (Primrec.fst : Primrec (Prod.fst : X → ℕ))
  exact (Primrec.option_bind hl ((Primrec.option_bind₁ primrec_decodeIndexFields).comp hget).to₂).to₂

theorem decodeTrialSetIndexAt_eq {c : ℕ} {S : Finset Index} (h : decode (α := Finset Index) c = some S)
    (i : Fin (Fintype.card S)) : decodeTrialSetIndexAt c i.1 =
      some (encodeIndexFields ((Encodable.fintypeEquivFin (α := S)).symm i).1) := by
  simp [decodeTrialSetIndexAt,decodeTrialSetCode_eq_decode,h,orderedTrialLabels_getElem?,decodeIndexFields_encode]

end PeriodicAcoustic.Inertia.R159
