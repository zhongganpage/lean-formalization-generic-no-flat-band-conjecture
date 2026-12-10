import PeriodicAcoustic.RationalCodeOperations
import PeriodicAcoustic.RationalOpenIntervalCover

/-! The finite open interval coverage checker in the primitive recursive
model, with the standard rational and list encodings. -/

namespace PeriodicAcoustic

/-- Boolean existential search over a primitive recursively supplied list. -/
theorem primrec_listAny {α β : Type*} [Primcodable α] [Primcodable β]
    {items : α → List β} {test : α → β → Bool} (hi : Primrec items) (ht : Primrec₂ test) :
    Primrec (fun x => (items x).any (test x)) := by
  refine (Primrec.list_foldr hi (Primrec.const false) (h := fun x t => test x t.1 || t.2) ?_).of_eq ?_
  · exact (Primrec.or.comp (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  · intro x
    induction items x with
    | nil => rfl
    | cons a l ih => simp [List.any_cons,ih]

/-- Boolean universal search over a primitive recursively supplied list. -/
theorem primrec_listAll {α β : Type*} [Primcodable α] [Primcodable β]
    {items : α → List β} {test : α → β → Bool} (hi : Primrec items) (ht : Primrec₂ test) :
    Primrec (fun x => (items x).all (test x)) := by
  refine (Primrec.list_foldr hi (Primrec.const true) (h := fun x t => test x t.1 && t.2) ?_).of_eq ?_
  · exact (Primrec.and.comp (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  · intro x
    induction items x with
    | nil => rfl
    | cons a l ih => simp [List.all_cons,ih]

namespace RationalOpenIntervalCover

open Encodable

abbrev IntervalCode := ℕ × ℕ

/-- A pair of the standard rational endpoint codes. -/
def encodeInterval (p : ℚ × ℚ) : IntervalCode := (encode p.1,encode p.2)

/-- Test whether the given rational code lies in an open member interval. -/
def pointCheckCode (intervals : List IntervalCode) (x : ℕ) : Bool :=
  intervals.any fun p => ratLtCode p.1 x && ratLtCode x p.2

theorem primrec_pointCheckCode : Primrec₂ pointCheckCode := by
  let X := List IntervalCode × ℕ
  have hx : Primrec (fun a : X × IntervalCode => a.1.2) := Primrec.snd.comp Primrec.fst
  have hl : Primrec (fun a : X × IntervalCode => a.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun a : X × IntervalCode => a.2.2) := Primrec.snd.comp Primrec.snd
  have hp : Primrec₂ (fun (a : X) (p : IntervalCode) => ratLtCode p.1 a.2 && ratLtCode a.2 p.2) :=
    (Primrec.and.comp (primrec_ratLtCode.comp hl hx) (primrec_ratLtCode.comp hx hr)).to₂
  exact (primrec_listAny Primrec.fst hp).to₂

/-- Check open coverage from canonical endpoint codes, using exactly the
left endpoint and right-endpoint tests of the rational checker. -/
def checkCode (intervals : List IntervalCode) (lo hi : ℕ) : Bool :=
  ratLeCode lo hi && pointCheckCode intervals lo &&
    intervals.all fun p =>
      bif ratLeCode lo p.2 && ratLeCode p.2 hi then pointCheckCode intervals p.2 else true

theorem primrec_checkCode : Primrec (fun x : List IntervalCode × ℕ × ℕ => checkCode x.1 x.2.1 x.2.2) := by
  let X := List IntervalCode × ℕ × ℕ
  have hs : Primrec (fun x : X => x.1) := Primrec.fst
  have hl : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have he : Primrec (fun x : X × IntervalCode => x.2.2) := Primrec.snd.comp Primrec.snd
  have htest : Primrec₂ (fun (x : X) (p : IntervalCode) =>
    bif ratLeCode x.2.1 p.2 && ratLeCode p.2 x.2.2 then pointCheckCode x.1 p.2 else true) :=
    (Primrec.cond (Primrec.and.comp (primrec_ratLeCode.comp (hl.comp Primrec.fst) he)
      (primrec_ratLeCode.comp he (hr.comp Primrec.fst)))
      (primrec_pointCheckCode.comp (hs.comp Primrec.fst) he) (Primrec.const true)).to₂
  exact Primrec.and.comp (Primrec.and.comp (primrec_ratLeCode.comp hl hr)
    (primrec_pointCheckCode.comp hs hl)) (primrec_listAll hs htest)

theorem pointCheckCode_encode (intervals : List (ℚ × ℚ)) (x : ℚ) :
    pointCheckCode (intervals.map encodeInterval) (encode x) = pointCheck intervals x := by
  simp [pointCheckCode,pointCheck,Function.comp_def,encodeInterval,ratLtCode_encode]

theorem checkCode_encode (intervals : List (ℚ × ℚ)) (lo hi : ℚ) :
    checkCode (intervals.map encodeInterval) (encode lo) (encode hi) = check intervals lo hi := by
  simp [checkCode,check,Function.comp_def,encodeInterval,ratLeCode_encode,pointCheckCode_encode]

/-- A pair has valid canonical rational codes at both endpoints. -/
def validIntervalCode (p : IntervalCode) : Bool :=
  (decode (α := ℚ) p.1).isSome && (decode (α := ℚ) p.2).isSome

theorem primrec_validIntervalCode : Primrec validIntervalCode :=
  Primrec.and.comp (primrec_rationalDecode_isSome.comp Primrec.fst)
    (primrec_rationalDecode_isSome.comp Primrec.snd)

/-- Validate all input codes before checking the cover. `none` indicates
invalid codes and `some false` indicates a well-formed failed cover. -/
def validatedCheckCode (intervals : List IntervalCode) (lo hi : ℕ) : Option Bool :=
  bif validIntervalCode (lo,hi) && intervals.all validIntervalCode then some (checkCode intervals lo hi) else none

theorem primrec_validatedCheckCode :
    Primrec (fun x : List IntervalCode × ℕ × ℕ => validatedCheckCode x.1 x.2.1 x.2.2) :=
  Primrec.cond (Primrec.and.comp (primrec_validIntervalCode.comp Primrec.snd)
    (primrec_listAll Primrec.fst (primrec_validIntervalCode.comp Primrec.snd).to₂))
    (Primrec.option_some_iff.mpr primrec_checkCode) (Primrec.const none)

theorem validatedCheckCode_encode (intervals : List (ℚ × ℚ)) (lo hi : ℚ) :
    validatedCheckCode (intervals.map encodeInterval) (encode lo) (encode hi) = some (check intervals lo hi) := by
  simp [validatedCheckCode,validIntervalCode,encodeInterval,encodek,checkCode_encode]

private def rawIntervalList (c : ℕ) : List IntervalCode :=
  (Denumerable.ofNat (List ℕ) c).map Nat.unpair

private theorem primrec_rawIntervalList : Primrec rawIntervalList :=
  Primrec.list_map (Primrec.ofNat (List ℕ)) (Primrec.unpair.comp Primrec.snd).to₂

private theorem validIntervalCode_unpair (c : ℕ) :
    validIntervalCode c.unpair = (decode (α := ℚ × ℚ) c).isSome := by
  rw [decode_prod_val]
  unfold validIntervalCode
  cases hl : decode (α := ℚ) c.unpair.1 <;> cases hr : decode (α := ℚ) c.unpair.2 <;> rfl

private theorem encodeInterval_of_decode {c : ℕ} {p : ℚ × ℚ}
    (h : decode (α := ℚ × ℚ) c = some p) : encodeInterval p = c.unpair := by
  rw [decode_prod_val] at h
  cases hl : decode (α := ℚ) c.unpair.1 with
  | none => simp [hl] at h
  | some l =>
    cases hr : decode (α := ℚ) c.unpair.2 with
    | none => simp [hl,hr] at h
    | some r =>
      have hp : (l,r) = p := by simpa [hl,hr] using h
      rw [← hp,encodeInterval,encode_rat_of_decode hl,encode_rat_of_decode hr]

private theorem validRawIntervalList_encode (raw : List ℕ) :
    (raw.map Nat.unpair).all validIntervalCode = (decode (α := List (ℚ × ℚ)) (encode raw)).isSome := by
  induction raw with
  | nil => simp
  | cons a raw ih =>
    rw [List.map_cons,List.all_cons,validIntervalCode_unpair,ih,encode_list_cons,decode_list_succ,Nat.unpair_pair]
    change ((decode (α := ℚ × ℚ) a).isSome && (decode (α := List (ℚ × ℚ)) (encode raw)).isSome) =
      ((· :: ·) <$> decode (α := ℚ × ℚ) a <*> decode (α := List (ℚ × ℚ)) (encode raw)).isSome
    cases ha : decode (α := ℚ × ℚ) a <;>
      cases hr : decode (α := List (ℚ × ℚ)) (encode raw) <;> rfl

private theorem map_encodeInterval_of_decode_raw (raw : List ℕ) {intervals : List (ℚ × ℚ)}
    (h : decode (α := List (ℚ × ℚ)) (encode raw) = some intervals) :
    intervals.map encodeInterval = raw.map Nat.unpair := by
  induction raw generalizing intervals with
  | nil => simpa using h.symm
  | cons a raw ih =>
    rw [encode_list_cons,decode_list_succ,Nat.unpair_pair] at h
    change (· :: ·) <$> (decode (α := ℚ × ℚ) a) <*> decode (α := List (ℚ × ℚ)) (encode raw) = some intervals at h
    cases ha : decode (α := ℚ × ℚ) a with
    | none =>
      rw [ha] at h
      change none = some intervals at h
      contradiction
    | some p =>
      cases hr : decode (α := List (ℚ × ℚ)) (encode raw) with
      | none =>
        rw [ha,hr] at h
        change none = some intervals at h
        contradiction
      | some ps =>
        have hps : p :: ps = intervals := by simpa [ha,hr] using h
        rw [← hps,List.map_cons,List.map_cons,encodeInterval_of_decode ha,ih hr]

/-- Check a cover from the actual code of a list and the two rational codes.
Success and failure of the cover are distinct from malformed input. -/
def encodedCoverCheck (intervals lo hi : ℕ) : Option Bool :=
  validatedCheckCode (rawIntervalList intervals) lo hi

private theorem encodedCoverCheck_eq_validated (intervals lo hi : ℕ) :
    encodedCoverCheck intervals lo hi = validatedCheckCode (rawIntervalList intervals) lo hi := rfl

theorem primrec_encodedCoverCheck : Primrec (fun x : ℕ × ℕ × ℕ => encodedCoverCheck x.1 x.2.1 x.2.2) := by
  have hl : Primrec (fun x : ℕ × ℕ × ℕ => rawIntervalList x.1) := primrec_rawIntervalList.comp Primrec.fst
  have hf : Primrec (fun x : ℕ × ℕ × ℕ => (rawIntervalList x.1,x.2)) := hl.pair Primrec.snd
  have hc : Primrec (fun x : ℕ × ℕ × ℕ => validatedCheckCode (rawIntervalList x.1) x.2.1 x.2.2) :=
    Primrec.comp (f := fun x : List IntervalCode × ℕ × ℕ => validatedCheckCode x.1 x.2.1 x.2.2)
      (g := fun x : ℕ × ℕ × ℕ => (rawIntervalList x.1,x.2)) primrec_validatedCheckCode hf
  exact hc.of_eq (fun x => (encodedCoverCheck_eq_validated x.1 x.2.1 x.2.2).symm)

/-- Exact agreement with the original decoder and rational checker on all
inputs. An invalid endpoint or interval list returns `none`, while a
valid failed cover returns `some false`. -/
theorem encodedCoverCheck_eq_decode (intervals lo hi : ℕ) : encodedCoverCheck intervals lo hi =
    match decode (α := List (ℚ × ℚ)) intervals, decode (α := ℚ) lo, decode (α := ℚ) hi with
    | some I, some l, some r => some (check I l r)
    | _, _, _ => none := by
  have hvalid : (rawIntervalList intervals).all validIntervalCode =
      (decode (α := List (ℚ × ℚ)) intervals).isSome := by
    simpa only [rawIntervalList,Denumerable.encode_ofNat] using
      validRawIntervalList_encode (Denumerable.ofNat (List ℕ) intervals)
  cases hl : decode (α := ℚ) lo with
  | none => simp [encodedCoverCheck,validatedCheckCode,validIntervalCode,hl]
  | some l =>
    cases hr : decode (α := ℚ) hi with
    | none => simp [encodedCoverCheck,validatedCheckCode,validIntervalCode,hr]
    | some r =>
      cases hI : decode (α := List (ℚ × ℚ)) intervals with
      | none => simp [encodedCoverCheck,validatedCheckCode,hvalid,hI]
      | some I =>
        have hm : I.map encodeInterval = rawIntervalList intervals := by
          apply map_encodeInterval_of_decode_raw
          rw [Denumerable.encode_ofNat,hI]
        rw [encodedCoverCheck,← hm,← encode_rat_of_decode hl,← encode_rat_of_decode hr,validatedCheckCode_encode]

end RationalOpenIntervalCover
end PeriodicAcoustic
