import PeriodicAcoustic.EtaRectanglePayloadCode
import PeriodicAcoustic.EtaHaltingExceptionBridge

/-! Arithmetize the panel, cover and exception searches around an exact
primitive recursive Boolean checker for one decoded rectangle. -/

namespace PeriodicAcoustic.Inertia.R159

set_option synthInstance.maxSize 1024

open Encodable
open RationalOpenIntervalCover (checkCode checkCode_encode primrec_checkCode encodeInterval)

abbrev IntervalCode := ℕ × ℕ
abbrev WindowCodeInput := ℕ × IntervalCode × ℕ
abbrev ExceptionCodeInput := (ℕ × IntervalCode) × ℕ × ℕ

private def rawList (c : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) c

private theorem primrec_rawList : Primrec rawList := Primrec.ofNat (List ℕ)

private theorem primrec_listMapM {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {xs : α → List β} {f : α → β → Option γ} (hx : Primrec xs) (hf : Primrec₂ f) :
    Primrec (fun x => (xs x).mapM (f x)) := by
  let Y := α × (β × Option (List γ))
  have hc : Primrec₂ (fun (y : Y) (b : γ) => y.2.2.map (List.cons b)) :=
    (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  have hf' : Primrec (fun y : Y => f y.1 y.2.1) := hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  refine (Primrec.list_foldr hx (Primrec.const (some [])) (Primrec.option_bind hf' hc).to₂).of_eq ?_
  intro x
  induction xs x with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons,List.mapM_cons]
    change (f x b).bind (fun z => (l.foldr _ (some [])).map (List.cons z)) = _
    rw [ih]
    cases hb : f x b <;> cases hl : l.mapM (f x) <;> rfl

private theorem decode_rawList_map {α β : Type*} [Encodable α] {f : ℕ → Option β} {view : α → β}
    (hf : ∀ c, f c = (decode (α := α) c).map view) (c : ℕ) :
    (rawList c).mapM f = (decode (α := List α) c).map (List.map view) := by
  have h (xs : List ℕ) : xs.mapM f = (decode (α := List α) (encode xs)).map (List.map view) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.mapM_cons,hf,ih,encode_list_cons,decode_list_succ,Nat.unpair_pair]
      change (do let b ← (decode (α := α) a).map view
                 let l ← (decode (α := List α) (encode xs)).map (List.map view)
                 pure (b :: l)) = ((· :: ·) <$> decode (α := α) a <*>
        decode (α := List α) (encode xs)).map (List.map view)
      cases hd : decode (α := α) a <;> cases hs : decode (α := List α) (encode xs) <;> rfl
  simpa only [rawList,Denumerable.encode_ofNat] using h (rawList c)

private def encodeNatRat (n : ℕ) : ℕ := mkRatCode (2*n) 1

private theorem primrec_encodeNatRat : Primrec encodeNatRat :=
  primrec_mkRatCode.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

private theorem encodeNatRat_eq (n : ℕ) : encodeNatRat n = encode (n : ℚ) := by
  change mkRatCode (encode (n : ℤ)) 1 = _
  rw [mkRatCode_encode,Rat.mkRat_eq_divInt]
  simp [Rat.divInt_one]

private def stageUpperCode (n : ℕ) : ℕ := encodeNatRat (n+1)

private theorem primrec_stageUpperCode : Primrec stageUpperCode :=
  primrec_encodeNatRat.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

private theorem stageUpperCode_eq (n : ℕ) : stageUpperCode n = encode (etaStageWindow n).2 := by
  rw [stageUpperCode,encodeNatRat_eq]
  simp [etaStageWindow]

private def dataEnergyInterval (box : RectanglePayloadCode) : IntervalCode := box.1.2.1

private def dataAmplitudeInterval (box : RectanglePayloadCode) : IntervalCode := box.1.1

private theorem primrec_dataEnergyInterval : Primrec dataEnergyInterval :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)

private theorem primrec_dataAmplitudeInterval : Primrec dataAmplitudeInterval :=
  Primrec.fst.comp Primrec.fst

private def checkPanelGeometry (n : ℕ) (I : IntervalCode) (P : List RectanglePayloadCode) : Bool :=
  ratLeCode I.1 I.2 && (P.all fun p => ratLtCode (dataAmplitudeInterval p).1 I.1 &&
    ratLtCode I.2 (dataAmplitudeInterval p).2) && checkCode (P.map dataEnergyInterval) (encode (0 : ℚ)) (stageUpperCode n)

private theorem primrec_checkPanelGeometry : Primrec (fun x : ℕ × IntervalCode × List RectanglePayloadCode =>
    checkPanelGeometry x.1 x.2.1 x.2.2) := by
  let X := ℕ × IntervalCode × List RectanglePayloadCode
  let Y := X × RectanglePayloadCode
  have hn : Primrec (fun x : X => x.1) := Primrec.fst
  have hI : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hP : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hlo := Primrec.fst.comp hI
  have hhi := Primrec.snd.comp hI
  have ha : Primrec (fun y : Y => dataAmplitudeInterval y.2) := primrec_dataAmplitudeInterval.comp Primrec.snd
  have hl := primrec_ratLtCode.comp (Primrec.fst.comp ha) (hlo.comp Primrec.fst)
  have hr := primrec_ratLtCode.comp (hhi.comp Primrec.fst) (Primrec.snd.comp ha)
  have hall := primrec_listAll hP (Primrec.and.comp hl hr).to₂
  have hEs := Primrec.list_map hP (primrec_dataEnergyInterval.comp Primrec.snd).to₂
  have hcover := primrec_checkCode.comp (hEs.pair ((Primrec.const (encode (0 : ℚ))).pair (primrec_stageUpperCode.comp hn)))
  exact Primrec.and.comp (Primrec.and.comp (primrec_ratLeCode.comp hlo hhi) hall) hcover

private theorem checkPanelGeometry_encode (n : ℕ) (I : ℚ × ℚ) (P : List EtaSchurRectangleData) :
    checkPanelGeometry n (encodeInterval I) (P.map orderedEtaRectangleData) =
      EtaRationalRectangle.windowCheck (P.map EtaSchurRectangleData.box) I (etaStageWindow n) := by
  have he : (P.map orderedEtaRectangleData).map dataEnergyInterval =
      ((P.map EtaSchurRectangleData.box).map (fun b => (b.energyLo,b.energyHi))).map encodeInterval := by
    simp [List.map_map,Function.comp_def,dataEnergyInterval,orderedEtaRectangleData,orderedEtaRectangleBox,encodeInterval]
  rw [checkPanelGeometry,he,stageUpperCode_eq,checkCode_encode]
  simp [EtaRationalRectangle.windowCheck,etaStageWindow,Function.comp_def,dataAmplitudeInterval,
    orderedEtaRectangleData,orderedEtaRectangleBox,encodeInterval,ratLeCode_encode,ratLtCode_encode]

/-- Execute one energy-window panel check around the exact supplied
checker for one decoded rectangle. -/
def etaWindowCodeModel (chk : RectanglePayloadCode → Bool) (x : WindowCodeInput) : Bool :=
  ((rawList x.2.2).mapM decodeEtaRectangleDataPayload).elim false
    (fun panel => panel.all chk && checkPanelGeometry x.1 x.2.1 panel)

theorem primrec_etaWindowCodeModel {chk : RectanglePayloadCode → Bool} (hc : Primrec chk) :
    Primrec (etaWindowCodeModel chk) := by
  let X := WindowCodeInput
  let Y := X × List RectanglePayloadCode
  have hp : Primrec (fun x : X => (rawList x.2.2).mapM decodeEtaRectangleDataPayload) :=
    primrec_listMapM (primrec_rawList.comp (Primrec.snd.comp Primrec.snd))
      (primrec_decodeEtaRectangleDataPayload.comp Primrec.snd).to₂
  have hcheck : Primrec (fun y : Y => y.2.all chk) :=
    primrec_listAll Primrec.snd (hc.comp Primrec.snd).to₂
  have hn : Primrec (fun y : Y => y.1.1) := Primrec.fst.comp Primrec.fst
  have hI : Primrec (fun y : Y => y.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hg := primrec_checkPanelGeometry.comp (hn.pair (hI.pair Primrec.snd))
  refine (Primrec.option_casesOn hp (Primrec.const false) (Primrec.and.comp hcheck hg).to₂).of_eq (fun x => ?_)
  unfold etaWindowCodeModel
  cases (rawList x.2.2).mapM decodeEtaRectangleDataPayload <;> rfl

theorem etaWindowCodeModel_encode {chk : RectanglePayloadCode → Bool}
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) (n : ℕ) (I : ℚ × ℚ) (c : ℕ) :
    etaWindowCodeModel chk (n,encodeInterval I,c) = etaSchurWindowCode n I c := by
  unfold etaWindowCodeModel etaSchurWindowCode
  rw [decode_rawList_map decodeEtaRectangleDataPayload_eq_decode]
  cases h : decode (α := List EtaSchurRectangleData) c with
  | none => rfl
  | some P =>
    change ((P.map orderedEtaRectangleData).all chk && checkPanelGeometry n (encodeInterval I)
      (P.map orderedEtaRectangleData)) = _
    simp [checkPanelGeometry_encode,etaSchurWindowPanelCheck,Function.comp_def,hchk]

private abbrev IntervalPanelCode := IntervalCode × ℕ

private def decodeIntervalPanelCode (c : ℕ) : Option IntervalPanelCode :=
  let I := c.unpair.1.unpair
  bif (decode (α := ℚ) I.1).isSome && (decode (α := ℚ) I.2).isSome then some (I,c.unpair.2) else none

private theorem primrec_decodeIntervalPanelCode : Primrec decodeIntervalPanelCode := by
  have hi := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have hL := primrec_rationalDecode_isSome.comp (Primrec.fst.comp hi)
  have hR := primrec_rationalDecode_isSome.comp (Primrec.snd.comp hi)
  exact Primrec.cond (Primrec.and.comp hL hR) (Primrec.option_some_iff.mpr
    (hi.pair (Primrec.snd.comp Primrec.unpair))) (Primrec.const none)

private theorem decodeIntervalPanelCode_eq (c : ℕ) : decodeIntervalPanelCode c =
    (decode (α := (ℚ × ℚ) × ℕ) c).map (fun p => (encodeInterval p.1,p.2)) := by
  unfold decodeIntervalPanelCode
  rw [decode_prod_val,decode_prod_val,decode_nat]
  change (bif (decode (α := ℚ) c.unpair.1.unpair.1).isSome &&
    (decode (α := ℚ) c.unpair.1.unpair.2).isSome then some (c.unpair.1.unpair,c.unpair.2) else none) = _
  cases hl : decode (α := ℚ) c.unpair.1.unpair.1 with
  | none => rfl
  | some l =>
    cases hr : decode (α := ℚ) c.unpair.1.unpair.2 with
    | none => rfl
    | some r => simp [encodeInterval,encode_rat_of_decode hl,encode_rat_of_decode hr]

/-- Execute a spectral cover code from the certified energy panels. -/
def etaSpectralCoverCodeModel (chk : RectanglePayloadCode → Bool) (x : WindowCodeInput) : Bool :=
  ((rawList x.2.2).mapM decodeIntervalPanelCode).elim false (fun P =>
    P.all (fun p => etaWindowCodeModel chk (x.1,p.1,p.2)) && checkCode (P.map Prod.fst) x.2.1.1 x.2.1.2)

theorem primrec_etaSpectralCoverCodeModel {chk : RectanglePayloadCode → Bool} (hc : Primrec chk) :
    Primrec (etaSpectralCoverCodeModel chk) := by
  let X := WindowCodeInput
  let Y := X × List IntervalPanelCode
  let Z := Y × IntervalPanelCode
  have hp : Primrec (fun x : X => (rawList x.2.2).mapM decodeIntervalPanelCode) :=
    primrec_listMapM (primrec_rawList.comp (Primrec.snd.comp Primrec.snd))
      (primrec_decodeIntervalPanelCode.comp Primrec.snd).to₂
  have hn : Primrec (fun z : Z => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hstage : Primrec₂ (fun (y : Y) (p : IntervalPanelCode) => etaWindowCodeModel chk (y.1.1,p.1,p.2)) :=
    ((primrec_etaWindowCodeModel hc).comp (hn.pair Primrec.snd)).to₂
  have hP : Primrec (fun y : Y => y.2) := Primrec.snd
  have hall := primrec_listAll hP hstage
  have hI : Primrec (fun y : Y => y.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hIs := Primrec.list_map hP (Primrec.fst.comp Primrec.snd).to₂
  have hcover := primrec_checkCode.comp (hIs.pair hI)
  refine (Primrec.option_casesOn hp (Primrec.const false) (Primrec.and.comp hall hcover).to₂).of_eq (fun x => ?_)
  unfold etaSpectralCoverCodeModel
  cases (rawList x.2.2).mapM decodeIntervalPanelCode <;> rfl

theorem etaSpectralCoverCodeModel_encode {chk : RectanglePayloadCode → Bool}
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) (n : ℕ) (I : ℚ × ℚ) (c : ℕ) :
    etaSpectralCoverCodeModel chk (n,encodeInterval I,c) = etaSpectralCoverCode n I c := by
  unfold etaSpectralCoverCodeModel etaSpectralCoverCode
  rw [decode_rawList_map decodeIntervalPanelCode_eq]
  cases h : decode (α := List ((ℚ × ℚ) × ℕ)) c with
  | none => rfl
  | some P =>
    change ((P.map (fun p => (encodeInterval p.1,p.2))).all _ &&
      checkCode ((P.map (fun p => (encodeInterval p.1,p.2))).map Prod.fst) (encode I.1) (encode I.2)) = _
    rw [show ((P.map (fun p => (encodeInterval p.1,p.2))).map Prod.fst) = (P.map Prod.fst).map encodeInterval by
      simp [List.map_map,Function.comp_def],checkCode_encode]
    simp [etaSpectralCoverCheck,Function.comp_def,etaWindowCodeModel_encode hchk]

private def dyadicCode (p : ℕ) : ℕ := mkRatCode (encode (1 : ℤ)) (2^p)

private theorem primrec_dyadicCode : Primrec dyadicCode :=
  primrec_mkRatCode.comp (Primrec.const (encode (1 : ℤ)))
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id)

private theorem dyadicCode_eq (p : ℕ) : dyadicCode p = encode ((1/2 : ℚ)^p) := by
  rw [dyadicCode,mkRatCode_encode,Rat.pow_eq_mkRat]
  have he : (1/2 : ℚ) = mkRat 1 2 := by
    rw [Rat.div_def',Rat.mkRat_eq_divInt]
    rfl
  have hn : (1/2 : ℚ).num = 1 := by rw [he]; decide
  have hd : (1/2 : ℚ).den = 2 := by rw [he]; decide
  rw [hn,hd,one_pow]

private abbrev CandidateCode := IntervalCode × ℕ × ℕ

private def encodedCandidate (d : EtaExceptionCandidate) : CandidateCode := (encodeInterval d.1,d.2.1,d.2.2)

private def decodeCandidateCode (c : ℕ) : Option CandidateCode :=
  (decodeIntervalPanelCode c).map fun d => (d.1,d.2.unpair.1,d.2.unpair.2)

private theorem primrec_decodeCandidateCode : Primrec decodeCandidateCode := by
  have h : Primrec (fun p : IntervalPanelCode => (p.1,p.2.unpair.1,p.2.unpair.2)) :=
    Primrec.fst.pair (Primrec.unpair.comp Primrec.snd)
  exact (Primrec.option_map₁ h).comp primrec_decodeIntervalPanelCode

private theorem decodeCandidateCode_eq (c : ℕ) : decodeCandidateCode c =
    (decode (α := EtaExceptionCandidate) c).map encodedCandidate := by
  rw [decodeCandidateCode,decodeIntervalPanelCode_eq]
  conv_lhs => rw [decode_prod_val,decode_nat]
  conv_rhs => rw [decode_prod_val]
  have hd : decode (α := ℕ × ℕ) c.unpair.2 = some c.unpair.2.unpair := by
    rw [decode_prod_val,decode_nat,decode_nat]
    rfl
  rw [hd]
  cases hi : decode (α := ℚ × ℚ) c.unpair.1 <;> rfl

private theorem canonicalCandidate_of_decode {c : ℕ} {d : EtaExceptionCandidate}
    (h : decode (α := EtaExceptionCandidate) c = some d) : encode d = c := by
  have he := decodeCandidateCode_eq c
  rw [h,Option.map_some] at he
  unfold decodeCandidateCode decodeIntervalPanelCode at he
  cases hv : (decode (α := ℚ) c.unpair.1.unpair.1).isSome && (decode (α := ℚ) c.unpair.1.unpair.2).isSome with
  | false => simp [hv] at he
  | true =>
    have hfields : (c.unpair.1.unpair,c.unpair.2.unpair.1,c.unpair.2.unpair.2) = encodedCandidate d := by
      simpa only [hv,Bool.cond_true,Option.map_some] using Option.some.inj (by
        simpa only [hv,Bool.cond_true,Option.map_some] using he)
    have h₁ : c.unpair.1.unpair = encodeInterval d.1 := congrArg Prod.fst hfields
    have h₂ : c.unpair.2.unpair = d.2 := congrArg Prod.snd hfields
    change Nat.pair (Nat.pair (encode d.1.1) (encode d.1.2)) (Nat.pair d.2.1 d.2.2) = c
    change c.unpair.1.unpair = (encode d.1.1,encode d.1.2) at h₁
    have h₁' : c.unpair.1 = Nat.pair (encode d.1.1) (encode d.1.2) := by
      simpa only [Nat.pair_unpair] using congrArg (fun p => Nat.pair p.1 p.2) h₁
    have h₂' : c.unpair.2 = Nat.pair d.2.1 d.2.2 := by
      simpa only [Nat.pair_unpair] using congrArg (fun p => Nat.pair p.1 p.2) h₂
    rw [← h₁',← h₂',Nat.pair_unpair]

private def checkCandidateWidth (I : IntervalCode) (p : ℕ) (d : CandidateCode) : Bool :=
  ratLeCode I.1 d.1.1 && ratLtCode d.1.1 d.1.2 && ratLeCode d.1.2 I.2 &&
    ratLeCode (ratSubCode d.1.2 d.1.1) (dyadicCode p)

private theorem primrec_checkCandidateWidth : Primrec (fun x : IntervalCode × ℕ × CandidateCode =>
    checkCandidateWidth x.1 x.2.1 x.2.2) := by
  let X := IntervalCode × ℕ × CandidateCode
  have hI : Primrec (fun x : X => x.1) := Primrec.fst
  have hp : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hJ : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl := Primrec.fst.comp hJ
  have hr := Primrec.snd.comp hJ
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_ratLeCode.comp (Primrec.fst.comp hI) hl) (primrec_ratLtCode.comp hl hr))
    (primrec_ratLeCode.comp hr (Primrec.snd.comp hI)))
    (primrec_ratLeCode.comp (primrec_ratSubCode.comp hr hl) (primrec_dyadicCode.comp hp))

private def checkCandidate (chk : RectanglePayloadCode → Bool) (x : ExceptionCodeInput) (d : CandidateCode) : Bool :=
  checkCandidateWidth x.1.2 x.2.1 d &&
    etaSpectralCoverCodeModel chk (x.1.1,(x.1.2.1,d.1.1),d.2.1) &&
    etaSpectralCoverCodeModel chk (x.1.1,(d.1.2,x.1.2.2),d.2.2)

private theorem primrec_checkCandidate {chk : RectanglePayloadCode → Bool} (hc : Primrec chk) :
    Primrec₂ (checkCandidate chk) := by
  let Y := ExceptionCodeInput × CandidateCode
  have hn : Primrec (fun y : Y => y.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hI : Primrec (fun y : Y => y.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp : Primrec (fun y : Y => y.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hJ : Primrec (fun y : Y => y.2.1) := Primrec.fst.comp Primrec.snd
  have hL : Primrec (fun y : Y => y.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hR : Primrec (fun y : Y => y.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hw := primrec_checkCandidateWidth.comp (hI.pair (hp.pair Primrec.snd))
  have hl := (primrec_etaSpectralCoverCodeModel hc).comp (hn.pair
    (((Primrec.fst.comp hI).pair (Primrec.fst.comp hJ)).pair hL))
  have hr := (primrec_etaSpectralCoverCodeModel hc).comp (hn.pair
    (((Primrec.snd.comp hJ).pair (Primrec.snd.comp hI)).pair hR))
  exact (Primrec.and.comp (Primrec.and.comp hw hl) hr).to₂

private theorem checkCandidate_encode {chk : RectanglePayloadCode → Bool}
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) (n : ℕ) (J : ℚ × ℚ) (p c : ℕ)
    (d : EtaExceptionCandidate) : checkCandidate chk ((n,encodeInterval J),p,c) (encodedCandidate d) =
      etaExceptionCandidateCheck n J p d := by
  have hL : (encode J.1,encode d.1.1) = encodeInterval (J.1,d.1.1) := rfl
  have hR : (encode d.1.2,encode J.2) = encodeInterval (d.1.2,J.2) := rfl
  simp only [checkCandidate,checkCandidateWidth,encodedCandidate,encodeInterval,ratLeCode_encode,ratLtCode_encode,
    dyadicCode_eq,ratSubCode_encode]
  rw [hL,hR,etaSpectralCoverCodeModel_encode hchk,etaSpectralCoverCodeModel_encode hchk]
  simp [etaExceptionCandidateCheck,Bool.and_assoc]

/-- The whole exception checker, parameterized by the arithmetic test for
one already decoded rectangle. -/
def etaCanonicalExceptionCheckCode (chk : RectanglePayloadCode → Bool) (x : ExceptionCodeInput) : Bool :=
  (decodeCandidateCode x.2.2).any (checkCandidate chk x)

private theorem etaCanonicalExceptionCheckCode_eq (chk : RectanglePayloadCode → Bool) (x : ExceptionCodeInput) :
    etaCanonicalExceptionCheckCode chk x = Option.casesOn (decodeCandidateCode x.2.2) false (checkCandidate chk x) := by
  unfold etaCanonicalExceptionCheckCode
  cases decodeCandidateCode x.2.2 <;> rfl

theorem primrec_etaCanonicalExceptionCheckCode {chk : RectanglePayloadCode → Bool} (hc : Primrec chk) :
    Primrec (etaCanonicalExceptionCheckCode chk) := by
  have hp : Primrec (fun x : ExceptionCodeInput => decodeCandidateCode x.2.2) :=
    primrec_decodeCandidateCode.comp (Primrec.snd.comp Primrec.snd)
  have hcheck := primrec_checkCandidate hc
  exact (Primrec.option_casesOn hp (Primrec.const false) hcheck).of_eq
    (fun x => (etaCanonicalExceptionCheckCode_eq chk x).symm)

theorem etaCanonicalExceptionCheckCode_encode {chk : RectanglePayloadCode → Bool}
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) (n : ℕ) (J : ℚ × ℚ) (p c : ℕ) :
    etaCanonicalExceptionCheckCode chk ((n,encodeInterval J),p,c) = etaCanonicalExceptionCheck n J p c := by
  unfold etaCanonicalExceptionCheckCode etaCanonicalExceptionCheck etaExceptionCode
  rw [decodeCandidateCode_eq]
  cases hd : decode (α := EtaExceptionCandidate) c with
  | none => rfl
  | some d =>
    have he := canonicalCandidate_of_decode hd
    rw [Option.map_some]
    change checkCandidate chk ((n,encodeInterval J),p,c) (encodedCandidate d) = _
    rw [checkCandidate_encode hchk]
    cases hh : etaExceptionCandidateCheck n J p d <;> simp [hh,he]

/-- Once one rectangle checker is arithmetized, every exact finite
checker used by the exception search is computable in Mathlib's model. -/
theorem etaCanonicalExceptionCheck_computable_of_rectangleCode {chk : RectanglePayloadCode → Bool}
    (hc : Primrec chk) (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) (n : ℕ) (J : ℚ × ℚ) :
    ComputablePred (fun p : ℕ × ℕ => etaCanonicalExceptionCheck n J p.1 p.2 = true) := by
  have h := (primrec_etaCanonicalExceptionCheckCode hc).comp ((Primrec.const (n,encodeInterval J)).pair
    (Primrec.id : Primrec (id : ℕ × ℕ → ℕ × ℕ)))
  refine ⟨inferInstance,h.to_comp.of_eq ?_⟩
  intro p
  rw [etaCanonicalExceptionCheckCode_encode hchk]
  simp

theorem etaHalting_noFlat_of_rectangleCode {chk : RectanglePayloadCode → Bool}
    (hanchor : NoFlatOn Class49.tensor.field Set.univ) (hc : Primrec chk)
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) : NoFlatOn (etaField etaHalting) Set.univ :=
  etaHalting_noFlat_of_finiteChecker_computable hanchor (etaCanonicalExceptionCheck_computable_of_rectangleCode hc hchk)

end PeriodicAcoustic.Inertia.R159
