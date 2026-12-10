import PeriodicAcoustic.EtaGramWitnessPayloadCode
import PeriodicAcoustic.EtaRationalSchurRectangleData

/-! The outer tagged records of the exact Class 116 rectangle certificate,
decoded to integer and rational codes without changing the standard encoding. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable RationalTrigTensor

private def decodeRationalWord (c : ℕ) : Option ℕ :=
  bif (decode (α := ℚ) c).isSome then some c else none

private theorem primrec_decodeRationalWord : Primrec decodeRationalWord :=
  Primrec.cond primrec_rationalDecode_isSome (Primrec.option_some_iff.mpr Primrec.id) (Primrec.const none)

private theorem decodeRationalWord_eq (c : ℕ) : decodeRationalWord c = (decode (α := ℚ) c).map encode := by
  cases h : decode (α := ℚ) c with
  | none => simp [decodeRationalWord,h]
  | some q => simp [decodeRationalWord,h,encode_rat_of_decode h]

private def decodePairCode {α β : Type*} (a : ℕ → Option α) (b : ℕ → Option β) (c : ℕ) : Option (α × β) :=
  (a c.unpair.1).bind (fun x => (b c.unpair.2).map (Prod.mk x))

private theorem primrec_decodePairCodeComp {σ α β : Type*} [Primcodable σ] [Primcodable α] [Primcodable β]
    {a : σ → ℕ → Option α} {b : σ → ℕ → Option β} (ha : Primrec₂ a) (hb : Primrec₂ b) :
    Primrec₂ (fun (x : σ) c => decodePairCode (a x) (b x) c) := by
  let X := σ × ℕ
  have hu : Primrec (fun x : X => x.2.unpair) := Primrec.unpair.comp Primrec.snd
  have hl := ha.comp (Primrec.fst : Primrec (Prod.fst : X → σ)) (Primrec.fst.comp hu)
  have hr := hb.comp (Primrec.fst : Primrec (Prod.fst : X → σ)) (Primrec.snd.comp hu)
  have hh : Primrec₂ (fun (x : X) (p : α) => (b x.1 x.2.unpair.2).map (Prod.mk p)) :=
    (Primrec.option_map (hr.comp Primrec.fst) (Primrec₂.pair.comp₂
      (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact (Primrec.option_bind hl hh).to₂

private theorem decodePairCode_eq {α β γ δ : Type*} [Encodable α] [Encodable β]
    {a : ℕ → Option γ} {b : ℕ → Option δ} {v : α → γ} {w : β → δ}
    (ha : ∀ c, a c = (decode (α := α) c).map v) (hb : ∀ c, b c = (decode (α := β) c).map w) (c : ℕ) :
    decodePairCode a b c = (decode (α := α × β) c).map (fun p => (v p.1,w p.2)) := by
  rw [decodePairCode,ha,hb,decode_prod_val]
  cases hl : decode (α := α) c.unpair.1 <;> cases hr : decode (α := β) c.unpair.2 <;> rfl

private theorem decodeLeftInverse_map {α β : Type*} [Encodable α] (f : β → α) (g : α → β)
    (h : Function.LeftInverse g f) (c : ℕ) : @decode _ (Encodable.ofLeftInverse f g h) c =
      (decode (α := α) c).map g := by
  change (decode (α := α) c).bind (some ∘ g) = _
  cases hd : decode (α := α) c <;> rfl

abbrev BoxPayloadCode := (ℕ × ℕ) × (ℕ × ℕ) × List ℕ
abbrev RectangleWitnessPayloadCode := (ℕ × ℕ) × (List GaussianGramPayloadCode × List GaussianGramPayloadCode) ×
  GaussianGramPayloadCode × List GaussianGramPayloadCode
abbrev RectanglePayloadCode := BoxPayloadCode × (ℕ × ℕ) × OrderedRawSchurTrial × RectangleWitnessPayloadCode

@[instance_reducible] private def boxEncodable : Encodable EtaRationalRectangle :=
  Encodable.ofLeftInverse
    (fun c => (c.amplitudeLo,c.amplitudeHi,c.energyLo,c.energyHi,c.phase))
    (fun p : ℚ × ℚ × ℚ × ℚ × (Fin 3 → ℚ) =>
      let ⟨al,ar,el,er,q⟩ := p
      ⟨al,ar,el,er,q⟩)
    (fun ⟨_,_,_,_,_⟩ => rfl)

def orderedEtaRectangleBox (b : EtaRationalRectangle) : BoxPayloadCode :=
  ((encode b.amplitudeLo,encode b.amplitudeHi),(encode b.energyLo,encode b.energyHi),
    List.ofFn (fun i => encode (b.phase i)))

private def decodeBoxWire : ℕ → Option (ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  decodePairCode decodeRationalWord (decodePairCode decodeRationalWord
    (decodePairCode decodeRationalWord (decodePairCode decodeRationalWord (decodeRationalVectorPayload 3))))

/-- Validate rational amplitudes, energies, and the three tagged phase coordinates. -/
def decodeEtaRectangleBoxPayload (c : ℕ) : Option BoxPayloadCode :=
  (decodeBoxWire c).map (fun p => ((p.1,p.2.1),(p.2.2.1,p.2.2.2.1),p.2.2.2.2))

theorem primrec_decodeEtaRectangleBoxPayload : Primrec decodeEtaRectangleBoxPayload := by
  let X := Unit × ℕ
  have hrat : Primrec₂ (fun (_ : Unit) => decodeRationalWord) := (primrec_decodeRationalWord.comp Primrec.snd).to₂
  have hphase : Primrec₂ (fun (_ : Unit) => decodeRationalVectorPayload 3) :=
    (primrec_decodeRationalVectorPayload.comp (Primrec.const 3) Primrec.snd).to₂
  have hw := primrec_decodePairCodeComp hrat (primrec_decodePairCodeComp hrat (primrec_decodePairCodeComp hrat
    (primrec_decodePairCodeComp hrat hphase)))
  have hwire : Primrec decodeBoxWire := hw.comp (Primrec.const ()) Primrec.id
  let P := ℕ × ℕ × ℕ × ℕ × List ℕ
  have h1 : Primrec (fun p : P => (p.1,p.2.1)) := Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec (fun p : P => (p.2.2.1,p.2.2.2.1)) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h3 : Primrec (fun p : P => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.option_map₁ (h1.pair (h2.pair h3))).comp hwire

theorem decodeEtaRectangleBoxPayload_eq_decode (c : ℕ) : decodeEtaRectangleBoxPayload c =
    (@decode _ boxEncodable c).map orderedEtaRectangleBox := by
  unfold decodeEtaRectangleBoxPayload decodeBoxWire
  rw [decodePairCode_eq decodeRationalWord_eq (fun c => decodePairCode_eq decodeRationalWord_eq
    (fun d => decodePairCode_eq decodeRationalWord_eq (fun e => decodePairCode_eq decodeRationalWord_eq
      (decodeRationalFinPiPayload_eq_decode 3) e) d) c) c]
  have h := decodeLeftInverse_map (fun b : EtaRationalRectangle =>
    (b.amplitudeLo,b.amplitudeHi,b.energyLo,b.energyHi,b.phase))
    (fun p : ℚ × ℚ × ℚ × ℚ × (Fin 3 → ℚ) =>
      let ⟨al,ar,el,er,q⟩ := p
      (⟨al,ar,el,er,q⟩ : EtaRationalRectangle)) (fun ⟨_,_,_,_,_⟩ => rfl) c
  change @decode _ boxEncodable c = _ at h
  rw [h,Option.map_map,Option.map_map]
  rfl

@[instance_reducible] private def witnessEncodable (S : Finset Index) : Encodable (EtaSchurRectangleWitness S) :=
  let _ : Encodable (GaussianGramWitness S) := gaussianGramWitnessEncodable
  let G := GaussianGramWitness S
  Encodable.ofLeftInverse (fun c => (c.cubeRadius,c.phaseBound,c.left,c.right,c.midpoint,c.deviation))
    (fun p : ℕ × ℚ × (Fin 4 → G) × (Fin 4 → G) × G × (Fin 4 → G) =>
      let ⟨radius,bound,left,right,mid,delta⟩ := p
      ⟨radius,bound,left,right,mid,delta⟩)
    (fun ⟨_,_,_,_,_,_⟩ => rfl)

def orderedEtaRectangleWitness {S : Finset Index} (w : EtaSchurRectangleWitness S) : RectangleWitnessPayloadCode :=
  ((w.cubeRadius,encode w.phaseBound),(List.ofFn (fun i => encodedOrderedGram (w.left i)),
    List.ofFn (fun i => encodedOrderedGram (w.right i))),encodedOrderedGram w.midpoint,
    List.ofFn (fun i => encodedOrderedGram (w.deviation i)))

private abbrev WitnessWire := ℕ × ℕ × List GaussianGramPayloadCode × List GaussianGramPayloadCode ×
  GaussianGramPayloadCode × List GaussianGramPayloadCode

private def decodeWitnessWire (n : ℕ) : ℕ → Option WitnessWire :=
  decodePairCode some (decodePairCode decodeRationalWord (decodePairCode (decodeGaussianGramArrayPayload n 4)
    (decodePairCode (decodeGaussianGramArrayPayload n 4) (decodePairCode (decodeGaussianGramPayload n)
      (decodeGaussianGramArrayPayload n 4)))))

/-- `n` is the dimension of the realified retained space. The three corner
arrays must have the four literal tagged entries. -/
def decodeEtaRectangleWitnessPayload (n c : ℕ) : Option RectangleWitnessPayloadCode :=
  (decodeWitnessWire n c).map (fun p => ((p.1,p.2.1),(p.2.2.1,p.2.2.2.1),p.2.2.2.2.1,p.2.2.2.2.2))

theorem primrec_decodeEtaRectangleWitnessPayload : Primrec₂ decodeEtaRectangleWitnessPayload := by
  have hnat : Primrec₂ (fun (_ : ℕ) (x : ℕ) => some x) := (Primrec.option_some_iff.mpr Primrec.snd).to₂
  have hr : Primrec₂ (fun (_ : ℕ) => decodeRationalWord) := (primrec_decodeRationalWord.comp Primrec.snd).to₂
  have harray : Primrec₂ (fun n c => decodeGaussianGramArrayPayload n 4 c) :=
    (primrec_decodeGaussianGramArrayPayload.comp
      (Primrec.fst.pair ((Primrec.const 4).pair Primrec.snd))).to₂
  have hw : Primrec₂ decodeWitnessWire := primrec_decodePairCodeComp hnat (primrec_decodePairCodeComp hr
    (primrec_decodePairCodeComp harray (primrec_decodePairCodeComp harray
      (primrec_decodePairCodeComp primrec_decodeGaussianGramPayload harray))))
  have h1 : Primrec (fun p : WitnessWire => (p.1,p.2.1)) := Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have htail : Primrec (fun p : WitnessWire => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2 := (Primrec.fst.comp htail).pair (Primrec.fst.comp (Primrec.snd.comp htail))
  have h3 := Primrec.snd.comp (Primrec.snd.comp htail)
  exact ((Primrec.option_map₁ (h1.pair (h2.pair h3))).comp (hw.comp Primrec.fst Primrec.snd)).to₂

theorem decodeEtaRectangleWitnessPayload_eq_decode (S : Finset Index) (c : ℕ) :
    decodeEtaRectangleWitnessPayload (Fintype.card (S ⊕ S)) c =
      (@decode _ (witnessEncodable S) c).map orderedEtaRectangleWitness := by
  let _ : Encodable (GaussianGramWitness S) := gaussianGramWitnessEncodable
  have hn (c : ℕ) : some c = (decode (α := ℕ) c).map id := by rw [decode_nat]; rfl
  have ha := decodeGaussianGramArrayPayload_eq_decode (I := S) 4
  have hg := decodeGaussianGramPayload_eq_decode (I := S)
  unfold decodeEtaRectangleWitnessPayload decodeWitnessWire
  rw [decodePairCode_eq hn (fun c => decodePairCode_eq decodeRationalWord_eq
    (fun d => decodePairCode_eq ha (fun e => decodePairCode_eq ha
      (fun f => decodePairCode_eq hg ha f) e) d) c) c]
  have h := decodeLeftInverse_map (fun w : EtaSchurRectangleWitness S =>
    (w.cubeRadius,w.phaseBound,w.left,w.right,w.midpoint,w.deviation))
    (fun p : ℕ × ℚ × (Fin 4 → GaussianGramWitness S) × (Fin 4 → GaussianGramWitness S) ×
      GaussianGramWitness S × (Fin 4 → GaussianGramWitness S) =>
      let ⟨radius,bound,left,right,mid,delta⟩ := p
      (⟨radius,bound,left,right,mid,delta⟩ : EtaSchurRectangleWitness S)) (fun ⟨_,_,_,_,_,_⟩ => rfl) c
  change @decode _ (witnessEncodable S) c = _ at h
  rw [h,Option.map_map,Option.map_map]
  rfl

local instance : Encodable EtaRationalRectangle := boxEncodable
local instance (S F : Finset Index) : Encodable (SchurTrial S F) := schurTrialEncodable S F
local instance (S : Finset Index) : Encodable (EtaSchurRectangleWitness S) := witnessEncodable S

private abbrev DependentTrial := Σ S F : Finset Index, SchurTrial S F × EtaSchurRectangleWitness S

private def orderedDependentTrial (p : DependentTrial) : OrderedRawSchurTrial × RectangleWitnessPayloadCode :=
  (((orderedTrialLabels p.1,orderedTrialLabels p.2.1),encodedOrderedTrial p.2.2.1),
    orderedEtaRectangleWitness p.2.2.2)

private def dependentTrialCode (c : ℕ) : Option (OrderedRawSchurTrial × RectangleWitnessPayloadCode) :=
  (decodeSchurTrialWithSets c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1).bind fun p =>
    (decodeEtaRectangleWitnessPayload (p.1.1.length+p.1.1.length) c.unpair.2.unpair.2.unpair.2).map (Prod.mk p)

private theorem primrec_dependentTrialCode : Primrec dependentTrialCode := by
  let Y := ℕ × OrderedRawSchurTrial
  have h₀ := Primrec.unpair
  have h₁ := Primrec.unpair.comp (Primrec.snd.comp h₀)
  have h₂ := Primrec.unpair.comp (Primrec.snd.comp h₁)
  have htrial := primrec_decodeSchurTrialWithSets.comp ((Primrec.fst.comp h₀).pair
    ((Primrec.fst.comp h₁).pair (Primrec.fst.comp h₂)))
  have hl : Primrec (fun y : Y => y.2.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hc : Primrec (fun y : Y => y.1.unpair.2.unpair.2.unpair.2) :=
    (Primrec.snd.comp h₂).comp Primrec.fst
  have hp := primrec_decodeEtaRectangleWitnessPayload.comp (Primrec.nat_add.comp hl hl) hc
  have hr : Primrec₂ (fun (y : Y) (w : RectangleWitnessPayloadCode) => (y.2,w)) :=
    Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right
  exact Primrec.option_bind htrial (Primrec.option_map hp hr).to₂

private theorem dependentTrialCode_eq_decode (c : ℕ) : dependentTrialCode c =
    (decode (α := DependentTrial) c).map orderedDependentTrial := by
  rw [dependentTrialCode,decodeSchurTrialWithSets_eq_decode,decode_sigma_val]
  cases hs : decode (α := Finset Index) c.unpair.1 with
  | none => rfl
  | some S =>
    simp only [Option.bind_some]
    rw [decode_sigma_val]
    cases hf : decode (α := Finset Index) c.unpair.2.unpair.1 with
    | none => rfl
    | some F =>
      rw [Option.bind_some,decode_prod_val]
      change ((decode (α := SchurTrial S F) c.unpair.2.unpair.2.unpair.1).map
        (fun X => ((orderedTrialLabels S,orderedTrialLabels F),encodedOrderedTrial X))).bind _ = _
      cases ht : decode (α := SchurTrial S F) c.unpair.2.unpair.2.unpair.1 with
      | none => rfl
      | some X =>
        have hdim : (orderedTrialLabels S).length + (orderedTrialLabels S).length = Fintype.card (S ⊕ S) := by
          simp [orderedTrialLabels]
        simp only [Option.map_some,Option.bind_some,hdim,decodeEtaRectangleWitnessPayload_eq_decode,
          Option.map_map,Function.comp_def]
        congr 1

private abbrev RectangleWire := EtaRationalRectangle × ℚ × ℚ × DependentTrial

private def decodeRectangleWire : ℕ → Option (BoxPayloadCode × ℕ × ℕ × (OrderedRawSchurTrial × RectangleWitnessPayloadCode)) :=
  decodePairCode decodeEtaRectangleBoxPayload (decodePairCode decodeRationalWord (decodePairCode decodeRationalWord dependentTrialCode))

/-- Decode the literal rectangle record. Valid payload fields are in the
exact dependent trial and witness orders, with malformed codes rejected. -/
def decodeEtaRectangleDataPayload (c : ℕ) : Option RectanglePayloadCode :=
  (decodeRectangleWire c).map fun p => (p.1,(p.2.1,p.2.2.1),p.2.2.2.1,p.2.2.2.2)

theorem primrec_decodeEtaRectangleDataPayload : Primrec decodeEtaRectangleDataPayload := by
  have hb : Primrec₂ (fun (_ : Unit) => decodeEtaRectangleBoxPayload) :=
    (primrec_decodeEtaRectangleBoxPayload.comp Primrec.snd).to₂
  have hr : Primrec₂ (fun (_ : Unit) => decodeRationalWord) := (primrec_decodeRationalWord.comp Primrec.snd).to₂
  have hd : Primrec₂ (fun (_ : Unit) => dependentTrialCode) := (primrec_dependentTrialCode.comp Primrec.snd).to₂
  have hwire : Primrec decodeRectangleWire := (primrec_decodePairCodeComp hb
    (primrec_decodePairCodeComp hr (primrec_decodePairCodeComp hr hd))).comp (Primrec.const ()) Primrec.id
  let P := BoxPayloadCode × ℕ × ℕ × (OrderedRawSchurTrial × RectangleWitnessPayloadCode)
  have hb' : Primrec (fun p : P => p.1) := Primrec.fst
  have hbounds : Primrec (fun p : P => (p.2.1,p.2.2.1)) := (Primrec.fst.comp Primrec.snd).pair
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hdep : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.option_map₁ (hb'.pair (hbounds.pair hdep))).comp hwire

def orderedEtaRectangleData (c : EtaSchurRectangleData) : RectanglePayloadCode :=
  (orderedEtaRectangleBox c.box,(encode c.floor,encode c.cap),
    ((orderedTrialLabels c.retained,orderedTrialLabels c.exterior),encodedOrderedTrial c.trial),
    orderedEtaRectangleWitness c.witness)

/-- Normative agreement with the existing dependent `Encodable` decoder
on every natural number, including invalid and noncanonical inputs. -/
theorem decodeEtaRectangleDataPayload_eq_decode (c : ℕ) : decodeEtaRectangleDataPayload c =
    (decode (α := EtaSchurRectangleData) c).map orderedEtaRectangleData := by
  unfold decodeEtaRectangleDataPayload decodeRectangleWire
  rw [decodePairCode_eq decodeEtaRectangleBoxPayload_eq_decode (fun c => decodePairCode_eq decodeRationalWord_eq
    (fun d => decodePairCode_eq decodeRationalWord_eq dependentTrialCode_eq_decode d) c) c]
  have h := decodeLeftInverse_map
    (fun d : EtaSchurRectangleData => ((d.box,d.floor,d.cap,⟨d.retained,d.exterior,d.trial,d.witness⟩) : RectangleWire))
    (fun p : RectangleWire =>
      let (rect,a,cap,⟨S,F,X,w⟩) := p
      (⟨rect,a,cap,S,F,X,w⟩ : EtaSchurRectangleData)) (fun ⟨_,_,_,_,_,_,_⟩ => rfl) c
  change decode (α := EtaSchurRectangleData) c = _ at h
  rw [h,Option.map_map,Option.map_map]
  rfl

end PeriodicAcoustic.Inertia.R159
