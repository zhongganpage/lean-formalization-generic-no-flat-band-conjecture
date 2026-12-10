import PeriodicAcoustic.EtaOrderedGramCheck
import PeriodicAcoustic.EtaRectangleTrialCode
import PeriodicAcoustic.EtaRectangleGuardCode

/-! The actual exact rectangle checker on its validated natural payload. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable GaussianRat
open scoped Matrix

private def cornerPointCode (i : Fin 4) (b : BoxPayloadCode) : ℕ × ℕ :=
  (if i.val < 2 then b.1.1 else b.1.2,if i.val % 2 = 0 then b.2.1.1 else b.2.1.2)

private theorem primrec_cornerPointCode (i : Fin 4) : Primrec (cornerPointCode i) := by
  fin_cases i
  · exact (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  · exact (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  · exact (Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  · exact (Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))

private theorem cornerPointCode_encode (i : Fin 4) (c : EtaSchurRectangleData) :
    cornerPointCode i (orderedEtaRectangleBox c.box) = (encode (c.corner i).1,encode (c.corner i).2) := by
  fin_cases i <;> rfl

private def midpointPointCode (b : BoxPayloadCode) : ℕ × ℕ :=
  (etaMidpointCode b.1.1 b.1.2,etaMidpointCode b.2.1.1 b.2.1.2)

private theorem primrec_midpointPointCode : Primrec midpointPointCode :=
  (primrec_etaMidpointCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).pair
    (primrec_etaMidpointCode.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))

private theorem midpointPointCode_encode (c : EtaSchurRectangleData) :
    midpointPointCode (orderedEtaRectangleBox c.box) = (encode (c.midpoint).1,encode (c.midpoint).2) := by
  simp [midpointPointCode,orderedEtaRectangleBox,etaMidpointCode_encode,EtaSchurRectangleData.midpoint]

private def retainedCodeLength (p : RectanglePayloadCode) : ℕ := p.2.2.1.1.1.length

private theorem primrec_retainedCodeLength : Primrec retainedCodeLength :=
  Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.snd.comp Primrec.snd))))

private theorem retainedCodeLength_encode (c : EtaSchurRectangleData) :
    retainedCodeLength (orderedEtaRectangleData c) = Fintype.card c.retained := by
  simp [retainedCodeLength,orderedEtaRectangleData,orderedTrialLabels,Encodable.length_sortedUniv]

private def oneWeights (n : ℕ) : List ℕ := (List.range n).map (fun _ => encode (1 : ℚ))

private theorem primrec_oneWeights : Primrec oneWeights :=
  Primrec.list_map Primrec.list_range (Primrec₂.const (encode (1 : ℚ)))

private theorem oneWeights_eq (n : ℕ) : oneWeights n = List.ofFn (fun _ : Fin n => encode (1 : ℚ)) := by
  apply List.ext_getElem (by simp [oneWeights])
  intro i hi hj
  simp [oneWeights]

private def emptyGramPayload : GaussianGramPayloadCode := (encode (0 : ℚ),[],[],[])

private def middleTrialCode (p : RectanglePayloadCode) : GaussianMatrixCode :=
  (etaRectangleTrialAtCode p (midpointPointCode p.1)).2.2

private theorem primrec_middleTrialCode : Primrec middleTrialCode :=
  Primrec.snd.comp (Primrec.snd.comp (primrec_etaRectangleTrialAtCode.comp Primrec.id
    (primrec_midpointPointCode.comp Primrec.fst)))

private def middlePassCode (p : RectanglePayloadCode) (mid : GaussianMatrixCode) : Bool :=
  let n := retainedCodeLength p
  let w := oneWeights n
  orderedGramCheck false (((n,n),mid,w,w),p.2.2.2.2.2.1)

private theorem primrec_middlePassCode : Primrec₂ middlePassCode := by
  let X := RectanglePayloadCode × GaussianMatrixCode
  have hn : Primrec (fun x : X => retainedCodeLength x.1) := primrec_retainedCodeLength.comp Primrec.fst
  have hw := primrec_oneWeights.comp hn
  have ht : Primrec (fun x : X => x.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact (primrec_orderedGramCheck.comp (Primrec.const false) (((hn.pair hn).pair
    (Primrec.snd.pair (hw.pair hw))).pair (Primrec.fst.comp ht))).to₂

private def cornerPassCode (i : Fin 4) (p : RectanglePayloadCode) (mid : GaussianMatrixCode) : Bool :=
  let n := retainedCodeLength p
  let w := oneWeights n
  let v := etaRectangleInverseWeights p
  let g := v.length
  let (R,L,Q) := etaRectangleTrialAtCode p (cornerPointCode i p.1)
  let witnesses := p.2.2.2.2
  let left := witnesses.1.1.getD i.val emptyGramPayload
  let right := witnesses.1.2.getD i.val emptyGramPayload
  let dev := witnesses.2.2.getD i.val emptyGramPayload
  orderedGramCheck true (((g,n),conjTransposeMatrixCode n g L,w,v),left) &&
    orderedGramCheck true (((g,n),R,w,v),right) &&
    orderedGramCheck true (((n,n),subMatrixCode n n Q mid,w,w),dev)

private theorem primrec_cornerPassCode (i : Fin 4) : Primrec₂ (cornerPassCode i) := by
  let X := RectanglePayloadCode × GaussianMatrixCode
  have hbox : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : X => retainedCodeLength x.1) := primrec_retainedCodeLength.comp Primrec.fst
  have hw := primrec_oneWeights.comp hn
  have hv : Primrec (fun x : X => etaRectangleInverseWeights x.1) :=
    primrec_etaRectangleInverseWeights.comp Primrec.fst
  have hg := Primrec.list_length.comp hv
  have htrial := primrec_etaRectangleTrialAtCode.comp (Primrec.fst : Primrec (Prod.fst : X → _))
    ((primrec_cornerPointCode i).comp hbox)
  have hR := Primrec.fst.comp htrial
  have hL := Primrec.fst.comp (Primrec.snd.comp htrial)
  have hQ := Primrec.snd.comp (Primrec.snd.comp htrial)
  have ht : Primrec (fun x : X => x.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hget {f : X → List GaussianGramPayloadCode} (hf : Primrec f) :
      Primrec (fun x => (f x).getD i.val emptyGramPayload) :=
    (Primrec.list_getD emptyGramPayload).comp hf (Primrec.const i.val)
  have hwl := hget (Primrec.fst.comp (Primrec.fst.comp ht))
  have hwr := hget (Primrec.snd.comp (Primrec.fst.comp ht))
  have hwd := hget (Primrec.snd.comp (Primrec.snd.comp ht))
  have hL' := primrec_conjTransposeMatrixCodeComp hn hg hL
  have hdelta := primrec_subMatrixCodeComp hn hn hQ (Primrec.snd : Primrec (Prod.snd : X → _))
  have hleft := primrec_orderedGramCheck.comp (Primrec.const true)
    (((hg.pair hn).pair (hL'.pair (hw.pair hv))).pair hwl)
  have hright := primrec_orderedGramCheck.comp (Primrec.const true)
    (((hg.pair hn).pair (hR.pair (hw.pair hv))).pair hwr)
  have hdev := primrec_orderedGramCheck.comp (Primrec.const true)
    (((hn.pair hn).pair (hdelta.pair (hw.pair hw))).pair hwd)
  exact (Primrec.and.comp (Primrec.and.comp hleft hright) hdev).to₂

private theorem list_getD_gram_encode {α : Type*} (f : Fin 4 → α) (a : α) (i : Fin 4) :
    (List.ofFn f).getD i a = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_ofFn]

private theorem cornerPassCode_encode (i : Fin 4) (c : EtaSchurRectangleData) :
    cornerPassCode i (orderedEtaRectangleData c) (middleTrialCode (orderedEtaRectangleData c)) =
      (c.leftPass i && c.rightPass i && c.deviationPass i) := by
  let η := (c.corner i).1
  let e := (c.corner i).2
  let g := etaExteriorRowsOrder η c.retained c.exterior
  let s := (Encodable.fintypeEquivFin (α := c.retained)).symm
  let n := Fintype.card c.retained
  let m := (etaOrderedExteriorRows c.retained c.exterior).length
  let A := etaRationalTensor η
  let L := A.leftSchurResidual c.q e c.trial (A.schurExteriorRows c.retained c.exterior)
  let R := A.rightSchurResidual c.q e c.trial (A.schurExteriorRows c.retained c.exterior)
  let v := fun l : A.schurExteriorRows c.retained c.exterior => (c.weight l.val)⁻¹
  let vcode := List.ofFn (fun j => encode (v (g j)))
  let wcode := List.ofFn (fun _ : Fin n => encode (1 : ℚ))
  let Q := c.effectiveAt η e
  let P := c.effectiveAt c.midpoint.1 c.midpoint.2
  simp only [cornerPassCode,middleTrialCode,
    show (orderedEtaRectangleData c).1 = orderedEtaRectangleBox c.box from rfl,
    cornerPointCode_encode,midpointPointCode_encode,etaRectangleTrialAtCode_encode,retainedCodeLength_encode,
    etaRectangleInverseWeights_encode c η,oneWeights_eq]
  change (orderedGramCheck true (((vcode.length,n),conjTransposeMatrixCode n vcode.length
      (encodeGaussianMatrix (L.submatrix s g)),wcode,vcode),
      (List.ofFn (fun j => encodedOrderedGram (c.witness.left j))).getD i.val emptyGramPayload) &&
    orderedGramCheck true (((vcode.length,n),encodeGaussianMatrix (R.submatrix g s),wcode,vcode),
      (List.ofFn (fun j => encodedOrderedGram (c.witness.right j))).getD i.val emptyGramPayload) &&
    orderedGramCheck true (((n,n),subMatrixCode n n (encodeGaussianMatrix (Q.submatrix s s))
      (encodeGaussianMatrix (P.submatrix s s)),wcode,wcode),
      (List.ofFn (fun j => encodedOrderedGram (c.witness.deviation j))).getD i.val emptyGramPayload)) = _
  have hlen : vcode.length = m := List.length_ofFn
  rw [hlen,conjTransposeMatrixCode_encode,subMatrixCode_encode,
    list_getD_gram_encode, list_getD_gram_encode, list_getD_gram_encode]
  have hL : (L.submatrix s g)ᴴ = Lᴴ.submatrix g s := rfl
  have hQ : Q.submatrix s s - P.submatrix s s = (Q-P).submatrix s s := rfl
  rw [hL,hQ,orderedGramCheck_encode true g (c.witness.left i) Lᴴ (fun _ => 1) v,
    orderedGramCheck_encode true g (c.witness.right i) R (fun _ => 1) v,
    orderedGramCheck_encode true s (c.witness.deviation i) (Q-P) (fun _ => 1) (fun _ => 1)]
  rfl

private theorem middlePassCode_encode (c : EtaSchurRectangleData) :
    middlePassCode (orderedEtaRectangleData c) (middleTrialCode (orderedEtaRectangleData c)) = c.midpointPass := by
  simp only [middlePassCode,middleTrialCode,
    show (orderedEtaRectangleData c).1 = orderedEtaRectangleBox c.box from rfl,
    midpointPointCode_encode,etaRectangleTrialAtCode_encode,retainedCodeLength_encode,oneWeights_eq]
  let s := (Encodable.fintypeEquivFin (α := c.retained)).symm
  change orderedGramCheck false (((_,_),encodeGaussianMatrix
    ((c.effectiveAt c.midpoint.1 c.midpoint.2).submatrix s s),_,_),encodedOrderedGram c.witness.midpoint) = _
  exact orderedGramCheck_encode false s c.witness.midpoint (c.effectiveAt c.midpoint.1 c.midpoint.2)
    (fun _ => 1) (fun _ => 1)

private def boundsPassCode (p : RectanglePayloadCode) : Bool :=
  etaRectangleBoundsCode (p.1.1,p.1.2.1,p.2.1,p.2.2.1.1)

private theorem primrec_boundsPassCode : Primrec boundsPassCode := by
  let X := RectanglePayloadCode
  have h₂ : Primrec (fun x : X => x.2) := Primrec.snd
  have hl : Primrec (fun x : X => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp h₂))
  exact primrec_etaRectangleBoundsCode.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair ((Primrec.fst.comp h₂).pair hl)))

private theorem boundsPassCode_encode (c : EtaSchurRectangleData) :
    boundsPassCode (orderedEtaRectangleData c) = decide c.BoundsValid :=
  etaRectangleBoundsCode_encode c

private def floorPassCode (p : RectanglePayloadCode) : Bool :=
  etaExteriorFloorCode (p.2.1.1,p.2.1.2,realPhaseListCode p.1.2.2,
    (rectangleTrialOrders p).1,p.2.2.2.1.1,p.2.2.2.1.2)

private theorem primrec_floorPassCode : Primrec floorPassCode := by
  let X := RectanglePayloadCode
  have hp : Primrec (fun x : X => x.2) := Primrec.snd
  have hfc := Primrec.fst.comp hp
  have hq : Primrec (fun x : X => realPhaseListCode x.1.2.2) :=
    primrec_realPhaseListCode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hNK : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  exact primrec_etaExteriorFloorCode.comp ((Primrec.fst.comp hfc).pair ((Primrec.snd.comp hfc).pair
    (hq.pair ((Primrec.fst.comp primrec_rectangleTrialOrders).pair hNK))))

private theorem floorPassCode_encode (c : EtaSchurRectangleData) :
    floorPassCode (orderedEtaRectangleData c) = c.floorPass := by
  have h := etaDecodedExteriorFloorCode_eq c.floor c.cap c.box.phase c.witness.cubeRadius c.witness.phaseBound
    (encodek c.retained)
  rw [floorPassCode,rectangleTrialOrders_encode]
  change etaExteriorFloorCode (encode c.floor,encode c.cap,
    realPhaseListCode (List.ofFn (fun i => encode (c.box.phase i))),_,c.witness.cubeRadius,
    encode c.witness.phaseBound) = _
  rw [realPhaseListCode_encode]
  simpa only [etaDecodedExteriorFloorCode,decodePencilModes_eq_of_decode (encodek c.retained),
    Option.map_some,Option.some.injEq,EtaSchurRectangleData.floorPass] using h

private abbrev MarginWitnessCode :=
  (List GaussianGramPayloadCode × List GaussianGramPayloadCode) × GaussianGramPayloadCode × List GaussianGramPayloadCode

private def marginOfWitnessCode (w : MarginWitnessCode) : Bool :=
  etaRectangleMarginCode (w.1.1.map Prod.fst,w.1.2.map Prod.fst,w.2.1.1,w.2.2.map Prod.fst)

private theorem primrec_marginOfWitnessCode : Primrec marginOfWitnessCode := by
  let X := MarginWitnessCode
  have hl : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hmid : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hd : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hf : Primrec₂ (fun (_ : X) (c : GaussianGramPayloadCode) => c.1) :=
    (Primrec.fst.comp Primrec.snd).to₂
  exact primrec_etaRectangleMarginCode.comp ((Primrec.list_map hl hf).pair
    ((Primrec.list_map hr hf).pair (hmid.pair (Primrec.list_map hd hf))))

private def marginPassCode (p : RectanglePayloadCode) : Bool := marginOfWitnessCode p.2.2.2.2

private theorem primrec_marginPassCode : Primrec marginPassCode := by
  have ht : Primrec (fun x : RectanglePayloadCode => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact primrec_marginOfWitnessCode.comp ht

private theorem marginPassCode_encode (c : EtaSchurRectangleData) :
    marginPassCode (orderedEtaRectangleData c) = decide c.HasMargin := by
  simpa only [marginPassCode,marginOfWitnessCode,orderedEtaRectangleData,orderedEtaRectangleWitness,List.map_ofFn,
    Function.comp_def,encodedOrderedGram] using etaRectangleMarginCode_encode c

/-- The literal finite rectangle Boolean evaluated on the ordered
payload produced by standard certificate decoding. -/
def etaRectangleCheckCode (p : RectanglePayloadCode) : Bool :=
  let mid := middleTrialCode p
  boundsPassCode p && floorPassCode p && middlePassCode p mid &&
    (cornerPassCode 0 p mid && cornerPassCode 1 p mid && cornerPassCode 2 p mid && cornerPassCode 3 p mid) &&
    marginPassCode p

theorem primrec_etaRectangleCheckCode : Primrec etaRectangleCheckCode := by
  have hm := primrec_middlePassCode.comp Primrec.id primrec_middleTrialCode
  have h (i : Fin 4) := (primrec_cornerPassCode i).comp Primrec.id primrec_middleTrialCode
  have hc := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (h 0) (h 1)) (h 2)) (h 3)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp primrec_boundsPassCode primrec_floorPassCode) hm) hc) primrec_marginPassCode

/-- Exact match with the public rectangle checker, with the original
bounded-chart and strict-margin tests and all thirteen Gram witnesses. -/
theorem etaRectangleCheckCode_encode (c : EtaSchurRectangleData) :
    etaRectangleCheckCode (orderedEtaRectangleData c) = c.check := by
  apply Bool.eq_iff_iff.mpr
  have hc : (∀ i : Fin 4, c.leftPass i = true ∧ c.rightPass i = true ∧ c.deviationPass i = true) ↔
      ((c.leftPass 0 = true ∧ c.rightPass 0 = true ∧ c.deviationPass 0 = true) ∧
        (c.leftPass 1 = true ∧ c.rightPass 1 = true ∧ c.deviationPass 1 = true) ∧
        (c.leftPass 2 = true ∧ c.rightPass 2 = true ∧ c.deviationPass 2 = true) ∧
        (c.leftPass 3 = true ∧ c.rightPass 3 = true ∧ c.deviationPass 3 = true)) := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
    · rintro ⟨h₀,h₁,h₂,h₃⟩ i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
  simp only [etaRectangleCheckCode,boundsPassCode_encode,floorPassCode_encode,middlePassCode_encode,
    cornerPassCode_encode,marginPassCode_encode,EtaSchurRectangleData.check,Bool.and_eq_true,
    decide_eq_true_eq,hc,and_assoc]

def etaDecodedRectangleCheckCode (c : ℕ) : Option Bool :=
  (decodeEtaRectangleDataPayload c).map etaRectangleCheckCode

theorem primrec_etaDecodedRectangleCheckCode : Primrec etaDecodedRectangleCheckCode :=
  (Primrec.option_map₁ primrec_etaRectangleCheckCode).comp primrec_decodeEtaRectangleDataPayload

theorem etaDecodedRectangleCheckCode_eq (c : ℕ) :
    etaDecodedRectangleCheckCode c = (decode (α := EtaSchurRectangleData) c).map EtaSchurRectangleData.check := by
  rw [etaDecodedRectangleCheckCode,decodeEtaRectangleDataPayload_eq_decode,Option.map_map]
  simp only [Function.comp_def,etaRectangleCheckCode_encode]

end PeriodicAcoustic.Inertia.R159
