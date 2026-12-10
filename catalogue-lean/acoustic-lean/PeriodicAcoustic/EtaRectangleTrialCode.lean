import PeriodicAcoustic.EtaExteriorRowsOrder
import PeriodicAcoustic.EtaRectanglePayloadCode

/-! Apply the exact trial and weight operations to the decoded rectangle
payload. The retained and trial orders are canonical, and the reachable
residual rows have the deterministic computed order. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable GaussianRat RationalTrigTensor

def realPhaseListCode (q : List ℕ) : PhaseCode :=
  let a := fun i => (q.getD i (encode (0 : ℚ)),encode (0 : ℚ))
  (a 0,a 1,a 2)

theorem primrec_realPhaseListCode : Primrec realPhaseListCode := by
  have h (i : ℕ) : Primrec (fun x : List ℕ => (x.getD i (encode (0 : ℚ)),encode (0 : ℚ))) :=
    ((Primrec.list_getD _).comp Primrec.id (Primrec.const i)).pair (Primrec.const _)
  exact (h 0).pair ((h 1).pair (h 2))

theorem realPhaseListCode_encode (q : Fin 3 → ℚ) :
    realPhaseListCode (List.ofFn (fun i => encode (q i))) = encodePhase (fun i => QuadraticAlgebra.C (q i)) := by
  have h (i : Fin 3) : (List.ofFn (fun j => encode (q j))).getD i (encode (0 : ℚ)) = encode (q i) := by
    have hi : i.val < (List.ofFn (fun j => encode (q j))).length := by simp
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_ofFn]
  have h₀ : (List.ofFn (fun j => encode (q j))).getD 0 (encode (0 : ℚ)) = encode (q 0) := h 0
  have h₁ : (List.ofFn (fun j => encode (q j))).getD 1 (encode (0 : ℚ)) = encode (q 1) := h 1
  have h₂ : (List.ofFn (fun j => encode (q j))).getD 2 (encode (0 : ℚ)) = encode (q 2) := h 2
  simp only [realPhaseListCode,encodePhase,encodeCode,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,h₀,h₁,h₂]

def rectangleTrialOrders (p : RectanglePayloadCode) : List ModeCode × List ModeCode × List ModeCode :=
  let S := trialModeCodes p.2.2.1.1.1
  let F := trialModeCodes p.2.2.1.1.2
  (S,F,etaExteriorRowsCode S F)

theorem primrec_rectangleTrialOrders : Primrec rectangleTrialOrders := by
  let X := RectanglePayloadCode
  have hl : Primrec (fun x : X => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hS := primrec_trialModeCodes.comp (Primrec.fst.comp hl)
  have hF := primrec_trialModeCodes.comp (Primrec.snd.comp hl)
  exact hS.pair (hF.pair (primrec_etaExteriorRowsCode.comp hS hF))

theorem rectangleTrialOrders_encode (c : EtaSchurRectangleData) :
    rectangleTrialOrders (orderedEtaRectangleData c) =
      (encodeModes (fun i => ((Encodable.fintypeEquivFin (α := c.retained)).symm i).val),
        encodeModes (fun i => ((Encodable.fintypeEquivFin (α := c.exterior)).symm i).val),
        etaOrderedExteriorRows c.retained c.exterior) := by
  change (trialModeCodes (orderedTrialLabels c.retained),trialModeCodes (orderedTrialLabels c.exterior),
    etaOrderedExteriorRows c.retained c.exterior) = _
  rw [trialModeCodes_orderedLabels,trialModeCodes_orderedLabels]

def etaRectangleTrialAtCode (p : RectanglePayloadCode) (point : ℕ × ℕ) :
    GaussianMatrixCode × GaussianMatrixCode × GaussianMatrixCode :=
  etaTrialBlocksCode ((point.1,realPhaseListCode p.1.2.2,point.2),rectangleTrialOrders p,p.2.2.1.2)

theorem primrec_etaRectangleTrialAtCode : Primrec₂ etaRectangleTrialAtCode := by
  let X := RectanglePayloadCode × (ℕ × ℕ)
  have hbox : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hq := primrec_realPhaseListCode.comp (Primrec.snd.comp (Primrec.snd.comp hbox))
  have hη : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hx : Primrec (fun x : X => x.1.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact (primrec_etaTrialBlocksCode.comp ((hη.pair (hq.pair he)).pair
    ((primrec_rectangleTrialOrders.comp Primrec.fst).pair hx))).to₂

theorem etaRectangleTrialAtCode_encode (c : EtaSchurRectangleData) (η e : ℚ) :
    let s := (Encodable.fintypeEquivFin (α := c.retained)).symm
    let g := etaExteriorRowsOrder η c.retained c.exterior
    etaRectangleTrialAtCode (orderedEtaRectangleData c) (encode η,encode e) =
      (encodeGaussianMatrix (((etaRationalTensor η).rightSchurResidual c.q e c.trial _).submatrix g s),
        encodeGaussianMatrix (((etaRationalTensor η).leftSchurResidual c.q e c.trial _).submatrix s g),
        encodeGaussianMatrix ((c.effectiveAt η e).submatrix s s)) := by
  dsimp only
  rw [etaRectangleTrialAtCode,rectangleTrialOrders_encode]
  conv_lhs => rw [etaOrderedExteriorRows_encodeModes η]
  change etaTrialBlocksCode ((encode η,realPhaseListCode (List.ofFn (fun i => encode (c.box.phase i))),encode e),
    _,encodedOrderedTrial c.trial) = _
  rw [realPhaseListCode_encode]
  exact etaTrialBlocksCode_encode η c.q e c.trial
    (Encodable.fintypeEquivFin (α := c.retained)).symm (Encodable.fintypeEquivFin (α := c.exterior)).symm
    (etaExteriorRowsOrder η c.retained c.exterior)

def etaRectangleInverseWeights (p : RectanglePayloadCode) : List ℕ :=
  (rectangleTrialOrders p).2.2.map (fun n => etaExteriorInverseWeightCode
    (p.2.1.1,p.2.1.2,realPhaseListCode p.1.2.2,n))

theorem primrec_etaRectangleInverseWeights : Primrec etaRectangleInverseWeights := by
  let X := RectanglePayloadCode
  have hG : Primrec (fun x : X => (rectangleTrialOrders x).2.2) :=
    Primrec.snd.comp (Primrec.snd.comp primrec_rectangleTrialOrders)
  have htail : Primrec (fun x : X × ModeCode => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : X × ModeCode => realPhaseListCode x.1.1.2.2) :=
    primrec_realPhaseListCode.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.list_map hG (primrec_etaExteriorInverseWeightCode.comp ((Primrec.fst.comp htail).pair
    ((Primrec.snd.comp htail).pair (hq.pair Primrec.snd)))).to₂

theorem etaRectangleInverseWeights_encode (c : EtaSchurRectangleData) (η : ℚ) :
    etaRectangleInverseWeights (orderedEtaRectangleData c) = List.ofFn (fun i =>
      encode (c.weight (etaExteriorRowsOrder η c.retained c.exterior i).val)⁻¹) := by
  rw [etaRectangleInverseWeights,rectangleTrialOrders_encode]
  conv_lhs => rw [etaOrderedExteriorRows_encodeModes η]
  change (encodeModes _).map (fun n => etaExteriorInverseWeightCode
    (encode c.floor,encode c.cap,realPhaseListCode (List.ofFn (fun i => encode (c.box.phase i))),n)) = _
  simp only [realPhaseListCode_encode,encodeModes,List.map_ofFn,EtaSchurRectangleData.weight]
  congr 1
  funext i
  exact etaExteriorInverseWeightCode_encode c.floor c.cap c.box.phase
    (etaExteriorRowsOrder η c.retained c.exterior i).val

end PeriodicAcoustic.Inertia.R159
