import PeriodicAcoustic.UniformApproximationAffineChecker
import PeriodicAcoustic.EtaTrialPencilDecoder

/-! Assemble the real-phase Schur point check for an arbitrary encoded
rational Fourier tensor, including its exterior mode order and weights. -/

open Encodable
open scoped Matrix

namespace PeriodicAcoustic.UniformAffineChecker

open Inertia.R159 GaussianRat RationalTrigTensor

/-- All nine tables of a typed tensor encoding carry the same Fourier
support, so the first table supplies its reachable mode shifts. -/
def tensorSupportCode (T : TensorCoefficientPayload) : List ModeCode :=
  (T.getD 0 (encodeCode 0,[])).2.map Prod.fst

theorem primrec_tensorSupportCode : Primrec tensorSupportCode := by
  have ht := (Primrec.list_getD (encodeCode 0,[])).comp
    (Primrec.id : Primrec (id : TensorCoefficientPayload → _)) (Primrec.const 0)
  exact Primrec.list_map (Primrec.snd.comp ht) (Primrec.fst.comp₂ Primrec₂.right)

theorem tensorSupportCode_encode (A : RationalTrigTensor) :
    tensorSupportCode (encodeTensorCoefficients A) = (canonicalFourierSupport A.frequencies).map encodeMode := by
  have ht : (encodeTensorCoefficients A).getD 0 (encodeCode 0,[]) = encodeCoefficientTable A 0 0 := by
    simp only [encodeTensorCoefficients,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    rfl
  simp only [tensorSupportCode,ht,encodeCoefficientTable,List.map_map,Function.comp_def]

private def canonicalModeLabels (S : Finset Index) : List Index :=
  List.ofFn (fun i => ((Encodable.fintypeEquivFin (α := S)).symm i).val)

private theorem canonicalModeLabels_toFinset (S : Finset Index) : (canonicalModeLabels S).toFinset = S := by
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
    trialModeCodes (orderedTrialLabels S) = (canonicalModeLabels S).map encodeMode := by
  simp [trialModeCodes_orderedLabels,canonicalModeLabels,encodeModes,Function.comp_def]

private theorem encodeMode_surjective : Function.Surjective encodeMode := by
  rintro ⟨a,b,c⟩
  refine ⟨![Denumerable.ofNat ℤ a,Denumerable.ofNat ℤ b,Denumerable.ofNat ℤ c],?_⟩
  change (encode (Denumerable.ofNat ℤ a),encode (Denumerable.ofNat ℤ b),encode (Denumerable.ofNat ℤ c)) = (a,b,c)
  rw [Denumerable.encode_ofNat,Denumerable.encode_ofNat,Denumerable.encode_ofNat]

/-- The ordered exterior mode list computed from a typed tensor and the
canonical retained and trial sets. -/
noncomputable def orderedExteriorRows (A : RationalTrigTensor) (S F : Finset Index) : List ModeCode :=
  exteriorRowsCode (tensorSupportCode (encodeTensorCoefficients A),
    trialModeCodes (orderedTrialLabels S),trialModeCodes (orderedTrialLabels F))

theorem orderedExteriorRows_mem_iff (A : RationalTrigTensor) (S F : Finset Index) (c : ModeCode) :
    c ∈ orderedExteriorRows A S F ↔ ∃ n ∈ A.schurExteriorRows S F, encodeMode n = c := by
  obtain ⟨n,rfl⟩ := encodeMode_surjective c
  simp only [orderedExteriorRows,tensorSupportCode_encode,trialModeCodes_eq_map,mem_exteriorRowsCode_encode,
    canonicalModeLabels_toFinset,encodeMode_injective.eq_iff,exists_eq_right]

private theorem exists_exteriorRowOrder (A : RationalTrigTensor) (S F : Finset Index) :
    ∃ e : Fin (orderedExteriorRows A S F).length ≃ A.schurExteriorRows S F,
      ∀ i, encodeMode (e i).val = (orderedExteriorRows A S F)[i.val] := by
  let L := orderedExteriorRows A S F
  let G := A.schurExteriorRows S F
  have hn : L.Nodup := exteriorRowsCode_nodup _
  have hr (i : Fin L.length) : ∃ n ∈ G, encodeMode n = L[i.val] :=
    (orderedExteriorRows_mem_iff A S F _).mp (List.getElem_mem i.isLt)
  choose n hnG hcode using hr
  let f : Fin L.length → G := fun i => ⟨n i,hnG i⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply (hn.get_inj_iff (i := i) (j := j)).mp
    change L[i.val] = L[j.val]
    exact (hcode i).symm.trans ((congrArg (fun g : G => encodeMode g.val) h).trans (hcode j))
  have hsurj : Function.Surjective f := by
    intro m
    have hm : encodeMode m.val ∈ L := (orderedExteriorRows_mem_iff A S F _).mpr ⟨m.val,m.property,rfl⟩
    obtain ⟨i,hi,hm⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i,hi⟩,Subtype.ext (encodeMode_injective ((hcode ⟨i,hi⟩).trans hm))⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hcode⟩

/-- Index the actual finite residual space in the order emitted by the
generic exterior-row code. -/
noncomputable def exteriorRowOrder (A : RationalTrigTensor) (S F : Finset Index) :
    Fin (orderedExteriorRows A S F).length ≃ A.schurExteriorRows S F :=
  (exists_exteriorRowOrder A S F).choose

theorem orderedExteriorRows_encodeModes (A : RationalTrigTensor) (S F : Finset Index) :
    orderedExteriorRows A S F = encodeModes (fun i => (exteriorRowOrder A S F i).val) := by
  apply List.ext_getElem (by simp [encodeModes])
  intro i hi hj
  have h := (exists_exteriorRowOrder A S F).choose_spec ⟨i,hi⟩
  simpa only [encodeModes,List.getElem_ofFn,exteriorRowOrder] using h.symm

abbrev RealPhasePayload := ℕ × ℕ × ℕ

def encodeRealPhasePayload (k : Fin 3 → ℚ) : RealPhasePayload := (encode (k 0),encode (k 1),encode (k 2))

def realPhaseAsGaussianCode (k : RealPhasePayload) : PhaseCode :=
  ((k.1,encode (0 : ℚ)),(k.2.1,encode (0 : ℚ)),(k.2.2,encode (0 : ℚ)))

theorem primrec_realPhaseAsGaussianCode : Primrec realPhaseAsGaussianCode := by
  let z : ℕ := encode (0 : ℚ)
  exact (Primrec.fst.pair (Primrec.const z)).pair
    (((Primrec.fst.comp Primrec.snd).pair (Primrec.const z)).pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.const z)))

theorem realPhaseAsGaussianCode_encode (k : Fin 3 → ℚ) :
    realPhaseAsGaussianCode (encodeRealPhasePayload k) = encodePhase (fun j => QuadraticAlgebra.C (k j)) := rfl

/-- Reciprocal rational sharp weights in the computed residual row order. -/
def realExteriorInverseWeights (x : (ℕ × ℕ × RealPhasePayload) × List ModeCode) : List ℕ :=
  x.2.map fun n => etaExteriorInverseWeightCode (x.1.1,x.1.2.1,realPhaseAsGaussianCode x.1.2.2,n)

theorem primrec_realExteriorInverseWeights : Primrec realExteriorInverseWeights := by
  let X := (ℕ × ℕ × RealPhasePayload) × List ModeCode
  let Y := X × ModeCode
  have h : Primrec (fun y : Y => y.1.1) := Primrec.fst.comp Primrec.fst
  have ha := Primrec.fst.comp h
  have hc := Primrec.fst.comp (Primrec.snd.comp h)
  have hk := primrec_realPhaseAsGaussianCode.comp (Primrec.snd.comp (Primrec.snd.comp h))
  exact Primrec.list_map Primrec.snd
    (primrec_etaExteriorInverseWeightCode.comp (ha.pair (hc.pair (hk.pair Primrec.snd)))).to₂

theorem realExteriorInverseWeights_encode (a cap : ℚ) (k : Fin 3 → ℚ) {n : ℕ} (row : Fin n → Index) :
    realExteriorInverseWeights ((encode a,encode cap,encodeRealPhasePayload k),encodeModes row) =
      List.ofFn (fun i => encode (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) (row i))⁻¹) := by
  simp only [realExteriorInverseWeights,realPhaseAsGaussianCode_encode,encodeModes,List.map_ofFn]
  congr 1
  funext i
  exact etaExteriorInverseWeightCode_encode a cap k (row i)

/-- The real-phase floor guard takes the retained labels from any decoded
trial and does not depend on the coefficient table. -/
def realExteriorFloorCode (x : (ℕ × ℕ × RealPhasePayload) × List ModeCode × ℕ × ℕ) : Bool :=
  etaExteriorFloorCode (x.1.1,x.1.2.1,realPhaseAsGaussianCode x.1.2.2,x.2.1,x.2.2.1,x.2.2.2)

theorem primrec_realExteriorFloorCode : Primrec realExteriorFloorCode := by
  let X := (ℕ × ℕ × RealPhasePayload) × List ModeCode × ℕ × ℕ
  have h : Primrec (fun x : X => x.1) := Primrec.fst
  have ha := Primrec.fst.comp h
  have hc := Primrec.fst.comp (Primrec.snd.comp h)
  have hk := primrec_realPhaseAsGaussianCode.comp (Primrec.snd.comp (Primrec.snd.comp h))
  exact primrec_etaExteriorFloorCode.comp (ha.pair (hc.pair (hk.pair Primrec.snd)))

theorem realExteriorFloorCode_encode (a cap : ℚ) (k : Fin 3 → ℚ) (S : Finset Index) (N : ℕ) (K : ℚ) :
    realExteriorFloorCode ((encode a,encode cap,encodeRealPhasePayload k),
      trialModeCodes (orderedTrialLabels S),N,encode K) = rationalExteriorFloorPasses a 0 cap k (fun _ => 0) S N K := by
  rw [realExteriorFloorCode,realPhaseAsGaussianCode_encode,trialModeCodes_eq_map,etaExteriorFloorCode_encode,
    canonicalModeLabels_toFinset]

abbrev RealPointCheckInput := (TensorCoefficientPayload × RealPhasePayload × ℕ) × (ℕ × ℕ) × PointStencilPayload

/-- The retained and trial columns use the standard dependent encoder
order. Exterior rows use the support-derived order of the actual tensor. -/
def realPointOrdersCode (x : RealPointCheckInput) : List ModeCode × List ModeCode × List ModeCode :=
  let S := trialModeCodes x.2.2.1.1.1
  let F := trialModeCodes x.2.2.1.1.2
  (S,F,exteriorRowsCode (tensorSupportCode x.1.1,S,F))

theorem primrec_realPointOrdersCode : Primrec realPointOrdersCode := by
  let X := RealPointCheckInput
  have h : Primrec (fun x : X => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hS := primrec_trialModeCodes.comp (Primrec.fst.comp h)
  have hF := primrec_trialModeCodes.comp (Primrec.snd.comp h)
  have hP : Primrec (fun x : X => tensorSupportCode x.1.1) :=
    primrec_tensorSupportCode.comp (Primrec.fst.comp Primrec.fst)
  exact hS.pair (hF.pair (primrec_exteriorRowsCode.comp (hP.pair (hS.pair hF))))

def orderedPointStencilPayload {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) : PointStencilPayload :=
  (((orderedTrialLabels S,orderedTrialLabels F),encodedOrderedTrial X),
    (c.cubeRadius,encode c.phaseBound),[encodedOrderedGram c.right,encodedOrderedGram c.left,encodedOrderedGram c.effective])

theorem decodePointStencil_eq_orderedPayload {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    decodePointStencil (encodePointStencil X c) = some (orderedPointStencilPayload X c) := by
  rw [decodePointStencil_encode]
  rfl

noncomputable def encodeRealPointCheckInput (A : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) : RealPointCheckInput :=
  ((encodeTensorCoefficients A,encodeRealPhasePayload k,encode e),(encode a,encode cap),orderedPointStencilPayload X c)

theorem realPointOrdersCode_encode (A : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    realPointOrdersCode (encodeRealPointCheckInput A a cap e k X c) =
      (encodeModes (fun i => ((fintypeEquivFin (α := S)).symm i).val),
        encodeModes (fun i => ((fintypeEquivFin (α := F)).symm i).val),orderedExteriorRows A S F) := by
  change (trialModeCodes (orderedTrialLabels S),trialModeCodes (orderedTrialLabels F),orderedExteriorRows A S F) = _
  rw [trialModeCodes_orderedLabels,trialModeCodes_orderedLabels]

def realPointTrialBlocksCode (x : RealPointCheckInput) : PointTrialBlocks :=
  trialBlocksCode ((x.1.1,realPhaseAsGaussianCode x.1.2.1,x.1.2.2),realPointOrdersCode x,x.2.2.1.2)

theorem primrec_realPointTrialBlocksCode : Primrec realPointTrialBlocksCode := by
  let X := RealPointCheckInput
  have h : Primrec (fun x : X => x.1) := Primrec.fst
  have hA := Primrec.fst.comp h
  have hk := primrec_realPhaseAsGaussianCode.comp (Primrec.fst.comp (Primrec.snd.comp h))
  have he := Primrec.snd.comp (Primrec.snd.comp h)
  have ht : Primrec (fun x : X => x.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact primrec_trialBlocksCode.comp ((hA.pair (hk.pair he)).pair (primrec_realPointOrdersCode.pair ht))

set_option maxHeartbeats 1100000 in
theorem realPointTrialBlocksCode_encode (A : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    let q : Fin 3 → GaussianRat := fun j => QuadraticAlgebra.C (k j)
    let s := (fintypeEquivFin (α := S)).symm
    let g := exteriorRowOrder A S F
    realPointTrialBlocksCode (encodeRealPointCheckInput A a cap e k X c) =
      (encodeGaussianMatrix ((A.rightSchurResidual q e X (A.schurExteriorRows S F)).submatrix g s),
        encodeGaussianMatrix ((A.leftSchurResidual q e X (A.schurExteriorRows S F)).submatrix s g),
        encodeGaussianMatrix ((A.trialSchurMatrix q e X).submatrix s s)) := by
  simp only [realPointTrialBlocksCode,realPointOrdersCode_encode]
  conv_lhs => rw [orderedExteriorRows_encodeModes]
  change trialBlocksCode ((encodeTensorCoefficients A,realPhaseAsGaussianCode (encodeRealPhasePayload k),encode e),
    _,encodedOrderedTrial X) = _
  rw [realPhaseAsGaussianCode_encode]
  exact trialBlocksCode_encode A _ e X (fintypeEquivFin (α := S)).symm (fintypeEquivFin (α := F)).symm
    (exteriorRowOrder A S F)

def realPointReciprocalWeightsCode (x : RealPointCheckInput) : List ℕ :=
  realExteriorInverseWeights ((x.2.1.1,x.2.1.2,x.1.2.1),(realPointOrdersCode x).2.2)

theorem primrec_realPointReciprocalWeightsCode : Primrec realPointReciprocalWeightsCode := by
  let X := RealPointCheckInput
  have hoc := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : X → _))
  have hk := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : X → _)))
  exact primrec_realExteriorInverseWeights.comp
    (((Primrec.fst.comp hoc).pair ((Primrec.snd.comp hoc).pair hk)).pair
      (Primrec.snd.comp (Primrec.snd.comp primrec_realPointOrdersCode)))

theorem realPointReciprocalWeightsCode_encode (A : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    realPointReciprocalWeightsCode (encodeRealPointCheckInput A a cap e k X c) = List.ofFn (fun i =>
      encode (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) (exteriorRowOrder A S F i).val)⁻¹) := by
  simp only [realPointReciprocalWeightsCode,realPointOrdersCode_encode]
  conv_lhs => rw [orderedExteriorRows_encodeModes]
  exact realExteriorInverseWeights_encode a cap k _

private def pointBasicMarginCode (x : ℕ × ℕ × List GaussianGramPayloadCode) : Bool :=
  let zero := (encode (0 : ℚ),[],[],[])
  let r := (x.2.2.getD 0 zero).1
  let l := (x.2.2.getD 1 zero).1
  let m := (x.2.2.getD 2 zero).1
  ratLeCode x.1 x.2.1 && ratLtCode (ratMulCode l r) m

private theorem primrec_pointBasicMarginCode : Primrec pointBasicMarginCode := by
  let X := ℕ × ℕ × List GaussianGramPayloadCode
  have hh : Primrec (fun x : X => ratLeCode x.1 x.2.1) :=
    primrec_ratLeCode.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hb (i : ℕ) : Primrec (fun x : X => (x.2.2.getD i (encode (0 : ℚ),[],[],[])).1) :=
    Primrec.fst.comp ((Primrec.list_getD _).comp (Primrec.snd.comp Primrec.snd) (Primrec.const i))
  exact Primrec.and.comp hh (primrec_ratLtCode.comp (primrec_ratMulCode.comp (hb 1) (hb 0)) (hb 2))

private theorem pointBasicMarginCode_encode (e cap : ℚ) {S : Finset Index} (c : SchurPointWitness S) :
    pointBasicMarginCode (encode e,encode cap,[encodedOrderedGram c.right,encodedOrderedGram c.left,encodedOrderedGram c.effective]) =
      decide (e ≤ cap ∧ c.left.bound*c.right.bound < c.effective.bound) := by
  change (ratLeCode (encode e) (encode cap) &&
    ratLtCode (ratMulCode (encode c.left.bound) (encode c.right.bound)) (encode c.effective.bound)) = _
  apply Bool.eq_iff_iff.mpr
  simp only [ratLeCode_encode,ratLtCode_encode,ratMulCode_encode,Bool.and_eq_true,decide_eq_true_eq]

/-- Complete finite point check for real rational phases and arbitrary
rational trigonometric tensors. The point witness verifies three Gram
inequalities, the finite exterior floor and the strict residual margin. -/
def realPointSchurCheckCode (x : RealPointCheckInput) : Bool :=
  let S := (realPointOrdersCode x).1
  let q := x.1.2.1
  let (a,cap) := x.2.1
  let (N,K) := x.2.2.2.1
  let grams := x.2.2.2.2
  let v := realPointReciprocalWeightsCode x
  realExteriorFloorCode ((a,cap,q),S,N,K) &&
    (pointBasicMarginCode (x.1.2.2,cap,grams) &&
      pointGramChecksCode ((S.length,v),realPointTrialBlocksCode x,grams))

set_option maxHeartbeats 1200000 in
theorem primrec_realPointSchurCheckCode : Primrec realPointSchurCheckCode := by
  let X := RealPointCheckInput
  have hS := Primrec.fst.comp primrec_realPointOrdersCode
  have hs := Primrec.list_length.comp hS
  have hp : Primrec (fun x : X => x.2) := Primrec.snd
  have ha := Primrec.fst.comp (Primrec.fst.comp hp)
  have hc := Primrec.snd.comp (Primrec.fst.comp hp)
  have hq : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hG := Primrec.snd.comp (Primrec.snd.comp hp)
  have hNK := Primrec.fst.comp hG
  have hgrams := Primrec.snd.comp hG
  have hfloor := primrec_realExteriorFloorCode.comp ((ha.pair (hc.pair hq)).pair (hS.pair hNK))
  have hmargin := primrec_pointBasicMarginCode.comp (he.pair (hc.pair hgrams))
  have hGram := primrec_pointGramChecksCode.comp ((hs.pair primrec_realPointReciprocalWeightsCode).pair
    (primrec_realPointTrialBlocksCode.pair hgrams))
  exact Primrec.and.comp hfloor (Primrec.and.comp hmargin hGram)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4000 in
theorem realPointSchurCheckCode_encode (A : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    realPointSchurCheckCode (encodeRealPointCheckInput A a cap e k X c) =
      A.schurPointPasses (fun j => QuadraticAlgebra.C (k j)) a 0 cap e X c := by
  let q : Fin 3 → GaussianRat := fun j => QuadraticAlgebra.C (k j)
  let G := A.schurExteriorRows S F
  let w (n : G) := (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n.val)⁻¹
  have hS : (realPointOrdersCode (encodeRealPointCheckInput A a cap e k X c)).1 =
      trialModeCodes (orderedTrialLabels S) := rfl
  have hs : (realPointOrdersCode (encodeRealPointCheckInput A a cap e k X c)).1.length = Fintype.card S := by
    rw [hS,trialModeCodes_orderedLabels]
    simp [encodeModes]
  have hFloor := realExteriorFloorCode_encode a cap k S c.cubeRadius c.phaseBound
  let g := exteriorRowOrder A S F
  let s := (fintypeEquivFin (α := S)).symm
  let blocks := (encodeGaussianMatrix ((A.rightSchurResidual q e X G).submatrix g s),
    encodeGaussianMatrix ((A.leftSchurResidual q e X G).submatrix s g),
    encodeGaussianMatrix ((A.trialSchurMatrix q e X).submatrix s s))
  let grams := [encodedOrderedGram c.right,encodedOrderedGram c.left,encodedOrderedGram c.effective]
  have hGram : pointGramChecksCode ((Fintype.card S,List.ofFn (fun i => encode (w (g i)))),blocks,grams) =
      (c.right.passesUpper (A.rightSchurResidual q e X G) (fun _ => 1) w &&
        (c.left.passesUpper (A.leftSchurResidual q e X G)ᴴ (fun _ => 1) w &&
          c.effective.passesLower (A.trialSchurMatrix q e X) (fun _ => 1) (fun _ => 1))) :=
    pointGramChecksCode_encode g (A.rightSchurResidual q e X G) (A.leftSchurResidual q e X G)
      (A.trialSchurMatrix q e X) w c
  simp only [realPointSchurCheckCode,realPointReciprocalWeightsCode_encode,realPointTrialBlocksCode_encode]
  rw [hs,hS]
  change (realExteriorFloorCode ((encode a,encode cap,encodeRealPhasePayload k),
      trialModeCodes (orderedTrialLabels S),c.cubeRadius,encode c.phaseBound) &&
    (pointBasicMarginCode (encode e,encode cap,grams) &&
      pointGramChecksCode ((Fintype.card S,List.ofFn (fun i => encode (w (g i)))),blocks,grams))) = _
  rw [hFloor,pointBasicMarginCode_encode,hGram]
  simp only [schurPointPasses,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,q,G,w]

/-- Apply the point checker to a raw dependent stencil, rejecting failures
of the canonical retained, trial, guard or Gram decoding. -/
def decodedRealPointSchurCheck (x : (TensorCoefficientPayload × RealPhasePayload × ℕ) × (ℕ × ℕ) × PointStencilInput) :
    Option Bool := (decodePointStencil x.2.2).map (fun p => realPointSchurCheckCode (x.1,x.2.1,p))

theorem primrec_decodedRealPointSchurCheck : Primrec decodedRealPointSchurCheck := by
  let X := (TensorCoefficientPayload × RealPhasePayload × ℕ) × (ℕ × ℕ) × PointStencilInput
  let Y := X × PointStencilPayload
  have hp : Primrec (fun x : X => decodePointStencil x.2.2) :=
    primrec_decodePointStencil.comp (Primrec.snd.comp Primrec.snd)
  have hspec : Primrec (fun y : Y => y.1.1) := Primrec.fst.comp Primrec.fst
  have hg : Primrec (fun y : Y => y.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.option_map hp (primrec_realPointSchurCheckCode.comp (hspec.pair (hg.pair Primrec.snd))).to₂

theorem decodedRealPointSchurCheck_encode (A : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    decodedRealPointSchurCheck ((encodeTensorCoefficients A,encodeRealPhasePayload k,encode e),
      (encode a,encode cap),encodePointStencil X c) =
      some (A.schurPointPasses (fun j => QuadraticAlgebra.C (k j)) a 0 cap e X c) := by
  simp only [decodedRealPointSchurCheck,decodePointStencil_eq_orderedPayload,Option.map_some]
  exact congrArg some (realPointSchurCheckCode_encode A a cap e k X c)

end PeriodicAcoustic.UniformAffineChecker
