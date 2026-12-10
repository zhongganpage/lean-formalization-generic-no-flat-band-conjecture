import PeriodicAcoustic.UniformApproximationJointCompleteness
import PeriodicAcoustic.ResolventIncrementGenericity
import PeriodicAcoustic.RationalIntervalCoverCode

/-! Enumerate joint affine rectangle certificates from supplied computable
reference and error names. Invalid scalar or stencil codes reject. -/

open Encodable MeasureTheory UnitAddTorus Set
open scoped Topology

namespace PeriodicAcoustic.UniformAffineChecker

open Inertia.R159 RationalTrigTensor

attribute [local instance] circleHaarMeasureSpace

/-- Executable names for the rational reference and its three certified
approximation quantities. The second input to the reference name is the
canonical code of the rational reference amplitude. -/
structure AffineExecutableName {A C : Field} (name : AffineReferenceName A C) where
  referenceCode : ℕ × ℕ → TensorCoefficientPayload
  errorsCode : ℕ → ℕ × ℕ × ℕ
  referenceCode_computable : Computable referenceCode
  errorsCode_computable : Computable errorsCode
  referenceCode_correct : ∀ n t, referenceCode (n,encode t) = encodeTensorCoefficients (name.reference n t)
  errorsCode_correct : ∀ n,
    errorsCode n = (encode (name.errorA n),encode (name.errorC n),encode (name.directionBound n))

/-- The wire stores the approximation index, rational scalars in fixed
order, the grid index, and the raw dependent stencil. -/
abbrev NamedAffineWire := ℕ × List ℕ × ℕ × PointStencilInput

private def scalarWord (L : List ℕ) (i : ℕ) : ℕ := L.getD i (encode (0 : ℚ))

private def rationalWord (L : List ℕ) (i : ℕ) : ℚ :=
  (decode (α := ℚ) (scalarWord L i)).getD 0

private def rectangleSpecFromWords (L : List ℕ) (mesh : ℕ) : AffineRectangleSpec :=
  ⟨rationalWord L 0,rationalWord L 1,rationalWord L 2,rationalWord L 3,rationalWord L 4,rationalWord L 5,
    (fun i => rationalWord L (6+i.val)),rationalWord L 9,rationalWord L 10,rationalWord L 11,
    rationalWord L 12,rationalWord L 13,rationalWord L 14,mesh⟩

private def encodeRectangleWords (b : AffineRectangleSpec) : List ℕ :=
  [encode b.paramLo,encode b.paramHi,encode b.referenceParam,encode b.energyLo,encode b.energyHi,
    encode b.referenceEnergy,encode (b.phase 0),encode (b.phase 1),encode (b.phase 2),encode b.floor,
    encode b.cap,encode b.chartFloor,encode b.chartNorm,encode b.leftNorm,encode b.rightNorm]

private theorem rectangleSpecFromWords_encode (b : AffineRectangleSpec) :
    rectangleSpecFromWords (encodeRectangleWords b) b.ellipticMesh = b := by
  cases b with
  | mk l u t m n e q a H μ d L R g =>
    have hq : (fun i : Fin 3 => rationalWord (encodeRectangleWords ⟨l,u,t,m,n,e,q,a,H,μ,d,L,R,g⟩) (6+i.val)) =
        q := by
      funext i
      fin_cases i <;> simp [rationalWord,scalarWord,encodeRectangleWords]
    unfold rectangleSpecFromWords
    rw [hq]
    simp only [encodeRectangleWords,rationalWord,scalarWord,List.getD_cons_zero,
      List.getD_cons_succ,encodek,Option.getD_some]

private def wordsValid (L : List ℕ) : Bool :=
  (L.length == 15) && L.all (fun i => (decode (α := ℚ) i).isSome)

private theorem primrec_wordsValid : Primrec wordsValid :=
  Primrec.and.comp (Primrec.beq.comp Primrec.list_length (Primrec.const 15))
    (primrec_listAll Primrec.id (primrec_rationalDecode_isSome.comp₂ Primrec₂.right))

private theorem wordsValid_encode (b : AffineRectangleSpec) : wordsValid (encodeRectangleWords b) = true := by
  simp [wordsValid,encodeRectangleWords]

private theorem scalarWord_roundtrip_of_valid {L : List ℕ} (h : wordsValid L = true) {i : ℕ}
    (hi : i < 15) : encode (rationalWord L i) = scalarWord L i := by
  simp only [wordsValid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hi' : i < L.length := h.1 ▸ hi
  have hm : scalarWord L i ∈ L := by
    unfold scalarWord
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
    exact List.getElem_mem _
  have hd := h.2 _ hm
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hd
  unfold rationalWord
  rw [hq,Option.getD_some,encode_rat_of_decode hq]

private def namedAffineInput (T : TensorCoefficientPayload) (err : ℕ × ℕ × ℕ)
    (x : NamedAffineWire) : AffineRectangleRawInput :=
  let w := scalarWord x.2.1
  let q : RealPhasePayload := (w 6,w 7,w 8)
  (((T,q,w 5),(w 9,w 10),x.2.2.2),
    (((w 0,w 1,w 2),(w 3,w 4)),err,(x.2.2.1,w 11),(w 12,w 13,w 14)))

set_option maxHeartbeats 1500000 in
private theorem primrec_namedAffineInput :
    Primrec (fun x : (TensorCoefficientPayload × (ℕ × ℕ × ℕ)) × NamedAffineWire =>
      namedAffineInput x.1.1 x.1.2 x.2) := by
  let X := (TensorCoefficientPayload × (ℕ × ℕ × ℕ)) × NamedAffineWire
  have hW : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h (i : ℕ) : Primrec (fun x : X => scalarWord x.2.2.1 i) :=
    (Primrec.list_getD _).comp hW (Primrec.const i)
  have hMesh : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hStencil : Primrec (fun x : X => x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hT : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hErr : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hAnchor := hT.pair (((h 6).pair ((h 7).pair (h 8))).pair (h 5))
  have hGeom := ((h 0).pair ((h 1).pair (h 2))).pair ((h 3).pair (h 4))
  exact (hAnchor.pair (((h 9).pair (h 10)).pair hStencil)).pair
    (hGeom.pair (hErr.pair ((hMesh.pair (h 11)).pair ((h 12).pair ((h 13).pair (h 14))))))

private abbrev NamedDispatchInput := (TensorCoefficientPayload × (ℕ × ℕ × ℕ)) × NamedAffineWire

private def namedDispatch (x : NamedDispatchInput) : Bool :=
  wordsValid x.2.2.1 && decodedAffineRectangleCheck (namedAffineInput x.1.1 x.1.2 x.2)

private theorem primrec_namedDispatch : Primrec namedDispatch := by
  have hW : Primrec (fun x : NamedDispatchInput => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.and.comp (primrec_wordsValid.comp hW) (primrec_decodedAffineRectangleCheck.comp primrec_namedAffineInput)

private def namedDispatchInput {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) (x : NamedAffineWire) : NamedDispatchInput :=
  ((ex.referenceCode (x.1,scalarWord x.2.1 2),ex.errorsCode x.1),x)

private def namedAffineWirePass {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) (x : NamedAffineWire) : Bool :=
  namedDispatch (namedDispatchInput ex x)

set_option maxHeartbeats 1200000 in
private theorem computable_namedDispatchInput {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) : Computable (namedDispatchInput ex) := by
  let X := NamedAffineWire
  have hs : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : X => scalarWord x.2.1 2) :=
    (Primrec.list_getD (encode (0 : ℚ))).comp hs (Primrec.const 2)
  have hT : Computable (fun x : X => ex.referenceCode (x.1,scalarWord x.2.1 2)) :=
    ex.referenceCode_computable.comp ((Primrec.fst : Primrec (Prod.fst : X → ℕ)).to_comp.pair ht.to_comp)
  have hEr : Computable (fun x : X => ex.errorsCode x.1) :=
    ex.errorsCode_computable.comp (Primrec.fst : Primrec (Prod.fst : X → ℕ)).to_comp
  exact (hT.pair hEr).pair Computable.id

private theorem computable_namedAffineWirePass {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) : Computable (namedAffineWirePass ex) :=
  primrec_namedDispatch.to_comp.comp (computable_namedDispatchInput ex)

/-- Total computable passing predicate on natural candidate labels. -/
def namedAffinePass {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) (i : ℕ) : Bool :=
  namedAffineWirePass ex (Denumerable.ofNat NamedAffineWire i)

theorem computable_namedAffinePass {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) : Computable (namedAffinePass ex) :=
  (computable_namedAffineWirePass ex).comp (Primrec.ofNat NamedAffineWire).to_comp

/-- Geometric projection of a natural candidate. An invalid rational word
is read as zero here and is rejected by the checker. -/
def namedAffineBox (i : ℕ) : EtaRationalRectangle :=
  let x := Denumerable.ofNat NamedAffineWire i
  (rectangleSpecFromWords x.2.1 x.2.2.1).box

/-- Give a natural label to a typed joint certificate. -/
def encodeNamedAffineCandidate (b : AffineRectangleSpec) (n : ℕ) {S F : Finset Index}
    (X : SchurTrial S F) (c : SchurPointWitness S) : ℕ :=
  encode ((n,encodeRectangleWords b,b.ellipticMesh,encodePointStencil X c) : NamedAffineWire)

theorem namedAffineBox_encode (b : AffineRectangleSpec) (n : ℕ) {S F : Finset Index}
    (X : SchurTrial S F) (c : SchurPointWitness S) :
    namedAffineBox (encodeNamedAffineCandidate b n X c) = b.box := by
  simp only [namedAffineBox,encodeNamedAffineCandidate,Denumerable.ofNat_encode,
    rectangleSpecFromWords_encode]

set_option maxHeartbeats 1500000 in
theorem namedAffinePass_encode {A C : Field} {name : AffineReferenceName A C} (ex : AffineExecutableName name)
    (b : AffineRectangleSpec) (n : ℕ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    namedAffinePass ex (encodeNamedAffineCandidate b n X c) =
      decodedAffineRectangleCheck (encodeAffineRectangleInput (name.reference n b.referenceParam) b
        (name.errorA n) (name.errorC n) (name.directionBound n) X c) := by
  simp only [namedAffinePass,encodeNamedAffineCandidate,Denumerable.ofNat_encode,namedAffineWirePass,
    namedDispatch,namedDispatchInput]
  rw [wordsValid_encode,Bool.true_and]
  simp only [namedAffineInput,encodeRectangleWords,scalarWord,List.getD_cons_zero,
    List.getD_cons_succ,ex.referenceCode_correct,ex.errorsCode_correct,encodeAffineRectangleInput,
    encodeAffineRectangleAux,encodeRealPhasePayload]

theorem namedAffinePass_locallyComplete (A C : Field) (name : AffineReferenceName A C)
    (ex : AffineExecutableName name) (hA : ∀ i j, Continuous (fun x => A x i j))
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    {D : Set ℝ} (hD : IsOpen D) (hDpos : ∀ s ∈ D, ∃ a > 0, RealElliptic (affineField A C s) a) :
    UniformAffineCover.LocallyComplete namedAffineBox (namedAffinePass ex) (affineField A C) D := by
  intro p hp hO
  obtain ⟨a,ha,hEll⟩ := hDpos p.1 hp
  obtain ⟨b,n,S,F,X,c,hp',_,h⟩ := exists_passing_affine_rectangle_of_not_flat A C name hA hC hSym hD p hp ha hEll hO
  refine ⟨encodeNamedAffineCandidate b n X c,?_,?_⟩
  · rw [namedAffinePass_encode, h]
  · rwa [namedAffineBox_encode]

private def normalizedScalarCode (c : ℕ) : ℕ :=
  bif (decode (α := ℚ) c).isSome then c else encode (0 : ℚ)

private theorem primrec_normalizedScalarCode : Primrec normalizedScalarCode :=
  Primrec.cond primrec_rationalDecode_isSome Primrec.id (Primrec.const _)

private theorem normalizedScalarCode_eq (c : ℕ) :
    normalizedScalarCode c = encode ((decode (α := ℚ) c).getD 0) := by
  cases h : decode (α := ℚ) c with
  | none => simp [normalizedScalarCode,h]
  | some q => simp [normalizedScalarCode,h,encode_rat_of_decode h]

private abbrev EncodedEndpoints := (ℕ × ℕ) × (ℕ × ℕ)

private def encodedWireEndpoints (x : NamedAffineWire) : EncodedEndpoints :=
  let q i := normalizedScalarCode (scalarWord x.2.1 i)
  ((q 0,q 1),(q 3,q 4))

private theorem primrec_encodedWireEndpoints : Primrec encodedWireEndpoints := by
  have hW : Primrec (fun x : NamedAffineWire => x.2.1) := Primrec.fst.comp Primrec.snd
  have h (i : ℕ) : Primrec (fun x : NamedAffineWire => normalizedScalarCode (scalarWord x.2.1 i)) :=
    primrec_normalizedScalarCode.comp ((Primrec.list_getD _).comp hW (Primrec.const i))
  exact ((h 0).pair (h 1)).pair ((h 3).pair (h 4))

theorem computable_namedAffineBox_endpoints :
    Computable (fun i => ((encode (namedAffineBox i).amplitudeLo,encode (namedAffineBox i).amplitudeHi),
      (encode (namedAffineBox i).energyLo,encode (namedAffineBox i).energyHi))) := by
  apply (primrec_encodedWireEndpoints.comp (Primrec.ofNat NamedAffineWire)).to_comp.of_eq
  intro i
  simp only [namedAffineBox,encodedWireEndpoints,normalizedScalarCode_eq,rectangleSpecFromWords,
    AffineRectangleSpec.box,rationalWord]

set_option maxHeartbeats 1500000 in
theorem exists_typed_pointStencil_of_decode {x : PointStencilInput} {p : PointStencilPayload}
    (h : decodePointStencil x = some p) :
    ∃ (S F : Finset Index) (X : SchurTrial S F) (c : SchurPointWitness S), p = orderedPointStencilPayload X c := by
  unfold decodePointStencil at h
  cases hK' : decode (α := ℚ) x.2.1.2 with
  | none => simp only [hK',Option.isSome_none,Bool.cond_false,reduceCtorEq] at h
  | some K =>
    simp only [hK',Option.isSome_some,Bool.cond_true] at h
    rw [decodeSchurTrialWithSets_eq_decode] at h
    cases hS : decode (α := Finset Index) x.1.1 with
    | none => simp [hS] at h
    | some S =>
      cases hF : decode (α := Finset Index) x.1.2.1 with
      | none => simp [hS,hF] at h
      | some F =>
        cases hX : @decode _ (schurTrialEncodable S F) x.1.2.2 with
        | none => simp [hS,hF,hX] at h
        | some X =>
          have hdim : (orderedTrialLabels S).length+(orderedTrialLabels S).length = Fintype.card (S ⊕ S) := by
            simp [orderedTrialLabels]
          simp only [hS,hF,hX,Option.map_some,Option.bind_some,hdim,decodeGaussianGramArrayPayload_eq_decode,
            Option.map_map] at h
          cases hGamma : @decode _ (@Encodable.finPi 3 (fun _ => GaussianGramWitness S)
            (fun _ => gaussianGramWitnessEncodable)) x.2.2 with
          | none => simp [hGamma] at h
          | some G =>
            have hKg := encode_rat_of_decode hK'
            refine ⟨S,F,X,⟨x.2.1.1,K,G 0,G 1,G 2⟩,?_⟩
            simp only [hGamma,Option.map_some,Option.some.injEq] at h
            rcases x with ⟨wire,⟨⟨N,k⟩,gram⟩⟩
            have h₁ : (0 : Fin 2).succ = (1 : Fin 3) := by decide
            have h₂ : (0 : Fin 1).succ.succ = (2 : Fin 3) := by decide
            simpa only [orderedPointStencilPayload,List.ofFn_succ,List.ofFn_zero,hKg,Function.comp_def,h₁,h₂] using h.symm

private theorem reference_code_at_valid_words {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) (x : NamedAffineWire) (hx : wordsValid x.2.1 = true) :
    ex.referenceCode (x.1,scalarWord x.2.1 2) =
      encodeTensorCoefficients (name.reference x.1 (rectangleSpecFromWords x.2.1 x.2.2.1).referenceParam) := by
  rw [← scalarWord_roundtrip_of_valid hx (by decide : 2 < 15),ex.referenceCode_correct]
  rfl

private theorem namedAffineInput_eq_typed {A C : Field} {name : AffineReferenceName A C}
    (ex : AffineExecutableName name) (x : NamedAffineWire) (hx : wordsValid x.2.1 = true)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    let b := rectangleSpecFromWords x.2.1 x.2.2.1
    let z := encodeAffineRectangleInput (name.reference x.1 b.referenceParam) b
      (name.errorA x.1) (name.errorC x.1) (name.directionBound x.1) X c
    namedAffineInput (ex.referenceCode (x.1,scalarWord x.2.1 2)) (ex.errorsCode x.1) x =
      ((z.1.1,z.1.2.1,x.2.2.2),z.2) := by
  simp only [reference_code_at_valid_words ex x hx,ex.errorsCode_correct,encodeAffineRectangleInput,
    namedAffineInput,encodeAffineRectangleAux,encodeRealPhasePayload,rectangleSpecFromWords]
  have h (i : ℕ) (hi : i < 15) := scalarWord_roundtrip_of_valid hx hi
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
    h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide)]
  change _ = (((_,(encode (rationalWord x.2.1 6),encode (rationalWord x.2.1 7),encode (rationalWord x.2.1 8)),_),_,_),_)
  rw [h 6 (by decide),h 7 (by decide),h 8 (by decide)]

set_option maxHeartbeats 1800000 in
theorem namedAffinePass_exists_typed {A C : Field} {name : AffineReferenceName A C} (ex : AffineExecutableName name)
    {i : ℕ} (h : namedAffinePass ex i = true) :
    ∃ (b : AffineRectangleSpec) (n : ℕ) (S F : Finset Index) (X : SchurTrial S F) (c : SchurPointWitness S),
      namedAffineBox i = b.box ∧
      decodedAffineRectangleCheck (encodeAffineRectangleInput (name.reference n b.referenceParam) b
        (name.errorA n) (name.errorC n) (name.directionBound n) X c) = true := by
  let x := Denumerable.ofNat NamedAffineWire i
  change namedAffineWirePass ex x = true at h
  simp only [namedAffineWirePass,namedDispatch,namedDispatchInput,Bool.and_eq_true] at h
  obtain ⟨hv,hcheck⟩ := h
  let b := rectangleSpecFromWords x.2.1 x.2.2.1
  have hex : ∃ p, decodePointStencil x.2.2.2 = some p := by
    unfold decodedAffineRectangleCheck at hcheck
    change ((decodePointStencil x.2.2.2).map _).getD false = true at hcheck
    cases hx : decodePointStencil x.2.2.2 with
    | none => simp only [hx,Option.map_none,Option.getD_none,Bool.false_eq_true] at hcheck
    | some p => exact ⟨p,rfl⟩
  obtain ⟨p,hp⟩ := hex
  obtain ⟨S,F,X,c,hp'⟩ := exists_typed_pointStencil_of_decode hp
  refine ⟨b,x.1,S,F,X,c,rfl,?_⟩
  rw [namedAffineInput_eq_typed ex x hv X c] at hcheck
  unfold decodedAffineRectangleCheck at hcheck ⊢
  simp only [encodeAffineRectangleInput,hp,hp',decodePointStencil_eq_orderedPayload,
    Option.map_some,Option.getD_some] at hcheck ⊢
  exact hcheck


set_option maxHeartbeats 1800000 in
private theorem accepted_typed_ellipticity {A C : Field} (name : AffineReferenceName A C)
    (b : AffineRectangleSpec) (n : ℕ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hA : ∀ i j, Continuous (fun x => A x i j)) (hC : ∀ i j, Continuous (fun x => C x i j))
    (h : decodedAffineRectangleCheck (encodeAffineRectangleInput (name.reference n b.referenceParam) b
      (name.errorA n) (name.errorC n) (name.directionBound n) X c) = true) :
    0 < b.floor ∧ ∀ s ∈ b.box.amplitudeInterval, RealElliptic (affineField A C s) (b.floor : ℝ) := by
  rw [decodedAffineRectangleCheck_encode] at h
  simp only [affineRectangleChecks,Bool.and_eq_true,and_assoc] at h
  have hPos := h.1
  change (etaTrialLabelsDisjointCode (orderedTrialLabels S) (orderedTrialLabels F) &&
    ratLtCode (encode (0 : ℚ)) (encode b.floor) && ratLeCode (encode b.paramLo) (encode b.paramHi) &&
    ratLeCode (encode b.energyLo) (encode b.energyHi) && ratLeCode (encode b.energyHi) (encode b.cap)) = true at hPos
  simp only [ratLtCode_encode,ratLeCode_encode,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hPos
  let B := name.reference n b.referenceParam
  let δ := affineUniformError b.paramLo b.paramHi b.referenceParam
    (name.errorA n) (name.errorC n) (name.directionBound n)
  have hE : RationalTensorEllipticGrid.tensorApproximationFloorCode (encodeTensorCoefficients B,
      encode b.floor,affineUniformErrorCode ((encode b.paramLo,encode b.paramHi,encode b.referenceParam),
        encode (name.errorA n),encode (name.errorC n),encode (name.directionBound n)),b.ellipticMesh) = true := h.2.1
  rw [affineUniformErrorCode_encode,RationalTensorEllipticGrid.tensorApproximationFloorCode_encode,
    ← affineUniformErrorCode_encode b.paramLo b.paramHi b.referenceParam
      (name.errorA n) (name.errorC n) (name.directionBound n)] at hE
  exact ⟨hPos.2.1,RationalTensorEllipticGrid.affine_elliptic_of_approximationFloorGridCode A C _ _ B
    b.floor b.paramLo b.paramHi b.referenceParam (name.errorA n) (name.errorC n) (name.directionBound n)
    b.ellipticMesh hA hC (name.reference_eq n b.referenceParam) (name.errorA_sound n) (name.errorC_sound n)
    (name.directionBound_sound n) (name.errorC_nonneg n) (name.directionBound_nonneg n) hE⟩

/-- All raw passing labels in the executable enumeration omit the energy
over the full rectangle, inside the natural ellipticity domain. -/
theorem namedAffinePass_sound (A C : Field) (name : AffineReferenceName A C) (ex : AffineExecutableName name)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i) :
    UniformAffineCover.Sound namedAffineBox (namedAffinePass ex) (affineField A C) (incrementEllipticityDomain A C) := by
  intro i hi p hp
  obtain ⟨b,n,S,F,X,c,hb,h⟩ := namedAffinePass_exists_typed ex hi
  rw [hb] at hp
  obtain ⟨hFloor,hEll⟩ := accepted_typed_ellipticity name b n X c hA hC h
  let B := name.reference n b.referenceParam
  have hO := decodedAffineRectangleCheck_sound_at_real_phase A C _ _ B b
    (name.errorA n) (name.errorC n) (name.directionBound n) X c hA hC hSym (name.reference_eq n b.referenceParam)
    (name.errorA_sound n) (name.errorC_sound n) (name.directionBound_sound n) (name.errorA_nonneg n)
    (name.errorC_nonneg n) (name.directionBound_nonneg n) h p.1 hp.1 p.2 hp.2
  exact ⟨⟨(b.floor : ℝ),Rat.cast_pos.mpr hFloor,hEll p.1 hp.1⟩,fun hf => hO (hf _)⟩

theorem isOpen_natural_affine_domain (A C : Field)
    (hC : ∀ i j, Continuous (fun x => C x i j)) :
    IsOpen (incrementEllipticityDomain A C) := by
  obtain ⟨u,hu⟩ := exists_quadratic_upper C hC
  obtain ⟨l,hl⟩ := exists_quadratic_upper (fun x i j => -C x i j) (fun i j => (hC i j).neg)
  let M : ℝ := max 0 (max (u : ℝ) l)
  have hM : 0 ≤ M := le_max_left _ _
  apply incrementEllipticityDomain_isOpen A C hM
  intro x v
  have hv : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have huM : (u : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hlM : (l : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hu' := (hu x v).trans (mul_le_mul_of_nonneg_right huM hv)
  have hl' := (hl x v).trans (mul_le_mul_of_nonneg_right hlM hv)
  simp only [neg_mul,Finset.sum_neg_distrib] at hl'
  exact abs_le.mpr ⟨by linarith only [hl'],hu'⟩

theorem namedAffinePass_locallyComplete_naturalDomain
    (A C : Field) (name : AffineReferenceName A C) (ex : AffineExecutableName name)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i) :
    UniformAffineCover.LocallyComplete namedAffineBox (namedAffinePass ex) (affineField A C)
      (incrementEllipticityDomain A C) :=
  namedAffinePass_locallyComplete A C name ex hA hC hSym (isOpen_natural_affine_domain A C hC) (fun _ h => h)


end PeriodicAcoustic.UniformAffineChecker
