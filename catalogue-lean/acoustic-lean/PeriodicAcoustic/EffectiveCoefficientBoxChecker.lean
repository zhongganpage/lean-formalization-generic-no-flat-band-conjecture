import PeriodicAcoustic.EffectiveCoefficientWindows
import PeriodicAcoustic.UniformApproximationNamedEnumeration
import PeriodicAcoustic.UniformApproximationCommonSupport
import PeriodicAcoustic.Class120CoordinateApproximation

/-! Executable finite-coordinate coefficient boxes with one energy
interval. The numerical test is the existing exact affine rectangle
test at a single dummy parameter. -/

open Encodable Set
open scoped BigOperators

namespace PeriodicAcoustic.EffectiveCoefficients

open Inertia.R159 RationalOpenIntervalCover UniformAffineChecker RationalTrigTensor GaussianRat

/-- Canonical rational codes for a lower endpoint, center and upper endpoint. -/
abbrev CoordinateWord := ℕ × ℕ × ℕ

/-- Coordinate triples, energy and stencil scalars, grid size, and raw stencil. -/
abbrev CoefficientBoxWire := List CoordinateWord × List ℕ × ℕ × PointStencilInput

/-- Canonical coordinate triples in coefficient order. -/
def encodeCoordinateWords {n : ℕ} (l u q : Fin n → ℚ) : List CoordinateWord :=
  List.ofFn fun i => (encode (l i),encode (q i),encode (u i))

private def coordinateCenterCodes (C : List CoordinateWord) : List ℕ := C.map fun w => w.2.1

private theorem primrec_coordinateCenterCodes : Primrec coordinateCenterCodes :=
  Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.snd).comp₂ Primrec₂.right)

private theorem coordinateCenterCodes_encode {n : ℕ} (l u q : Fin n → ℚ) :
    coordinateCenterCodes (encodeCoordinateWords l u q) = List.ofFn (fun i => encode (q i)) := by
  simp [coordinateCenterCodes,encodeCoordinateWords,List.map_ofFn,Function.comp_def]

/-- Exact rational reference tensors and radii, with executable encodings.
The radius is an entrywise field-error budget, in physical units. -/
structure CoordinateBoxExecutableName (n : ℕ) where
  reference : (Fin n → ℚ) → RationalTrigTensor
  radius : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  radius_nonneg : ∀ l u q, 0 ≤ radius l u q
  referenceCode : List ℕ → TensorCoefficientPayload
  radiusCode : List CoordinateWord → ℕ
  referenceCode_computable : Computable referenceCode
  radiusCode_computable : Computable radiusCode
  referenceCode_correct : ∀ q, referenceCode (List.ofFn fun i => encode (q i)) =
    encodeTensorCoefficients (reference q)
  radiusCode_correct : ∀ l u q, radiusCode (encodeCoordinateWords l u q) = encode (radius l u q)

private def scalarWord (L : List ℕ) (i : ℕ) : ℕ := L.getD i (encode (0 : ℚ))

private def rationalWord (L : List ℕ) (i : ℕ) : ℚ :=
  (decode (α := ℚ) (scalarWord L i)).getD 0

private def defCoord : CoordinateWord := (encode (0 : ℚ),encode (0 : ℚ),encode (0 : ℚ))

private def coordAt (L : List CoordinateWord) (i : ℕ) : CoordinateWord := L.getD i defCoord

private def decodeRatZero (c : ℕ) : ℚ := (decode (α := ℚ) c).getD 0

/-- Lower endpoint of a labelled coefficient box. Malformed labels cannot pass. -/
def coefficientBoxLower {n : ℕ} (i : ℕ) (j : Fin n) : ℚ :=
  decodeRatZero (coordAt (Denumerable.ofNat CoefficientBoxWire i).1 j.val).1

/-- Upper endpoint of a labelled coefficient box. -/
def coefficientBoxUpper {n : ℕ} (i : ℕ) (j : Fin n) : ℚ :=
  decodeRatZero (coordAt (Denumerable.ofNat CoefficientBoxWire i).1 j.val).2.2

/-- Rational center of a labelled coefficient box. -/
def coefficientBoxCenter {n : ℕ} (i : ℕ) (j : Fin n) : ℚ :=
  decodeRatZero (coordAt (Denumerable.ofNat CoefficientBoxWire i).1 j.val).2.1

private def specFromWords (L : List ℕ) (mesh : ℕ) : AffineRectangleSpec :=
  ⟨0,0,0,rationalWord L 0,rationalWord L 1,rationalWord L 2,
    (fun i => rationalWord L (3+i.val)),rationalWord L 6,rationalWord L 7,
    rationalWord L 8,rationalWord L 9,rationalWord L 10,rationalWord L 11,mesh⟩

private def encodeSpecWords (b : AffineRectangleSpec) : List ℕ :=
  [encode b.energyLo,encode b.energyHi,encode b.referenceEnergy,
    encode (b.phase 0),encode (b.phase 1),encode (b.phase 2),
    encode b.floor,encode b.cap,encode b.chartFloor,encode b.chartNorm,encode b.leftNorm,encode b.rightNorm]

theorem specFromWords_encode (b : AffineRectangleSpec) :
    specFromWords (encodeSpecWords b) b.ellipticMesh = b.zeroParameter := by
  cases b with
  | mk l u t m n e q a H μ d L R g =>
    have hq : (fun i : Fin 3 => rationalWord (encodeSpecWords ⟨l,u,t,m,n,e,q,a,H,μ,d,L,R,g⟩) (3+i.val)) =
        q := by
      funext i
      fin_cases i <;> simp [rationalWord,scalarWord,encodeSpecWords]
    unfold specFromWords
    rw [hq]
    simp only [encodeSpecWords,rationalWord,scalarWord,List.getD_cons_zero,
      List.getD_cons_succ,encodek,Option.getD_some,AffineRectangleSpec.zeroParameter]

def coefficientBoxSpec (i : ℕ) : AffineRectangleSpec :=
  let w := Denumerable.ofNat CoefficientBoxWire i
  specFromWords w.2.1 w.2.2.1

def coefficientBoxEnergy (i : ℕ) : ℚ × ℚ :=
  ((coefficientBoxSpec i).energyLo,(coefficientBoxSpec i).energyHi)

private def canonicalScalarCode (c : ℕ) : ℕ :=
  bif (decode (α := ℚ) c).isSome then c else encode (0 : ℚ)

private theorem primrec_canonicalScalarCode : Primrec canonicalScalarCode :=
  Primrec.cond primrec_rationalDecode_isSome Primrec.id (Primrec.const _)

private theorem canonicalScalarCode_eq (c : ℕ) :
    canonicalScalarCode c = encode (decodeRatZero c) := by
  cases h : decode (α := ℚ) c with
  | none => simp [canonicalScalarCode,decodeRatZero,h]
  | some q => simp [canonicalScalarCode,decodeRatZero,h,encode_rat_of_decode h]

/-- The region metadata is exactly the rational cuts consumed by the
effective compact-window search. -/
def coefficientBoxRegion (n : ℕ) (i : ℕ) : List (Cut n) :=
  let w := Denumerable.ofNat CoefficientBoxWire i
  ((List.finRange n).map fun j => (j,true,(coordAt w.1 j.val).1)) ++
    ((List.finRange n).map fun j => (j,false,(coordAt w.1 j.val).2.2))

set_option maxHeartbeats 1000000 in
theorem primrec_coefficientBoxRegion (n : ℕ) : Primrec (coefficientBoxRegion n) := by
  let Y := CoefficientBoxWire × Fin n
  have hidx : Primrec (fun y : Y => y.2.val) := (Primrec.encode : Primrec (encode : Fin n → ℕ)).comp Primrec.snd
  have hcoord : Primrec (fun y : Y => coordAt y.1.1 y.2.val) :=
    (Primrec.list_getD defCoord).comp (Primrec.fst.comp Primrec.fst) hidx
  have hl : Primrec (fun y : Y => (y.2,true,(coordAt y.1.1 y.2.val).1)) :=
    Primrec.snd.pair ((Primrec.const true).pair (Primrec.fst.comp hcoord))
  have hu : Primrec (fun y : Y => (y.2,false,(coordAt y.1.1 y.2.val).2.2)) :=
    Primrec.snd.pair ((Primrec.const false).pair (Primrec.snd.comp (Primrec.snd.comp hcoord)))
  exact (Primrec.list_append.comp (Primrec.list_map (Primrec.const (List.finRange n)) hl.to₂)
    (Primrec.list_map (Primrec.const (List.finRange n)) hu.to₂)).comp (Primrec.ofNat CoefficientBoxWire)

theorem primrec_encoded_coefficientBoxEnergy : Primrec (encodeInterval ∘ coefficientBoxEnergy) := by
  have hW : Primrec (fun x : CoefficientBoxWire => x.2.1) := Primrec.fst.comp Primrec.snd
  have hw (i : ℕ) : Primrec (fun x : CoefficientBoxWire => canonicalScalarCode (scalarWord x.2.1 i)) :=
    primrec_canonicalScalarCode.comp ((Primrec.list_getD _).comp hW (Primrec.const i))
  refine ((hw 0).pair (hw 1)).comp (Primrec.ofNat CoefficientBoxWire) |>.of_eq fun i => ?_
  simp only [canonicalScalarCode_eq,encodeInterval,coefficientBoxEnergy,coefficientBoxSpec,
    specFromWords,decodeRatZero,rationalWord,Function.comp_apply]

private def validCode (c : ℕ) : Bool := (decode (α := ℚ) c).isSome

private def validCoordinate (w : CoordinateWord) : Bool :=
  validCode w.1 && validCode w.2.1 && validCode w.2.2

private theorem primrec_validCoordinate : Primrec validCoordinate :=
  Primrec.and.comp (Primrec.and.comp (primrec_rationalDecode_isSome.comp Primrec.fst)
    (primrec_rationalDecode_isSome.comp (Primrec.fst.comp Primrec.snd)))
    (primrec_rationalDecode_isSome.comp (Primrec.snd.comp Primrec.snd))

private def wireValid (n : ℕ) (x : CoefficientBoxWire) : Bool :=
  (x.1.length == n) && x.1.all validCoordinate &&
    (x.2.1.length == 12) && x.2.1.all validCode

private theorem primrec_wireValid (n : ℕ) : Primrec (wireValid n) := by
  have hC : Primrec (fun x : CoefficientBoxWire => x.1) := Primrec.fst
  have hW : Primrec (fun x : CoefficientBoxWire => x.2.1) := Primrec.fst.comp Primrec.snd
  have hl := Primrec.beq.comp (Primrec.list_length.comp hC) (Primrec.const n)
  have hu := Primrec.beq.comp (Primrec.list_length.comp hW) (Primrec.const 12)
  have h1 := primrec_listAll hC (primrec_validCoordinate.comp₂ Primrec₂.right)
  have h2 := primrec_listAll hW (primrec_rationalDecode_isSome.comp₂ Primrec₂.right)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hl h1) hu) h2

private def boxInput (T : TensorCoefficientPayload) (δ : ℕ) (x : CoefficientBoxWire) :
    AffineRectangleRawInput :=
  let w := scalarWord x.2.1
  let z₀ := encode (0 : ℚ)
  (((T,(w 3,w 4,w 5),w 2),(w 6,w 7),x.2.2.2),
    (((z₀,z₀,z₀),(w 0,w 1)),(δ,z₀,z₀),(x.2.2.1,w 8),(w 9,w 10,w 11)))

set_option maxHeartbeats 1500000 in
private theorem primrec_boxInput :
    Primrec (fun x : (TensorCoefficientPayload × ℕ) × CoefficientBoxWire =>
      boxInput x.1.1 x.1.2 x.2) := by
  let X := (TensorCoefficientPayload × ℕ) × CoefficientBoxWire
  have hW : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h (i : ℕ) : Primrec (fun x : X => scalarWord x.2.2.1 i) :=
    (Primrec.list_getD _).comp hW (Primrec.const i)
  have hMesh : Primrec (fun x : X => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hStencil : Primrec (fun x : X => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hT : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hδ : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  let z : ℕ := encode (0 : ℚ)
  have hAnchor := hT.pair (((h 3).pair ((h 4).pair (h 5))).pair (h 2))
  have hGeom := (Primrec.const (z,z,z)).pair ((h 0).pair (h 1))
  exact (hAnchor.pair (((h 6).pair (h 7)).pair hStencil)).pair
    (hGeom.pair ((hδ.pair (Primrec.const (z,z))).pair ((hMesh.pair (h 8)).pair ((h 9).pair ((h 10).pair (h 11))))))

private def rawBoxPass {n : ℕ} (ex : CoordinateBoxExecutableName n) (x : CoefficientBoxWire) : Bool :=
  wireValid n x && decodedAffineRectangleCheck (boxInput
    (ex.referenceCode (coordinateCenterCodes x.1)) (ex.radiusCode x.1) x)

private theorem computable_rawBoxPass {n : ℕ} (ex : CoordinateBoxExecutableName n) :
    Computable (rawBoxPass ex) := by
  have hC : Computable (fun x : CoefficientBoxWire => x.1) := Computable.fst
  have hT := ex.referenceCode_computable.comp (primrec_coordinateCenterCodes.to_comp.comp hC)
  have hD := ex.radiusCode_computable.comp hC
  have hbox := primrec_boxInput.to_comp.comp ((hT.pair hD).pair Computable.id)
  exact Primrec.and.to_comp.comp (primrec_wireValid n).to_comp
    (primrec_decodedAffineRectangleCheck.to_comp.comp hbox)

/-- Natural labels of passing coefficient–energy boxes. -/
def coefficientBoxPass {n : ℕ} (ex : CoordinateBoxExecutableName n) (i : ℕ) : Bool :=
  rawBoxPass ex (Denumerable.ofNat CoefficientBoxWire i)

theorem computable_coefficientBoxPass {n : ℕ} (ex : CoordinateBoxExecutableName n) :
    Computable (coefficientBoxPass ex) :=
  (computable_rawBoxPass ex).comp (Computable.ofNat CoefficientBoxWire)

/-- Encode one typed candidate using the dummy affine singleton. -/
def encodeCoefficientBoxCandidate {n : ℕ} (l u q : Fin n → ℚ) (b : AffineRectangleSpec)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) : ℕ :=
  encode ((encodeCoordinateWords l u q,encodeSpecWords b,b.ellipticMesh,encodePointStencil X c) : CoefficientBoxWire)

theorem coefficientBoxSpec_encode {n : ℕ} (l u q : Fin n → ℚ) (b : AffineRectangleSpec)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    coefficientBoxSpec (encodeCoefficientBoxCandidate l u q b X c) = b.zeroParameter := by
  simp only [coefficientBoxSpec,encodeCoefficientBoxCandidate,Denumerable.ofNat_encode,specFromWords_encode]

theorem coefficientBoxEnergy_encode {n : ℕ} (l u q : Fin n → ℚ) (b : AffineRectangleSpec)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    coefficientBoxEnergy (encodeCoefficientBoxCandidate l u q b X c) = (b.energyLo,b.energyHi) := by
  rw [coefficientBoxEnergy,coefficientBoxSpec_encode]
  rfl

private theorem wireValid_encode {n : ℕ} (l u q : Fin n → ℚ) (b : AffineRectangleSpec)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    wireValid n (encodeCoordinateWords l u q,encodeSpecWords b,b.ellipticMesh,encodePointStencil X c) = true := by
  simp [wireValid,encodeCoordinateWords,encodeSpecWords,validCoordinate,validCode,List.all_eq_true]

set_option maxHeartbeats 1800000 in
theorem coefficientBoxPass_encode {n : ℕ} (ex : CoordinateBoxExecutableName n)
    (l u q : Fin n → ℚ) (b : AffineRectangleSpec)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    coefficientBoxPass ex (encodeCoefficientBoxCandidate l u q b X c) =
      decodedAffineRectangleCheck (encodeAffineRectangleInput (ex.reference q) b.zeroParameter
        (ex.radius l u q) 0 0 X c) := by
  simp only [coefficientBoxPass,encodeCoefficientBoxCandidate,Denumerable.ofNat_encode,rawBoxPass,
    wireValid_encode,Bool.true_and,coordinateCenterCodes_encode,ex.referenceCode_correct,ex.radiusCode_correct]
  simp only [boxInput,encodeSpecWords,scalarWord,List.getD_cons_zero,List.getD_cons_succ,
    encodeAffineRectangleInput,encodeAffineRectangleAux,encodeRealPhasePayload,AffineRectangleSpec.zeroParameter]

private theorem valid_wire_fields {n : ℕ} {x : CoefficientBoxWire} (hx : wireValid n x = true) :
    x.1.length = n ∧ (∀ w ∈ x.1, validCoordinate w = true) ∧ x.2.1.length = 12 ∧
      (∀ c ∈ x.2.1, validCode c = true) := by
  simpa only [wireValid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,and_assoc] using hx

private theorem encode_decodeRatZero_of_valid {c : ℕ} (hc : validCode c = true) :
    encode (decodeRatZero c) = c := by
  have hc' : (decode (α := ℚ) c).isSome = true := hc
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hc'
  simp only [decodeRatZero,hr,Option.getD_some,encode_rat_of_decode hr]

private theorem scalarWord_reencoded {n : ℕ} {x : CoefficientBoxWire}
    (hx : wireValid n x = true) {i : ℕ} (hi : i < 12) :
    encode (rationalWord x.2.1 i) = scalarWord x.2.1 i := by
  have hw := valid_wire_fields hx
  have hi' : i < x.2.1.length := hw.2.2.1 ▸ hi
  have hm : scalarWord x.2.1 i ∈ x.2.1 := by
    rw [scalarWord,List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem _
  exact encode_decodeRatZero_of_valid (hw.2.2.2 _ hm)

private theorem coordinates_reencoded {n : ℕ} {i : ℕ}
    (hx : wireValid n (Denumerable.ofNat CoefficientBoxWire i) = true) :
    encodeCoordinateWords (coefficientBoxLower (n := n) i) (coefficientBoxUpper i) (coefficientBoxCenter i) =
      (Denumerable.ofNat CoefficientBoxWire i).1 := by
  let x := Denumerable.ofNat CoefficientBoxWire i
  have hw := valid_wire_fields hx
  apply List.ext_getElem
  · simpa only [encodeCoordinateWords,List.length_ofFn] using hw.1.symm
  · intro j _ hj
    let w := x.1[j]
    have hv : validCoordinate w = true := hw.2.1 w (List.getElem_mem hj)
    have hv' : validCode w.1 = true ∧ validCode w.2.1 = true ∧ validCode w.2.2 = true := by
      simpa only [validCoordinate,Bool.and_eq_true,and_assoc] using hv
    simp only [encodeCoordinateWords,List.getElem_ofFn,coefficientBoxLower,coefficientBoxUpper,
      coefficientBoxCenter,coordAt]
    change (encode (decodeRatZero (x.1.getD j defCoord).1),
      encode (decodeRatZero (x.1.getD j defCoord).2.1),
      encode (decodeRatZero (x.1.getD j defCoord).2.2)) = w
    rw [List.getD_eq_getElem _ _ hj]
    rw [encode_decodeRatZero_of_valid hv'.1,encode_decodeRatZero_of_valid hv'.2.1,
      encode_decodeRatZero_of_valid hv'.2.2]

private theorem mem_coefficientBoxRegion_iff_of_reencoding {n : ℕ} {i : ℕ} {l u q : Fin n → ℚ}
    (hw : encodeCoordinateWords l u q = (Denumerable.ofNat CoefficientBoxWire i).1) (v : Fin n → ℝ) :
    v ∈ openRegion (coefficientBoxRegion n i) ↔ ∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ) := by
  have hcoord (j : Fin n) : coordAt (encodeCoordinateWords l u q) j.val =
      (encode (l j),encode (q j),encode (u j)) := by
    simp [coordAt,encodeCoordinateWords,List.getD_eq_getElem?_getD,j.isLt]
  have hregion : coefficientBoxRegion n i =
      (List.finRange n).map (fun j => (j,true,encode (l j))) ++
        (List.finRange n).map (fun j => (j,false,encode (u j))) := by
    simp only [coefficientBoxRegion,← hw,hcoord]
  rw [hregion]
  change (∀ c ∈ _, Cut.holds c v) ↔ _
  constructor
  · intro h j
    have hL := h (j,true,encode (l j)) (List.mem_append_left _
      (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
    have hU := h (j,false,encode (u j)) (List.mem_append_right _
      (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
    exact ⟨by simpa [Cut.holds,encodek] using hL,by simpa [Cut.holds,encodek] using hU⟩
  · intro h c hc
    rcases List.mem_append.mp hc with hl | hu
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      simpa [Cut.holds,encodek] using (h j).1
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      simpa [Cut.holds,encodek] using (h j).2

theorem mem_coefficientBoxRegion_iff_of_pass {n : ℕ} (ex : CoordinateBoxExecutableName n)
    {i : ℕ} (hi : coefficientBoxPass ex i = true) (v : Fin n → ℝ) :
    v ∈ openRegion (coefficientBoxRegion n i) ↔
      ∀ j, (coefficientBoxLower i j : ℝ) < v j ∧ v j < (coefficientBoxUpper i j : ℝ) := by
  have h := hi
  simp only [coefficientBoxPass,rawBoxPass,Bool.and_eq_true] at h
  have hv : wireValid n (Denumerable.ofNat CoefficientBoxWire i) = true := h.1
  exact mem_coefficientBoxRegion_iff_of_reencoding (coordinates_reencoded hv) v

theorem mem_coefficientBoxRegion_iff_encode {n : ℕ} (l u q : Fin n → ℚ) (b : AffineRectangleSpec)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) (v : Fin n → ℝ) :
    v ∈ openRegion (coefficientBoxRegion n (encodeCoefficientBoxCandidate l u q b X c)) ↔
      ∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ) := by
  apply mem_coefficientBoxRegion_iff_of_reencoding (q := q)
  simp only [encodeCoefficientBoxCandidate,Denumerable.ofNat_encode]

set_option maxHeartbeats 2000000 in
private theorem boxInput_eq_typed {n : ℕ} (ex : CoordinateBoxExecutableName n) {i : ℕ}
    (hx : wireValid n (Denumerable.ofNat CoefficientBoxWire i) = true)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    let x := Denumerable.ofNat CoefficientBoxWire i
    let z := encodeAffineRectangleInput (ex.reference (coefficientBoxCenter i)) (coefficientBoxSpec i)
      (ex.radius (coefficientBoxLower i) (coefficientBoxUpper i) (coefficientBoxCenter i)) 0 0 X c
    boxInput (ex.referenceCode (coordinateCenterCodes x.1)) (ex.radiusCode x.1) x =
      ((z.1.1,z.1.2.1,x.2.2.2),z.2) := by
  let x := Denumerable.ofNat CoefficientBoxWire i
  have hcoords := coordinates_reencoded hx
  have hT : ex.referenceCode (coordinateCenterCodes x.1) =
      encodeTensorCoefficients (ex.reference (coefficientBoxCenter i)) := by
    rw [show x.1 = _ from hcoords.symm,coordinateCenterCodes_encode,ex.referenceCode_correct]
  have hδ : ex.radiusCode x.1 = encode (ex.radius (coefficientBoxLower i)
      (coefficientBoxUpper i) (coefficientBoxCenter i)) := by
    rw [show x.1 = _ from hcoords.symm,ex.radiusCode_correct]
  change boxInput (ex.referenceCode (coordinateCenterCodes x.1)) (ex.radiusCode x.1) x = _
  rw [hT,hδ]
  simp only [boxInput,encodeAffineRectangleInput,encodeAffineRectangleAux,
    encodeRealPhasePayload,coefficientBoxSpec,specFromWords]
  have h (j : ℕ) (hj : j < 12) := scalarWord_reencoded hx hj
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),
    h 9 (by decide),h 10 (by decide),h 11 (by decide)]
  change _ = (((_,(encode (rationalWord x.2.1 3),encode (rationalWord x.2.1 4),
    encode (rationalWord x.2.1 5)),_),_,_),_)
  rw [h 3 (by decide),h 4 (by decide),h 5 (by decide)]

/-- Every accepted raw label supplies an accepted typed spectral certificate
for its actual decoded coefficient box and energy interval. -/
theorem coefficientBoxPass_exists_typed {n : ℕ} (ex : CoordinateBoxExecutableName n)
    {i : ℕ} (hi : coefficientBoxPass ex i = true) :
    ∃ (S F : Finset Index) (X : SchurTrial S F) (c : SchurPointWitness S),
      decodedAffineRectangleCheck (encodeAffineRectangleInput (ex.reference (coefficientBoxCenter i))
        (coefficientBoxSpec i)
        (ex.radius (coefficientBoxLower i) (coefficientBoxUpper i) (coefficientBoxCenter i)) 0 0 X c) = true := by
  let x := Denumerable.ofNat CoefficientBoxWire i
  have hx : rawBoxPass ex x = true := hi
  simp only [rawBoxPass,Bool.and_eq_true] at hx
  obtain ⟨hvalid,hcheck⟩ := hx
  have hex : ∃ p, decodePointStencil x.2.2.2 = some p := by
    unfold decodedAffineRectangleCheck at hcheck
    change ((decodePointStencil x.2.2.2).map _).getD false = true at hcheck
    cases h : decodePointStencil x.2.2.2 with
    | none => simp only [h,Option.map_none,Option.getD_none,Bool.false_eq_true] at hcheck
    | some p => exact ⟨p,rfl⟩
  obtain ⟨p,hp⟩ := hex
  obtain ⟨S,F,X,c,hp'⟩ := exists_typed_pointStencil_of_decode hp
  refine ⟨S,F,X,c,?_⟩
  rw [boxInput_eq_typed ex hvalid X c] at hcheck
  have hp₀ : decodePointStencil (Denumerable.ofNat CoefficientBoxWire i).2.2.2 = some p := hp
  unfold decodedAffineRectangleCheck at hcheck ⊢
  simp only [encodeAffineRectangleInput,hp₀,hp',decodePointStencil_eq_orderedPayload,
    Option.map_some,Option.getD_some] at hcheck ⊢
  exact hcheck

@[simp] theorem coefficientBoxSpec_zeroParameter (i : ℕ) :
    (coefficientBoxSpec i).zeroParameter = coefficientBoxSpec i := by
  simp only [coefficientBoxSpec,AffineRectangleSpec.zeroParameter,specFromWords]

private theorem computable_ratSum {T : Type*} [Primcodable T] {m : ℕ}
    (f : T → Fin m → ℚ) (h : ∀ j, Computable (fun t => encode (f t j))) :
    Computable (fun t => encode (∑ j, f t j)) := by
  induction m with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact Computable.const _
  | succ m ih =>
    have hsum := ih (fun t j => f t j.succ) (fun j => h j.succ)
    refine (primrec_ratAddCode.to_comp.comp (h 0) hsum).of_eq fun t => ?_
    simp only [ratAddCode_encode,Fin.sum_univ_succ]

private theorem computable_gaussianSum {T : Type*} [Primcodable T] {m : ℕ}
    (f : T → Fin m → GaussianRat) (h : ∀ j, Computable (fun t => encodeCode (f t j))) :
    Computable (fun t => encodeCode (∑ j, f t j)) := by
  induction m with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact Computable.const _
  | succ m ih =>
    have hsum := ih (fun t j => f t j.succ) (fun j => h j.succ)
    refine (primrec_addCode.to_comp.comp (h 0) hsum).of_eq fun t => ?_
    simp only [addCode_encode,Fin.sum_univ_succ]

private def decodeCenterWords (n : ℕ) (L : List ℕ) (i : Fin n) : ℚ := rationalWord L i.val

private theorem decodeCenterWords_encode {n : ℕ} (q : Fin n → ℚ) :
    decodeCenterWords n (List.ofFn fun i => encode (q i)) = q := by
  funext i
  simp [decodeCenterWords,rationalWord,scalarWord,List.getD_eq_getElem?_getD,i.isLt,encodek]

private theorem computable_rationalReferenceCode {n : ℕ} (F : RationalFourierArrayFamily (Fin n)) :
    Computable (fun L : List ℕ => encodeTensorCoefficients (F.tensorAt (decodeCenterWords n L))) := by
  let B (c : ℕ) := F.tensorAt (decodeCenterWords n (Denumerable.ofNat (List ℕ) c))
  have hcenter (i : Fin n) : Computable (fun c : ℕ =>
      encode (decodeCenterWords n (Denumerable.ofNat (List ℕ) c) i)) := by
    have hget : Primrec (fun c : ℕ => scalarWord (Denumerable.ofNat (List ℕ) c) i.val) :=
      (Primrec.list_getD _).comp (Primrec.ofNat (List ℕ)) (Primrec.const i.val)
    exact (primrec_canonicalScalarCode.comp hget).to_comp.of_eq fun c => canonicalScalarCode_eq _
  have hamp (g : Index) (i j : Fin 3) : Computable (fun c : ℕ => encodeCode ((B c).amplitude g i j)) := by
    apply computable_gaussianSum (f := fun c (k : Fin n) =>
      QuadraticAlgebra.C (decodeCenterWords n (Denumerable.ofNat (List ℕ) c) k)*F.amplitude k g i j)
    intro k
    have hcast : Computable (fun c : ℕ =>
        encodeCode (QuadraticAlgebra.C (decodeCenterWords n (Denumerable.ofNat (List ℕ) c) k))) :=
      (hcenter k).pair (Computable.const (encode (0 : ℚ)))
    exact (primrec_mulCode.to_comp.comp hcast (Computable.const (encodeCode (F.amplitude k g i j)))).of_eq
      fun c => mulCode_encode _ _
  have hcode := computable_encodeTensorCoefficients_of_fixedSupport B F.support
    (fun _ => rfl) (fun i j => Computable.const (encode (F.background i j))) (fun g _ i j => hamp g i j)
  exact (hcode.comp Computable.encode).of_eq fun L => by dsimp [B]; rw [Denumerable.ofNat_encode]

private def decodeLowerWords (n : ℕ) (L : List CoordinateWord) (i : Fin n) : ℚ :=
  decodeRatZero (coordAt L i.val).1

private def decodeUpperWords (n : ℕ) (L : List CoordinateWord) (i : Fin n) : ℚ :=
  decodeRatZero (coordAt L i.val).2.2

private def decodeMidWords (n : ℕ) (L : List CoordinateWord) (i : Fin n) : ℚ :=
  decodeRatZero (coordAt L i.val).2.1

private theorem decodeCoordinateWords_encode {n : ℕ} (l u q : Fin n → ℚ) :
    decodeLowerWords n (encodeCoordinateWords l u q) = l ∧
      decodeUpperWords n (encodeCoordinateWords l u q) = u ∧
      decodeMidWords n (encodeCoordinateWords l u q) = q := by
  refine ⟨funext fun i => ?_,funext fun i => ?_,funext fun i => ?_⟩ <;>
    simp [decodeLowerWords,decodeUpperWords,decodeMidWords,decodeRatZero,coordAt,encodeCoordinateWords,
      List.getD_eq_getElem?_getD,i.isLt,encodek]

private theorem computable_rationalRadiusCode {n : ℕ} (F : RationalFourierArrayFamily (Fin n)) :
    Computable (fun L : List CoordinateWord =>
      encode (F.boxError (decodeLowerWords n L) (decodeUpperWords n L) (decodeMidWords n L))) := by
  unfold RationalFourierArrayFamily.boxError
  apply computable_ratSum
  intro i
  have hC : Primrec (fun L : List CoordinateWord => coordAt L i.val) :=
    (Primrec.list_getD defCoord).comp Primrec.id (Primrec.const i.val)
  have hl : Primrec (fun L : List CoordinateWord => encode (decodeLowerWords n L i)) :=
    (primrec_canonicalScalarCode.comp (Primrec.fst.comp hC)).of_eq fun L => canonicalScalarCode_eq _
  have hu : Primrec (fun L : List CoordinateWord => encode (decodeUpperWords n L i)) :=
    (primrec_canonicalScalarCode.comp (Primrec.snd.comp (Primrec.snd.comp hC))).of_eq
      fun L => canonicalScalarCode_eq _
  have hq : Primrec (fun L : List CoordinateWord => encode (decodeMidWords n L i)) :=
    (primrec_canonicalScalarCode.comp (Primrec.fst.comp (Primrec.snd.comp hC))).of_eq
      fun L => canonicalScalarCode_eq _
  have he := primrec_ratMaxCode.comp (primrec_ratAbsCode.comp (primrec_ratSubCode.comp hl hq))
    (primrec_ratAbsCode.comp (primrec_ratSubCode.comp hu hq))
  exact (primrec_ratMulCode.comp (Primrec.const (encode (F.weight i))) he).to_comp.of_eq fun L => by
    simp only [ratSubCode_encode,ratAbsCode_encode,ratMaxCode_encode,ratMulCode_encode]

/-- The fixed-mean rational Fourier family has the exact executable
reference and radius required by the finite coefficient-box search. -/
noncomputable def rationalCoordinateBoxName {n : ℕ}
    (F : RationalFourierArrayFamily (Fin n)) : CoordinateBoxExecutableName n where
  reference := F.tensorAt
  radius := F.boxError
  radius_nonneg := F.boxError_nonneg
  referenceCode L := encodeTensorCoefficients (F.tensorAt (decodeCenterWords n L))
  radiusCode L := encode (F.boxError (decodeLowerWords n L) (decodeUpperWords n L) (decodeMidWords n L))
  referenceCode_computable := computable_rationalReferenceCode F
  radiusCode_computable := computable_rationalRadiusCode F
  referenceCode_correct q := by rw [decodeCenterWords_encode]
  radiusCode_correct l u q := by
    obtain ⟨hl,hu,hq⟩ := decodeCoordinateWords_encode l u q
    rw [hl,hu,hq]

end PeriodicAcoustic.EffectiveCoefficients
