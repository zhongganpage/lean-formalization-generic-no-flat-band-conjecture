import PeriodicAcoustic.EtaSchurTrialPayloadCode
import PeriodicAcoustic.RationalGramCode

/-! Machine decoders for the rational factor fields and Gaussian Gram
witnesses in the exact amplitude–energy rectangle certificates. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable Matrix RationalFactor RationalTrigTensor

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

private def rationalWordValid (c : ℕ) : Bool := (decode (α := ℚ) c).isSome

/-- Validate the positional tags and each rational entry in a vector. -/
def decodeRationalVectorPayload (n c : ℕ) : Option (List ℕ) :=
  (decodeTaggedFields n c).bind fun a =>
    bif a.all rationalWordValid then some a else none

theorem primrec_decodeRationalVectorPayload : Primrec₂ decodeRationalVectorPayload := by
  let X := ℕ × ℕ
  let Y := X × List ℕ
  have hv : Primrec (fun y : Y => y.2.all rationalWordValid) :=
    primrec_listAll Primrec.snd (primrec_rationalDecode_isSome.comp Primrec.snd).to₂
  have hr : Primrec (fun x : X => decodeTaggedFields x.1 x.2) :=
    primrec_decodeTaggedFields.comp Primrec.fst Primrec.snd
  exact (Primrec.option_bind hr (Primrec.cond hv (Primrec.option_some_iff.mpr Primrec.snd)
    (Primrec.const none)).to₂).to₂

/-- Validate the two nested tagged layers of an ordered rational matrix. -/
def decodeRationalMatrixPayload (m n c : ℕ) : Option MatrixCode :=
  (decodeTaggedFields m c).bind fun rows => rows.mapM (decodeRationalVectorPayload n)

theorem primrec_decodeRationalMatrixPayload : Primrec (fun x : ℕ × ℕ × ℕ =>
    decodeRationalMatrixPayload x.1 x.2.1 x.2.2) := by
  let X := ℕ × ℕ × ℕ
  let Y := X × List ℕ
  have hr : Primrec (fun x : X => decodeTaggedFields x.1 x.2.2) :=
    primrec_decodeTaggedFields.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hd : Primrec₂ (fun (y : Y) (r : ℕ) => decodeRationalVectorPayload y.1.2.1 r) :=
    (primrec_decodeRationalVectorPayload.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.snd).to₂
  exact Primrec.option_bind hr (primrec_listMapM (Primrec.snd : Primrec (Prod.snd : Y → List ℕ)) hd).to₂

abbrev FactorPayloadCode := MatrixCode × MatrixCode × List ℕ

/-- Decode transform, supplied left inverse, and pivot codes, in that
order, with one common dimension from the dependent index type. -/
def decodeRationalFactorPayload (n c : ℕ) : Option FactorPayloadCode :=
  (decodeRationalMatrixPayload n n c.unpair.1).bind fun T =>
    (decodeRationalMatrixPayload n n c.unpair.2.unpair.1).bind fun U =>
      (decodeRationalVectorPayload n c.unpair.2.unpair.2).map fun pivots => (T,U,pivots)

private theorem decodeRationalFactorPayload_eq (n c : ℕ) : decodeRationalFactorPayload n c =
    (decodeRationalMatrixPayload n n c.unpair.1).bind (fun T =>
      (decodeRationalMatrixPayload n n c.unpair.2.unpair.1).bind fun U =>
        (decodeRationalVectorPayload n c.unpair.2.unpair.2).map fun p => (T,U,p)) := rfl

theorem primrec_decodeRationalFactorPayload : Primrec₂ decodeRationalFactorPayload := by
  let X := ℕ × ℕ
  let Y := X × MatrixCode
  let Z := Y × MatrixCode
  have hn : Primrec (fun x : X => x.1) := Primrec.fst
  have hc : Primrec (fun x : X => x.2.unpair) := Primrec.unpair.comp Primrec.snd
  have ht := primrec_decodeRationalMatrixPayload.comp (hn.pair (hn.pair (Primrec.fst.comp hc)))
  have hrest := Primrec.unpair.comp (Primrec.snd.comp hc)
  have hu := primrec_decodeRationalMatrixPayload.comp (hn.pair (hn.pair (Primrec.fst.comp hrest)))
  have hp := primrec_decodeRationalVectorPayload.comp hn (Primrec.snd.comp hrest)
  let Q := Z × List ℕ
  have hT : Primrec (fun z : Q => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hU : Primrec (fun z : Q => z.1.2) := Primrec.snd.comp Primrec.fst
  have hP : Primrec (fun z : Q => z.2) := Primrec.snd
  have hout : Primrec₂ (fun (z : Z) (p : List ℕ) => (z.1.2,z.2,p)) :=
    (hT.pair (hU.pair hP)).to₂
  have hmap := Primrec.option_map (hp.comp (Primrec.fst.comp Primrec.fst)) hout
  have hbody : Primrec₂ (fun (x : X) (T : MatrixCode) =>
      (decodeRationalMatrixPayload x.1 x.1 x.2.unpair.2.unpair.1).bind fun U =>
        (decodeRationalVectorPayload x.1 x.2.unpair.2.unpair.2).map fun p => (T,U,p)) :=
    (Primrec.option_bind (hu.comp (Primrec.fst : Primrec (Prod.fst : Y → X))) hmap.to₂).to₂
  exact ((Primrec.option_bind ht hbody).of_eq (fun x => (decodeRationalFactorPayload_eq x.1 x.2).symm)).to₂

abbrev GaussianGramPayloadCode := ℕ × FactorPayloadCode

/-- Decode the rational bound and the factor on the realified index set. -/
def decodeGaussianGramPayload (n c : ℕ) : Option GaussianGramPayloadCode :=
  bif rationalWordValid c.unpair.1 then
    (decodeRationalFactorPayload n c.unpair.2).map (Prod.mk c.unpair.1)
  else none

theorem primrec_decodeGaussianGramPayload : Primrec₂ decodeGaussianGramPayload := by
  let X := ℕ × ℕ
  have hc : Primrec (fun x : X => x.2.unpair) := Primrec.unpair.comp Primrec.snd
  have hb := Primrec.fst.comp hc
  have hf := primrec_decodeRationalFactorPayload.comp Primrec.fst (Primrec.snd.comp hc)
  have ho : Primrec₂ (fun (x : X) (p : FactorPayloadCode) => (x.2.unpair.1,p)) :=
    Primrec₂.pair.comp₂ (hb.comp₂ Primrec₂.left) Primrec₂.right
  exact (Primrec.cond (primrec_rationalDecode_isSome.comp hb) (Primrec.option_map hf ho) (Primrec.const none)).to₂

@[instance_reducible] private def rationalMatrixEncodable (I J : Type*) [Fintype I] [Fintype J] [Encodable I] [Encodable J] :
    Encodable (Matrix I J ℚ) :=
  Encodable.ofLeftInverse (fun A : Matrix I J ℚ => fun i j => A i j) Matrix.of (fun _ => rfl)

@[instance_reducible] private def rationalFactorEncodable (I : Type*) [Fintype I] [Encodable I] : Encodable (RationalFactor I) :=
  let _ : Encodable (Matrix I I ℚ) := rationalMatrixEncodable I I
  Encodable.ofLeftInverse (fun c => (c.transform,c.leftInverse,c.pivots))
    (fun p : Matrix I I ℚ × Matrix I I ℚ × (I → ℚ) => ⟨p.1,p.2.1,p.2.2⟩) (fun ⟨_,_,_⟩ => rfl)

/-- The factor code embedded in `gaussianGramWitnessEncodable`. -/
def encodeRationalFactor (I : Type*) [Fintype I] [Encodable I] (c : RationalFactor I) : ℕ :=
  @encode _ (rationalFactorEncodable I) c

private def finiteArrowView {I β : Type*} [Fintype I] [Encodable I] (f : I → β) : Fin (Fintype.card I) → β :=
  fun i => f (Encodable.fintypeEquivFin.symm i)

private theorem encode_finiteArrow {I β : Type*} [Fintype I] [Encodable I] [Encodable β] (f : I → β) :
    @encode _ Encodable.fintypeArrowOfEncodable f =
      @encode _ (Encodable.finPi _ (fun _ => β)) (finiteArrowView f) := rfl

theorem decodeRationalVectorPayload_encode {I : Type*} [Fintype I] [Encodable I] (a : I → ℚ) :
    decodeRationalVectorPayload (Fintype.card I) (@encode _ Encodable.fintypeArrowOfEncodable a) =
      some (List.ofFn (fun i => encode (finiteArrowView a i))) := by
  rw [decodeRationalVectorPayload,encode_finiteArrow,decodeTaggedFields_encode,Option.bind_some]
  have hv : (List.ofFn fun i => encode (finiteArrowView a i)).all rationalWordValid = true := by
    simp only [List.all_eq_true,List.mem_ofFn']
    rintro x ⟨i,rfl⟩
    simp [rationalWordValid,encodek]
  rw [hv,Bool.cond_true]

private theorem mapM_ofFn_some {α β : Type*} {n : ℕ} (f : Fin n → α) (g : α → Option β)
    (v : Fin n → β) (h : ∀ i, g (f i) = some (v i)) : (List.ofFn f).mapM g = some (List.ofFn v) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,List.mapM_cons,h,ih _ _ (fun i => h i.succ)]

private theorem encode_rationalMatrix_arrow {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
    (A : Matrix I J ℚ) : @encode _ (rationalMatrixEncodable I J) A =
      @encode _ (@Encodable.finPi (Fintype.card I) (fun _ => J → ℚ)
        (fun _ => @Encodable.fintypeArrowOfEncodable J ℚ _ _ _)) (finiteArrowView fun i j => A i j) := rfl

theorem decodeRationalMatrixPayload_encode {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
    (A : Matrix I J ℚ) : decodeRationalMatrixPayload (Fintype.card I) (Fintype.card J)
      (@encode _ (rationalMatrixEncodable I J) A) = some (encodeMatrix
        (A.submatrix (Encodable.fintypeEquivFin (α := I)).symm (Encodable.fintypeEquivFin (α := J)).symm)) := by
  let _ : Encodable (J → ℚ) := Encodable.fintypeArrowOfEncodable
  rw [decodeRationalMatrixPayload,encode_rationalMatrix_arrow,decodeTaggedFields_encode,Option.bind_some]
  rw [mapM_ofFn_some _ _ _ (fun i => decodeRationalVectorPayload_encode (finiteArrowView (fun i j => A i j) i))]
  rfl

/-- The two ordered matrices and the pivots associated to a typed factor. -/
def encodedOrderedFactor {I : Type*} [Fintype I] [Encodable I] (c : RationalFactor I) : FactorPayloadCode :=
  (encodeMatrix (c.transform.submatrix (fintypeEquivFin (α := I)).symm (fintypeEquivFin (α := I)).symm),
    encodeMatrix (c.leftInverse.submatrix (fintypeEquivFin (α := I)).symm (fintypeEquivFin (α := I)).symm),
    List.ofFn (fun i => encode (finiteArrowView c.pivots i)))

theorem decodeRationalFactorPayload_encode {I : Type*} [Fintype I] [Encodable I] (c : RationalFactor I) :
    decodeRationalFactorPayload (Fintype.card I) (encodeRationalFactor I c) = some (encodedOrderedFactor c) := by
  change decodeRationalFactorPayload _ (Nat.pair (@encode _ (rationalMatrixEncodable I I) c.transform)
    (Nat.pair (@encode _ (rationalMatrixEncodable I I) c.leftInverse)
      (@encode _ Encodable.fintypeArrowOfEncodable c.pivots))) = _
  rw [decodeRationalFactorPayload,Nat.unpair_pair,Nat.unpair_pair,decodeRationalMatrixPayload_encode c.transform,
    Option.bind_some,decodeRationalMatrixPayload_encode c.leftInverse,Option.bind_some,
    decodeRationalVectorPayload_encode c.pivots]
  rfl

/-- Put a Gaussian witness into the coded format used by the weighted Gram checker. -/
def encodedOrderedGram {I : Type*} [Fintype I] [Encodable I] (c : GaussianGramWitness I) : GaussianGramPayloadCode :=
  (encode c.bound,encodedOrderedFactor c.factor)

theorem decodeGaussianGramPayload_encode {I : Type} [Fintype I] [Encodable I] (c : GaussianGramWitness I) :
    decodeGaussianGramPayload (Fintype.card (I ⊕ I)) (@encode _ gaussianGramWitnessEncodable c) =
      some (encodedOrderedGram c) := by
  change decodeGaussianGramPayload _ (Nat.pair (encode c.bound) (encodeRationalFactor (I ⊕ I) c.factor)) = _
  rw [decodeGaussianGramPayload,Nat.unpair_pair,decodeRationalFactorPayload_encode]
  simp [rationalWordValid,encodedOrderedGram,encodek]

theorem decodeRationalVectorPayload_some_valid {n c : ℕ} {a : List ℕ}
    (h : decodeRationalVectorPayload n c = some a) :
    a.length = n ∧ ∀ x ∈ a, (decode (α := ℚ) x).isSome = true := by
  obtain ⟨l,hl,hvalid⟩ := Option.bind_eq_some_iff.mp h
  cases hv : l.all rationalWordValid with
  | false => simp [hv] at hvalid
  | true =>
    have he : l = a := by simpa [hv] using hvalid
    subst a
    exact ⟨decodeTaggedFields_some_length hl,List.all_eq_true.mp hv⟩

private theorem rationalVectorPayload_exists {I : Type*} [Fintype I] [Encodable I] {c : ℕ} {a : List ℕ}
    (h : decodeRationalVectorPayload (Fintype.card I) c = some a) :
    ∃ f : I → ℚ, @encode _ Encodable.fintypeArrowOfEncodable f = c := by
  obtain ⟨l,hl,hvalid⟩ := Option.bind_eq_some_iff.mp h
  have hv : l.all rationalWordValid = true := by cases hh : l.all rationalWordValid <;> simp_all
  have ht (x : ℕ) (hx : x ∈ l) : ∃ q : ℚ, encode q = x := by
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hv x hx)
    exact ⟨q,encode_rat_of_decode hq⟩
  obtain ⟨f,hf,_⟩ := reconstructTaggedFields (β := ℚ) hl ht
  let g (i : I) := f ((fintypeEquivFin (α := I)) i)
  have he : finiteArrowView g = f := by funext i; simp [finiteArrowView,g]
  exact ⟨g,by rw [encode_finiteArrow,he,hf]⟩

private theorem mapM_some_of_mem {α β : Type*} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some y =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨y,ha⟩
      · cases hs : xs.mapM f with
        | none => simp [ha,hs] at h
        | some z => exact ih hs hmem

private theorem rationalMatrixPayload_exists {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
    {c : ℕ} {A : MatrixCode}
    (h : decodeRationalMatrixPayload (Fintype.card I) (Fintype.card J) c = some A) :
    ∃ M : Matrix I J ℚ, @encode _ (rationalMatrixEncodable I J) M = c := by
  let _ : Encodable (J → ℚ) := Encodable.fintypeArrowOfEncodable
  obtain ⟨rows,hrows,hA⟩ := Option.bind_eq_some_iff.mp h
  have hval (code : ℕ) (hc : code ∈ rows) : ∃ row : J → ℚ, encode row = code := by
    obtain ⟨l,hl⟩ := mapM_some_of_mem hA hc
    exact rationalVectorPayload_exists hl
  obtain ⟨f,hf,_⟩ := reconstructTaggedFields hrows hval
  let M : Matrix I J ℚ := Matrix.of (fun i => f ((fintypeEquivFin (α := I)) i))
  have heq : finiteArrowView (fun i j => M i j) = f := by
    funext i j
    simp [finiteArrowView,M]
  exact ⟨M,by rw [encode_rationalMatrix_arrow,heq,hf]⟩

private theorem rationalFactorPayload_exists {I : Type*} [Fintype I] [Encodable I] {c : ℕ} {p : FactorPayloadCode}
    (h : decodeRationalFactorPayload (Fintype.card I) c = some p) : ∃ X : RationalFactor I, encodeRationalFactor I X = c := by
  obtain ⟨T,hT,hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨U,hU,hp⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨T',hT'⟩ := rationalMatrixPayload_exists (I := I) (J := I) hT
  obtain ⟨U',hU'⟩ := rationalMatrixPayload_exists (I := I) (J := I) hU
  obtain ⟨v',hv'⟩ := rationalVectorPayload_exists (I := I) hv
  refine ⟨⟨T',U',v'⟩,?_⟩
  change Nat.pair (@encode _ (rationalMatrixEncodable I I) T')
    (Nat.pair (@encode _ (rationalMatrixEncodable I I) U') (@encode _ Encodable.fintypeArrowOfEncodable v')) = c
  rw [hT',hU',hv',Nat.pair_unpair,Nat.pair_unpair]

theorem decodeRationalMatrixPayload_some_valid (m n c : ℕ) (A : MatrixCode)
    (h : decodeRationalMatrixPayload m n c = some A) : matrixValidCode m n A = true := by
  have hm : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨M,hM⟩ := rationalMatrixPayload_exists (I := Fin m) (J := Fin n) (by rwa [hm,hn])
  have hcode := decodeRationalMatrixPayload_encode M
  rw [hM] at hcode
  have hh : decodeRationalMatrixPayload (Fintype.card (Fin m)) (Fintype.card (Fin n)) c = some A := by
    simpa only [hm,hn] using h
  rw [Option.some.inj (hh.symm.trans hcode)]
  simpa only [hm,hn] using matrixValidCode_encode
      (M.submatrix (fintypeEquivFin (α := Fin m)).symm (fintypeEquivFin (α := Fin n)).symm)

private theorem canonical_rat : CanonicalCode ℚ := fun _ _ h => encode_rat_of_decode h

theorem decodeRationalFinPiPayload_eq_decode (n c : ℕ) : decodeRationalVectorPayload n c =
    (@decode (Fin n → ℚ) (Encodable.finPi n (fun _ => ℚ)) c).map (fun f => List.ofFn (fun i => encode (f i))) := by
  let e : Encodable (Fin n → ℚ) := Encodable.finPi n _
  change _ = (@decode _ e c).map _
  cases hd : @decode _ e c with
  | none =>
    cases hp : decodeRationalVectorPayload n c with
    | none => rfl
    | some a =>
      obtain ⟨l,hl,hvalid⟩ := Option.bind_eq_some_iff.mp hp
      have hv : l.all rationalWordValid = true := by cases hh : l.all rationalWordValid <;> simp_all
      have hx (x : ℕ) (hx : x ∈ l) : ∃ q : ℚ, encode q = x := by
        obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hv x hx)
        exact ⟨q,encode_rat_of_decode hq⟩
      obtain ⟨f,hf,_⟩ := reconstructTaggedFields (β := ℚ) hl hx
      have hh := @encodek _ e f
      change @encode _ e f = c at hf
      rw [hf,hd] at hh
      contradiction
  | some f =>
    have he := canonical_finPi (fun _ : Fin n => canonical_rat) c f hd
    rw [← he,decodeRationalVectorPayload,decodeTaggedFields_encode,Option.bind_some,Option.map_some]
    have hv : (List.ofFn fun i => encode (f i)).all rationalWordValid = true := by
      simp only [List.all_eq_true,List.mem_ofFn']
      rintro x ⟨i,rfl⟩
      simp [rationalWordValid,encodek]
    rw [hv,Bool.cond_true]

private theorem canonical_rationalMatrix {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J] :
    @CanonicalCode (Matrix I J ℚ) (rationalMatrixEncodable I J) := by
  let _ : Encodable (J → ℚ) := Encodable.fintypeArrowOfEncodable
  let _ : Encodable (I → J → ℚ) := Encodable.fintypeArrowOfEncodable
  exact canonical_inverse (fun M : Matrix I J ℚ => fun i j => M i j) Matrix.of (fun _ => rfl) (fun _ => rfl)
    (canonical_fintypeArrow (canonical_fintypeArrow canonical_rat))

private theorem canonical_rationalFactor {I : Type*} [Fintype I] [Encodable I] :
    @CanonicalCode (RationalFactor I) (rationalFactorEncodable I) := by
  let _ : Encodable (Matrix I I ℚ) := rationalMatrixEncodable I I
  exact canonical_inverse (fun c : RationalFactor I => (c.transform,c.leftInverse,c.pivots))
    (fun p => ⟨p.1,p.2.1,p.2.2⟩) (fun ⟨_,_,_⟩ => rfl) (fun ⟨_,_,_⟩ => rfl)
    (canonical_prod canonical_rationalMatrix (canonical_prod canonical_rationalMatrix (canonical_fintypeArrow canonical_rat)))

private theorem canonical_gaussianGram {I : Type} [Fintype I] [Encodable I] :
    @CanonicalCode (GaussianGramWitness I) gaussianGramWitnessEncodable := by
  let _ : Encodable (RationalFactor (I ⊕ I)) := rationalFactorEncodable (I ⊕ I)
  exact canonical_inverse (fun c : GaussianGramWitness I => (c.bound,c.factor)) (fun p => ⟨p.1,p.2⟩)
    (fun ⟨_,_⟩ => rfl) (fun ⟨_,_⟩ => rfl) (canonical_prod canonical_rat canonical_rationalFactor)

private theorem gaussianGramPayload_exists {I : Type} [Fintype I] [Encodable I] {c : ℕ} {p : GaussianGramPayloadCode}
    (h : decodeGaussianGramPayload (Fintype.card (I ⊕ I)) c = some p) :
    ∃ x : GaussianGramWitness I, @encode _ gaussianGramWitnessEncodable x = c := by
  unfold decodeGaussianGramPayload at h
  cases hv : rationalWordValid c.unpair.1 with
  | false => simp [hv] at h
  | true =>
    have hr : (decode (α := ℚ) c.unpair.1).isSome = true := hv
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hr
    have hm : (decodeRationalFactorPayload (Fintype.card (I ⊕ I)) c.unpair.2).map
      (Prod.mk c.unpair.1) = some p := by simpa only [hv,Bool.cond_true] using h
    obtain ⟨_,hp,_⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨factor,hfactor⟩ := rationalFactorPayload_exists (I := I ⊕ I) hp
    refine ⟨⟨b,factor⟩,?_⟩
    change Nat.pair (encode b) (encodeRationalFactor _ factor) = c
    rw [encode_rat_of_decode hb,hfactor,Nat.pair_unpair]

theorem decodeRationalVectorPayload_eq_decode {I : Type*} [Fintype I] [Encodable I] (c : ℕ) :
    decodeRationalVectorPayload (Fintype.card I) c =
      (@decode (I → ℚ) Encodable.fintypeArrowOfEncodable c).map (fun f => List.ofFn (fun i => encode (finiteArrowView f i))) := by
  cases hd : @decode (I → ℚ) Encodable.fintypeArrowOfEncodable c with
  | none =>
    cases hp : decodeRationalVectorPayload (Fintype.card I) c with
    | none => rfl
    | some a =>
      obtain ⟨f,hf⟩ := rationalVectorPayload_exists (I := I) hp
      rw [← hf,encodek] at hd
      contradiction
  | some f => rw [← canonical_fintypeArrow canonical_rat c f hd,decodeRationalVectorPayload_encode,Option.map_some]

theorem decodeRationalMatrixPayload_eq_decode {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J] (c : ℕ) :
    decodeRationalMatrixPayload (Fintype.card I) (Fintype.card J) c =
      (@decode _ (rationalMatrixEncodable I J) c).map (fun A => encodeMatrix
        (A.submatrix (fintypeEquivFin (α := I)).symm (fintypeEquivFin (α := J)).symm)) := by
  cases hd : @decode _ (rationalMatrixEncodable I J) c with
  | none =>
    cases hp : decodeRationalMatrixPayload (Fintype.card I) (Fintype.card J) c with
    | none => rfl
    | some a =>
      obtain ⟨A,hA⟩ := rationalMatrixPayload_exists (I := I) (J := J) hp
      have hh := @encodek _ (rationalMatrixEncodable I J) A
      rw [hA,hd] at hh
      contradiction
  | some A => rw [← canonical_rationalMatrix c A hd,decodeRationalMatrixPayload_encode,Option.map_some]

theorem decodeRationalFactorPayload_eq_decode {I : Type*} [Fintype I] [Encodable I] (c : ℕ) :
    decodeRationalFactorPayload (Fintype.card I) c =
      (@decode _ (rationalFactorEncodable I) c).map encodedOrderedFactor := by
  cases hd : @decode _ (rationalFactorEncodable I) c with
  | none =>
    cases hp : decodeRationalFactorPayload (Fintype.card I) c with
    | none => rfl
    | some a =>
      obtain ⟨A,hA⟩ := rationalFactorPayload_exists (I := I) hp
      change @encode _ (rationalFactorEncodable I) A = c at hA
      have hh := @encodek _ (rationalFactorEncodable I) A
      rw [hA,hd] at hh
      contradiction
  | some A =>
    have h := canonical_rationalFactor c A hd
    change encodeRationalFactor I A = c at h
    rw [← h,decodeRationalFactorPayload_encode,Option.map_some]

/-- Exact agreement between the code-level witness decoder and the actual
`gaussianGramWitnessEncodable` decoder, including malformed payloads. -/
theorem decodeGaussianGramPayload_eq_decode {I : Type} [Fintype I] [Encodable I] (c : ℕ) :
    decodeGaussianGramPayload (Fintype.card (I ⊕ I)) c =
      (@decode (GaussianGramWitness I) gaussianGramWitnessEncodable c).map encodedOrderedGram := by
  cases hd : @decode (GaussianGramWitness I) gaussianGramWitnessEncodable c with
  | none =>
    cases hp : decodeGaussianGramPayload (Fintype.card (I ⊕ I)) c with
    | none => rfl
    | some a =>
      obtain ⟨x,hx⟩ := gaussianGramPayload_exists (I := I) hp
      have hh := @encodek _ gaussianGramWitnessEncodable x
      rw [hx,hd] at hh
      contradiction
  | some A => rw [← canonical_gaussianGram c A hd,decodeGaussianGramPayload_encode,Option.map_some]

/-- Decode a fixed-length, tagged array of Gram witnesses, using one
dimension for their realified matrices. -/
def decodeGaussianGramArrayPayload (n k c : ℕ) : Option (List GaussianGramPayloadCode) :=
  (decodeTaggedFields k c).bind (fun a => a.mapM (decodeGaussianGramPayload n))

private theorem decodeGaussianGramArrayPayload_eq (n k c : ℕ) : decodeGaussianGramArrayPayload n k c =
    (decodeTaggedFields k c).bind (fun a => a.mapM (decodeGaussianGramPayload n)) := rfl

private theorem primrec_decodeGramArrayValues : Primrec₂
    (fun (n : ℕ) (a : List ℕ) => a.mapM (decodeGaussianGramPayload n)) := by
  let X := ℕ × List ℕ
  have hd : Primrec₂ (fun (x : X) (c : ℕ) => decodeGaussianGramPayload x.1 c) :=
    primrec_decodeGaussianGramPayload.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right
  exact (primrec_listMapM (Primrec.snd : Primrec (Prod.snd : X → List ℕ)) hd).to₂

theorem primrec_decodeGaussianGramArrayPayload : Primrec (fun x : ℕ × ℕ × ℕ =>
    decodeGaussianGramArrayPayload x.1 x.2.1 x.2.2) := by
  let X := ℕ × ℕ × ℕ
  have ha : Primrec (fun x : X => decodeTaggedFields x.2.1 x.2.2) :=
    primrec_decodeTaggedFields.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hm : Primrec₂ (fun (x : X) (l : List ℕ) => l.mapM (decodeGaussianGramPayload x.1)) :=
    primrec_decodeGramArrayValues.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right
  exact (Primrec.option_bind ha hm).of_eq (fun x => (decodeGaussianGramArrayPayload_eq x.1 x.2.1 x.2.2).symm)

theorem decodeGaussianGramArrayPayload_encode {I : Type} [Fintype I] [Encodable I] {k : ℕ}
    (a : Fin k → GaussianGramWitness I) : decodeGaussianGramArrayPayload (Fintype.card (I ⊕ I)) k
      (@encode _ (@Encodable.finPi k (fun _ => GaussianGramWitness I) (fun _ => gaussianGramWitnessEncodable)) a) =
      some (List.ofFn (fun i => encodedOrderedGram (a i))) := by
  let _ : Encodable (GaussianGramWitness I) := gaussianGramWitnessEncodable
  rw [decodeGaussianGramArrayPayload,decodeTaggedFields_encode,Option.bind_some]
  exact mapM_ofFn_some _ _ _ (fun _ => decodeGaussianGramPayload_encode _)

theorem decodeGaussianGramArrayPayload_eq_decode {I : Type} [Fintype I] [Encodable I] (k c : ℕ) :
    decodeGaussianGramArrayPayload (Fintype.card (I ⊕ I)) k c =
      (@decode _ (@Encodable.finPi k (fun _ => GaussianGramWitness I) (fun _ => gaussianGramWitnessEncodable)) c).map
        (fun a => List.ofFn (fun i => encodedOrderedGram (a i))) := by
  let _ : Encodable (GaussianGramWitness I) := gaussianGramWitnessEncodable
  let e : Encodable (Fin k → GaussianGramWitness I) := Encodable.finPi k _
  change _ = (@decode _ e c).map _
  cases hd : @decode _ e c with
  | none =>
    cases hp : decodeGaussianGramArrayPayload (Fintype.card (I ⊕ I)) k c with
    | none => rfl
    | some l =>
      obtain ⟨a,ha,hm⟩ := Option.bind_eq_some_iff.mp hp
      have hx (code : ℕ) (hc : code ∈ a) : ∃ x : GaussianGramWitness I, encode x = code := by
        obtain ⟨p,hp⟩ := mapM_some_of_mem hm hc
        exact gaussianGramPayload_exists (I := I) hp
      obtain ⟨v,hv,_⟩ := reconstructTaggedFields ha hx
      have hh := @encodek _ e v
      change @encode _ e v = c at hv
      rw [hv,hd] at hh
      contradiction
  | some v =>
    have h := canonical_finPi (fun _ : Fin k => canonical_gaussianGram (I := I)) c v hd
    rw [← h,decodeGaussianGramArrayPayload_encode,Option.map_some]

end PeriodicAcoustic.Inertia.R159
