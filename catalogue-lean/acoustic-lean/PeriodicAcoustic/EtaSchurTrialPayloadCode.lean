import PeriodicAcoustic.EtaTrialSetCode
import PeriodicAcoustic.GaussianTrialMatrixCode
import PeriodicAcoustic.RationalSchurSearch

/-! Decode standard finite-function payloads and the two dependent trial
matrices in the coordinate order of `schurTrialEncodable`. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable Matrix GaussianRat RationalTrigTensor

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

private theorem rawList_injective : Function.Injective rawList := by
  intro x y h
  exact (Denumerable.encode_ofNat (α := List ℕ) x).symm.trans
    ((congrArg (fun l : List ℕ => encode l) h).trans (Denumerable.encode_ofNat y))

private theorem rawList_encode_finPi {n : ℕ} {β : Type*} [Encodable β] (f : Fin n → β) :
    rawList (@encode _ (Encodable.finPi n (fun _ => β)) f) =
      List.ofFn (fun i => Nat.pair i.1 (encode (f i))) := by
  have he : @encode _ (Encodable.finPi n (fun _ => β)) f =
      encode (List.Vector.toList (List.Vector.ofFn (fun i : Fin n => (⟨i,f i⟩ : Σ _ : Fin n, β)))) := rfl
  rw [he,List.Vector.toList_ofFn]
  rw [rawList_encode,List.map_ofFn]
  rfl

private def tagsCorrect (n : ℕ) (a : List ℕ) : Bool :=
  (a.length == n) && (List.range n).all fun i => (a.getD i 0).unpair.1 == i

/-- Validate the literal positional tags and remove them, retaining each
encoded value for its own type-specific validation. -/
def decodeTaggedFields (n c : ℕ) : Option (List ℕ) :=
  let a := rawList c
  bif tagsCorrect n a then some (a.map fun w => w.unpair.2) else none

theorem primrec_decodeTaggedFields : Primrec₂ decodeTaggedFields := by
  let X := ℕ × ℕ
  have ha : Primrec (fun x : X => rawList x.2) := primrec_rawList.comp Primrec.snd
  have hn : Primrec (fun x : X => x.1) := Primrec.fst
  have hi : Primrec (fun p : X × ℕ => p.2) := Primrec.snd
  have hget := (Primrec.list_getD 0).comp (ha.comp Primrec.fst) hi
  have htag := Primrec.beq.comp (Primrec.fst.comp (Primrec.unpair.comp hget)) hi
  have hshape := Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp ha) hn)
    (primrec_listAll (Primrec.list_range.comp hn) htag.to₂)
  have hfields := Primrec.list_map ha (Primrec.snd.comp (Primrec.unpair.comp hi)).to₂
  exact (Primrec.cond hshape (Primrec.option_some_iff.mpr hfields) (Primrec.const none)).to₂

theorem decodeTaggedFields_encode {n : ℕ} {β : Type*} [Encodable β] (f : Fin n → β) :
    decodeTaggedFields n (@encode _ (Encodable.finPi n (fun _ => β)) f) =
      some (List.ofFn fun i => encode (f i)) := by
  unfold decodeTaggedFields
  rw [rawList_encode_finPi]
  have h : tagsCorrect n (List.ofFn fun i => Nat.pair i.1 (encode (f i))) = true := by
    simp only [tagsCorrect,List.length_ofFn,beq_self_eq_true,Bool.true_and,List.all_eq_true,List.mem_range]
    intro i hi
    simp [List.getD_eq_getElem?_getD,hi]
  simp [h,List.map_ofFn,Function.comp_def]

theorem decodeTaggedFields_some_length {n c : ℕ} {l : List ℕ} (h : decodeTaggedFields n c = some l) :
    l.length = n := by
  unfold decodeTaggedFields at h
  cases ht : tagsCorrect n (rawList c) with
  | false => simp [ht] at h
  | true =>
    have hl : (rawList c).map (fun w => w.unpair.2) = l := by simpa [ht] using h
    have hv := ht
    simp only [tagsCorrect,Bool.and_eq_true,beq_iff_eq] at hv
    simpa [← hl] using hv.1

theorem reconstructTaggedFields {β : Type*} [Encodable β] {n c : ℕ} {l : List ℕ}
    (h : decodeTaggedFields n c = some l) (hval : ∀ x ∈ l, ∃ z : β, encode z = x) :
    ∃ (f : Fin n → β), @encode _ (Encodable.finPi n (fun _ => β)) f = c ∧
      (List.ofFn fun i => encode (f i)) = l := by
  classical
  have hn := decodeTaggedFields_some_length h
  let f (i : Fin n) : β := Classical.choose (hval l[i.1] (List.getElem_mem (by simp [hn])))
  have hf (i : Fin n) : encode (f i) = l[i.1] := Classical.choose_spec (hval _ (List.getElem_mem _))
  have he : (List.ofFn fun i => encode (f i)) = l := by
    apply List.ext_getElem (by simpa using hn.symm)
    intro i hi _
    simpa only [List.getElem_ofFn] using hf ⟨i,by simpa using hi⟩
  refine ⟨f,rawList_injective ?_,he⟩
  rw [rawList_encode_finPi]
  unfold decodeTaggedFields at h
  cases ht : tagsCorrect n (rawList c) with
  | false => simp [ht] at h
  | true =>
    have hl : (rawList c).map (fun w => w.unpair.2) = l := by simpa [ht] using h
    have htag : ∀ i < n, ((rawList c).getD i 0).unpair.1 = i := by
      have hh := ht
      simp only [tagsCorrect,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at hh
      exact hh.2
    apply List.ext_getElem (by simpa [← hl] using hn.symm)
    intro i hi hj
    have hii : i < n := by simpa using hi
    have hword : l[i] = ((rawList c)[i]).unpair.2 := by simp [← hl]
    have hnat : ((rawList c)[i]).unpair.1 = i := by
      simpa [List.getD_eq_getElem?_getD,hj] using htag i hii
    rw [List.getElem_ofFn,hf,hword]
    exact (congrArg (fun t => Nat.pair t ((rawList c)[i]).unpair.2) hnat.symm).trans (Nat.pair_unpair _)

@[instance_reducible] private def gaussEncodable : Encodable GaussianRat :=
  Encodable.ofLeftInverse (fun z => (z.re,z.im)) (fun p : ℚ × ℚ => ⟨p.1,p.2⟩) (fun ⟨_,_⟩ => rfl)

@[instance_reducible] private def gaussMatrixEncodable (I J : Type*) [Fintype I] [Fintype J] [Encodable I] [Encodable J] :
    Encodable (Matrix I J GaussianRat) :=
  let _ : Encodable GaussianRat := gaussEncodable
  Encodable.ofLeftInverse (fun M : Matrix I J GaussianRat => fun i j => M i j) Matrix.of (fun _ => rfl)

private def finiteArrowView {I β : Type*} [Fintype I] [Encodable I] (f : I → β) : Fin (Fintype.card I) → β :=
  fun i => f (Encodable.fintypeEquivFin.symm i)

private theorem encode_finiteArrow {I β : Type*} [Fintype I] [Encodable I] [Encodable β] (f : I → β) :
    @encode _ Encodable.fintypeArrowOfEncodable f =
      @encode _ (Encodable.finPi _ (fun _ => β)) (finiteArrowView f) := rfl

private def gaussianWordValid (c : ℕ) : Bool :=
  (decode (α := ℚ) c.unpair.1).isSome && (decode (α := ℚ) c.unpair.2).isSome

private theorem primrec_gaussianWordValid : Primrec gaussianWordValid :=
  Primrec.and.comp (primrec_rationalDecode_isSome.comp (Primrec.fst.comp Primrec.unpair))
    (primrec_rationalDecode_isSome.comp (Primrec.snd.comp Primrec.unpair))

private theorem gaussianWordValid_encode (z : GaussianRat) :
    gaussianWordValid (@encode _ gaussEncodable z) = true := by
  change gaussianWordValid (Nat.pair (encode z.re) (encode z.im)) = true
  simp [gaussianWordValid,encodek]

private theorem gaussianWordValid_exists {c : ℕ} (h : gaussianWordValid c = true) :
    ∃ z : GaussianRat, @encode _ gaussEncodable z = c := by
  simp only [gaussianWordValid,Bool.and_eq_true] at h
  obtain ⟨hr,hi⟩ := h
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hi
  refine ⟨⟨r,i⟩,?_⟩
  change Nat.pair (encode r) (encode i) = c
  rw [encode_rat_of_decode hr,encode_rat_of_decode hi,Nat.pair_unpair]

private def decodeGaussianRow (n c : ℕ) : Option (List Code) :=
  (decodeTaggedFields n c).bind fun l =>
    bif l.all gaussianWordValid then some (l.map Nat.unpair) else none

private theorem primrec_decodeGaussianRow : Primrec₂ decodeGaussianRow := by
  let X := ℕ × ℕ
  have he : Primrec (fun p : X × List ℕ => p.2.all gaussianWordValid) :=
    primrec_listAll Primrec.snd (primrec_gaussianWordValid.comp Primrec.snd).to₂
  have hu : Primrec (fun p : X × List ℕ => p.2.map Nat.unpair) :=
    Primrec.list_map Primrec.snd (Primrec.unpair.comp Primrec.snd).to₂
  exact (Primrec.option_bind (primrec_decodeTaggedFields.comp Primrec.fst Primrec.snd)
    (Primrec.cond he (Primrec.option_some_iff.mpr hu) (Primrec.const none)).to₂).to₂

private theorem decodeGaussianRow_encode {J : Type*} [Encodable J] [Fintype J] (row : J → GaussianRat) :
    decodeGaussianRow (Fintype.card J) (@encode _ (@Encodable.fintypeArrowOfEncodable J GaussianRat _ _ gaussEncodable) row) =
      some (List.ofFn (fun i => encodeCode (finiteArrowView row i))) := by
  let _ : Encodable GaussianRat := gaussEncodable
  rw [decodeGaussianRow,encode_finiteArrow,decodeTaggedFields_encode]
  have ha : (List.ofFn fun i => encode (finiteArrowView row i)).all gaussianWordValid = true := by
    simp only [List.all_eq_true,List.mem_ofFn']
    rintro x ⟨i,rfl⟩
    exact gaussianWordValid_encode (finiteArrowView row i)
  simp only [Option.bind_some,ha,Bool.cond_true,List.map_ofFn,Function.comp_def]
  congr 2
  funext i
  change (Nat.pair (encode (finiteArrowView row i).re) (encode (finiteArrowView row i).im)).unpair = _
  exact Nat.unpair_pair _ _

private theorem primrec_listMapM {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {xs : α → List β} {f : α → β → Option γ} (hx : Primrec xs) (hf : Primrec₂ f) :
    Primrec (fun x => (xs x).mapM (f x)) := by
  let Y := α × (β × Option (List γ))
  have hc : Primrec₂ (fun (y : Y) (b : γ) => y.2.2.map (List.cons b)) :=
    (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  have hf' : Primrec (fun y : Y => f y.1 y.2.1) := hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hstep := (Primrec.option_bind hf' hc).to₂
  refine (Primrec.list_foldr hx (Primrec.const (some [])) hstep).of_eq ?_
  intro x
  induction xs x with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons,List.mapM_cons]
    change (f x b).bind (fun z => (l.foldr _ (some [])).map (List.cons z)) = _
    rw [ih]
    cases hb : f x b <;> cases hl : l.mapM (f x) <;> rfl

private def splitGaussianRows (rs : List (List Code)) : GaussianMatrixCode :=
  (rs.map (fun r => r.map Prod.fst),rs.map (fun r => r.map Prod.snd))

private theorem primrec_splitGaussianRows : Primrec splitGaussianRows := by
  have hr : Primrec (fun r : List Code => r.map Prod.fst) := Primrec.list_map Primrec.id
    (Primrec.fst.comp Primrec.snd).to₂
  have hi : Primrec (fun r : List Code => r.map Prod.snd) := Primrec.list_map Primrec.id
    (Primrec.snd.comp Primrec.snd).to₂
  exact (Primrec.list_map Primrec.id (hr.comp Primrec.snd).to₂).pair
    (Primrec.list_map Primrec.id (hi.comp Primrec.snd).to₂)

/-- Decode the literal nested tagged matrix payload at its two dependent
dimensions. Each Gaussian entry must be a valid pair of rational codes. -/
def decodeGaussianMatrixPayload (m n c : ℕ) : Option GaussianMatrixCode :=
  (decodeTaggedFields m c).bind fun rows => (rows.mapM (decodeGaussianRow n)).map splitGaussianRows

theorem primrec_decodeGaussianMatrixPayload : Primrec (fun x : ℕ × ℕ × ℕ => decodeGaussianMatrixPayload x.1 x.2.1 x.2.2) := by
  let X := ℕ × ℕ × ℕ
  let Y := X × List ℕ
  have hr : Primrec (fun x : X => decodeTaggedFields x.1 x.2.2) :=
    primrec_decodeTaggedFields.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hd : Primrec₂ (fun (y : Y) (r : ℕ) => decodeGaussianRow y.1.2.1 r) :=
    (primrec_decodeGaussianRow.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd).to₂
  have hm := primrec_listMapM (Primrec.snd : Primrec (Prod.snd : Y → List ℕ)) hd
  exact Primrec.option_bind hr ((Primrec.option_map₁ primrec_splitGaussianRows).comp hm).to₂

private theorem encode_gaussMatrix_arrow {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
    (A : Matrix I J GaussianRat) : @encode _ (gaussMatrixEncodable I J) A =
      @encode _ (@Encodable.finPi (Fintype.card I) (fun _ => J → GaussianRat)
        (fun _ => @Encodable.fintypeArrowOfEncodable J GaussianRat _ _ gaussEncodable))
        (finiteArrowView fun i j => A i j) := rfl

private theorem mapM_ofFn_some {α β : Type*} {n : ℕ} (f : Fin n → α) (g : α → Option β)
    (v : Fin n → β) (h : ∀ i, g (f i) = some (v i)) : (List.ofFn f).mapM g = some (List.ofFn v) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,List.mapM_cons,h,ih _ _ (fun i => h i.succ)]

theorem decodeGaussianMatrixPayload_encode {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
    (A : Matrix I J GaussianRat) : decodeGaussianMatrixPayload (Fintype.card I) (Fintype.card J)
      (@encode _ (gaussMatrixEncodable I J) A) = some (encodeGaussianMatrix
        (A.submatrix (Encodable.fintypeEquivFin (α := I)).symm (Encodable.fintypeEquivFin (α := J)).symm)) := by
  let _ : Encodable GaussianRat := gaussEncodable
  let _ : Encodable (J → GaussianRat) := Encodable.fintypeArrowOfEncodable
  rw [decodeGaussianMatrixPayload,encode_gaussMatrix_arrow,decodeTaggedFields_encode,Option.bind_some]
  rw [mapM_ofFn_some _ _ _ (fun i => decodeGaussianRow_encode (finiteArrowView (fun i j => A i j) i))]
  simp [splitGaussianRows,encodeGaussianMatrix,RationalFactor.encodeMatrix,encodeCode,finiteArrowView,
    List.map_ofFn,Function.comp_def]

abbrev SchurTrialPayloadCode := GaussianMatrixCode × GaussianMatrixCode

/-- Decode the right `F×S` and left `S×F` payloads, in that order. -/
def decodeSchurTrialPayload (s f c : ℕ) : Option SchurTrialPayloadCode :=
  (decodeGaussianMatrixPayload f s c.unpair.1).bind fun r =>
    (decodeGaussianMatrixPayload s f c.unpair.2).map fun l => (r,l)

theorem primrec_decodeSchurTrialPayload : Primrec (fun x : ℕ × ℕ × ℕ => decodeSchurTrialPayload x.1 x.2.1 x.2.2) := by
  let X := ℕ × ℕ × ℕ
  have hs : Primrec (fun x : X => x.1) := Primrec.fst
  have hf : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun x : X => x.2.2.unpair) := Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
  have hr := primrec_decodeGaussianMatrixPayload.comp (hf.pair (hs.pair (Primrec.fst.comp hc)))
  have hl := primrec_decodeGaussianMatrixPayload.comp (hs.pair (hf.pair (Primrec.snd.comp hc)))
  have hp : Primrec₂ (fun (x : X) (r : GaussianMatrixCode) =>
      (decodeGaussianMatrixPayload x.1 x.2.1 x.2.2.unpair.2).map (Prod.mk r)) :=
    (Primrec.option_map (hl.comp Primrec.fst) (Primrec₂.pair.comp₂
      (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact Primrec.option_bind hr hp

/-- Express a typed trial in the row and column orders of its standard
dependent encoding. -/
def encodedOrderedTrial {S F : Finset Index} (X : SchurTrial S F) : SchurTrialPayloadCode :=
  (encodeGaussianMatrix (X.right.submatrix (Encodable.fintypeEquivFin (α := F)).symm
      (Encodable.fintypeEquivFin (α := S)).symm),
    encodeGaussianMatrix (X.left.submatrix (Encodable.fintypeEquivFin (α := S)).symm
      (Encodable.fintypeEquivFin (α := F)).symm))

theorem decodeSchurTrialPayload_encode {S F : Finset Index} (X : SchurTrial S F) :
    decodeSchurTrialPayload (Fintype.card S) (Fintype.card F) (@encode _ (schurTrialEncodable S F) X) =
      some (encodedOrderedTrial X) := by
  change decodeSchurTrialPayload _ _ (Nat.pair (@encode _ (gaussMatrixEncodable F S) X.right)
    (@encode _ (gaussMatrixEncodable S F) X.left)) = _
  rw [decodeSchurTrialPayload,Nat.unpair_pair,decodeGaussianMatrixPayload_encode X.right,Option.bind_some,
    decodeGaussianMatrixPayload_encode X.left]
  rfl

private theorem decodeGaussianRow_exists {J : Type*} [Fintype J] [Encodable J] {c : ℕ} {l : List Code}
    (h : decodeGaussianRow (Fintype.card J) c = some l) :
    ∃ row : J → GaussianRat, @encode _ (@Encodable.fintypeArrowOfEncodable J GaussianRat _ _ gaussEncodable) row = c := by
  let _ : Encodable GaussianRat := gaussEncodable
  obtain ⟨fields,hfields,hvalid⟩ := Option.bind_eq_some_iff.mp h
  have hv : fields.all gaussianWordValid = true := by
    cases hh : fields.all gaussianWordValid <;> simp_all
  obtain ⟨f,hf,_⟩ := reconstructTaggedFields (β := GaussianRat) hfields
    (fun x hx => gaussianWordValid_exists (List.all_eq_true.mp hv x hx))
  let row (j : J) := f ((fintypeEquivFin (α := J)) j)
  have heq : finiteArrowView row = f := by funext i; simp [finiteArrowView,row]
  exact ⟨row,by rw [encode_finiteArrow,heq,hf]⟩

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

theorem decodeGaussianMatrixPayload_exists {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
    {c : ℕ} {p : GaussianMatrixCode}
    (h : decodeGaussianMatrixPayload (Fintype.card I) (Fintype.card J) c = some p) :
    ∃ A : Matrix I J GaussianRat, @encode _ (gaussMatrixEncodable I J) A = c := by
  let _ : Encodable GaussianRat := gaussEncodable
  let _ : Encodable (J → GaussianRat) := Encodable.fintypeArrowOfEncodable
  obtain ⟨rows,hrows,hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs,hrs,_⟩ := Option.map_eq_some_iff.mp hm
  have hval (code : ℕ) (hc : code ∈ rows) : ∃ row : J → GaussianRat, encode row = code := by
    obtain ⟨l,hl⟩ := mapM_some_of_mem hrs hc
    exact decodeGaussianRow_exists hl
  obtain ⟨f,hf,_⟩ := reconstructTaggedFields hrows hval
  let A : Matrix I J GaussianRat := Matrix.of (fun i => f ((fintypeEquivFin (α := I)) i))
  have heq : finiteArrowView (fun i j => A i j) = f := by
    funext i j
    simp [finiteArrowView,A]
  exact ⟨A,by rw [encode_gaussMatrix_arrow,heq,hf]⟩

/-- Every successful dimensioned payload is the actual standard code of a
typed `SchurTrial`; malformed lengths, tags and rational entries are rejected. -/
theorem decodeSchurTrialPayload_exists {S F : Finset Index} {c : ℕ} {p : SchurTrialPayloadCode}
    (h : decodeSchurTrialPayload (Fintype.card S) (Fintype.card F) c = some p) :
    ∃ X : SchurTrial S F, @encode _ (schurTrialEncodable S F) X = c := by
  obtain ⟨right,hr,hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨left,hl,_⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨R,hR⟩ := decodeGaussianMatrixPayload_exists (I := F) (J := S) hr
  obtain ⟨L,hL⟩ := decodeGaussianMatrixPayload_exists (I := S) (J := F) hl
  refine ⟨⟨R,L⟩,?_⟩
  change Nat.pair (@encode _ (gaussMatrixEncodable F S) R) (@encode _ (gaussMatrixEncodable S F) L) = c
  rw [hR,hL,Nat.pair_unpair]

def CanonicalCode (α : Type*) [Encodable α] : Prop :=
  ∀ c : ℕ, ∀ a : α, decode c = some a → encode a = c

theorem canonical_inverse {α β : Type*} [Encodable α] (f : β → α) (g : α → β)
    (lh : Function.LeftInverse g f) (rh : Function.RightInverse g f) (h : CanonicalCode α) :
    @CanonicalCode β (Encodable.ofLeftInverse f g lh) := by
  intro c b hb
  change (decode (α := α) c).bind (some ∘ g) = some b at hb
  obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hb
  have he' : g a = b := Option.some.inj he
  change encode (f b) = c
  rw [← he',rh a,h c a ha]

private theorem canonical_equiv {α β : Type*} [Encodable α] (e : β ≃ α) (h : CanonicalCode α) :
    @CanonicalCode β (Encodable.ofEquiv α e) := canonical_inverse e e.symm e.left_inv e.right_inv h

private theorem canonical_subtype {α : Type*} [Encodable α] {p : α → Prop} [DecidablePred p]
    (h : CanonicalCode α) : CanonicalCode (Subtype p) := by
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

private theorem canonical_list_codes {α : Type*} [Encodable α] (h : CanonicalCode α)
    (xs : List ℕ) {as : List α} (ha : decode (α := List α) (encode xs) = some as) :
    as.map (fun a => encode a) = xs := by
  induction xs generalizing as with
  | nil =>
    rw [encode_list_nil,decode_list_zero] at ha
    rw [← Option.some.inj ha]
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

private theorem canonical_list {α : Type*} [Encodable α] (h : CanonicalCode α) : CanonicalCode (List α) := by
  intro c as ha
  have he : encode (rawList c) = c := Denumerable.encode_ofNat _
  have hm := canonical_list_codes h (rawList c) (by rwa [he])
  rw [← encode_map_encode as,hm,he]

private theorem canonical_sigma {α : Type*} [Encodable α] {β : α → Type*} [∀ a, Encodable (β a)]
    (ha : CanonicalCode α) (hb : ∀ a, CanonicalCode (β a)) : CanonicalCode (Sigma β) := by
  intro c a h
  rw [decode_sigma_val] at h
  cases hl : decode (α := α) c.unpair.1 with
  | none => simp [hl] at h
  | some l =>
    rw [hl,Option.bind_some] at h
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [encode_sigma_val,ha _ _ hl,hb l _ _ hr,Nat.pair_unpair]

theorem canonical_prod {α β : Type*} [Encodable α] [Encodable β]
    (ha : CanonicalCode α) (hb : CanonicalCode β) : CanonicalCode (α × β) :=
  canonical_equiv (Equiv.sigmaEquivProd α β).symm (canonical_sigma ha (fun _ => hb))

private theorem canonical_fin (n : ℕ) : CanonicalCode (Fin n) := by
  apply canonical_equiv Fin.equivSubtype
  apply canonical_subtype
  intro c a ha
  rw [decode_nat] at ha
  obtain rfl := Option.some.inj ha
  rfl

private theorem canonical_finArrow {α : Type*} [Encodable α] {n : ℕ} (h : CanonicalCode α) :
    @CanonicalCode (Fin n → α) (@Encodable.finArrow α _ n) :=
  canonical_equiv (Equiv.vectorEquivFin α n).symm (canonical_subtype (canonical_list h))

theorem canonical_finPi {n : ℕ} {π : Fin n → Type*} [∀ i, Encodable (π i)]
    (h : ∀ i, CanonicalCode (π i)) : @CanonicalCode (∀ i, π i) (Encodable.finPi n π) := by
  let _ : Encodable (Fin n → Sigma π) := Encodable.finArrow
  exact canonical_equiv (Equiv.piEquivSubtypeSigma (Fin n) π)
    (canonical_subtype (canonical_finArrow (canonical_sigma (canonical_fin n) h)))

theorem canonical_fintypeArrow {I β : Type*} [Encodable I] [Fintype I] [Encodable β]
    (h : CanonicalCode β) : @CanonicalCode (I → β) Encodable.fintypeArrowOfEncodable :=
  canonical_equiv (Equiv.arrowCongr (fintypeEquivFin (α := I)) (Equiv.refl β)) (canonical_finPi (fun _ => h))

private theorem canonical_gauss : @CanonicalCode GaussianRat gaussEncodable :=
  canonical_inverse _ _ (fun ⟨_,_⟩ => rfl) (fun ⟨_,_⟩ => rfl)
    (canonical_prod (fun _ _ h => encode_rat_of_decode h) (fun _ _ h => encode_rat_of_decode h))

private theorem canonical_gaussMatrix {I J : Type*} [Fintype I] [Fintype J] [Encodable I] [Encodable J] :
    @CanonicalCode (Matrix I J GaussianRat) (gaussMatrixEncodable I J) := by
  let _ : Encodable GaussianRat := gaussEncodable
  let _ : Encodable (J → GaussianRat) := Encodable.fintypeArrowOfEncodable
  let _ : Encodable (I → J → GaussianRat) := Encodable.fintypeArrowOfEncodable
  exact canonical_inverse (fun M : Matrix I J GaussianRat => fun i j => M i j) Matrix.of (fun _ => rfl) (fun _ => rfl)
    (canonical_fintypeArrow (canonical_fintypeArrow canonical_gauss))

private theorem canonical_schurTrial (S F : Finset Index) : @CanonicalCode (SchurTrial S F) (schurTrialEncodable S F) := by
  let _ : Encodable (Matrix F S GaussianRat) := gaussMatrixEncodable F S
  let _ : Encodable (Matrix S F GaussianRat) := gaussMatrixEncodable S F
  exact canonical_inverse (fun X : SchurTrial S F => (X.right,X.left)) (fun p => ⟨p.1,p.2⟩)
    (fun _ => rfl) (fun _ => rfl) (canonical_prod canonical_gaussMatrix canonical_gaussMatrix)

/-- The raw machine decoder agrees with the original dependent Schur trial
decoder on every input, including malformed payloads. -/
theorem decodeSchurTrialPayload_eq_decode (S F : Finset Index) (c : ℕ) :
    decodeSchurTrialPayload (Fintype.card S) (Fintype.card F) c =
      (@decode _ (schurTrialEncodable S F) c).map encodedOrderedTrial := by
  cases hd : @decode _ (schurTrialEncodable S F) c with
  | none =>
    cases hp : decodeSchurTrialPayload (Fintype.card S) (Fintype.card F) c with
    | none => rfl
    | some p =>
      obtain ⟨X,hX⟩ := decodeSchurTrialPayload_exists (S := S) (F := F) hp
      rw [← hX,encodek] at hd
      contradiction
  | some X => rw [← canonical_schurTrial S F c X hd,decodeSchurTrialPayload_encode,Option.map_some]

abbrev OrderedRawSchurTrial := (List ℕ × List ℕ) × SchurTrialPayloadCode

/-- Decode retained and exterior label sets together with their dependent
trial payload. Returned label orders match the decoded trial row arrays. -/
def decodeSchurTrialWithSets (s f c : ℕ) : Option OrderedRawSchurTrial :=
  (decodeTrialSetCode s).bind fun S =>
    (decodeTrialSetCode f).bind fun F =>
      (decodeSchurTrialPayload S.length F.length c).map fun p => ((S,F),p)

theorem primrec_decodeSchurTrialWithSets : Primrec (fun x : ℕ × ℕ × ℕ =>
    decodeSchurTrialWithSets x.1 x.2.1 x.2.2) := by
  let X := ℕ × ℕ × ℕ
  let Y := X × List ℕ
  let Z := Y × List ℕ
  have hS : Primrec (fun x : X => decodeTrialSetCode x.1) := primrec_decodeTrialSetCode.comp Primrec.fst
  have hF : Primrec (fun y : Y => decodeTrialSetCode y.1.2.1) :=
    primrec_decodeTrialSetCode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hf : Primrec (fun z : Z => z.2) := Primrec.snd
  have hc : Primrec (fun z : Z => z.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hp := primrec_decodeSchurTrialPayload.comp ((Primrec.list_length.comp hs).pair ((Primrec.list_length.comp hf).pair hc))
  have hout : Primrec₂ (fun (z : Z) (p : SchurTrialPayloadCode) => ((z.1.2,z.2),p)) :=
    (Primrec₂.pair.comp₂ ((hs.pair hf).comp₂ Primrec₂.left) Primrec₂.right)
  exact Primrec.option_bind hS (Primrec.option_bind hF (Primrec.option_map hp hout).to₂).to₂

theorem decodeSchurTrialWithSets_eq_decode (s f c : ℕ) : decodeSchurTrialWithSets s f c =
    match decode (α := Finset Index) s, decode (α := Finset Index) f with
    | some S, some F => (@decode _ (schurTrialEncodable S F) c).map
        (fun X => ((orderedTrialLabels S,orderedTrialLabels F),encodedOrderedTrial X))
    | _,_ => none := by
  rw [decodeSchurTrialWithSets,decodeTrialSetCode_eq_decode,decodeTrialSetCode_eq_decode]
  cases hs : decode (α := Finset Index) s with
  | none => rfl
  | some S =>
    cases hf : decode (α := Finset Index) f with
    | none => rfl
    | some F =>
      have hl (U : Finset Index) : (orderedTrialLabels U).length = Fintype.card U := by simp [orderedTrialLabels]
      simp only [Option.map_some,Option.bind_some,hl,decodeSchurTrialPayload_eq_decode,Option.map_map,Function.comp_def]

end PeriodicAcoustic.Inertia.R159
