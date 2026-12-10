import PeriodicAcoustic.RationalGramCode

/-! The weighted Gaussian-rational Gram target itself, computed from the
coded real and imaginary matrix entries and rational weights. -/

namespace PeriodicAcoustic.Inertia.RationalFactor

open Encodable Matrix
open scoped Matrix

private def zeroCode : ℕ := encode (0 : ℚ)

private def listTabulate (n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range n).map f

private def matrixTabulate (m n : ℕ) (f : ℕ → ℕ → ℕ) : MatrixCode :=
  (List.range m).map (fun i => listTabulate n (f i))

private theorem ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.1) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

private theorem listTabulate_encode {n : ℕ} {f : ℕ → ℕ} (v : Fin n → ℚ)
    (h : ∀ i : Fin n, f i = encode (v i)) : listTabulate n f = List.ofFn (fun i => encode (v i)) := by
  simp only [listTabulate,← ofFn_val_eq_range,List.map_ofFn,Function.comp_def,h]

private theorem matrixTabulate_encode {m n : ℕ} {f : ℕ → ℕ → ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (h : ∀ (i : Fin m) (j : Fin n), f i j = encode (A i j)) : matrixTabulate m n f = encodeMatrix A := by
  simp only [matrixTabulate,← ofFn_val_eq_range,List.map_ofFn,Function.comp_def,encodeMatrix]
  congr 1
  funext i
  exact listTabulate_encode (A i) (h i)

private theorem primrec_matrixTabulate {α : Type*} [Primcodable α] {m n : α → ℕ} {f : α → ℕ × ℕ → ℕ}
    (hm : Primrec m) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => matrixTabulate (m a) (n a) (fun i j => f a (i,j))) := by
  have hl : Primrec (fun a : α × ℕ => List.range (n a.1)) := Primrec.list_range.comp (hn.comp Primrec.fst)
  have he : Primrec₂ (fun (a : α × ℕ) (j : ℕ) => f a.1 (a.2,j)) :=
    hf.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact Primrec.list_map (Primrec.list_range.comp hm) (Primrec.list_map hl he).to₂

private theorem primrec_entryCode' : Primrec (fun p : MatrixCode × ℕ × ℕ => entryCode p.1 p.2.1 p.2.2) := by
  have hr : Primrec (fun p : MatrixCode × ℕ × ℕ => p.1.getD p.2.1 []) :=
    (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_getD (encode (0 : ℚ))).comp hr (Primrec.snd.comp Primrec.snd)

private theorem primrec_entryComp {α : Type*} [Primcodable α] {A : α → MatrixCode} {i j : α → ℕ}
    (hA : Primrec A) (hi : Primrec i) (hj : Primrec j) : Primrec (fun x => entryCode (A x) (i x) (j x)) :=
  primrec_entryCode'.comp (hA.pair (hi.pair hj))

private theorem primrec_productComp {α : Type*} [Primcodable α] {m k n : α → ℕ} {A B : α → MatrixCode}
    (hm : Primrec m) (hk : Primrec k) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => matrixProductCode (m x) (k x) (n x) (A x) (B x)) :=
  primrec_matrixProductCode.comp ((hm.pair (hk.pair hn)).pair (hA.pair hB))

private def rectTranspose (m n : ℕ) (A : MatrixCode) : MatrixCode :=
  matrixTabulate n m fun i j => entryCode A j i

private theorem rectTranspose_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    rectTranspose m n (encodeMatrix A) = encodeMatrix Aᵀ :=
  matrixTabulate_encode Aᵀ (fun i j => entryCode_encode A j i)

private theorem primrec_rectTransposeComp {α : Type*} [Primcodable α] {m n : α → ℕ} {A : α → MatrixCode}
    (hm : Primrec m) (hn : Primrec n) (hA : Primrec A) :
    Primrec (fun x => rectTranspose (m x) (n x) (A x)) :=
  primrec_matrixTabulate hn hm (primrec_entryComp (hA.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂

private def matrixSubtract (m n : ℕ) (A B : MatrixCode) : MatrixCode :=
  matrixTabulate m n fun i j => ratSubCode (entryCode A i j) (entryCode B i j)

private theorem matrixSubtract_eq_tabulate (m n : ℕ) (A B : MatrixCode) :
    matrixSubtract m n A B = matrixTabulate m n (fun i j => ratSubCode (entryCode A i j) (entryCode B i j)) := rfl

private theorem matrixSubtract_encode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) :
    matrixSubtract m n (encodeMatrix A) (encodeMatrix B) = encodeMatrix (A-B) := by
  apply matrixTabulate_encode
  intro i j
  rw [entryCode_encode,entryCode_encode,ratSubCode_encode,Matrix.sub_apply]

private theorem primrec_matrixSubtractComp {α : Type*} [Primcodable α] {m n : α → ℕ} {A B : α → MatrixCode}
    (hm : Primrec m) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => matrixSubtract (m x) (n x) (A x) (B x)) := by
  let X := α × (ℕ × ℕ)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have h₁ : Primrec (fun x : X => entryCode (A x.1) x.2.1 x.2.2) := primrec_entryComp (hA.comp Primrec.fst) hi hj
  have h₂ : Primrec (fun x : X => entryCode (B x.1) x.2.1 x.2.2) := primrec_entryComp (hB.comp Primrec.fst) hi hj
  have hf : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => ratSubCode (entryCode (A a) p.1 p.2) (entryCode (B a) p.1 p.2)) :=
    (primrec_ratSubCode.comp h₁ h₂).to₂
  have ht := primrec_matrixTabulate hm hn hf
  exact ht.of_eq (fun x => (matrixSubtract_eq_tabulate (m x) (n x) (A x) (B x)).symm)

private def blockEntry (m n : ℕ) (M N : MatrixCode) (i j : ℕ) : ℕ :=
  if i < m then
    if j < n then entryCode M i j else ratNegCode (entryCode N i (j-n))
  else
    if j < n then entryCode N (i-m) j else entryCode M (i-m) (j-n)

private def complexBlockCode (m n : ℕ) (M N : MatrixCode) : MatrixCode :=
  matrixTabulate (m+m) (n+n) (blockEntry m n M N)

private theorem primrec_complexBlockComp {α : Type*} [Primcodable α] {m n : α → ℕ} {M N : α → MatrixCode}
    (hm : Primrec m) (hn : Primrec n) (hM : Primrec M) (hN : Primrec N) :
    Primrec (fun x => complexBlockCode (m x) (n x) (M x) (N x)) := by
  let X := α × (ℕ × ℕ)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hml : Primrec (fun x : X => m x.1) := hm.comp Primrec.fst
  have hnl : Primrec (fun x : X => n x.1) := hn.comp Primrec.fst
  have hir := Primrec.nat_sub.comp hi hml
  have hjr := Primrec.nat_sub.comp hj hnl
  have hrow := Primrec.nat_lt.comp hi hml
  have hcol := Primrec.nat_lt.comp hj hnl
  have hM' := hM.comp (Primrec.fst : Primrec (Prod.fst : X → α))
  have hN' := hN.comp (Primrec.fst : Primrec (Prod.fst : X → α))
  have hblock := Primrec.ite hrow
    (Primrec.ite hcol (primrec_entryComp hM' hi hj) (primrec_ratNegCode.comp (primrec_entryComp hN' hi hjr)))
    (Primrec.ite hcol (primrec_entryComp hN' hir hj) (primrec_entryComp hM' hir hjr))
  exact primrec_matrixTabulate (Primrec.nat_add.comp hm hm) (Primrec.nat_add.comp hn hn) hblock.to₂

/-- Enumerate the real coordinates first and the imaginary coordinates second. -/
def sumIndex (n : ℕ) : Fin (n+n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm

private theorem complexBlockCode_encode {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℚ) :
    complexBlockCode m n (encodeMatrix M) (encodeMatrix N) =
      encodeMatrix ((rationalComplexBlock M N).submatrix (sumIndex m) (sumIndex n)) := by
  apply matrixTabulate_encode
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)).surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [sumIndex,blockEntry,rationalComplexBlock,i.isLt,j.isLt,entryCode_encode]
    | inr j => simp [-Fin.natAdd_eq_addNat,sumIndex,blockEntry,rationalComplexBlock,i.isLt,entryCode_encode,ratNegCode_encode]
  | inr i =>
    cases j with
    | inl j => simp [-Fin.natAdd_eq_addNat,sumIndex,blockEntry,rationalComplexBlock,j.isLt,entryCode_encode]
    | inr j => simp [-Fin.natAdd_eq_addNat,sumIndex,blockEntry,rationalComplexBlock,entryCode_encode]

private def doubledWeights (n : ℕ) (w : List ℕ) (β : ℕ) : List ℕ :=
  listTabulate (n+n) fun j => ratMulCode β (w.getD (if j < n then j else j-n) zeroCode)

private theorem primrec_doubledWeightsComp {α : Type*} [Primcodable α] {n : α → ℕ} {w : α → List ℕ} {β : α → ℕ}
    (hn : Primrec n) (hw : Primrec w) (hb : Primrec β) :
    Primrec (fun x => doubledWeights (n x) (w x) (β x)) := by
  let X := α × ℕ
  have hj : Primrec (fun x : X => x.2) := Primrec.snd
  have hni : Primrec (fun x : X => n x.1) := hn.comp Primrec.fst
  have hidx := Primrec.ite (Primrec.nat_lt.comp hj hni) hj (Primrec.nat_sub.comp hj hni)
  have hweight := (Primrec.list_getD zeroCode).comp (hw.comp (Primrec.fst : Primrec (Prod.fst : X → α))) hidx
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp hn hn))
    (primrec_ratMulCode.comp (hb.comp Primrec.fst) hweight).to₂

private theorem doubledWeights_encode {n : ℕ} (w : Fin n → ℚ) (β : ℚ) :
    doubledWeights n (List.ofFn fun j => encode (w j)) (encode β) =
      List.ofFn (fun j => encode (β * Sum.elim w w (sumIndex n j))) := by
  apply listTabulate_encode
  intro j
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)).surjective j
  cases j with
  | inl j => simp [sumIndex,j.isLt,List.getD_eq_getElem?_getD,ratMulCode_encode]
  | inr j => simp [-Fin.natAdd_eq_addNat,sumIndex,j.isLt,List.getD_eq_getElem?_getD,ratMulCode_encode]

abbrev GramInput := (ℕ × ℕ) × (MatrixCode × MatrixCode) × (List ℕ × List ℕ) × ℕ

private def weightedGramParts (x : GramInput) : MatrixCode × MatrixCode :=
  let m := x.1.1
  let n := x.1.2
  let T := complexBlockCode m n x.2.1.1 x.2.1.2
  let Dw := diagonalCode (n+n) (doubledWeights n x.2.2.1.1 x.2.2.2)
  let Dv := diagonalCode (m+m) (doubledWeights m x.2.2.1.2 (encode (1 : ℚ)))
  let G := matrixProductCode (n+n) (m+m) (n+n)
    (matrixProductCode (n+n) (m+m) (m+m) (rectTranspose (m+m) (n+n) T) Dv) T
  (Dw,G)

private theorem primrec_weightedGramParts : Primrec weightedGramParts := by
  have hm : Primrec (fun x : GramInput => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : GramInput => x.1.2) := Primrec.snd.comp Primrec.fst
  have hMr : Primrec (fun x : GramInput => x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hMi : Primrec (fun x : GramInput => x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hw : Primrec (fun x : GramInput => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hv : Primrec (fun x : GramInput => x.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun x : GramInput => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm₂ := Primrec.nat_add.comp hm hm
  have hn₂ := Primrec.nat_add.comp hn hn
  have hT := primrec_complexBlockComp hm hn hMr hMi
  have hW := primrec_diagonalCode.comp hn₂ (primrec_doubledWeightsComp hn hw hb)
  have hV := primrec_diagonalCode.comp hm₂ (primrec_doubledWeightsComp hm hv (Primrec.const (encode (1 : ℚ))))
  have hpart := primrec_productComp hn₂ hm₂ hm₂ (primrec_rectTransposeComp hm₂ hn₂ hT) hV
  exact hW.pair (primrec_productComp hn₂ hm₂ hn₂ hpart hT)

/-- Form the exact upper (`true`) or lower (`false`) weighted Gram target. -/
def weightedGramTargetCode (upper : Bool) (x : GramInput) : MatrixCode :=
  let p := weightedGramParts x
  let n := x.1.2+x.1.2
  bif upper then matrixSubtract n n p.1 p.2 else matrixSubtract n n p.2 p.1

theorem primrec_weightedGramTargetCode : Primrec₂ weightedGramTargetCode := by
  let X := Bool × GramInput
  have hn : Primrec (fun x : X => x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hn₂ := Primrec.nat_add.comp hn hn
  have hp := primrec_weightedGramParts.comp (Primrec.snd : Primrec (Prod.snd : X → GramInput))
  have hl := Primrec.fst.comp hp
  have hr := Primrec.snd.comp hp
  exact (Primrec.cond Primrec.fst (primrec_matrixSubtractComp hn₂ hn₂ hl hr)
    (primrec_matrixSubtractComp hn₂ hn₂ hr hl)).to₂

/-- Encode a rational matrix pair and weights in the ascending `Fin` order. -/
def encodeWeightedGramInput {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℚ) (w : Fin n → ℚ) (v : Fin m → ℚ)
    (β : ℚ) : GramInput := ((m,n),(encodeMatrix M,encodeMatrix N),
      (List.ofFn (fun i => encode (w i)),List.ofFn (fun i => encode (v i))),encode β)

theorem weightedGramTargetCode_encode {m n : ℕ} (upper : Bool) (M N : Matrix (Fin m) (Fin n) ℚ)
    (w : Fin n → ℚ) (v : Fin m → ℚ) (β : ℚ) :
    weightedGramTargetCode upper (encodeWeightedGramInput M N w v β) =
      encodeMatrix ((bif upper then upperWeightedGram M N w v β else lowerWeightedGram M N w v β).submatrix
        (sumIndex n) (sumIndex n)) := by
  simp only [weightedGramTargetCode,weightedGramParts,encodeWeightedGramInput]
  rw [complexBlockCode_encode,doubledWeights_encode,doubledWeights_encode,diagonalCode_encode,diagonalCode_encode]
  simp only [one_mul,rectTranspose_encode,matrixProductCode_encode]
  have hv : (Matrix.diagonal (Sum.elim v v)).submatrix (sumIndex m) (sumIndex m) =
      Matrix.diagonal (fun i => Sum.elim v v (sumIndex m i)) := Matrix.submatrix_diagonal_equiv _ _
  have hw : (Matrix.diagonal (fun i => β*Sum.elim w w i)).submatrix (sumIndex n) (sumIndex n) =
      Matrix.diagonal (fun i => β*Sum.elim w w (sumIndex n i)) := Matrix.submatrix_diagonal_equiv _ _
  let T := rationalComplexBlock M N
  have hG : Tᵀ.submatrix (sumIndex n) (sumIndex m) * Matrix.diagonal (fun i => Sum.elim v v (sumIndex m i)) *
      T.submatrix (sumIndex m) (sumIndex n) = (Tᵀ * Matrix.diagonal (Sum.elim v v) * T).submatrix
        (sumIndex n) (sumIndex n) := by
    rw [← hv,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  cases upper <;>
    simp only [Bool.cond_false,Bool.cond_true,matrixSubtract_encode,Matrix.transpose_submatrix] <;>
    change encodeMatrix _ = encodeMatrix _ <;>
    congr 1 <;>
    rw [hG,← hw] <;>
    rfl

private def vectorInputValid (n : ℕ) (a : List ℕ) : Bool :=
  (a.length == n) && a.all fun x => (decode (α := ℚ) x).isSome

private theorem primrec_vectorInputValid : Primrec₂ vectorInputValid :=
  (Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
    (primrec_listAll Primrec.snd (primrec_rationalDecode_isSome.comp Primrec.snd).to₂)).to₂

private theorem vectorInputValid_encode {n : ℕ} (w : Fin n → ℚ) :
    vectorInputValid n (List.ofFn fun i => encode (w i)) = true := by
  simp only [vectorInputValid,List.length_ofFn,beq_self_eq_true,Bool.true_and,List.all_eq_true,List.mem_ofFn']
  rintro x ⟨i,rfl⟩
  simp [encodek]

abbrev GramWitnessInput := ((ℕ × ℕ) × (MatrixCode × MatrixCode) × (List ℕ × List ℕ)) ×
  ℕ × MatrixCode × MatrixCode × List ℕ

/-- Build and check the weighted Gram target in one operation. Dimensions,
matrix entries, weights, bound and witness codes are validated. -/
def checkedWeightedGramWitnessCode (upper : Bool) (x : GramWitnessInput) : Option Bool :=
  let m := x.1.1.1
  let n := x.1.1.2
  let M := x.1.2.1.1
  let N := x.1.2.1.2
  let w := x.1.2.2.1
  let v := x.1.2.2.2
  let b := x.2.1
  bif matrixValidCode m n M && matrixValidCode m n N && vectorInputValid n w && vectorInputValid m v then
    checkedGramTargetCode b (n+n,x.2.2.1,x.2.2.2.1,x.2.2.2.2,
      weightedGramTargetCode upper ((m,n),(M,N),(w,v),ratMulCode b b))
  else none

theorem primrec_checkedWeightedGramWitnessCode : Primrec₂ checkedWeightedGramWitnessCode := by
  let X := Bool × GramWitnessInput
  have hd : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hm : Primrec (fun x : X => x.2.1.1.1) := Primrec.fst.comp hd
  have hn : Primrec (fun x : X => x.2.1.1.2) := Primrec.snd.comp hd
  have hmn : Primrec (fun x : X => x.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hM := Primrec.fst.comp hmn
  have hN := Primrec.snd.comp hmn
  have hwv : Primrec (fun x : X => x.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hw := Primrec.fst.comp hwv
  have hv := Primrec.snd.comp hwv
  have hc : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hb := Primrec.fst.comp hc
  have hb₂ := primrec_ratMulCode.comp hb hb
  have hT := Primrec.fst.comp (Primrec.snd.comp hc)
  have hU := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))
  have hp := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))
  have hpre := Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (primrec_matrixValidCode.comp (hm.pair (hn.pair hM)))
      (primrec_matrixValidCode.comp (hm.pair (hn.pair hN))))
    (primrec_vectorInputValid.comp hn hw)) (primrec_vectorInputValid.comp hm hv)
  have hA := primrec_weightedGramTargetCode.comp Primrec.fst (hd.pair (hmn.pair (hwv.pair hb₂)))
  have hdata := (Primrec.nat_add.comp hn hn).pair (hT.pair (hU.pair (hp.pair hA)))
  exact (Primrec.cond hpre (primrec_checkedGramTargetCode.comp hb hdata) (Primrec.const none)).to₂

/-- Build the scalar, matrix and witness codes in real-first order. -/
def encodeWeightedGramWitnessInput {m n : ℕ} (c : GaussianGramWitness (Fin n))
    (M : Matrix (Fin m) (Fin n) GaussianRat) (w : Fin n → ℚ) (v : Fin m → ℚ) : GramWitnessInput :=
  (((m,n),(encodeMatrix (M.map fun z => z.re),encodeMatrix (M.map fun z => z.im)),
    (List.ofFn (fun i => encode (w i)),List.ofFn (fun i => encode (v i)))),
    encode c.bound,encodeMatrix (c.factor.transform.submatrix (sumIndex n) (sumIndex n)),
    encodeMatrix (c.factor.leftInverse.submatrix (sumIndex n) (sumIndex n)),
    List.ofFn (fun i => encode (c.factor.pivots (sumIndex n i))))

/-- The coded operation computes the original upper or lower Gaussian Gram
witness check, including constructing its exact weighted target. -/
theorem checkedWeightedGramWitnessCode_encode {m n : ℕ} (upper : Bool) (c : GaussianGramWitness (Fin n))
    (M : Matrix (Fin m) (Fin n) GaussianRat) (w : Fin n → ℚ) (v : Fin m → ℚ) :
    checkedWeightedGramWitnessCode upper (encodeWeightedGramWitnessInput c M w v) =
      some (bif upper then c.passesUpper M w v else c.passesLower M w v) := by
  simp only [checkedWeightedGramWitnessCode,encodeWeightedGramWitnessInput,matrixValidCode_encode,
    vectorInputValid_encode,Bool.and_self,Bool.cond_true,ratMulCode_encode,← pow_two]
  change checkedGramTargetCode _ (_,_,_,_,weightedGramTargetCode upper
    (encodeWeightedGramInput (M.map fun z => z.re) (M.map fun z => z.im) w v (c.bound^2))) = _
  rw [weightedGramTargetCode_encode]
  cases upper
  · exact checkedGramTargetCode_lower c M w v (sumIndex n)
  · exact checkedGramTargetCode_upper c M w v (sumIndex n)

end PeriodicAcoustic.Inertia.RationalFactor
