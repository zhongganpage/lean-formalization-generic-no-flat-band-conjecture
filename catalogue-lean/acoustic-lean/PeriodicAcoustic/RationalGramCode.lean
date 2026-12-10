import PeriodicAcoustic.GaussianRationalDotCode
import PeriodicAcoustic.RationalIntervalCoverCode
import PeriodicAcoustic.GaussianGramWitness

/-! Sized row-list matrix codes for the rational congruence witness used by
the exact Gaussian-rational Gram checker. -/

namespace PeriodicAcoustic.Inertia.RationalFactor

open Encodable Matrix
open scoped Matrix BigOperators

abbrev MatrixCode := List (List ℕ)

/-- Matrix entries in ascending row and column order. -/
def encodeMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : MatrixCode :=
  List.ofFn fun i => List.ofFn fun j => encode (A i j)

def entryCode (A : MatrixCode) (i j : ℕ) : ℕ := (A.getD i []).getD j (encode (0 : ℚ))

theorem entryCode_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    entryCode (encodeMatrix A) i j = encode (A i j) := by
  simp [entryCode,encodeMatrix,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

theorem encodeMatrix_injective {m n : ℕ} : Function.Injective (@encodeMatrix m n) := by
  intro A B h
  ext i j
  have he := congrArg (fun M => entryCode M i j) h
  exact Encodable.encode_injective (by simpa only [entryCode_encode] using he)

private theorem primrec_entryCode : Primrec (fun p : MatrixCode × ℕ × ℕ => entryCode p.1 p.2.1 p.2.2) := by
  have hr : Primrec (fun p : MatrixCode × ℕ × ℕ => p.1.getD p.2.1 []) :=
    (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_getD (encode (0 : ℚ))).comp hr (Primrec.snd.comp Primrec.snd)

private def tabulateCode (m n : ℕ) (f : ℕ → ℕ → ℕ) : MatrixCode :=
  (List.range m).map fun i => (List.range n).map (f i)

private theorem list_ofFn_val (n : ℕ) : List.ofFn (fun i : Fin n => i.1) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

private theorem tabulateCode_encode {m n : ℕ} {f : ℕ → ℕ → ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (h : ∀ (i : Fin m) (j : Fin n), f i j = encode (A i j)) : tabulateCode m n f = encodeMatrix A := by
  simp only [tabulateCode,← list_ofFn_val,List.map_ofFn,Function.comp_def,encodeMatrix,h]

private theorem primrec_tabulate {α : Type*} [Primcodable α] {m n : α → ℕ} {f : α → ℕ × ℕ → ℕ}
    (hm : Primrec m) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => tabulateCode (m a) (n a) (fun i j => f a (i,j))) := by
  have hl : Primrec (fun a : α × ℕ => List.range (n a.1)) := Primrec.list_range.comp (hn.comp Primrec.fst)
  have he : Primrec₂ (fun (a : α × ℕ) (j : ℕ) => f a.1 (a.2,j)) :=
    hf.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact Primrec.list_map (Primrec.list_range.comp hm) (Primrec.list_map hl he).to₂

private def dotCode (u v : List ℕ) : ℕ :=
  (GaussianRat.dotProductCode (u.map fun x => (x,encode (0 : ℚ))) (v.map fun x => (x,encode (0 : ℚ)))).1

private theorem primrec_dotCode : Primrec₂ dotCode := by
  let X := List ℕ × List ℕ
  have hp : Primrec₂ (fun (_ : X) (x : ℕ) => (x,encode (0 : ℚ))) :=
    (Primrec.snd.pair (Primrec.const (encode (0 : ℚ)))).to₂
  have hu := Primrec.list_map (Primrec.fst : Primrec (Prod.fst : X → List ℕ)) hp
  have hv := Primrec.list_map (Primrec.snd : Primrec (Prod.snd : X → List ℕ)) hp
  exact (Primrec.fst.comp (GaussianRat.primrec_dotProductCode.comp hu hv)).to₂

private theorem dotCode_encode_ofFn {n : ℕ} (u v : Fin n → ℚ) :
    dotCode (List.ofFn fun i => encode (u i)) (List.ofFn fun i => encode (v i)) = encode (u ⬝ᵥ v) := by
  have h := congrArg Prod.fst (GaussianRat.dotProductCode_ofFn
    (fun i => algebraMap ℚ GaussianRat (u i)) (fun i => algebraMap ℚ GaussianRat (v i)))
  simpa [dotCode,GaussianRat.encodeCode,List.map_ofFn,Function.comp_def,dotProduct,← map_mul,← map_sum] using h

/-- Rectangular product with explicit row, inner and column dimensions. -/
def matrixProductCode (m k n : ℕ) (A B : MatrixCode) : MatrixCode :=
  tabulateCode m n fun i j => dotCode (A.getD i []) ((List.range k).map fun l => entryCode B l j)

theorem matrixProductCode_encode {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (B : Matrix (Fin k) (Fin n) ℚ) :
    matrixProductCode m k n (encodeMatrix A) (encodeMatrix B) = encodeMatrix (A*B) := by
  apply tabulateCode_encode
  intro i j
  have ha : (encodeMatrix A).getD i [] = List.ofFn (fun l => encode (A i l)) := by
    simp [encodeMatrix,List.getD_eq_getElem?_getD,i.isLt]
  have hb : (List.range k).map (fun l => entryCode (encodeMatrix B) l j) =
      List.ofFn (fun l => encode (B l j)) := by
    simp only [← list_ofFn_val,List.map_ofFn,Function.comp_def,entryCode_encode]
  rw [ha,hb,dotCode_encode_ofFn]
  rfl

abbrev ProductInput := (ℕ × ℕ × ℕ) × MatrixCode × MatrixCode

theorem primrec_matrixProductCode : Primrec (fun x : ProductInput =>
    matrixProductCode x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  let X := ProductInput × (ℕ × ℕ)
  have hk : Primrec (fun x : X => x.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have ha : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec₂ (fun (x : X) (l : ℕ) => entryCode x.1.2.2 l x.2.2) :=
    (primrec_entryCode.comp ((hb.comp Primrec.fst).pair
      (Primrec.snd.pair (hj.comp Primrec.fst)))).to₂
  have hl := Primrec.list_map (Primrec.list_range.comp hk) hd
  have hf := (primrec_dotCode.comp ((Primrec.list_getD []).comp ha hi) hl).to₂
  exact primrec_tabulate (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hf

def transposeCode (n : ℕ) (A : MatrixCode) : MatrixCode := tabulateCode n n fun i j => entryCode A j i

theorem transposeCode_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    transposeCode n (encodeMatrix A) = encodeMatrix Aᵀ :=
  tabulateCode_encode Aᵀ (fun i j => entryCode_encode A j i)

theorem primrec_transposeCode : Primrec₂ transposeCode := by
  have hf : Primrec₂ (fun (a : ℕ × MatrixCode) (p : ℕ × ℕ) => entryCode a.2 p.2 p.1) :=
    (primrec_entryCode.comp ((Primrec.snd.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))).to₂
  exact (primrec_tabulate Primrec.fst Primrec.fst hf).to₂

def diagonalCode (n : ℕ) (d : List ℕ) : MatrixCode :=
  tabulateCode n n fun i j => if i = j then d.getD i (encode (0 : ℚ)) else encode (0 : ℚ)

theorem diagonalCode_encode {n : ℕ} (d : Fin n → ℚ) :
    diagonalCode n (List.ofFn fun i => encode (d i)) = encodeMatrix (Matrix.diagonal d) := by
  apply tabulateCode_encode
  intro i j
  by_cases hij : i = j
  · subst j
    simp [List.getD_eq_getElem?_getD,i.isLt]
  · have h : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    simp [h,Matrix.diagonal_apply_ne _ hij]

theorem primrec_diagonalCode : Primrec₂ diagonalCode := by
  let X := (ℕ × List ℕ) × (ℕ × ℕ)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hf := (Primrec.ite (Primrec.eq.comp hi hj)
    ((Primrec.list_getD (encode (0 : ℚ))).comp hd hi) (Primrec.const (encode (0 : ℚ)))).to₂
  exact (primrec_tabulate Primrec.fst Primrec.fst hf).to₂

private def identityCode (n : ℕ) : MatrixCode :=
  tabulateCode n n fun i j => if i = j then encode (1 : ℚ) else encode (0 : ℚ)

private theorem identityCode_encode (n : ℕ) : identityCode n = encodeMatrix (1 : Matrix (Fin n) (Fin n) ℚ) := by
  apply tabulateCode_encode
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · have h : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    simp [h,Matrix.one_apply_ne hij]

private theorem primrec_identityCode : Primrec identityCode := by
  let X := ℕ × (ℕ × ℕ)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hf := (Primrec.ite (Primrec.eq.comp hi hj) (Primrec.const (encode (1 : ℚ)))
    (Primrec.const (encode (0 : ℚ)))).to₂
  exact primrec_tabulate Primrec.id Primrec.id hf

/-- Exact congruence test on explicitly sized encoded matrices. -/
def factorCheckCode (n : ℕ) (T U : MatrixCode) (pivots : List ℕ) (A : MatrixCode) : Bool :=
  decide (matrixProductCode n n n U T = identityCode n) &&
    decide (A = matrixProductCode n n n (matrixProductCode n n n (transposeCode n T) (diagonalCode n pivots)) T)

abbrev FactorInput := ℕ × MatrixCode × MatrixCode × List ℕ × MatrixCode

private theorem primrec_squareMul {α : Type*} [Primcodable α] {n : α → ℕ} {A B : α → MatrixCode}
    (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun a => matrixProductCode (n a) (n a) (n a) (A a) (B a)) :=
  primrec_matrixProductCode.comp ((hn.pair (hn.pair hn)).pair (hA.pair hB))

theorem primrec_factorCheckCode : Primrec (fun x : FactorInput =>
    factorCheckCode x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hn : Primrec (fun x : FactorInput => x.1) := Primrec.fst
  have hT : Primrec (fun x : FactorInput => x.2.1) := Primrec.fst.comp Primrec.snd
  have hU : Primrec (fun x : FactorInput => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun x : FactorInput => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA : Primrec (fun x : FactorInput => x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hleft := Primrec.beq.comp (primrec_squareMul hn hU hT) (primrec_identityCode.comp hn)
  have hr := primrec_squareMul hn (primrec_transposeCode.comp hn hT) (primrec_diagonalCode.comp hn hp)
  exact Primrec.and.comp hleft (Primrec.beq.comp hA (primrec_squareMul hn hr hT))

/-- The coded equalities are the literal `RationalFactor.passes` test. -/
theorem factorCheckCode_encode {n : ℕ} (c : RationalFactor (Fin n)) (A : Matrix (Fin n) (Fin n) ℚ) :
    factorCheckCode n (encodeMatrix c.transform) (encodeMatrix c.leftInverse)
      (List.ofFn fun i => encode (c.pivots i)) (encodeMatrix A) = c.passes A := by
  unfold factorCheckCode
  rw [transposeCode_encode,diagonalCode_encode,matrixProductCode_encode,matrixProductCode_encode,
    matrixProductCode_encode,identityCode_encode]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,encodeMatrix_injective.eq_iff,passes,decide_eq_true_eq]

private def vectorValidCode (n : ℕ) (v : List ℕ) : Bool :=
  (v.length == n) && v.all fun z => (decode (α := ℚ) z).isSome

private theorem primrec_vectorValidCode : Primrec₂ vectorValidCode :=
  (Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
    (primrec_listAll Primrec.snd (primrec_rationalDecode_isSome.comp Primrec.snd).to₂)).to₂

private theorem vectorValidCode_encode {n : ℕ} (v : Fin n → ℚ) :
    vectorValidCode n (List.ofFn fun i => encode (v i)) = true := by
  simp only [vectorValidCode,List.length_ofFn,beq_self_eq_true,Bool.true_and,List.all_eq_true,List.mem_ofFn']
  rintro x ⟨i,rfl⟩
  simp [encodek]

/-- Test the row lengths and validate every rational entry code. -/
def matrixValidCode (m n : ℕ) (A : MatrixCode) : Bool :=
  (A.length == m) && A.all (vectorValidCode n)

theorem primrec_matrixValidCode : Primrec (fun x : ℕ × ℕ × MatrixCode => matrixValidCode x.1 x.2.1 x.2.2) :=
  Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
    (primrec_listAll (Primrec.snd.comp Primrec.snd)
      (primrec_vectorValidCode.comp₂ ((Primrec.fst.comp Primrec.snd).comp₂ Primrec₂.left) Primrec₂.right))

theorem matrixValidCode_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    matrixValidCode m n (encodeMatrix A) = true := by
  simp only [matrixValidCode,encodeMatrix,List.length_ofFn,beq_self_eq_true,Bool.true_and,List.all_eq_true,List.mem_ofFn']
  rintro r ⟨i,rfl⟩
  exact vectorValidCode_encode (A i)

/-- Check the congruence and nonnegative pivots, distinguishing malformed
matrices or pivot codes from valid witnesses that fail the test. -/
def checkedPositiveFactorCode (n : ℕ) (T U : MatrixCode) (pivots : List ℕ) (A : MatrixCode) : Option Bool :=
  bif matrixValidCode n n T && matrixValidCode n n U && matrixValidCode n n A && vectorValidCode n pivots then
    some (pivots.all (ratLeCode (encode (0 : ℚ))) && factorCheckCode n T U pivots A)
  else none

private theorem primrec_squareValid {α : Type*} [Primcodable α] {n : α → ℕ} {A : α → MatrixCode}
    (hn : Primrec n) (hA : Primrec A) : Primrec (fun a => matrixValidCode (n a) (n a) (A a)) :=
  primrec_matrixValidCode.comp (hn.pair (hn.pair hA))

theorem primrec_checkedPositiveFactorCode : Primrec (fun x : FactorInput =>
    checkedPositiveFactorCode x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hn : Primrec (fun x : FactorInput => x.1) := Primrec.fst
  have hT : Primrec (fun x : FactorInput => x.2.1) := Primrec.fst.comp Primrec.snd
  have hU : Primrec (fun x : FactorInput => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun x : FactorInput => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA : Primrec (fun x : FactorInput => x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (primrec_squareValid hn hT)
    (primrec_squareValid hn hU)) (primrec_squareValid hn hA)) (primrec_vectorValidCode.comp hn hp)
  have hpos := primrec_listAll hp
    ((primrec_ratLeCode.comp (Primrec.const (encode (0 : ℚ))) Primrec.snd).to₂)
  exact Primrec.cond hb (Primrec.option_some_iff.mpr (Primrec.and.comp hpos primrec_factorCheckCode)) (Primrec.const none)

theorem checkedPositiveFactorCode_encode {n : ℕ} (c : RationalFactor (Fin n)) (A : Matrix (Fin n) (Fin n) ℚ) :
    checkedPositiveFactorCode n (encodeMatrix c.transform) (encodeMatrix c.leftInverse)
      (List.ofFn fun i => encode (c.pivots i)) (encodeMatrix A) =
      some (decide (∀ i, 0 ≤ c.pivots i) && c.passes A) := by
  have hp : (List.ofFn fun i => encode (c.pivots i)).all (ratLeCode (encode (0 : ℚ))) =
      decide (∀ i, 0 ≤ c.pivots i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_ofFn', Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff,ratLeCode_encode,decide_eq_true_eq]
  simp [checkedPositiveFactorCode,matrixValidCode_encode,vectorValidCode_encode,factorCheckCode_encode,hp]

/-- Arrange a witness in the same order as the accompanying matrix. -/
def reindexFin {ι : Type*} {n : ℕ} (c : RationalFactor ι) (e : Fin n ≃ ι) : RationalFactor (Fin n) :=
  ⟨c.transform.submatrix e e,c.leftInverse.submatrix e e,c.pivots ∘ e⟩

theorem passes_reindexFin {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (c : RationalFactor ι)
    (A : Matrix ι ι ℚ) (e : Fin n ≃ ι) : (reindexFin c e).passes (A.submatrix e e) = c.passes A := by
  have hi : Function.Injective (fun B : Matrix ι ι ℚ => B.submatrix e e) := by
    intro X Y h
    ext i j
    have hh := congrFun (congrFun h (e.symm i)) (e.symm j)
    simpa only [Matrix.submatrix_apply,e.apply_symm_apply] using hh
  apply Bool.eq_iff_iff.mpr
  simp only [passes,reindexFin,decide_eq_true_eq,Matrix.transpose_submatrix]
  rw [← Matrix.submatrix_diagonal_equiv c.pivots e]
  simp only [Matrix.submatrix_mul_equiv]
  rw [← Matrix.submatrix_one_equiv e,hi.eq_iff,hi.eq_iff]

theorem checkedPositiveFactorCode_reindexFin {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (c : RationalFactor ι) (A : Matrix ι ι ℚ) (e : Fin n ≃ ι) :
    checkedPositiveFactorCode n (encodeMatrix (c.transform.submatrix e e)) (encodeMatrix (c.leftInverse.submatrix e e))
      (List.ofFn fun i => encode (c.pivots (e i))) (encodeMatrix (A.submatrix e e)) =
      some (decide (∀ i, 0 ≤ c.pivots i) && c.passes A) := by
  change checkedPositiveFactorCode n (encodeMatrix (reindexFin c e).transform) (encodeMatrix (reindexFin c e).leftInverse)
    (List.ofFn fun i => encode ((reindexFin c e).pivots i)) (encodeMatrix (A.submatrix e e)) = _
  rw [checkedPositiveFactorCode_encode,passes_reindexFin]
  have h : (∀ i, 0 ≤ (reindexFin c e).pivots i) ↔ ∀ i, 0 ≤ c.pivots i :=
    ⟨fun hp i => by simpa only [reindexFin,Function.comp_apply,e.apply_symm_apply] using hp (e.symm i),
      fun hp i => hp (e i)⟩
  simp only [h]

/-- Verify the Gram bound sign and the nonnegative factor witness for a
supplied encoded rational Gram target. -/
def checkedGramTargetCode (b : ℕ) (x : FactorInput) : Option Bool :=
  bif (decode (α := ℚ) b).isSome then
    (checkedPositiveFactorCode x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).map
      (fun pass => ratLeCode (encode (0 : ℚ)) b && pass)
  else none

theorem primrec_checkedGramTargetCode : Primrec₂ checkedGramTargetCode := by
  let X := ℕ × FactorInput
  have hf : Primrec (fun x : X => checkedPositiveFactorCode x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
    primrec_checkedPositiveFactorCode.comp Primrec.snd
  have hb : Primrec (fun x : X => ratLeCode (encode (0 : ℚ)) x.1) :=
    primrec_ratLeCode.comp (Primrec.const (encode (0 : ℚ))) Primrec.fst
  have hg : Primrec₂ (fun (x : X) b => ratLeCode (encode (0 : ℚ)) x.1 && b) :=
    (Primrec.and.comp (hb.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.cond (primrec_rationalDecode_isSome.comp Primrec.fst) (Primrec.option_map hf hg)
    (Primrec.const none)).to₂

theorem checkedGramTargetCode_reindexFin {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (b : ℚ) (c : RationalFactor ι) (A : Matrix ι ι ℚ) (e : Fin n ≃ ι) :
    checkedGramTargetCode (encode b) (n,encodeMatrix (c.transform.submatrix e e),
      encodeMatrix (c.leftInverse.submatrix e e),List.ofFn (fun i => encode (c.pivots (e i))),
      encodeMatrix (A.submatrix e e)) = some (decide (0 ≤ b ∧ ∀ i, 0 ≤ c.pivots i) && c.passes A) := by
  simp [checkedGramTargetCode,encodek,checkedPositiveFactorCode_reindexFin,ratLeCode_encode,Bool.and_assoc]

/-- On the supplied upper Gram target, this is exactly the Gaussian witness
checker, even when its finite index type is not a `Fin`. -/
theorem checkedGramTargetCode_upper {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}
    (c : GaussianGramWitness J) (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ) (e : Fin n ≃ J ⊕ J) :
    let A := upperWeightedGram (M.map fun z => z.re) (M.map fun z => z.im) w v (c.bound^2)
    checkedGramTargetCode (encode c.bound) (n,encodeMatrix (c.factor.transform.submatrix e e),
      encodeMatrix (c.factor.leftInverse.submatrix e e),List.ofFn (fun i => encode (c.factor.pivots (e i))),
      encodeMatrix (A.submatrix e e)) = some (c.passesUpper M w v) :=
  checkedGramTargetCode_reindexFin c.bound c.factor _ e

/-- On the supplied lower Gram target, this is exactly the Gaussian witness
checker, including the same sign conditions. -/
theorem checkedGramTargetCode_lower {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}
    (c : GaussianGramWitness J) (M : Matrix I J GaussianRat) (w : J → ℚ) (v : I → ℚ) (e : Fin n ≃ J ⊕ J) :
    let A := lowerWeightedGram (M.map fun z => z.re) (M.map fun z => z.im) w v (c.bound^2)
    checkedGramTargetCode (encode c.bound) (n,encodeMatrix (c.factor.transform.submatrix e e),
      encodeMatrix (c.factor.leftInverse.submatrix e e),List.ofFn (fun i => encode (c.factor.pivots (e i))),
      encodeMatrix (A.submatrix e e)) = some (c.passesLower M w v) :=
  checkedGramTargetCode_reindexFin c.bound c.factor _ e

end PeriodicAcoustic.Inertia.RationalFactor
