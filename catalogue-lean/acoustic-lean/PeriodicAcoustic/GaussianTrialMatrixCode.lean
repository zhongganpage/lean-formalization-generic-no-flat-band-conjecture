import PeriodicAcoustic.RationalGramTargetCode
import PeriodicAcoustic.RationalSchurMatrices

/-! Rectangular Gaussian-rational matrix algebra and the finite two-sided
Schur trial blocks, with both coordinates given by exact rational codes. -/

namespace PeriodicAcoustic.GaussianRat

open Encodable Matrix Inertia.RationalFactor
open scoped Matrix BigOperators

abbrev GaussianMatrixCode := MatrixCode × MatrixCode

/-- Keep the real and imaginary rational matrices in the same row order. -/
def encodeGaussianMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussianRat) : GaussianMatrixCode :=
  (encodeMatrix (A.map QuadraticAlgebra.re),encodeMatrix (A.map QuadraticAlgebra.im))

private def matrixTabulate (m n : ℕ) (f : ℕ → ℕ → ℕ) : MatrixCode :=
  (List.range m).map fun i => (List.range n).map (f i)

private theorem ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.1) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

private theorem matrixTabulate_encode {m n : ℕ} {f : ℕ → ℕ → ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (h : ∀ (i : Fin m) (j : Fin n), f i j = encode (A i j)) : matrixTabulate m n f = encodeMatrix A := by
  simp only [matrixTabulate,← ofFn_val_eq_range,List.map_ofFn,Function.comp_def,encodeMatrix,h]

private theorem primrec_matrixTabulate {α : Type*} [Primcodable α] {m n : α → ℕ} {f : α → ℕ × ℕ → ℕ}
    (hm : Primrec m) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => matrixTabulate (m a) (n a) (fun i j => f a (i,j))) := by
  have hl : Primrec (fun a : α × ℕ => List.range (n a.1)) := Primrec.list_range.comp (hn.comp Primrec.fst)
  have he : Primrec₂ (fun (a : α × ℕ) (j : ℕ) => f a.1 (a.2,j)) :=
    hf.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact Primrec.list_map (Primrec.list_range.comp hm) (Primrec.list_map hl he).to₂

/-- Tabulate the two coordinate matrices of a coded entry function. -/
def matrixCodeOfEntries (m n : ℕ) (entry : ℕ → ℕ → Code) : GaussianMatrixCode :=
  (matrixTabulate m n (fun i j => (entry i j).1),matrixTabulate m n (fun i j => (entry i j).2))

theorem primrec_matrixCodeOfEntriesComp {α : Type*} [Primcodable α] {m n : α → ℕ}
    {f : α → ℕ × ℕ → Code} (hm : Primrec m) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => matrixCodeOfEntries (m x) (n x) (fun i j => f x (i,j))) :=
  (primrec_matrixTabulate hm hn (Primrec.fst.comp hf).to₂).pair
    (primrec_matrixTabulate hm hn (Primrec.snd.comp hf).to₂)

theorem matrixCodeOfEntries_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussianRat)
    {f : ℕ → ℕ → Code} (h : ∀ (i : Fin m) (j : Fin n), f i j = encodeCode (A i j)) :
    matrixCodeOfEntries m n f = encodeGaussianMatrix A := by
  simp only [matrixCodeOfEntries,encodeGaussianMatrix]
  rw [matrixTabulate_encode (A.map QuadraticAlgebra.re) (fun i j => congrArg Prod.fst (h i j)),
    matrixTabulate_encode (A.map QuadraticAlgebra.im) (fun i j => congrArg Prod.snd (h i j))]

private theorem primrec_entryComp {α : Type*} [Primcodable α] {A : α → MatrixCode} {i j : α → ℕ}
    (hA : Primrec A) (hi : Primrec i) (hj : Primrec j) : Primrec (fun x => entryCode (A x) (i x) (j x)) := by
  have hr : Primrec (fun x => (A x).getD (i x) []) := (Primrec.list_getD []).comp hA hi
  exact (Primrec.list_getD (encode (0 : ℚ))).comp hr hj

private def matrixBinary (f : ℕ → ℕ → ℕ) (m n : ℕ) (A B : MatrixCode) : MatrixCode :=
  matrixTabulate m n fun i j => f (entryCode A i j) (entryCode B i j)

private theorem matrixBinary_eq_tabulate (f : ℕ → ℕ → ℕ) (m n : ℕ) (A B : MatrixCode) :
    matrixBinary f m n A B = matrixTabulate m n (fun i j => f (entryCode A i j) (entryCode B i j)) := rfl

private theorem matrixBinary_encode {m n : ℕ} {f : ℕ → ℕ → ℕ} {g : ℚ → ℚ → ℚ}
    (h : ∀ a b, f (encode a) (encode b) = encode (g a b)) (A B : Matrix (Fin m) (Fin n) ℚ) :
    matrixBinary f m n (encodeMatrix A) (encodeMatrix B) = encodeMatrix (of fun i j => g (A i j) (B i j)) := by
  apply matrixTabulate_encode
  intro i j
  rw [entryCode_encode,entryCode_encode,h]
  rfl

private theorem primrec_matrixBinaryComp {α : Type*} [Primcodable α] {f : ℕ → ℕ → ℕ} {m n : α → ℕ}
    {A B : α → MatrixCode} (hf : Primrec₂ f) (hm : Primrec m) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => matrixBinary f (m x) (n x) (A x) (B x)) := by
  let X := α × (ℕ × ℕ)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have h₁ : Primrec (fun x : X => entryCode (A x.1) x.2.1 x.2.2) := primrec_entryComp (hA.comp Primrec.fst) hi hj
  have h₂ : Primrec (fun x : X => entryCode (B x.1) x.2.1 x.2.2) := primrec_entryComp (hB.comp Primrec.fst) hi hj
  have hfun : Primrec₂ (fun (x : α) (p : ℕ × ℕ) => f (entryCode (A x) p.1 p.2) (entryCode (B x) p.1 p.2)) :=
    (hf.comp h₁ h₂).to₂
  exact (primrec_matrixTabulate hm hn hfun).of_eq (fun x => (matrixBinary_eq_tabulate f (m x) (n x) (A x) (B x)).symm)

private theorem primrec_matrixProductComp {α : Type*} [Primcodable α] {m k n : α → ℕ} {A B : α → MatrixCode}
    (hm : Primrec m) (hk : Primrec k) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => matrixProductCode (m x) (k x) (n x) (A x) (B x)) :=
  primrec_matrixProductCode.comp ((hm.pair (hk.pair hn)).pair (hA.pair hB))

def addMatrixCode (m n : ℕ) (A B : GaussianMatrixCode) : GaussianMatrixCode :=
  (matrixBinary ratAddCode m n A.1 B.1,matrixBinary ratAddCode m n A.2 B.2)

def subMatrixCode (m n : ℕ) (A B : GaussianMatrixCode) : GaussianMatrixCode :=
  (matrixBinary ratSubCode m n A.1 B.1,matrixBinary ratSubCode m n A.2 B.2)

def mulMatrixCode (m k n : ℕ) (A B : GaussianMatrixCode) : GaussianMatrixCode :=
  (matrixBinary ratSubCode m n (matrixProductCode m k n A.1 B.1) (matrixProductCode m k n A.2 B.2),
    matrixBinary ratAddCode m n (matrixProductCode m k n A.1 B.2) (matrixProductCode m k n A.2 B.1))

theorem primrec_addMatrixCodeComp {α : Type*} [Primcodable α] {m n : α → ℕ} {A B : α → GaussianMatrixCode}
    (hm : Primrec m) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => addMatrixCode (m x) (n x) (A x) (B x)) :=
  (primrec_matrixBinaryComp primrec_ratAddCode hm hn (Primrec.fst.comp hA) (Primrec.fst.comp hB)).pair
    (primrec_matrixBinaryComp primrec_ratAddCode hm hn (Primrec.snd.comp hA) (Primrec.snd.comp hB))

theorem primrec_subMatrixCodeComp {α : Type*} [Primcodable α] {m n : α → ℕ} {A B : α → GaussianMatrixCode}
    (hm : Primrec m) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => subMatrixCode (m x) (n x) (A x) (B x)) :=
  (primrec_matrixBinaryComp primrec_ratSubCode hm hn (Primrec.fst.comp hA) (Primrec.fst.comp hB)).pair
    (primrec_matrixBinaryComp primrec_ratSubCode hm hn (Primrec.snd.comp hA) (Primrec.snd.comp hB))

theorem primrec_mulMatrixCodeComp {α : Type*} [Primcodable α] {m k n : α → ℕ} {A B : α → GaussianMatrixCode}
    (hm : Primrec m) (hk : Primrec k) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec (fun x => mulMatrixCode (m x) (k x) (n x) (A x) (B x)) := by
  have hAr := Primrec.fst.comp hA
  have hAi := Primrec.snd.comp hA
  have hBr := Primrec.fst.comp hB
  have hBi := Primrec.snd.comp hB
  exact (primrec_matrixBinaryComp primrec_ratSubCode hm hn
    (primrec_matrixProductComp hm hk hn hAr hBr) (primrec_matrixProductComp hm hk hn hAi hBi)).pair
      (primrec_matrixBinaryComp primrec_ratAddCode hm hn
        (primrec_matrixProductComp hm hk hn hAr hBi) (primrec_matrixProductComp hm hk hn hAi hBr))

theorem addMatrixCode_encode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) GaussianRat) :
    addMatrixCode m n (encodeGaussianMatrix A) (encodeGaussianMatrix B) = encodeGaussianMatrix (A+B) := by
  simp only [addMatrixCode,encodeGaussianMatrix]
  rw [matrixBinary_encode ratAddCode_encode,matrixBinary_encode ratAddCode_encode]
  rfl

theorem subMatrixCode_encode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) GaussianRat) :
    subMatrixCode m n (encodeGaussianMatrix A) (encodeGaussianMatrix B) = encodeGaussianMatrix (A-B) := by
  simp only [subMatrixCode,encodeGaussianMatrix]
  rw [matrixBinary_encode ratSubCode_encode,matrixBinary_encode ratSubCode_encode]
  rfl

private def realPart : GaussianRat →+ ℚ where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imagPart : GaussianRat →+ ℚ where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem map_re_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) GaussianRat) (B : Matrix (Fin k) (Fin n) GaussianRat) :
    (A*B).map QuadraticAlgebra.re = A.map QuadraticAlgebra.re * B.map QuadraticAlgebra.re -
      A.map QuadraticAlgebra.im * B.map QuadraticAlgebra.im := by
  ext i j
  simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.mul_apply]
  change realPart (∑ l, A i l * B l j) = _
  rw [map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  change (A i l * B l j).re = _
  simp [sub_eq_add_neg]

private theorem map_im_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) GaussianRat) (B : Matrix (Fin k) (Fin n) GaussianRat) :
    (A*B).map QuadraticAlgebra.im = A.map QuadraticAlgebra.re * B.map QuadraticAlgebra.im +
      A.map QuadraticAlgebra.im * B.map QuadraticAlgebra.re := by
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply]
  change imagPart (∑ l, A i l * B l j) = _
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  change (A i l * B l j).im = _
  simp

theorem mulMatrixCode_encode {m k n : ℕ} (A : Matrix (Fin m) (Fin k) GaussianRat) (B : Matrix (Fin k) (Fin n) GaussianRat) :
    mulMatrixCode m k n (encodeGaussianMatrix A) (encodeGaussianMatrix B) = encodeGaussianMatrix (A*B) := by
  simp only [mulMatrixCode,encodeGaussianMatrix,matrixProductCode_encode]
  rw [matrixBinary_encode ratSubCode_encode,matrixBinary_encode ratAddCode_encode,map_re_mul,map_im_mul]
  rfl

def conjTransposeMatrixCode (m n : ℕ) (A : GaussianMatrixCode) : GaussianMatrixCode :=
  (matrixTabulate n m (fun i j => entryCode A.1 j i),
    matrixTabulate n m (fun i j => ratNegCode (entryCode A.2 j i)))

private theorem conjTransposeMatrixCode_eq_tabulate (m n : ℕ) (A : GaussianMatrixCode) :
    conjTransposeMatrixCode m n A = (matrixTabulate n m (fun i j => entryCode A.1 j i),
      matrixTabulate n m (fun i j => ratNegCode (entryCode A.2 j i))) := rfl

theorem primrec_conjTransposeMatrixCodeComp {α : Type*} [Primcodable α] {m n : α → ℕ} {A : α → GaussianMatrixCode}
    (hm : Primrec m) (hn : Primrec n) (hA : Primrec A) :
    Primrec (fun x => conjTransposeMatrixCode (m x) (n x) (A x)) := by
  let X := α × (ℕ × ℕ)
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hr := primrec_entryComp (Primrec.fst.comp (hA.comp (Primrec.fst : Primrec (Prod.fst : X → α)))) hj hi
  have hg := primrec_entryComp (Primrec.snd.comp (hA.comp (Primrec.fst : Primrec (Prod.fst : X → α)))) hj hi
  have h₁ := primrec_matrixTabulate hn hm hr.to₂
  have h₂ := primrec_matrixTabulate hn hm (primrec_ratNegCode.comp hg).to₂
  exact (h₁.pair h₂).of_eq (fun x => (conjTransposeMatrixCode_eq_tabulate (m x) (n x) (A x)).symm)

theorem conjTransposeMatrixCode_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussianRat) :
    conjTransposeMatrixCode m n (encodeGaussianMatrix A) = encodeGaussianMatrix Aᴴ := by
  simp only [conjTransposeMatrixCode,encodeGaussianMatrix]
  congr 1
  · apply matrixTabulate_encode
    intro i j
    rw [entryCode_encode]
    simp [Matrix.conjTranspose_apply,QuadraticAlgebra.re_star]
  · apply matrixTabulate_encode
    intro i j
    rw [entryCode_encode,ratNegCode_encode]
    simp [Matrix.conjTranspose_apply,QuadraticAlgebra.im_star]

end PeriodicAcoustic.GaussianRat

namespace PeriodicAcoustic.RationalTrigTensor

open Matrix GaussianRat
open scoped Matrix

/-- Right trial residual from encoded `G×S`, `G×F` and `F×S` blocks. -/
def rightSchurResidualCode (g f s : ℕ) (pGS pGF right : GaussianMatrixCode) : GaussianMatrixCode :=
  subMatrixCode g s pGS (mulMatrixCode g f s pGF right)

/-- Left trial residual from encoded `S×G`, `S×F` and `F×G` blocks. -/
def leftSchurResidualCode (s f g : ℕ) (pSG left pFG : GaussianMatrixCode) : GaussianMatrixCode :=
  subMatrixCode s g pSG (mulMatrixCode s f g left pFG)

/-- Effective block of the two-sided trial from the coded pencil blocks. -/
def trialSchurMatrixCode (s f : ℕ) (pSS pSF pFS pFF right left : GaussianMatrixCode) : GaussianMatrixCode :=
  subMatrixCode s s (subMatrixCode s s pSS (mulMatrixCode s f s pSF right))
    (mulMatrixCode s f s left (rightSchurResidualCode f f s pFS pFF right))

theorem primrec_rightSchurResidualCodeComp {α : Type*} [Primcodable α] {g f s : α → ℕ}
    {pGS pGF right : α → GaussianMatrixCode} (hg : Primrec g) (hf : Primrec f) (hs : Primrec s)
    (hGS : Primrec pGS) (hGF : Primrec pGF) (hR : Primrec right) :
    Primrec (fun x => rightSchurResidualCode (g x) (f x) (s x) (pGS x) (pGF x) (right x)) :=
  primrec_subMatrixCodeComp hg hs hGS (primrec_mulMatrixCodeComp hg hf hs hGF hR)

theorem primrec_leftSchurResidualCodeComp {α : Type*} [Primcodable α] {s f g : α → ℕ}
    {pSG left pFG : α → GaussianMatrixCode} (hs : Primrec s) (hf : Primrec f) (hg : Primrec g)
    (hSG : Primrec pSG) (hL : Primrec left) (hFG : Primrec pFG) :
    Primrec (fun x => leftSchurResidualCode (s x) (f x) (g x) (pSG x) (left x) (pFG x)) :=
  primrec_subMatrixCodeComp hs hg hSG (primrec_mulMatrixCodeComp hs hf hg hL hFG)

theorem primrec_trialSchurMatrixCodeComp {α : Type*} [Primcodable α] {s f : α → ℕ}
    {pSS pSF pFS pFF right left : α → GaussianMatrixCode} (hs : Primrec s) (hf : Primrec f)
    (hSS : Primrec pSS) (hSF : Primrec pSF) (hFS : Primrec pFS) (hFF : Primrec pFF)
    (hR : Primrec right) (hL : Primrec left) :
    Primrec (fun x => trialSchurMatrixCode (s x) (f x) (pSS x) (pSF x) (pFS x) (pFF x) (right x) (left x)) :=
  primrec_subMatrixCodeComp hs hs (primrec_subMatrixCodeComp hs hs hSS (primrec_mulMatrixCodeComp hs hf hs hSF hR))
    (primrec_mulMatrixCodeComp hs hf hs hL (primrec_rightSchurResidualCodeComp hf hf hs hFS hFF hR))

/-- The exact pencil block in explicit finite row and column orders. -/
def encodeTrialPencilBlock (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ)
    (Y Z : Finset Index) {m n : ℕ} (rows : Fin m ≃ Y) (cols : Fin n ≃ Z) : GaussianMatrixCode :=
  encodeGaussianMatrix ((A.pencilMatrix q e Y Z).submatrix rows cols)

theorem rightSchurResidualCode_pencil (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ)
    {S F G : Finset Index} (X : SchurTrial S F) {s f g : ℕ}
    (es : Fin s ≃ S) (ef : Fin f ≃ F) (eg : Fin g ≃ G) :
    rightSchurResidualCode g f s (encodeTrialPencilBlock A q e G S eg es)
      (encodeTrialPencilBlock A q e G F eg ef) (encodeGaussianMatrix (X.right.submatrix ef es)) =
      encodeGaussianMatrix ((A.rightSchurResidual q e X G).submatrix eg es) := by
  simp only [rightSchurResidualCode,encodeTrialPencilBlock,mulMatrixCode_encode,subMatrixCode_encode,
    Matrix.submatrix_mul_equiv,RationalTrigTensor.rightSchurResidual]
  rfl

theorem leftSchurResidualCode_pencil (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ)
    {S F G : Finset Index} (X : SchurTrial S F) {s f g : ℕ}
    (es : Fin s ≃ S) (ef : Fin f ≃ F) (eg : Fin g ≃ G) :
    leftSchurResidualCode s f g (encodeTrialPencilBlock A q e S G es eg)
      (encodeGaussianMatrix (X.left.submatrix es ef)) (encodeTrialPencilBlock A q e F G ef eg) =
      encodeGaussianMatrix ((A.leftSchurResidual q e X G).submatrix es eg) := by
  simp only [leftSchurResidualCode,encodeTrialPencilBlock,mulMatrixCode_encode,subMatrixCode_encode,
    Matrix.submatrix_mul_equiv,RationalTrigTensor.leftSchurResidual]
  rfl

theorem trialSchurMatrixCode_pencil (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) {s f : ℕ} (es : Fin s ≃ S) (ef : Fin f ≃ F) :
    trialSchurMatrixCode s f (encodeTrialPencilBlock A q e S S es es) (encodeTrialPencilBlock A q e S F es ef)
      (encodeTrialPencilBlock A q e F S ef es) (encodeTrialPencilBlock A q e F F ef ef)
      (encodeGaussianMatrix (X.right.submatrix ef es)) (encodeGaussianMatrix (X.left.submatrix es ef)) =
      encodeGaussianMatrix ((A.trialSchurMatrix q e X).submatrix es es) := by
  rw [trialSchurMatrixCode,rightSchurResidualCode_pencil A q e X es ef ef]
  simp only [encodeTrialPencilBlock,mulMatrixCode_encode,subMatrixCode_encode,Matrix.submatrix_mul_equiv,
    RationalTrigTensor.trialSchurMatrix]
  rfl

end PeriodicAcoustic.RationalTrigTensor
