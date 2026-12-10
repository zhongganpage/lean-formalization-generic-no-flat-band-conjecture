import PeriodicAcoustic.RationalCodeOperations
import PeriodicAcoustic.RationalComplexFourier

/-! Finite Gaussian-rational dot products, with both coordinates represented
by the standard rational codes. -/

namespace PeriodicAcoustic.GaussianRat

open Encodable
open scoped Matrix

abbrev Code := ℕ × ℕ

/-- Standard rational codes for the real and imaginary parts. -/
def encodeCode (z : GaussianRat) : Code := (encode z.re,encode z.im)

def addCode (z w : Code) : Code := (ratAddCode z.1 w.1,ratAddCode z.2 w.2)

def mulCode (z w : Code) : Code :=
  (ratSubCode (ratMulCode z.1 w.1) (ratMulCode z.2 w.2),
    ratAddCode (ratMulCode z.1 w.2) (ratMulCode z.2 w.1))

def starCode (z : Code) : Code := (z.1,ratNegCode z.2)

theorem primrec_addCode : Primrec₂ addCode := by
  have h₁ : Primrec (fun a : Code × Code => ratAddCode a.1.1 a.2.1) :=
    primrec_ratAddCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h₂ : Primrec (fun a : Code × Code => ratAddCode a.1.2 a.2.2) :=
    primrec_ratAddCode.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact (h₁.pair h₂).to₂

theorem primrec_mulCode : Primrec₂ mulCode := by
  have hr : Primrec (fun a : Code × Code => a.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun a : Code × Code => a.1.2) := Primrec.snd.comp Primrec.fst
  have kr : Primrec (fun a : Code × Code => a.2.1) := Primrec.fst.comp Primrec.snd
  have ki : Primrec (fun a : Code × Code => a.2.2) := Primrec.snd.comp Primrec.snd
  exact ((primrec_ratSubCode.comp (primrec_ratMulCode.comp hr kr) (primrec_ratMulCode.comp hi ki)).pair
    (primrec_ratAddCode.comp (primrec_ratMulCode.comp hr ki) (primrec_ratMulCode.comp hi kr))).to₂

theorem primrec_starCode : Primrec starCode :=
  Primrec.fst.pair (primrec_ratNegCode.comp Primrec.snd)

theorem addCode_encode (z w : GaussianRat) : addCode (encodeCode z) (encodeCode w) = encodeCode (z+w) := by
  simp [addCode,encodeCode,ratAddCode_encode]

theorem mulCode_encode (z w : GaussianRat) : mulCode (encodeCode z) (encodeCode w) = encodeCode (z*w) := by
  simp [mulCode,encodeCode,ratMulCode_encode,ratAddCode_encode,ratSubCode_encode,sub_eq_add_neg]

theorem starCode_encode (z : GaussianRat) : starCode (encodeCode z) = encodeCode (star z) := by
  simp [starCode,encodeCode,ratNegCode_encode,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

/-- Concrete dot product as the left fold of the products of corresponding
entries. As with `List.zip`, an unmatched suffix contributes no terms. -/
def dotProductFold (xs ys : List GaussianRat) : GaussianRat :=
  (xs.zip ys).foldl (fun acc p => acc + p.1*p.2) 0

private def dotStep (st : Code × List Code) (z : Code) : Code × List Code :=
  match st.2 with
  | [] => st
  | w :: tail => (addCode st.1 (mulCode z w),tail)

private theorem primrec_dotStep : Primrec₂ dotStep := by
  let X := (Code × List Code) × Code
  let Y := Code × List Code
  have hlist : Primrec (fun a : X => a.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun a : X × Y => a.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hz : Primrec (fun a : X × Y => a.1.2) := Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun a : X × Y => a.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun a : X × Y => a.2.2) := Primrec.snd.comp Primrec.snd
  have hcons : Primrec (fun a : X × Y => (addCode a.1.1.1 (mulCode a.1.2 a.2.1),a.2.2)) :=
    (primrec_addCode.comp hacc (primrec_mulCode.comp hz hw)).pair ht
  refine (Primrec.list_casesOn hlist Primrec.fst hcons.to₂).to₂.of_eq (fun st z => ?_)
  cases h : st.2 <;> simp [dotStep,h]

/-- Evaluate the finite zipped dot product of the two coded lists. -/
def dotProductCode (xs ys : List Code) : Code :=
  (xs.foldl dotStep (encodeCode 0,ys)).1

theorem primrec_dotProductCode : Primrec₂ dotProductCode := by
  let X := List Code × List Code
  have hs : Primrec (fun a : X => (encodeCode 0,a.2)) := (Primrec.const (encodeCode 0)).pair Primrec.snd
  have hstep : Primrec₂ (fun (_ : X) (p : (Code × List Code) × Code) => dotStep p.1 p.2) :=
    primrec_dotStep.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right)
  exact (Primrec.fst.comp (Primrec.list_foldl Primrec.fst hs hstep)).to₂

private theorem foldl_dotStep_empty (xs : List Code) (acc : Code) :
    xs.foldl dotStep (acc,[]) = (acc,[]) := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa only [List.foldl_cons,dotStep] using ih

private theorem foldl_dotStep_encode (xs ys : List GaussianRat) (acc : GaussianRat) :
    ((xs.map encodeCode).foldl dotStep (encodeCode acc,ys.map encodeCode)).1 =
      encodeCode ((xs.zip ys).foldl (fun t p => t+p.1*p.2) acc) := by
  induction xs generalizing ys acc with
  | nil => rfl
  | cons z xs ih =>
    cases ys with
    | nil =>
      rw [List.map_nil,foldl_dotStep_empty]
      rfl
    | cons w ys =>
      simp only [List.map_cons,List.foldl_cons,List.zip_cons_cons,dotStep,mulCode_encode,addCode_encode]
      exact ih ys (acc+z*w)

/-- Exact agreement with the concrete Gaussian-rational dot product for
all lengths, including either list empty. -/
theorem dotProductCode_encode (xs ys : List GaussianRat) :
    dotProductCode (xs.map encodeCode) (ys.map encodeCode) = encodeCode (dotProductFold xs ys) :=
  foldl_dotStep_encode xs ys 0

/-- A row and column in their common `Fin n` order give the standard
matrix dot product. -/
theorem dotProductFold_ofFn {n : ℕ} (x y : Fin n → GaussianRat) :
    dotProductFold (List.ofFn x) (List.ofFn y) = x ⬝ᵥ y := by
  have hzip : ((List.ofFn x).zip (List.ofFn y)).map (fun p => p.1*p.2) = List.ofFn (fun i => x i*y i) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.ofFn_succ,ih]
  rw [dotProductFold,← List.foldl_map,← List.sum_eq_foldl,hzip,List.sum_ofFn]
  rfl

theorem dotProductCode_ofFn {n : ℕ} (x y : Fin n → GaussianRat) :
    dotProductCode ((List.ofFn x).map encodeCode) ((List.ofFn y).map encodeCode) =
      encodeCode (x ⬝ᵥ y) := by
  rw [dotProductCode_encode,dotProductFold_ofFn]

end PeriodicAcoustic.GaussianRat
