import PeriodicAcoustic.EtaGramOrderCode
import PeriodicAcoustic.GaussianTrialMatrixCode

/-! Check the weighted Gram inequalities with witness arrays read in
their standard encoded order and residuals in the supplied row order. -/

namespace PeriodicAcoustic.Inertia.R159

open Matrix Encodable GaussianRat Inertia.RationalFactor
open scoped Matrix

abbrev OrderedGramCheckInput := ((ℕ × ℕ) × GaussianMatrixCode × List ℕ × List ℕ) × GaussianGramPayloadCode

/-- Build the weighted Gram target and check the decoded witness after
translating its canonical index order into the block order. -/
def orderedGramCheck (upper : Bool) (x : OrderedGramCheckInput) : Bool :=
  let ((dims,M,w,v),c) := x
  let n := dims.2
  let (b,T,U,pivots) := blockOrderGramPayload n c
  let target := weightedGramTargetCode upper (dims,M,(w,v),ratMulCode b b)
  (checkedGramTargetCode b (n+n,T,U,pivots,target)).getD false

theorem primrec_orderedGramCheck : Primrec₂ orderedGramCheck := by
  let X := Bool × OrderedGramCheckInput
  have hx : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp hx
  have hn := Primrec.snd.comp hd
  have hM := Primrec.fst.comp (Primrec.snd.comp hx)
  have hwv := Primrec.snd.comp (Primrec.snd.comp hx)
  have hc := primrec_blockOrderGramPayload.comp hn (Primrec.snd.comp Primrec.snd)
  have hb := Primrec.fst.comp hc
  have hf := Primrec.snd.comp hc
  have hT := Primrec.fst.comp hf
  have hU := Primrec.fst.comp (Primrec.snd.comp hf)
  have hp := Primrec.snd.comp (Primrec.snd.comp hf)
  have htarget := primrec_weightedGramTargetCode.comp Primrec.fst
    (hd.pair (hM.pair (hwv.pair (primrec_ratMulCode.comp hb hb))))
  exact (Primrec.option_getD.comp (primrec_checkedGramTargetCode.comp hb
    ((Primrec.nat_add.comp hn hn).pair (hT.pair (hU.pair (hp.pair htarget))))) (Primrec.const false)).to₂

private theorem complexBlock_reindex {I J : Type*} {m n : ℕ}
    (f : Fin m ≃ I) (g : Fin n ≃ J) (A B : Matrix I J ℚ) :
    Inertia.rationalComplexBlock (A.submatrix f g) (B.submatrix f g) =
      (Inertia.rationalComplexBlock A B).submatrix (Equiv.sumCongr f f) (Equiv.sumCongr g g) := by
  ext i j
  cases i <;> cases j <;> rfl

private theorem weightedGram_reindex {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J] {m n : ℕ}
    (f : Fin m ≃ I) (g : Fin n ≃ J) (A B : Matrix I J ℚ) (w : J → ℚ) (v : I → ℚ) (β : ℚ)
    (upper : Bool) :
    (bif upper then Inertia.upperWeightedGram (A.submatrix f g) (B.submatrix f g) (w ∘ g) (v ∘ f) β
      else Inertia.lowerWeightedGram (A.submatrix f g) (B.submatrix f g) (w ∘ g) (v ∘ f) β) =
    (bif upper then Inertia.upperWeightedGram A B w v β else Inertia.lowerWeightedGram A B w v β).submatrix
      (Equiv.sumCongr g g) (Equiv.sumCongr g g) := by
  let R := Equiv.sumCongr f f
  let S := Equiv.sumCongr g g
  let T := Inertia.rationalComplexBlock A B
  have hv : (diagonal (Sum.elim v v)).submatrix R R = diagonal (Sum.elim (v ∘ f) (v ∘ f)) := by
    rw [submatrix_diagonal_equiv]
    congr 1
    funext i
    cases i <;> rfl
  have hw : (diagonal (fun i => β * Sum.elim w w i)).submatrix S S =
      diagonal (fun i => β * Sum.elim (w ∘ g) (w ∘ g) i) := by
    rw [submatrix_diagonal_equiv]
    congr 1
    funext i
    cases i <;> rfl
  have hG : (T.submatrix R S)ᵀ * diagonal (Sum.elim (v ∘ f) (v ∘ f)) * (T.submatrix R S) =
      (Tᵀ * diagonal (Sum.elim v v) * T).submatrix S S := by
    rw [← hv,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  cases upper
  · simp only [Bool.cond_false,Inertia.lowerWeightedGram,complexBlock_reindex]
    change _ = (Tᵀ * diagonal (Sum.elim v v) * T).submatrix S S -
      (diagonal (fun i => β * Sum.elim w w i)).submatrix S S
    rw [hG,hw]
  · simp only [Bool.cond_true,Inertia.upperWeightedGram,complexBlock_reindex]
    change _ = (diagonal (fun i => β * Sum.elim w w i)).submatrix S S -
      (Tᵀ * diagonal (Sum.elim v v) * T).submatrix S S
    rw [hw,hG]

set_option maxHeartbeats 1000000 in
/-- The row order may be chosen independently. The column order and the
witness are those of the encoded retained set. -/
theorem orderedGramCheck_encode {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Encodable J] {m : ℕ}
    (upper : Bool) (r : Fin m ≃ I) (c : GaussianGramWitness J) (M : Matrix I J GaussianRat)
    (w : J → ℚ) (v : I → ℚ) :
    let s := (Encodable.fintypeEquivFin (α := J)).symm
    orderedGramCheck upper (((m,Fintype.card J),encodeGaussianMatrix (M.submatrix r s),
      List.ofFn (fun i => encode (w (s i))),List.ofFn (fun i => encode (v (r i)))),encodedOrderedGram c) =
        (bif upper then c.passesUpper M w v else c.passesLower M w v) := by
  let n := Fintype.card J
  let s := (Encodable.fintypeEquivFin (α := J)).symm
  let A := M.map (fun z => z.re)
  let B := M.map (fun z => z.im)
  dsimp only
  simp only [orderedGramCheck,blockOrderGramPayload_encode,ratMulCode_encode,← pow_two]
  change (checkedGramTargetCode (encode c.bound)
    (n+n,encodeMatrix (c.factor.transform.submatrix (blockGramIndex J) (blockGramIndex J)),
      encodeMatrix (c.factor.leftInverse.submatrix (blockGramIndex J) (blockGramIndex J)),
      List.ofFn (fun i => encode (c.factor.pivots (blockGramIndex J i))),
      weightedGramTargetCode upper (encodeWeightedGramInput (A.submatrix r s) (B.submatrix r s)
        (w ∘ s) (v ∘ r) (c.bound^2)))).getD false = _
  rw [weightedGramTargetCode_encode,weightedGram_reindex,Matrix.submatrix_submatrix]
  have horder : (Equiv.sumCongr s s) ∘ sumIndex n = blockGramIndex J := rfl
  rw [horder]
  cases upper
  · rw [Bool.cond_false,checkedGramTargetCode_lower c M w v (blockGramIndex J),Option.getD_some]
    rfl
  · rw [Bool.cond_true,checkedGramTargetCode_upper c M w v (blockGramIndex J),Option.getD_some]
    rfl

end PeriodicAcoustic.Inertia.R159
