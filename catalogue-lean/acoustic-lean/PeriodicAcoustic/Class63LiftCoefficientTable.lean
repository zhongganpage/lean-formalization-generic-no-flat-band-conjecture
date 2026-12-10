import PeriodicAcoustic.Class63LiftPivotOrder

/-! Executable constant-time lookup of the exact eight-row lift stencil. -/

namespace PeriodicAcoustic.Class63

private def copyRow (a : ℕ) : LiftRow := (decide (4 ≤ a),Fin.ofNat 4 a)

private theorem copyRow_liftCopyIndex (i : LiftRow) : copyRow (liftCopyIndex i) = i := by
  rcases i with ⟨b,k⟩
  have hk := k.isLt
  cases b
  · have h : ¬ 4 ≤ k.val := by omega
    simp [copyRow,liftCopyIndex,h,Fin.ofNat, show k.val % 4 = k.val from Nat.mod_eq_of_lt hk]
  · have h : 4 ≤ 4+k.val := by omega
    simp [copyRow,liftCopyIndex,h,Fin.ofNat,show (4+k.val)%4 = k.val by omega]

private theorem liftCopyIndex_lt (i : LiftRow) : liftCopyIndex i < 8 := by
  rcases i with ⟨b,k⟩
  have hk := k.isLt
  cases b <;> simp [liftCopyIndex] <;> omega

private def coefficientTableDecode (k : ℕ) : TransverseIndex × LiftRow × LiftRow :=
  (![((k/5%9:ℕ):ℤ)-4,((k%5:ℕ):ℤ)-2],copyRow (k/360),copyRow (k/45%8))

def liftCoefficientTable : Array GaussianRat := Array.ofFn (fun k : Fin 2880 =>
  let p := coefficientTableDecode k.val
  liftedPotentialCoefficient p.1 p.2.1 p.2.2)

private def coefficientTablePosition (a b : ℕ) (i j : LiftRow) : ℕ :=
  360*liftCopyIndex i+45*liftCopyIndex j+5*a+b

private theorem coefficientTablePosition_lt {a b : ℕ} (ha : a < 9) (hb : b < 5) (i j : LiftRow) :
    coefficientTablePosition a b i j < 2880 := by
  have hi := liftCopyIndex_lt i
  have hj := liftCopyIndex_lt j
  unfold coefficientTablePosition
  omega

private theorem coefficientTable_decode_encode {a b : ℕ} (ha : a < 9) (hb : b < 5) (i j : LiftRow) :
    coefficientTableDecode (coefficientTablePosition a b i j) = (![(a:ℤ)-4,(b:ℤ)-2],i,j) := by
  let k := coefficientTablePosition a b i j
  have hI := liftCopyIndex_lt i
  have hJ := liftCopyIndex_lt j
  have hA : k/5%9 = a := by dsimp only [k,coefficientTablePosition]; omega
  have hB : k%5 = b := by dsimp only [k,coefficientTablePosition]; omega
  have hC : k/360 = liftCopyIndex i := by dsimp only [k,coefficientTablePosition]; omega
  have hD : k/45%8 = liftCopyIndex j := by dsimp only [k,coefficientTablePosition]; omega
  change coefficientTableDecode k = _
  simp only [coefficientTableDecode,hA,hB,hC,hD,copyRow_liftCopyIndex]

private def frequencyInBox (q : TransverseIndex) : Prop := -4 ≤ q 0 ∧ q 0 ≤ 4 ∧ -2 ≤ q 1 ∧ q 1 ≤ 2

private instance (q : TransverseIndex) : Decidable (frequencyInBox q) := by
  unfold frequencyInBox
  infer_instance

private theorem frequencyInBox_of_mem {q : TransverseIndex} (hq : q ∈ liftFrequencyBox) : frequencyInBox q := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  rw [Finset.mem_range] at ha hb
  change -4 ≤ (a:ℤ)-4 ∧ (a:ℤ)-4 ≤ 4 ∧ -2 ≤ (b:ℤ)-2 ∧ (b:ℤ)-2 ≤ 2
  omega

def coefficientFromTable (tab : Array GaussianRat) (q : TransverseIndex) (i j : LiftRow) : GaussianRat :=
  if frequencyInBox q then (tab[coefficientTablePosition (q 0+4).toNat (q 1+2).toNat i j]?).getD 0 else 0

theorem coefficientFromTable_exact (q : TransverseIndex) (i j : LiftRow) :
    coefficientFromTable liftCoefficientTable q i j = liftedPotentialCoefficient q i j := by
  by_cases h : frequencyInBox q
  · let a := (q 0+4).toNat
    let b := (q 1+2).toNat
    have ha : a < 9 := by unfold frequencyInBox at h; dsimp [a]; omega
    have hb : b < 5 := by unfold frequencyInBox at h; dsimp [b]; omega
    have hSize : coefficientTablePosition a b i j < liftCoefficientTable.size := by
      simpa only [liftCoefficientTable,Array.size_ofFn] using coefficientTablePosition_lt ha hb i j
    have hq : (![(a:ℤ)-4,(b:ℤ)-2] : TransverseIndex) = q := by
      funext d
      unfold frequencyInBox at h
      fin_cases d <;> simp [a,b] <;> omega
    rw [coefficientFromTable,ite_eq_left h]
    change (liftCoefficientTable[coefficientTablePosition a b i j]?).getD 0 = _
    rw [Array.getElem?_eq_getElem hSize,Option.getD_some]
    simp only [liftCoefficientTable,Array.getElem_ofFn,coefficientTable_decode_encode ha hb i j,hq]
  · rw [coefficientFromTable,ite_eq_right h,liftedPotentialCoefficient_zero_outside _ _ _ (fun hq => h (frequencyInBox_of_mem hq))]

end PeriodicAcoustic.Class63
