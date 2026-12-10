import PeriodicAcoustic.GaussianGramResidual
import PeriodicAcoustic.BalancedPackedRows

/-! Check one residual row by two integer linear combinations of
packed columns, instead of checking each dot product separately. -/

open scoped BigOperators

namespace PeriodicAcoustic.GaussianGramResidual

variable {n m : ℕ}

private theorem pack_add (B : ℤ) (f g : Fin n → ℤ) :
    signedHornerPackFin B (fun i => f i + g i) =
      signedHornerPackFin B f + signedHornerPackFin B g := by
  simp only [signedHornerPackFin_eq_sum, add_mul, Finset.sum_add_distrib]

private theorem pack_sub (B : ℤ) (f g : Fin n → ℤ) :
    signedHornerPackFin B (fun i => f i - g i) =
      signedHornerPackFin B f - signedHornerPackFin B g := by
  simp only [signedHornerPackFin_eq_sum, sub_mul, Finset.sum_sub_distrib]

private theorem pack_mul (B c : ℤ) (f : Fin n → ℤ) :
    signedHornerPackFin B (fun i => c * f i) = c * signedHornerPackFin B f := by
  simp only [signedHornerPackFin_eq_sum, Finset.mul_sum, mul_assoc]

private theorem pack_sum {κ : Type*} [Fintype κ] (B : ℤ) (f : κ → Fin n → ℤ) :
    signedHornerPackFin B (fun i => ∑ j, f j i) = ∑ j, signedHornerPackFin B (f j) := by
  simp only [signedHornerPackFin_eq_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem pack_diagonal (B c : ℤ) (i : Fin n) :
    signedHornerPackFin B (fun j => if i = j then c else 0) = c * B^i.val := by
  rw [signedHornerPackFin_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def packedRealRow (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (B D d : ℤ) (i : Fin n) : ℤ :=
  D^2 * signedHornerPackFin B (fun j => (a i j).1) -
    (∑ k, ((L i k).1 * signedHornerPackFin B (fun j => (L j k).1) +
      (L i k).2 * signedHornerPackFin B (fun j => (L j k).2))) -
    D^2*d*B^i.val

def packedImagRow (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (B D : ℤ) (i : Fin n) : ℤ :=
  D^2 * signedHornerPackFin B (fun j => (a i j).2) -
    (∑ k, ((L i k).2 * signedHornerPackFin B (fun j => (L j k).1) -
      (L i k).1 * signedHornerPackFin B (fun j => (L j k).2)))

theorem pack_residual_real (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (B D d : ℤ) (i : Fin n) :
    signedHornerPackFin B (fun j => (residualPair a L D d i j).1) =
      packedRealRow a L B D d i := by
  simp only [residualPair, packedRealRow]
  rw [pack_sub, pack_sub, pack_mul, pack_sum, pack_diagonal]
  simp_rw [pack_add, pack_mul]

theorem pack_residual_imag (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (B D d : ℤ) (i : Fin n) :
    signedHornerPackFin B (fun j => (residualPair a L D d i j).2) =
      packedImagRow a L B D i := by
  simp only [residualPair, packedImagRow]
  rw [pack_sub, pack_mul, pack_sum]
  simp_rw [pack_sub, pack_mul]

theorem residual_row_eq_of_packed
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (B D d : ℤ) (i : Fin n)
    (e : Fin n → ℤ × ℤ) (hB : 0 < B)
    (hSmallReal : ∀ j, |(residualPair a L D d i j).1 - (e j).1| < B)
    (hSmallImag : ∀ j, |(residualPair a L D d i j).2 - (e j).2| < B)
    (hReal : packedRealRow a L B D d i = signedHornerPackFin B (fun j => (e j).1))
    (hImag : packedImagRow a L B D i = signedHornerPackFin B (fun j => (e j).2)) :
    ∀ j, residualPair a L D d i j = e j := by
  intro j
  apply Prod.ext
  · exact congrFun (signedHornerPackFin_eq_of_difference_bound B hB _ _ hSmallReal
      ((pack_residual_real a L B D d i).trans hReal)) j
  · exact congrFun (signedHornerPackFin_eq_of_difference_bound B hB _ _ hSmallImag
      ((pack_residual_imag a L B D d i).trans hImag)) j

/-- The integer row sum of a proposed residual, using the real and imaginary parts. -/
def residualDataRowSize (e : Fin n → ℤ × ℤ) : ℕ :=
  ∑ j, ((e j).1.natAbs + (e j).2.natAbs)

private theorem abs_sub_bound (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem abs_mul_bound {x y X Y : ℤ} (hX : |x| ≤ X) (hY : |y| ≤ Y) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)

private theorem gram_sum_abs_bound (hm : m ≤ 1500) (f : Fin m → ℤ)
    (hf : ∀ k, |f k| ≤ (2 : ℤ)^53) : |∑ k, f k| ≤ (2 : ℤ)^64 := by
  have hm' : (m : ℤ) ≤ 1500 := by exact_mod_cast hm
  calc
    |∑ k, f k| ≤ ∑ k, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (2 : ℤ)^53 := Finset.sum_le_sum (fun k _ => hf k)
    _ = (m : ℤ) * (2 : ℤ)^53 := by simp
    _ ≤ (1500 : ℤ) * (2 : ℤ)^53 := mul_le_mul_of_nonneg_right hm' (by norm_num)
    _ ≤ (2 : ℤ)^64 := by norm_num

private theorem datum_bounds (e : Fin n → ℤ × ℤ) (j : Fin n) :
    |(e j).1| ≤ (residualDataRowSize e : ℤ) ∧ |(e j).2| ≤ (residualDataRowSize e : ℤ) := by
  have hs : (e j).1.natAbs + (e j).2.natAbs ≤ residualDataRowSize e := by
    unfold residualDataRowSize
    exact Finset.single_le_sum (f := fun k => (e k).1.natAbs + (e k).2.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hR : (e j).1.natAbs ≤ residualDataRowSize e := (by omega : (e j).1.natAbs ≤ _).trans hs
  have hI : (e j).2.natAbs ≤ residualDataRowSize e := (by omega : (e j).2.natAbs ≤ _).trans hs
  exact ⟨by simpa only [← Int.natCast_natAbs] using (show ((e j).1.natAbs : ℤ) ≤ _ by exact_mod_cast hR),
    by simpa only [← Int.natCast_natAbs] using (show ((e j).2.natAbs : ℤ) ≤ _ by exact_mod_cast hI)⟩

/-- The Class 227 size bounds keep the real and imaginary digit differences
strictly below the base used for the packed Gram check. -/
theorem residual_entry_difference_abs_lt_pow70
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (D d : ℤ) (i : Fin n)
    (e : Fin n → ℤ × ℤ) (hm : m ≤ 1500)
    (hD : |D| ≤ (2 : ℤ)^22) (hd0 : 0 ≤ d) (hd : d ≤ (2 : ℤ)^22)
    (ha : ∀ j, |(a i j).1| ≤ (2 : ℤ)^22 ∧ |(a i j).2| ≤ (2 : ℤ)^22)
    (hL : ∀ j k, |(L j k).1| ≤ (2 : ℤ)^26 ∧ |(L j k).2| ≤ (2 : ℤ)^26)
    (he : (residualDataRowSize e : ℤ) < D^2*d) (j : Fin n) :
    |(residualPair a L D d i j).1 - (e j).1| < (2 : ℤ)^70 ∧
      |(residualPair a L D d i j).2 - (e j).2| < (2 : ℤ)^70 := by
  have hD2 : |D^2| ≤ (2 : ℤ)^44 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg D) hD 2).trans_eq (by norm_num)
  have hA (q : ℤ) (hq : |q| ≤ (2 : ℤ)^22) : |D^2*q| ≤ (2 : ℤ)^66 :=
    (abs_mul_bound hD2 hq).trans_eq (by norm_num)
  have hDiag : |(if i = j then D^2*d else 0 : ℤ)| ≤ (2 : ℤ)^66 := by
    split_ifs
    · exact hA d (by rwa [abs_of_nonneg hd0])
    · norm_num
  have hDD : D^2*d ≤ (2 : ℤ)^66 := by
    have h := hA d (by rwa [abs_of_nonneg hd0])
    simpa only [abs_of_nonneg (mul_nonneg (sq_nonneg D) hd0)] using h
  have hDigit : |(e j).1| ≤ (2 : ℤ)^66 ∧ |(e j).2| ≤ (2 : ℤ)^66 :=
    ⟨(datum_bounds e j).1.trans (he.le.trans hDD), (datum_bounds e j).2.trans (he.le.trans hDD)⟩
  let x (k : Fin m) := (L i k).1 * (L j k).1 + (L i k).2 * (L j k).2
  let y (k : Fin m) := (L i k).2 * (L j k).1 - (L i k).1 * (L j k).2
  have hX : |∑ k, x k| ≤ (2 : ℤ)^64 := by
    apply gram_sum_abs_bound hm
    intro k
    exact ((abs_add_le _ _).trans (add_le_add (abs_mul_bound (hL i k).1 (hL j k).1)
      (abs_mul_bound (hL i k).2 (hL j k).2))).trans_eq (by norm_num)
  have hY : |∑ k, y k| ≤ (2 : ℤ)^64 := by
    apply gram_sum_abs_bound hm
    intro k
    exact ((abs_sub_bound _ _).trans (add_le_add (abs_mul_bound (hL i k).2 (hL j k).1)
      (abs_mul_bound (hL i k).1 (hL j k).2))).trans_eq (by norm_num)
  constructor
  · change |D^2*(a i j).1 - (∑ k, x k) - (if i = j then D^2*d else 0) - (e j).1| < _
    calc
      _ ≤ (2 : ℤ)^66 + (2 : ℤ)^64 + (2 : ℤ)^66 + (2 : ℤ)^66 :=
        (abs_sub_bound _ _).trans (add_le_add
          ((abs_sub_bound _ _).trans (add_le_add
            ((abs_sub_bound _ _).trans (add_le_add (hA _ (ha j).1) hX)) hDiag)) hDigit.1)
      _ < _ := by norm_num
  · change |D^2*(a i j).2 - (∑ k, y k) - (e j).2| < _
    calc
      _ ≤ (2 : ℤ)^66 + (2 : ℤ)^64 + (2 : ℤ)^66 :=
        (abs_sub_bound _ _).trans (add_le_add
          ((abs_sub_bound _ _).trans (add_le_add (hA _ (ha j).2) hY)) hDigit.2)
      _ < _ := by norm_num

/-- Two packed integer equalities and the small candidate row sum give the
strict row bound for the exact residual used by the Gram certificate. -/
theorem residualRowSize_lt_of_packed_pow70
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (D d : ℤ) (i : Fin n)
    (e : Fin n → ℤ × ℤ) (hm : m ≤ 1500)
    (hD : |D| ≤ (2 : ℤ)^22) (hd0 : 0 ≤ d) (hd : d ≤ (2 : ℤ)^22)
    (ha : ∀ j, |(a i j).1| ≤ (2 : ℤ)^22 ∧ |(a i j).2| ≤ (2 : ℤ)^22)
    (hL : ∀ j k, |(L j k).1| ≤ (2 : ℤ)^26 ∧ |(L j k).2| ≤ (2 : ℤ)^26)
    (he : (residualDataRowSize e : ℤ) < D^2*d)
    (hR : packedRealRow a L (2^70) D d i = signedHornerPackFin (2^70) (fun j => (e j).1))
    (hI : packedImagRow a L (2^70) D i = signedHornerPackFin (2^70) (fun j => (e j).2)) :
    (residualRowSize a L D d i : ℤ) < D^2*d := by
  have hSmall := residual_entry_difference_abs_lt_pow70 a L D d i e hm hD hd0 hd ha hL he
  have heq := residual_row_eq_of_packed a L (2^70) D d i e (by norm_num)
    (fun j => (hSmall j).1) (fun j => (hSmall j).2) hR hI
  unfold residualRowSize
  simp_rw [heq]
  exact he

/-- A centered digit scan computes the residual row norm without a separate witness row. -/
theorem residualRowSize_eq_decode_packed
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ))
    (L : Matrix (Fin n) (Fin m) (ℤ × ℤ)) (D d : ℤ) (i : Fin n)
    (hm : m ≤ 1500)
    (hD0 : D ≠ 0) (hD : |D| ≤ (2 : ℤ)^22) (hd0 : 0 < d) (hd : d ≤ (2 : ℤ)^22)
    (ha : ∀ j, |(a i j).1| ≤ (2 : ℤ)^22 ∧ |(a i j).2| ≤ (2 : ℤ)^22)
    (hL : ∀ j k, |(L j k).1| ≤ (2 : ℤ)^26 ∧ |(L j k).2| ≤ (2 : ℤ)^26) :
    residualRowSize a L D d i =
      balancedPackedAbsSum (2^71) n (packedRealRow a L (2^71) D d i) +
      balancedPackedAbsSum (2^71) n (packedImagRow a L (2^71) D i) := by
  let zeroRow : Fin n → ℤ × ℤ := fun _ => (0,0)
  have hzero : (residualDataRowSize zeroRow : ℤ) < D^2*d := by
    simpa [residualDataRowSize, zeroRow] using (mul_pos (sq_pos_of_ne_zero hD0) hd0)
  have hSmall := residual_entry_difference_abs_lt_pow70 a L D d i zeroRow
    hm hD hd0.le hd ha hL hzero
  have hDigit (z : ℤ) (hz : |z| < (2 : ℤ)^70) :
      -((2 : ℤ)^71/2) ≤ z ∧ z < (2 : ℤ)^71/2 := by
    have h := abs_lt.mp hz
    norm_num at h ⊢
    omega
  have hReal j := hDigit (residualPair a L D d i j).1
    (by simpa only [zeroRow, sub_zero] using (hSmall j).1)
  have hImag j := hDigit (residualPair a L D d i j).2
    (by simpa only [zeroRow, sub_zero] using (hSmall j).2)
  rw [← pack_residual_real, ← pack_residual_imag,
    balancedPackedAbsSum_vec _ (by norm_num) _ hReal,
    balancedPackedAbsSum_vec _ (by norm_num) _ hImag]
  exact Finset.sum_add_distrib

end PeriodicAcoustic.GaussianGramResidual
