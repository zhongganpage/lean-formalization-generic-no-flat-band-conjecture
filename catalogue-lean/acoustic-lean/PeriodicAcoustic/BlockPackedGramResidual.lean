import PeriodicAcoustic.PackedGramResidual
import Mathlib.Logic.Equiv.Fin.Basic

/-! Independent packed column blocks avoid growing an integer across the full grid. -/

open scoped BigOperators

namespace PeriodicAcoustic.GaussianGramResidual

open private pack_add pack_sub pack_mul pack_sum from PeriodicAcoustic.PackedGramResidual

variable {n m blocks width : ℕ}

def blockColumnResidual (D d diag : ℤ) (pa : ℤ × ℤ) (active : Finset (Fin m))
    (row cols : Fin m → ℤ × ℤ) : ℤ × ℤ :=
  (D^2*pa.1 - (∑ k ∈ active, ((row k).1*(cols k).1 + (row k).2*(cols k).2)) - D^2*d*diag,
   D^2*pa.2 - (∑ k ∈ active, ((row k).2*(cols k).1 - (row k).1*(cols k).2)))

/-- A block need not contain the diagonal entry of the row. `diag` is
the pack of its restricted Kronecker indicator. -/
theorem packedResidualBlock_eq_shared
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ)) (L : Matrix (Fin n) (Fin m) (ℤ × ℤ))
    (B D d : ℤ) (i : Fin n) (slot : Fin width → Fin n) (pa : ℤ × ℤ) (diag : ℤ)
    (active : Finset (Fin m)) (row cols : Fin m → ℤ × ℤ)
    (hpa : (signedHornerPackFin B (fun j => (a i (slot j)).1),
      signedHornerPackFin B (fun j => (a i (slot j)).2)) = pa)
    (hdiag : signedHornerPackFin B (fun j => if i = slot j then 1 else 0) = diag)
    (hrow : ∀ k ∈ active, L i k = row k)
    (hzero : ∀ k ∉ active, L i k = (0, 0))
    (hcols : ∀ k, (signedHornerPackFin B (fun j => (L (slot j) k).1),
      signedHornerPackFin B (fun j => (L (slot j) k).2)) = cols k) :
    (signedHornerPackFin B (fun j => (residualPair a L D d i (slot j)).1),
      signedHornerPackFin B (fun j => (residualPair a L D d i (slot j)).2)) =
        blockColumnResidual D d diag pa active row cols := by
  have ha₁ := congrArg Prod.fst hpa
  have ha₂ := congrArg Prod.snd hpa
  have hcols₁ (k : Fin m) := congrArg Prod.fst (hcols k)
  have hcols₂ (k : Fin m) := congrArg Prod.snd (hcols k)
  dsimp only at ha₁ ha₂ hcols₁ hcols₂
  have hDdiag : signedHornerPackFin B (fun j => if i = slot j then D^2*d else 0) = D^2*d*diag := by
    rw [← hdiag, ← pack_mul]
    congr 1
    funext j
    split_ifs <;> simp
  have hGRe : (∑ k, ((L i k).1*(cols k).1 + (L i k).2*(cols k).2)) =
      ∑ k ∈ active, ((row k).1*(cols k).1 + (row k).2*(cols k).2) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun k _ hk => by simp [hzero k hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [hrow k hk]
  have hGIm : (∑ k, ((L i k).2*(cols k).1 - (L i k).1*(cols k).2)) =
      ∑ k ∈ active, ((row k).2*(cols k).1 - (row k).1*(cols k).2) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun k _ hk => by simp [hzero k hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [hrow k hk]
  apply Prod.ext
  · change signedHornerPackFin B (fun j => (residualPair a L D d i (slot j)).1) = _
    simp only [residualPair, blockColumnResidual]
    rw [pack_sub, pack_sub, pack_mul, pack_sum, hDdiag]
    simp only [pack_add, pack_mul, ha₁, hcols₁, hcols₂, hGRe]
  · change signedHornerPackFin B (fun j => (residualPair a L D d i (slot j)).2) = _
    simp only [residualPair, blockColumnResidual]
    rw [pack_sub, pack_mul, pack_sum]
    simp only [pack_sub, pack_mul, ha₂, hcols₁, hcols₂, hGIm]

/-- Disjoint column blocks give the original residual row norm after
decoding and adding their exact norms. -/
theorem residualRowSize_eq_sum_decoded_blocks
    (a : Matrix (Fin n) (Fin n) (ℤ × ℤ)) (L : Matrix (Fin n) (Fin m) (ℤ × ℤ))
    (D d : ℤ) (i : Fin n) (partition : Fin blocks × Fin width ≃ Fin n)
    (p : Fin blocks → ℤ × ℤ)
    (hm : m ≤ 1500) (hD0 : D ≠ 0) (hD : |D| ≤ (2 : ℤ)^22) (hd0 : 0 < d) (hd : d ≤ (2 : ℤ)^22)
    (ha : ∀ j, |(a i j).1| ≤ (2 : ℤ)^22 ∧ |(a i j).2| ≤ (2 : ℤ)^22)
    (hL : ∀ j k, |(L j k).1| ≤ (2 : ℤ)^26 ∧ |(L j k).2| ≤ (2 : ℤ)^26)
    (hp : ∀ b, (signedHornerPackFin (2^71) (fun j => (residualPair a L D d i (partition (b,j))).1),
      signedHornerPackFin (2^71) (fun j => (residualPair a L D d i (partition (b,j))).2)) = p b) :
    residualRowSize a L D d i = ∑ b, (balancedPackedAbsSum (2^71) width (p b).1 +
      balancedPackedAbsSum (2^71) width (p b).2) := by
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
  unfold residualRowSize
  let f (j : Fin n) := (residualPair a L D d i j).1.natAbs + (residualPair a L D d i j).2.natAbs
  change (∑ j, f j) = _
  rw [← partition.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hp₁ := congrArg Prod.fst (hp b)
  have hp₂ := congrArg Prod.snd (hp b)
  dsimp only at hp₁ hp₂
  rw [← hp₁, ← hp₂,
    balancedPackedAbsSum_vec _ (by norm_num) _ (fun j => hReal (partition (b,j))),
    balancedPackedAbsSum_vec _ (by norm_num) _ (fun j => hImag (partition (b,j))),
    ← Finset.sum_add_distrib]


end PeriodicAcoustic.GaussianGramResidual
