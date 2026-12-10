import PeriodicAcoustic.Class48WeightedRows

/-! The rational half-line certificate bounds every finite restriction of
the signed physical row comparison on integer axial labels. -/

noncomputable section

namespace PeriodicAcoustic.Class48

open scoped BigOperators

/-- The common natural label on the positive and negative axial halves. -/
def signedRowHalfIndex : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => n

@[simp] theorem signedRowHalfIndex_natCast (n : ℕ) : signedRowHalfIndex (n : ℤ) = n :=
  rfl

@[simp] theorem signedRowHalfIndex_negSucc (n : ℕ) : signedRowHalfIndex (Int.negSucc n) = n :=
  rfl

def signedRowOddMomentum (r : ℤ) : ℝ :=
  (oddMomentum (signedRowHalfIndex r) : ℚ)

def signedRowWeight (r : ℤ) : ℝ :=
  (rowWeight (signedRowHalfIndex r) : ℚ)

def signedRowDiagonal (r : ℤ) : ℝ :=
  (19/10)*signedRowOddMomentum r

def signedRowMargin (r : ℤ) : ℝ :=
  signedRowOddMomentum r/100

/-- The symmetric magnitude envelope at normalized imaginary height 3/2. -/
def signedRowEdge (r m : ℤ) : ℝ :=
  if (r-m).natAbs = 1 then
    if (0 ≤ r ↔ 0 ≤ m) then (signedRowOddMomentum r+signedRowOddMomentum m)*(9/40) else 39/80
  else if (r-m).natAbs = 2 then
    if (0 ≤ r ↔ 0 ≤ m) then (signedRowOddMomentum r+signedRowOddMomentum m)*(11/50) else 77/100
  else 0

theorem signedRowOddMomentum_pos (r : ℤ) : 0 < signedRowOddMomentum r := by
  unfold signedRowOddMomentum oddMomentum
  positivity

theorem signedRowWeight_pos (r : ℤ) : 0 < signedRowWeight r := by
  unfold signedRowWeight
  exact_mod_cast rowWeight_pos (signedRowHalfIndex r)

theorem signedRowEdge_nonneg (r m : ℤ) : 0 ≤ signedRowEdge r m := by
  have hr := (signedRowOddMomentum_pos r).le
  have hm := (signedRowOddMomentum_pos m).le
  unfold signedRowEdge
  split_ifs <;> positivity

theorem signedRowEdge_symm (r m : ℤ) : signedRowEdge r m = signedRowEdge m r := by
  have hd : (m-r).natAbs = (r-m).natAbs := by rw [← neg_sub r m,Int.natAbs_neg]
  have hSign : ((0 ≤ m ↔ 0 ≤ r) ↔ (0 ≤ r ↔ 0 ≤ m)) := iff_comm
  simp only [signedRowEdge,hd,hSign,add_comm]

theorem signedRowEdge_lag_one {r m : ℤ} (h : (r-m).natAbs = 1) :
    signedRowEdge r m =
      if (0 ≤ r ↔ 0 ≤ m) then (signedRowOddMomentum r+signedRowOddMomentum m)*(9/40) else 39/80 := by
  simp only [signedRowEdge,h,ite_true]

theorem signedRowEdge_lag_two {r m : ℤ} (h : (r-m).natAbs = 2) :
    signedRowEdge r m =
      if (0 ≤ r ↔ 0 ≤ m) then (signedRowOddMomentum r+signedRowOddMomentum m)*(11/50) else 77/100 := by
  simp only [signedRowEdge,h,show (2 : ℕ) ≠ 1 by decide,ite_true,ite_false]

theorem signedRowEdge_zero_of_other_lag {r m : ℤ}
    (h₁ : (r-m).natAbs ≠ 1) (h₂ : (r-m).natAbs ≠ 2) : signedRowEdge r m = 0 := by
  simp only [signedRowEdge,h₁,h₂,ite_false]

/-- The four possible off-diagonal entries at one signed axial row. -/
def signedRowNeighbors (r : ℤ) : Finset ℤ :=
  ({-2,-1,1,2} : Finset ℤ).image (fun k => r+k)

private theorem sum_signedRowNeighbors (r : ℤ) (f : ℤ → ℝ) :
    (∑ m ∈ signedRowNeighbors r, f m) = f (r-2)+f (r-1)+f (r+1)+f (r+2) := by
  rw [signedRowNeighbors,Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
  norm_num [Finset.sum_insert,sub_eq_add_neg,add_assoc]

private theorem signedRowEdge_zero_off_neighbors (r m : ℤ) (h : m ∉ signedRowNeighbors r) :
    signedRowEdge r m = 0 := by
  apply signedRowEdge_zero_of_other_lag
  · intro he
    have hm : m = r-1 ∨ m = r+1 := by omega
    apply h
    rcases hm with hm | hm
    · exact Finset.mem_image.mpr ⟨-1,by simp,by omega⟩
    · exact Finset.mem_image.mpr ⟨1,by simp,by omega⟩
  · intro he
    have hm : m = r-2 ∨ m = r+2 := by omega
    apply h
    rcases hm with hm | hm
    · exact Finset.mem_image.mpr ⟨-2,by simp,by omega⟩
    · exact Finset.mem_image.mpr ⟨2,by simp,by omega⟩

private theorem sum_signedRowEdge_mul_weight_le (S : Finset ℤ) (r : ℤ) :
    (∑ m ∈ S, signedRowEdge r m*signedRowWeight m) ≤
      ∑ m ∈ signedRowNeighbors r, signedRowEdge r m*signedRowWeight m := by
  let f (m : ℤ) := signedRowEdge r m*signedRowWeight m
  calc
    _ ≤ ∑ m ∈ S ∪ signedRowNeighbors r, f m :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun m _ _ => mul_nonneg (signedRowEdge_nonneg r m) (signedRowWeight_pos m).le)
    _ = _ := (Finset.sum_subset Finset.subset_union_right
      (fun m _ hm => by simp only [f,signedRowEdge_zero_off_neighbors r m hm,zero_mul])).symm

private def adjacentWeightOne (n m : ℕ) : ℝ :=
  (9/40)*((oddMomentum n : ℝ)+(oddMomentum m : ℝ))*(rowWeight m : ℝ)

private def adjacentWeightTwo (n m : ℕ) : ℝ :=
  (11/50)*((oddMomentum n : ℝ)+(oddMomentum m : ℝ))*(rowWeight m : ℝ)

private theorem signedRowEdge_mul_weight_same_one (n m : ℕ) (h : ((n : ℤ)-(m : ℤ)).natAbs = 1) :
    signedRowEdge (n : ℤ) (m : ℤ)*signedRowWeight (m : ℤ) = adjacentWeightOne n m := by
  rw [signedRowEdge_lag_one h,ite_eq_left (by omega)]
  simp only [adjacentWeightOne,signedRowOddMomentum,signedRowWeight,signedRowHalfIndex_natCast]
  ring

private theorem signedRowEdge_mul_weight_same_two (n m : ℕ) (h : ((n : ℤ)-(m : ℤ)).natAbs = 2) :
    signedRowEdge (n : ℤ) (m : ℤ)*signedRowWeight (m : ℤ) = adjacentWeightTwo n m := by
  rw [signedRowEdge_lag_two h,ite_eq_left (by omega)]
  simp only [adjacentWeightTwo,signedRowOddMomentum,signedRowWeight,signedRowHalfIndex_natCast]
  ring

private theorem signedRowEdge_weight_left_one (n : ℕ) :
    signedRowEdge (n : ℤ) ((n : ℤ)-1)*signedRowWeight ((n : ℤ)-1) =
      if n = 0 then (39/80)*(rowWeight 0 : ℝ) else adjacentWeightOne n (n-1) := by
  by_cases h : n = 0
  · subst n
    norm_num [signedRowEdge,signedRowWeight,rowWeight,show signedRowHalfIndex (-1) = 0 from rfl]
  · rw [ite_eq_right h,show (n : ℤ)-1 = ((n-1 : ℕ) : ℤ) by omega]
    exact signedRowEdge_mul_weight_same_one n (n-1) (by omega)

private theorem signedRowEdge_weight_left_two (n : ℕ) :
    signedRowEdge (n : ℤ) ((n : ℤ)-2)*signedRowWeight ((n : ℤ)-2) =
      if 2 ≤ n then adjacentWeightTwo n (n-2) else (77/100)*(rowWeight (1-n) : ℝ) := by
  by_cases h : 2 ≤ n
  · rw [ite_eq_left h,show (n : ℤ)-2 = ((n-2 : ℕ) : ℤ) by omega]
    exact signedRowEdge_mul_weight_same_two n (n-2) (by omega)
  · have hn : n < 2 := by omega
    interval_cases n <;> norm_num [signedRowEdge,signedRowWeight,rowWeight,
      show signedRowHalfIndex (-1) = 0 from rfl,show signedRowHalfIndex (-2) = 1 from rfl]

private theorem signedRowEdge_weight_right_one (n : ℕ) :
    signedRowEdge (n : ℤ) ((n : ℤ)+1)*signedRowWeight ((n : ℤ)+1) = adjacentWeightOne n (n+1) := by
  rw [show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) by omega]
  exact signedRowEdge_mul_weight_same_one n (n+1) (by omega)

private theorem signedRowEdge_weight_right_two (n : ℕ) :
    signedRowEdge (n : ℤ) ((n : ℤ)+2)*signedRowWeight ((n : ℤ)+2) = adjacentWeightTwo n (n+2) := by
  rw [show (n : ℤ)+2 = ((n+2 : ℕ) : ℤ) by omega]
  exact signedRowEdge_mul_weight_same_two n (n+2) (by omega)

/-- At a nonnegative integer label the complete signed row comparison is
exactly the rational certificate, including its two boundary crossings. -/
theorem signedRow_full_residual_natCast (n : ℕ) :
    signedRowDiagonal (n : ℤ)*signedRowWeight (n : ℤ) -
      (∑ m ∈ signedRowNeighbors (n : ℤ), signedRowEdge (n : ℤ) m*signedRowWeight m) =
        (weightedRowResidual n : ℝ) := by
  rw [sum_signedRowNeighbors,signedRowEdge_weight_left_two,signedRowEdge_weight_left_one,
    signedRowEdge_weight_right_one,signedRowEdge_weight_right_two]
  unfold weightedRowResidual signedRowDiagonal signedRowOddMomentum signedRowWeight
    adjacentWeightOne adjacentWeightTwo
  simp only [signedRowHalfIndex_natCast]
  push_cast
  by_cases hn : 2 ≤ n
  · have h₀ : n ≠ 0 := by omega
    have h₁ : 1 ≤ n := by omega
    have h₂ : ¬ n ≤ 1 := by omega
    simp only [ite_eq_left hn,ite_eq_left h₁,ite_eq_right h₀,ite_eq_right h₂]
    push_cast
    ring
  · have h : n < 2 := by omega
    interval_cases n <;> norm_num [oddMomentum,rowWeight]

private theorem signedRow_restricted_dominance_natCast (S : Finset ℤ) (n : ℕ) :
    signedRowMargin (n : ℤ) + (∑ m ∈ S, signedRowEdge (n : ℤ) m*(signedRowWeight m/signedRowWeight (n : ℤ))) ≤
      signedRowDiagonal (n : ℤ) := by
  let r : ℤ := n
  have hPos := signedRowWeight_pos r
  have hCert : ((oddMomentum n : ℝ)*(rowWeight n : ℝ)/100) ≤ (weightedRowResidual n : ℝ) := by
    exact_mod_cast weightedRowResidual_lower n
  have hMargin : signedRowMargin r*signedRowWeight r = (oddMomentum n : ℝ)*(rowWeight n : ℝ)/100 := by
    simp only [r,signedRowMargin,signedRowOddMomentum,signedRowWeight,signedRowHalfIndex_natCast]
    ring
  have hFull := signedRow_full_residual_natCast n
  apply (le_of_mul_le_mul_right · hPos)
  calc
    _ = signedRowMargin r*signedRowWeight r + (∑ m ∈ S, signedRowEdge r m*signedRowWeight m) := by
      rw [add_mul,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_assoc,div_mul_cancel₀ _ hPos.ne']
    _ ≤ signedRowMargin r*signedRowWeight r +
        (∑ m ∈ signedRowNeighbors r, signedRowEdge r m*signedRowWeight m) :=
      add_le_add le_rfl (sum_signedRowEdge_mul_weight_le S r)
    _ ≤ _ := by
      rw [hMargin]
      linarith only [hCert,hFull]

private def reflectSignedRow (r : ℤ) : ℤ := -r-1

private theorem reflectSignedRow_injective : Function.Injective reflectSignedRow := by
  intro r m h
  unfold reflectSignedRow at h
  omega

private theorem signedRowHalfIndex_reflect (r : ℤ) :
    signedRowHalfIndex (reflectSignedRow r) = signedRowHalfIndex r := by
  cases r with
  | ofNat n =>
    change signedRowHalfIndex (reflectSignedRow (n : ℤ)) = signedRowHalfIndex (n : ℤ)
    rw [show reflectSignedRow (n : ℤ) = Int.negSucc n by unfold reflectSignedRow; omega]
    rfl
  | negSucc n =>
    rw [show reflectSignedRow (Int.negSucc n) = (n : ℤ) by simp [reflectSignedRow,Int.negSucc_eq]]
    rfl

private theorem signedRowWeight_reflect (r : ℤ) : signedRowWeight (reflectSignedRow r) = signedRowWeight r := by
  simp only [signedRowWeight,signedRowHalfIndex_reflect]

private theorem signedRowOddMomentum_reflect (r : ℤ) :
    signedRowOddMomentum (reflectSignedRow r) = signedRowOddMomentum r := by
  simp only [signedRowOddMomentum,signedRowHalfIndex_reflect]

private theorem signedRowEdge_reflect (r m : ℤ) :
    signedRowEdge (reflectSignedRow r) (reflectSignedRow m) = signedRowEdge r m := by
  have hlag : (reflectSignedRow r-reflectSignedRow m).natAbs = (r-m).natAbs := by
    rw [show reflectSignedRow r-reflectSignedRow m = -(r-m) by unfold reflectSignedRow; ring,Int.natAbs_neg]
  have hSign : ((0 ≤ reflectSignedRow r ↔ 0 ≤ reflectSignedRow m) ↔ (0 ≤ r ↔ 0 ≤ m)) := by
    unfold reflectSignedRow
    omega
  simp only [signedRowEdge,hlag,hSign,signedRowOddMomentum_reflect]

/-- Deleting arbitrary columns can only improve each weighted signed row.
The residual margin is the same on both axial halves. -/
theorem signedRow_restricted_dominance (S : Finset ℤ) (r : ℤ) :
    signedRowMargin r + (∑ m ∈ S, signedRowEdge r m*(signedRowWeight m/signedRowWeight r)) ≤
      signedRowDiagonal r := by
  cases r with
  | ofNat n => exact signedRow_restricted_dominance_natCast S n
  | negSucc n =>
    have h := signedRow_restricted_dominance_natCast (S.image reflectSignedRow) n
    rw [← show reflectSignedRow (Int.negSucc n) = (n : ℤ) by simp [reflectSignedRow,Int.negSucc_eq],
      Finset.sum_image (fun _ _ _ _ he => reflectSignedRow_injective he)] at h
    simpa only [signedRowMargin,signedRowDiagonal,signedRowOddMomentum_reflect,signedRowWeight_reflect,
      signedRowEdge_reflect] using h

/-- The signed imaginary form envelope has margin w/100 on every finite
axial profile, with the natural label taken separately on each half. -/
theorem finite_signedRows_lower (S : Finset ℤ) (u : ℤ → ℝ) :
    (∑ i ∈ S, signedRowMargin i*(u i)^2) ≤
      (∑ i ∈ S, signedRowDiagonal i*(u i)^2) -
        ∑ i ∈ S, ∑ j ∈ S, signedRowEdge i j*u i*u j :=
  finite_weightedRows_lower S signedRowWeight signedRowDiagonal signedRowMargin u signedRowEdge
    (fun i _ => signedRowWeight_pos i) (fun i _ j _ => signedRowEdge_nonneg i j)
    (fun i _ j _ => signedRowEdge_symm i j) (fun i _ => signedRow_restricted_dominance S i)

/-- The odd-momentum margin in particular controls the unweighted
finite norm with constant 1/100. -/
theorem signedRowMargin_lower (r : ℤ) : (1/100 : ℝ) ≤ signedRowMargin r := by
  unfold signedRowMargin signedRowOddMomentum oddMomentum
  push_cast
  have hn : 0 ≤ (signedRowHalfIndex r : ℝ) := by positivity
  linarith only [hn]

/-- A finite matrix whose real entries obey the physical diagonal and
off-diagonal comparisons inherits the signed row margin. -/
theorem finite_signedRows_lower_of_entry_bounds
    (S : Finset ℤ) (u : ℤ → ℝ) (T : ℤ → ℤ → ℝ)
    (hDiag : ∀ i ∈ S, signedRowDiagonal i*(u i)^2 ≤ T i i)
    (hOff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -(signedRowEdge i j*u i*u j) ≤ T i j) :
    (∑ i ∈ S, signedRowMargin i*(u i)^2) ≤ ∑ i ∈ S, ∑ j ∈ S, T i j := by
  let d (i j : ℤ) := if i = j then signedRowDiagonal i*(u i)^2 else 0
  have hd : (∑ i ∈ S, ∑ j ∈ S, d i j) = ∑ i ∈ S, signedRowDiagonal i*(u i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp only [d,ite_true]
    · intro j _ hj
      simp only [d,Ne.symm hj,ite_false]
  have hBound (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) :
      d i j-signedRowEdge i j*u i*u j ≤ T i j := by
    by_cases he : i = j
    · subst j
      have hzero : signedRowEdge i i = 0 := by simp [signedRowEdge]
      simpa only [d,ite_true,hzero,zero_mul,sub_zero] using hDiag i hi
    · simpa only [d,he,ite_false,zero_sub] using hOff i hi j hj he
  refine (finite_signedRows_lower S u).trans ?_
  rw [← hd,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hBound i hi j hj))

end PeriodicAcoustic.Class48
