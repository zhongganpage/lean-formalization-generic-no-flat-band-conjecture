import PeriodicAcoustic.Class63CoreMasks

/-! Euclidean coordinates in a finite transverse section preserve the
original inner product and extend every row by zero. -/

noncomputable section

open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class63

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

abbrev SectionRows (ι α : Type*) :=
  PiLp 2 (fun _ : ι => lp (fun _ : α => ℂ) 2)

abbrev SectionCoordinates (ι : Type*) (S : Finset α) :=
  EuclideanSpace ℂ (ι × {m // m ∈ S})

def finiteRowsInsertValue (S : Finset α) (x : SectionCoordinates ι S) : SectionRows ι α :=
  WithLp.toLp 2 fun i => ∑ m : {m // m ∈ S}, lp.single 2 m.val (x (i,m))

omit [Fintype ι] in
theorem finiteRowsInsertValue_apply (S : Finset α) (x : SectionCoordinates ι S)
    (i : ι) (m : α) :
    finiteRowsInsertValue S x i m = if h : m ∈ S then x (i,⟨m,h⟩) else 0 := by
  classical
  change (∑ j : {m // m ∈ S}, (lp.single 2 j.val (x (i,j)) : lp (fun _ : α => ℂ) 2)) m = _
  rw [lp.coeFn_sum,Finset.sum_apply]
  by_cases hm : m ∈ S
  · rw [dite_eq_left hm,Finset.sum_eq_single ⟨m,hm⟩]
    · simp [lp.single_apply]
    · intro j _ hj
      have h : m ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [lp.single_apply,Pi.single_eq_of_ne h]
    · simp
  · rw [dite_eq_right hm]
    apply Finset.sum_eq_zero
    intro j _
    have h : m ≠ j.val := fun he => hm (he.symm ▸ j.property)
    simp [lp.single_apply,Pi.single_eq_of_ne h]

def finiteRowsInsert (S : Finset α) : SectionCoordinates ι S →ₗ[ℂ] SectionRows ι α where
  toFun := finiteRowsInsertValue S
  map_add' x y := by
    apply PiLp.ext
    intro i
    apply lp.ext
    funext m
    change finiteRowsInsertValue S (x+y) i m = (finiteRowsInsertValue S x+finiteRowsInsertValue S y) i m
    simp only [finiteRowsInsertValue_apply,PiLp.add_apply,lp.coeFn_add,Pi.add_apply]
    by_cases hm : m ∈ S <;> simp [hm]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    apply lp.ext
    funext m
    change finiteRowsInsertValue S (c • x) i m = (c • finiteRowsInsertValue S x) i m
    simp only [finiteRowsInsertValue_apply,PiLp.smul_apply,lp.coeFn_smul,Pi.smul_apply]
    by_cases hm : m ∈ S <;> simp [hm]

def finiteRowsRestrict (S : Finset α) : SectionRows ι α →ₗ[ℂ] SectionCoordinates ι S where
  toFun x := WithLp.toLp 2 fun j => x j.1 j.2.val
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

omit [Fintype ι] in
theorem finiteRowsRestrict_insert (S : Finset α) (x : SectionCoordinates ι S) :
    finiteRowsRestrict S (finiteRowsInsert S x) = x := by
  apply PiLp.ext
  intro j
  change finiteRowsInsertValue S x j.1 j.2.val = x j
  rw [finiteRowsInsertValue_apply,dite_eq_left j.2.property]

omit [Fintype ι] in
theorem finiteRowsInsert_restrict (S : Finset α) (x : SectionRows ι α) (i : ι) (m : α) :
    finiteRowsInsert S (finiteRowsRestrict S x) i m = if m ∈ S then x i m else 0 := by
  change finiteRowsInsertValue S (finiteRowsRestrict S x) i m = _
  rw [finiteRowsInsertValue_apply]
  by_cases h : m ∈ S
  · simp only [dite_eq_left h,ite_eq_left h]
    rfl
  · simp only [dite_eq_right h,ite_eq_right h]

theorem inner_finiteRowsInsert (S : Finset α) (x y : SectionCoordinates ι S) :
    inner ℂ (finiteRowsInsert S x) (finiteRowsInsert S y) = inner ℂ x y := by
  classical
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [lp.inner_eq_tsum,tsum_eq_sum (s := S)]
  · rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro j _
    change inner ℂ (finiteRowsInsertValue S x i j.val) (finiteRowsInsertValue S y i j.val) = _
    simp only [finiteRowsInsertValue_apply,dite_eq_left j.property]
  · intro m hm
    change inner ℂ (finiteRowsInsertValue S x i m) (finiteRowsInsertValue S y i m) = 0
    simp [finiteRowsInsertValue_apply,hm]

theorem norm_finiteRowsInsert (S : Finset α) (x : SectionCoordinates ι S) :
    ‖finiteRowsInsert S x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (finiteRowsInsert S x),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) x,inner_finiteRowsInsert]

end PeriodicAcoustic.Class63

