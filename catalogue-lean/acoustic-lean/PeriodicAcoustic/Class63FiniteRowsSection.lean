import PeriodicAcoustic.Class63FiniteRowsChart

/-! Restriction is the Hilbert adjoint of finite section inclusion. -/

noncomputable section

open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class63

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem inner_finiteRowsInsert_restrict (S : Finset α) (x : SectionCoordinates ι S)
    (y : SectionRows ι α) :
    inner ℂ (finiteRowsInsert S x) y = inner ℂ x (finiteRowsRestrict S y) := by
  classical
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [lp.inner_eq_tsum,tsum_eq_sum (s := S)]
  · rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro j _
    change inner ℂ (finiteRowsInsertValue S x i j.val) (y i j.val) =
      inner ℂ (x (i,j)) (y i j.val)
    rw [finiteRowsInsertValue_apply,dite_eq_left j.property]
  · intro m hm
    change inner ℂ (finiteRowsInsertValue S x i m) (y i m) = 0
    simp [finiteRowsInsertValue_apply,hm]

def finiteRowsInsertIsometry (S : Finset α) : SectionCoordinates ι S →ₗᵢ[ℂ] SectionRows ι α where
  toLinearMap := finiteRowsInsert S
  norm_map' := norm_finiteRowsInsert S

def finiteRowsSection (S : Finset α) : SectionRows ι α →L[ℂ] SectionCoordinates ι S :=
  (finiteRowsInsertIsometry S).toContinuousLinearMap.adjoint

theorem finiteRowsSection_eq_restrict (S : Finset α) (y : SectionRows ι α) :
    finiteRowsSection S y = finiteRowsRestrict S y := by
  apply ext_inner_left ℂ
  intro x
  rw [finiteRowsSection,ContinuousLinearMap.adjoint_inner_right]
  exact inner_finiteRowsInsert_restrict S x y

theorem finiteRowsSection_norm_le (S : Finset α) : ‖finiteRowsSection (ι := ι) S‖ ≤ 1 := by
  rw [finiteRowsSection,ContinuousLinearMap.adjoint.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

end PeriodicAcoustic.Class63

