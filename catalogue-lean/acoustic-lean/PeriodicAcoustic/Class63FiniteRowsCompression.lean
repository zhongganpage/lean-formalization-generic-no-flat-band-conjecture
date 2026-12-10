import PeriodicAcoustic.Class63FiniteRowsSection

/-! Compression into Euclidean Fourier coordinates preserves norms
and the quadratic form of the compressed operator. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def finiteRowsCompress (S : Finset α) (A : SectionRows ι α →L[ℂ] SectionRows ι α) :
    SectionCoordinates ι S →L[ℂ] SectionCoordinates ι S :=
  (finiteRowsSection S).comp (A.comp (finiteRowsInsertIsometry S).toContinuousLinearMap)

theorem finiteRowsCompress_apply (S : Finset α) (A : SectionRows ι α →L[ℂ] SectionRows ι α)
    (x : SectionCoordinates ι S) :
    finiteRowsCompress S A x = finiteRowsRestrict S (A (finiteRowsInsert S x)) :=
  finiteRowsSection_eq_restrict S _

theorem finiteRowsCompress_norm_le (S : Finset α)
    (A : SectionRows ι α →L[ℂ] SectionRows ι α) : ‖finiteRowsCompress S A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  let u := A (finiteRowsInsert S x)
  change ‖finiteRowsSection S u‖ ≤ ‖A‖*‖x‖
  calc
    _ ≤ ‖finiteRowsSection S‖*‖u‖ := (finiteRowsSection S).le_opNorm u
    _ ≤ ‖u‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (finiteRowsSection_norm_le S) (norm_nonneg u)
    _ ≤ ‖A‖*‖finiteRowsInsert S x‖ := A.le_opNorm _
    _ = _ := by rw [norm_finiteRowsInsert]

theorem inner_finiteRowsCompress (S : Finset α) (A : SectionRows ι α →L[ℂ] SectionRows ι α)
    (x y : SectionCoordinates ι S) :
    inner ℂ x (finiteRowsCompress S A y) =
      inner ℂ (finiteRowsInsert S x) (A (finiteRowsInsert S y)) := by
  rw [finiteRowsCompress_apply,inner_finiteRowsInsert_restrict]

end PeriodicAcoustic.Class63
