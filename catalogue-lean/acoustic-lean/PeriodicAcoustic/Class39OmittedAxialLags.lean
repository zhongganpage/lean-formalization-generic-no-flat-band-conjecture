import PeriodicAcoustic.Class38FiniteTraceProjection
import PeriodicAcoustic.Class37SmoothOuterCross

/-! Bounded axial lags omitted by the two-tail reference. The individual
lags have orthogonal inputs and outputs, so their bounds do not grow
with the number of rows. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class37 Class38

attribute [local instance] circleHaarMeasureSpace

/-- The reference keeps the actual compressions only when both labels
belong to the same exterior tail. -/
def IsOmittedAxialPair (N : ℕ) (r m : ℤ) : Prop :=
  ¬ ((N:ℤ) < r ∧ (N:ℤ) < m) ∧ ¬ (r < -(N:ℤ) ∧ m < -(N:ℤ))

instance (N : ℕ) (r m : ℤ) : Decidable (IsOmittedAxialPair N r m) := inferInstanceAs
  (Decidable (¬ ((N:ℤ) < r ∧ (N:ℤ) < m) ∧ ¬ (r < -(N:ℤ) ∧ m < -(N:ℤ))))

theorem abs_le_of_omittedAxialPair {N : ℕ} {r m : ℤ} (h : IsOmittedAxialPair N r m) :
    |r| ≤ (N:ℤ)+|r-m| ∧ |m| ≤ (N:ℤ)+|r-m| := by
  rcases h with ⟨hp,hm⟩
  rw [abs_le,abs_le]
  rcases le_or_gt 0 (r-m) with hd | hd
  · rw [abs_of_nonneg hd]
    omega
  · rw [abs_of_neg hd]
    omega

def omittedAxialLagRows (N : ℕ) (j : ℤ) : Finset ℤ :=
  (Finset.Icc (-(N:ℤ)-|j|) ((N:ℤ)+|j|)).filter (fun r => IsOmittedAxialPair N r (r-j))

theorem mem_omittedAxialLagRows {N : ℕ} {j r : ℤ} :
    r ∈ omittedAxialLagRows N j ↔ IsOmittedAxialPair N r (r-j) := by
  rw [omittedAxialLagRows,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨Finset.mem_Icc.mpr ?_,h⟩⟩
  have hb := (abs_le.mp (abs_le_of_omittedAxialPair h).1)
  have hj : r-(r-j) = j := by omega
  rw [hj] at hb
  omega

abbrev AxialBlockFamily := ℤ → ℤ → CellL2 →L[ℂ] CellL2

def projectedAxialBlock (W : AxialBlockFamily) (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (axialL2Projection r).comp ((W r m).comp (axialL2Projection m))

/-- Sum the omitted blocks with one fixed axial displacement. -/
def omittedAxialLag (N : ℕ) (W : AxialBlockFamily) (j : ℤ) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ omittedAxialLagRows N j, projectedAxialBlock W r (r-j)

private theorem norm_sum_sq_of_axialOrthogonal {J : Finset ℤ} (f : ℤ → CellL2)
    (hf : ∀ r ∈ J, ∀ m ∈ J, r ≠ m → inner ℂ (f r) (f m) = 0) :
    ‖∑ r ∈ J, f r‖^2 = ∑ r ∈ J, ‖f r‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),sum_inner]
  simp only [inner_sum,RCLike.re_eq_complex_re,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_eq_single_of_mem r hr]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f r)).symm
  · intro m hm hmr
    rw [hf r hr m hm hmr.symm,Complex.zero_re]

/-- One lag costs at most the common norm of its blocks, with no row
count factor. -/
theorem omittedAxialLag_opNorm_le (N : ℕ) (W : AxialBlockFamily) (j : ℤ)
    {e : ℝ} (he : 0 ≤ e)
    (hW : ∀ r ∈ omittedAxialLagRows N j, ‖projectedAxialBlock W r (r-j)‖ ≤ e) :
    ‖omittedAxialLag N W j‖ ≤ e := by
  let J := omittedAxialLagRows N j
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro u
  let z (r : ℤ) := projectedAxialBlock W r (r-j) u
  let f (r : ℤ) := axialL2Projection (r-j) u
  change ‖(∑ r ∈ J, projectedAxialBlock W r (r-j)) u‖ ≤ e*‖u‖
  rw [sum_apply]
  change ‖∑ r ∈ J, z r‖ ≤ e*‖u‖
  have hz (r : ℤ) (hr : r ∈ J) : ‖z r‖ ≤ e*‖f r‖ := by
    have heq : projectedAxialBlock W r (r-j) (f r) = z r := by
      simp only [projectedAxialBlock,ContinuousLinearMap.comp_apply,f,z,axialL2Projection_idempotent]
    rw [← heq]
    exact ((projectedAxialBlock W r (r-j)).le_opNorm (f r)).trans
      (mul_le_mul_of_nonneg_right (hW r hr) (norm_nonneg _))
  have horth (r : ℤ) (_ : r ∈ J) (m : ℤ) (_ : m ∈ J) (h : r ≠ m) : inner ℂ (z r) (z m) = 0 := by
    simp only [z,projectedAxialBlock,ContinuousLinearMap.comp_apply,axialL2Projection_inner,
      axialL2Projection_orthogonal h,inner_zero_right]
  have hsum : (∑ r ∈ J, ‖f r‖^2) ≤ ‖u‖^2 := by
    have hu := axialL2Projection_norm_hasSum u
    have hInj : Set.InjOn (fun r : ℤ => r-j) ↑J := by
      intro x _ y _ h
      change x-j = y-j at h
      omega
    have hImage : (∑ r ∈ J.image (fun r : ℤ => r-j), ‖axialL2Projection r u‖^2) =
        ∑ r ∈ J, ‖axialL2Projection (r-j) u‖^2 := Finset.sum_image hInj
    change (∑ r ∈ J, ‖axialL2Projection (r-j) u‖^2) ≤ ‖u‖^2
    rw [← hImage,← hu.tsum_eq]
    exact hu.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg u))).mp
  rw [norm_sum_sq_of_axialOrthogonal z horth,mul_pow]
  calc
    _ ≤ ∑ r ∈ J, (e*‖f r‖)^2 := Finset.sum_le_sum fun r hr =>
      pow_le_pow_left₀ (norm_nonneg _) (hz r hr) 2
    _ = e^2*(∑ r ∈ J, ‖f r‖^2) := by simp only [mul_pow,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

def omittedAxialOperator (N : ℕ) (W : AxialBlockFamily) : CellL2 →L[ℂ] CellL2 :=
  ∑' j : ℤ, omittedAxialLag N W j

set_option maxHeartbeats 600000 in
/-- A common summable envelope bounds the full omitted operator and
each finite-lag approximation, uniformly in any family of coefficients. -/
theorem omittedAxialOperator_tail_le (N : ℕ) (W : AxialBlockFamily) (e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hSum : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j)
    (S : Finset ℤ) :
    ‖omittedAxialOperator N W - ∑ j ∈ S, omittedAxialLag N W j‖ ≤ ∑' j : ↥((↑S : Set ℤ)ᶜ), e j := by
  have hLag (j : ℤ) : ‖omittedAxialLag N W j‖ ≤ e j :=
    omittedAxialLag_opNorm_le N W j (he j) (hW j)
  have hN : Summable (fun j => ‖omittedAxialLag N W j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hLag hSum
  have hEq : omittedAxialOperator N W - ∑ j ∈ S, omittedAxialLag N W j =
      ∑' j : ↥((↑S : Set ℤ)ᶜ), omittedAxialLag N W j := by
    rw [omittedAxialOperator,← hN.of_norm.sum_add_tsum_compl (s := S),add_sub_cancel_left]
  rw [hEq]
  exact (norm_tsum_le_tsum_norm (hN.subtype _)).trans
    (Summable.tsum_le_tsum (fun j => hLag j) (hN.subtype _) (hSum.subtype _))

end PeriodicAcoustic.Class39
