import PeriodicAcoustic.Class56BlockRowNorm
import PeriodicAcoustic.Class38FiniteTraceProjection
import PeriodicAcoustic.AxialProductInvariance

/-! Orthogonal physical row analysis realizes a finite Hilbert row
matrix on the value space without changing its norm bound. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

attribute [local instance] circleHaarMeasureSpace

section Rows

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def physicalRowAnalysis (r : ι → ℤ) : CellL2 →L[ℂ] PiLp 2 (fun _ : ι => CellL2) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => axialL2Projection (r i)))

omit [Fintype ι] in
theorem physicalRowAnalysis_apply (r : ι → ℤ) (f : CellL2) (i : ι) :
    physicalRowAnalysis r f i = axialL2Projection (r i) f := by simp [physicalRowAnalysis]

theorem physicalRowAnalysis_norm_le (r : ι → ℤ) (hr : Function.Injective r) :
    ‖physicalRowAnalysis r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [physicalRowAnalysis_apply]
  have h := (axialL2Projection_norm_hasSum f).tsum_eq
  have hs : (∑ j ∈ Finset.univ.image r, ‖axialL2Projection j f‖^2) =
      ∑ i : ι, ‖axialL2Projection (r i) f‖^2 :=
    Finset.sum_image (fun _ _ _ _ he => hr he)
  rw [← h,← hs]
  exact (axialL2Projection_norm_hasSum f).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem physicalRowAnalysis_adjoint_apply (r : ι → ℤ) (v : PiLp 2 (fun _ : ι => CellL2)) :
    (physicalRowAnalysis r).adjoint v = ∑ i, axialL2Projection (r i) (v i) := by
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,inner_sum]
  simp only [physicalRowAnalysis_apply,axialL2Projection_inner]

def physicalRowMatrix (r : ι → ℤ) (m : κ → ℤ) (B : ι → κ → CellL2 →L[ℂ] CellL2) :
    CellL2 →L[ℂ] CellL2 :=
  (physicalRowAnalysis r).adjoint.comp ((blockRowOperator B).comp (physicalRowAnalysis m))

theorem physicalRowMatrix_eq_sum (r : ι → ℤ) (m : κ → ℤ)
    (B : ι → κ → CellL2 →L[ℂ] CellL2) :
    physicalRowMatrix r m B = ∑ i, ∑ j,
      (axialL2Projection (r i)).comp ((B i j).comp (axialL2Projection (m j))) := by
  ext f : 1
  simp only [physicalRowMatrix,ContinuousLinearMap.comp_apply,physicalRowAnalysis_adjoint_apply,
    blockRowOperator_apply,physicalRowAnalysis_apply,sum_apply,map_sum]

theorem physicalRowMatrix_norm_le (r : ι → ℤ) (m : κ → ℤ)
    (hr : Function.Injective r) (hm : Function.Injective m) (B : ι → κ → CellL2 →L[ℂ] CellL2) :
    ‖physicalRowMatrix r m B‖ ≤ ‖blockRowOperator B‖ := by
  unfold physicalRowMatrix
  calc
    _ ≤ ‖(physicalRowAnalysis r).adjoint‖*‖(blockRowOperator B).comp (physicalRowAnalysis m)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*(‖blockRowOperator B‖*1) := by
      refine mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one
      · rw [ContinuousLinearMap.adjoint.norm_map]
        exact physicalRowAnalysis_norm_le r hr
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (physicalRowAnalysis_norm_le m hm) (norm_nonneg _))
    _ = _ := by simp

end Rows

end PeriodicAcoustic.Class56
