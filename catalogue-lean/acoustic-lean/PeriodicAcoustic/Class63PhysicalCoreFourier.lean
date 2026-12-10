import PeriodicAcoustic.Class63LiftStencil
import PeriodicAcoustic.Class63BoundaryTraceMass
import PeriodicAcoustic.Class59PhysicalBlockOperator
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! The actual four physical axial rows in the Fourier coordinates of
the lift, and the exact bounded hop symbol in those rows. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class37 Class38 Class43 Class56 Class59

attribute [local instance] circleHaarMeasureSpace

private theorem finiteCoordinate_proj_norm_le {ι : Type*} [Fintype ι] (i : ι) :
    ‖(PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => ℂ) i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [PiLp.proj_apply,one_mul] using PiLp.norm_apply_le v i

private def blockFourierComponent {ι : Type*} [Fintype ι] (i : ι) :
    TransverseBlockL2 (EuclideanSpace ℂ ι) →L[ℂ] TransverseBlockL2 ℂ :=
  lp.mapCLM 2 (fun _ => PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => ℂ) i)
    (by norm_num) (fun _ => finiteCoordinate_proj_norm_le i)

def physicalFourierRowsCLM {ι : Type*} [Fintype ι] (rows : ι → ℤ) :
    CellL2 →L[ℂ] PiLp 2 (fun _ : ι => TransverseBlockL2 ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => TransverseBlockL2 ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (blockFourierComponent i).comp (physicalAxialBlockFourierCLM rows))

theorem physicalFourierRowsCLM_apply {ι : Type*} [Fintype ι] (rows : ι → ℤ)
    (f : CellL2) (i : ι) (m : TransverseMode) :
    physicalFourierRowsCLM rows f i m = mFourierCoeff f (Fin.cons (rows i) m) := rfl

theorem physicalFourierRowsCLM_norm_sq {ι : Type*} [Fintype ι] (rows : ι → ℤ) (f : CellL2) :
    ‖physicalFourierRowsCLM rows f‖^2 = ∑ i, ‖axialL2Projection (rows i) f‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [transverseBlock_norm_sq,physicalAxialRow_norm_sq]
  simp only [physicalFourierRowsCLM_apply]

abbrev CoreTransverseRows := PiLp 2 (fun _ : Fin 4 => TransverseBlockL2 ℂ)

abbrev coreFourierRows := physicalFourierRowsCLM coreAxialLabel
abbrev boundaryFourierRows := physicalFourierRowsCLM tailAxialLabel

theorem coreAxialLabel_injective : Function.Injective coreAxialLabel := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [coreAxialLabel] at h

theorem coreAxialLabel_mem_rows (r : ℤ) : r ∈ coreAxialRows ↔ ∃ i, coreAxialLabel i = r := by
  rw [mem_coreAxialRows]
  constructor
  · intro hr
    have he : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 := by omega
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide +kernel

theorem coreFourierRows_norm_eq_trace (f : CellL2) :
    ‖coreFourierRows f‖ = ‖finiteAxialTrace coreAxialRows f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [physicalFourierRowsCLM_norm_sq,norm_sq_finiteAxialTrace]
  have hRows : Finset.univ.image coreAxialLabel = coreAxialRows := by
    ext r
    simp only [Finset.mem_image,Finset.mem_univ,true_and,coreAxialLabel_mem_rows]
  rw [← hRows,Finset.sum_image (fun _ _ _ _ h => coreAxialLabel_injective h)]

private theorem normalizedAxialHopMomentum_eq (r m : ℤ) :
    ((physicalScale:ℂ)⁻¹)*axialHopMomentum ((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I) r m =
      shiftedAxialMomentum r*shiftedAxialMomentum m := by
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold physicalScale axialHopMomentum shiftedAxialMomentum
  push_cast
  field_simp [hπ]
  ring

/-- The exact symbol in the finite stencil is the literal bounded
physical axial hop, with the source's normalized momentum factors. -/
theorem normalizedReferenceHop_pair_eq_symbol (r m : ℤ) (f g : CellL2) :
    inner ℂ f (normalizedReferenceHop r m g) =
      ∫ y : TransverseCell, axialSymbol r m y*
        (conj (transverseSectorForcing r f y)*transverseSectorForcing m g y) := by
  rw [normalizedReferenceHop,smul_apply,inner_smul_right,finiteAxialHop_pair_eq_slice]
  change ((physicalScale:ℂ)⁻¹)*(axialHopMomentum ((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I) r m * _) = _
  rw [← mul_assoc,normalizedAxialHopMomentum_eq,← integral_const_mul]
  congr 1
  funext y
  simp only [axialSymbol]
  ring

end PeriodicAcoustic.Class63
