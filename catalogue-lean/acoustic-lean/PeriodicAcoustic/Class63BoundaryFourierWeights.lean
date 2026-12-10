import PeriodicAcoustic.Class63PhysicalCoreFourier
import PeriodicAcoustic.Class63LiteralDiskReduction

/-! Exact boundary weights and signs in the transverse Fourier chart. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class38 Class56 Class59

attribute [local instance] circleHaarMeasureSpace

theorem tailAxialLabel_injective : Function.Injective tailAxialLabel := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [tailAxialLabel] at h

theorem tailAxialLabel_mem_boundary (r : ℤ) : r ∈ tailBoundaryAxialRows ↔ ∃ i, tailAxialLabel i = r := by
  rw [mem_tailBoundaryAxialRows]
  constructor
  · intro hr
    have he : r = -4 ∨ r = -3 ∨ r = 2 ∨ r = 3 := by omega
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide +kernel

theorem boundaryFourierRows_norm_eq_trace (f : CellL2) :
    ‖boundaryFourierRows f‖ = ‖finiteAxialTrace tailBoundaryAxialRows f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [physicalFourierRowsCLM_norm_sq,norm_sq_finiteAxialTrace]
  have hRows : Finset.univ.image tailAxialLabel = tailBoundaryAxialRows := by
    ext r
    simp only [Finset.mem_image,Finset.mem_univ,true_and,tailAxialLabel_mem_boundary]
  rw [← hRows,Finset.sum_image (fun _ _ _ _ h => tailAxialLabel_injective h)]

theorem axialTraceWeight_tailAxialLabel (i : Fin 4) : axialTraceWeight (tailAxialLabel i) = (tailWeight i:ℝ) := by
  fin_cases i <;> norm_num [axialTraceWeight,tailAxialLabel,tailWeight]

theorem boundaryFourierRows_sqrt (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    boundaryFourierRows (tailTraceSqrt f) i m =
      (Real.sqrt (tailWeight i:ℝ):ℂ)*boundaryFourierRows f i m := by
  have hi : tailAxialLabel i ∈ tailBoundaryAxialRows := (tailAxialLabel_mem_boundary _).mpr ⟨i,rfl⟩
  simp only [physicalFourierRowsCLM_apply,tailTraceSqrt,weightedAxialTrace_coeff,Fin.cons_zero,
    ite_eq_left hi,axialTraceWeight_tailAxialLabel]

theorem boundaryFourierRows_invSqrt (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    boundaryFourierRows (tailTraceInvSqrt f) i m =
      ((Real.sqrt (tailWeight i:ℝ))⁻¹:ℂ)*boundaryFourierRows f i m := by
  have hi : tailAxialLabel i ∈ tailBoundaryAxialRows := (tailAxialLabel_mem_boundary _).mpr ⟨i,rfl⟩
  simp only [physicalFourierRowsCLM_apply,tailTraceInvSqrt,weightedAxialTrace_coeff,Fin.cons_zero,
    ite_eq_left hi,axialTraceWeight_tailAxialLabel,Complex.ofReal_inv]

theorem boundaryFourierRows_sign (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    boundaryFourierRows (tailBoundarySign f) i m = (tailSign i:ℂ)*boundaryFourierRows f i m := by
  let T := finiteAxialTrace ({-4,-3}:Finset ℤ)
  change mFourierCoeff (f-((2:ℝ):ℂ) • T f) (Fin.cons (tailAxialLabel i) m) = _
  simp only [physicalFourierRowsCLM_apply,← coefficientCLM_apply,map_sub,map_smul,smul_eq_mul]
  simp only [coefficientCLM_apply,T,finiteAxialTrace_coeff,Fin.cons_zero]
  fin_cases i <;> norm_num [tailAxialLabel,tailSign] <;> ring

/-- The physical weighted boundary insertion is exactly the source
signed inverse weight on the transverse Fourier boundary. -/
theorem boundaryFourierRows_signedInverse (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    boundaryFourierRows (tailTraceInvSqrt (tailBoundarySign (tailTraceInvSqrt f))) i m =
      ((tailSign i*(tailWeight i)⁻¹:ℚ):ℂ)*boundaryFourierRows f i m := by
  rw [boundaryFourierRows_invSqrt,boundaryFourierRows_sign,boundaryFourierRows_invSqrt]
  have hi : 0 < (tailWeight i:ℝ) := by fin_cases i <;> norm_num [tailWeight]
  have hSq : ((Real.sqrt (tailWeight i:ℝ)):ℂ)^2 = (tailWeight i:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hi.le,Complex.ofReal_ratCast]
  let a : ℂ := (Real.sqrt (tailWeight i:ℝ):ℂ)
  have hInv : a⁻¹*a⁻¹ = (tailWeight i:ℂ)⁻¹ := by
    rw [← pow_two,inv_pow]
    change (((Real.sqrt (tailWeight i:ℝ)):ℂ)^2)⁻¹ = _
    rw [hSq]
  calc
    _ = (tailSign i:ℂ)*(a⁻¹*a⁻¹)*boundaryFourierRows f i m := by dsimp only [a]; ring
    _ = _ := by rw [hInv,Rat.cast_mul,Rat.cast_inv]

end PeriodicAcoustic.Class63
