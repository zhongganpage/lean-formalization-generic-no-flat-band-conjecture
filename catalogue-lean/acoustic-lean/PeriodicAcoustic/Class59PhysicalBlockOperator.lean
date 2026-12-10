import PeriodicAcoustic.Class59RetainedFourierOperator
import PeriodicAcoustic.Class38FiniteHopOperator

/-! The extraction of finitely many actual axial rows is a continuous
linear map into their transverse Fourier blocks. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

open Class38

private theorem physicalAxialBlockFourier_norm_le {ι : Type*} [Fintype ι]
    (rows : ι → ℤ) (f : CellL2) :
    ‖physicalAxialBlockFourier rows f‖ ≤ Real.sqrt (Fintype.card ι)*‖f‖ := by
  have hC : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [physicalAxialBlockFourier_norm_sq,mul_pow,Real.sq_sqrt hC]
  calc
    _ ≤ ∑ _ : ι, ‖f‖^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (axialL2Projection_norm_le (rows i) f) 2)
    _ = _ := by simp

def physicalAxialBlockFourierCLM {ι : Type*} [Fintype ι] (rows : ι → ℤ) :
    CellL2 →L[ℂ] TransverseBlockL2 (EuclideanSpace ℂ ι) :=
  (show CellL2 →ₗ[ℂ] TransverseBlockL2 (EuclideanSpace ℂ ι) from
    { toFun := physicalAxialBlockFourier rows
      map_add' f g := by
        apply lp.ext
        funext m
        apply (WithLp.ext_iff 2).mpr
        funext i
        simp only [lp.coeFn_add,Pi.add_apply,PiLp.add_apply,physicalAxialBlockFourier_apply,
          ← coefficientCLM_apply,map_add]
      map_smul' a f := by
        apply lp.ext
        funext m
        apply (WithLp.ext_iff 2).mpr
        funext i
        simp only [lp.coeFn_smul,Pi.smul_apply,PiLp.smul_apply,physicalAxialBlockFourier_apply,
          ← coefficientCLM_apply,map_smul,RingHom.id_apply] }
  ).mkContinuous (Real.sqrt (Fintype.card ι)) (physicalAxialBlockFourier_norm_le rows)

@[simp] theorem physicalAxialBlockFourierCLM_apply {ι : Type*} [Fintype ι] (rows : ι → ℤ)
    (f : CellL2) : physicalAxialBlockFourierCLM rows f = physicalAxialBlockFourier rows f := rfl

theorem retainedPhysicalFourier_continuous : Continuous retainedPhysicalFourier :=
  (physicalAxialBlockFourierCLM retainedLabel).continuous

/-- The actual retained quadratic form is continuous in physical mass norm. -/
def retainedPhysicalPairing (f : CellL2) : ℝ :=
  (inner ℂ (retainedFourierOperator (retainedPhysicalFourier f)) (retainedPhysicalFourier f)).re

theorem retainedPhysicalPairing_continuous : Continuous retainedPhysicalPairing :=
  Complex.continuous_re.comp ((retainedFourierOperator.continuous.comp
    retainedPhysicalFourier_continuous).inner retainedPhysicalFourier_continuous)

end PeriodicAcoustic.Class59
