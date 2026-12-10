import PeriodicAcoustic.WeightedTestedRows
import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.LowMassCoordinates

/-! Finite Gaussian-rational Gram estimates use dimensionless weak rows.
In physical coordinates a residual norm gains a factor `√(4π²)`, while
the retained Schur norm gains `4π²`. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem norm_euclidean_eq_complexWeightedNorm_one {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖x‖ = Inertia.complexWeightedNorm (fun _ : ι => 1) (fun i => x i) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖x‖^2 = Inertia.complexWeightedNorm (fun _ : ι => 1) (fun i => x i)^2
  rw [EuclideanSpace.norm_sq_eq,Inertia.complexWeightedNorm_sq _ (fun _ => zero_le_one)]
  simp [Inertia.complexWeightedEnergy]

/-- The Euclidean low norm is exactly scaled by the physical energy unit. -/
theorem norm_lowRows_eq_scaledWeightedNorm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) (r : ι → ℂ) (h : ∀ n, v n = (fourierEnergyUnit : ℂ)*r n) :
    ‖v‖ = fourierEnergyUnit * Inertia.complexWeightedNorm (fun _ : ι => 1) r := by
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 r
  have hw : v = (fourierEnergyUnit : ℂ) • w := by
    ext n
    exact h n
  rw [hw,norm_smul,Complex.norm_real,Real.norm_of_nonneg fourierEnergyUnit_pos.le,
    norm_euclidean_eq_complexWeightedNorm_one]

set_option maxHeartbeats 1350000 in
/-- Exact conversion of a finite tested residual to the reciprocal-weight
Euclidean norm of its dimensionless Fourier rows. -/
theorem ComparableFourierWeight.exteriorTestVector_norm_eq_scaledWeightedNorm
    (W : ComparableFourierWeight) (S F : Finset Index) (v : formGraph 0) (hF : FourierGraphSupported F v)
    (w : (F \ S : Finset Index) → ℚ) (hw : ∀ n, 0 < w n)
    (hW : ∀ n, W.weight n.1 = fourierEnergyUnit * (w n : ℝ))
    (r : (F \ S : Finset Index) → ℂ)
    (hrows : ∀ n, inner ℂ (fourierGraphMode n.1) v = (fourierEnergyUnit : ℂ)*r n) :
    ‖W.exteriorTestVector S v‖ = Real.sqrt fourierEnergyUnit *
      Inertia.complexWeightedNorm (fun n => (w n)⁻¹) r := by
  let C := fourierEnergyUnit
  have hC : 0 < C := fourierEnergyUnit_pos
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  change ‖W.exteriorTestVector S v‖^2 = (Real.sqrt C * Inertia.complexWeightedNorm (fun n => (w n)⁻¹) r)^2
  rw [W.exteriorAdjoint_norm_sq_finset S v F hF,mul_pow,Real.sq_sqrt hC.le,
    Inertia.complexWeightedNorm_sq _ (fun n => (inv_pos.mpr (hw n)).le)]
  let g (n : Index) := ‖inner ℂ (fourierGraphMode n) v‖^2 / W.weight n
  change ∑ n ∈ F \ S, g n = C * ∑ n : (F \ S : Finset Index), ((w n)⁻¹ : ℚ) * ‖r n‖^2
  calc
    _ = ∑ n : (F \ S : Finset Index), g n.1 := ((F \ S).sum_attach g).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      have hn : (w n : ℝ) ≠ 0 := by exact_mod_cast (hw n).ne'
      change ‖inner ℂ (fourierGraphMode n.1) v‖^2 / W.weight n.1 = _
      rw [hrows n,hW n,norm_mul,Complex.norm_real,Real.norm_of_nonneg hC.le,Rat.cast_inv,mul_pow]
      field_simp [hC.ne',hn]
      change C * ‖r n‖^2 / C = ‖r n‖^2
      field_simp [hC.ne']

end PeriodicAcoustic
