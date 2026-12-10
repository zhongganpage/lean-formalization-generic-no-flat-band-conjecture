import PeriodicAcoustic.R053DistributionalRegularization

/-! A bounded coefficient with bounded directional derivative acts on
the maximal L² directional graph by the weak product rule. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

variable {d : Type*} [Fintype d]

def torusFourierCLM (n : d → ℤ) : TorusL2 d →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : d → ℤ => ℂ) 2 n).comp mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem torusFourierCLM_apply (n : d → ℤ) (u : TorusL2 d) :
    torusFourierCLM n u = mFourierCoeff u n :=
  mFourierBasis_repr u n

@[simp] theorem directionFrequency_sub (ω : d → ℝ) (n j : d → ℤ) :
    directionFrequency ω (n-j) = directionFrequency ω n - directionFrequency ω j := by
  simp only [directionFrequency,Pi.sub_apply,Int.cast_sub,sub_mul,
    Finset.sum_sub_distrib,mul_sub]

private theorem coeff_multiplier_character (B : BoundedTorusMultiplier d) (j n : d → ℤ) :
    mFourierCoeff (B.prodL2 (mFourierLp 2 j)) n =
      mFourierCoeff B.l2 (n-j) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [B.prodL2_ae (mFourierLp 2 j),B.l2_ae,coeFn_mFourierLp 2 j] with x hx hB hj
  simp only [smul_eq_mul,hx,hB,hj]
  rw [show -(n-j) = -n+j by abel,mFourier_add]
  ring

/-- Directional derivative of a bounded multiplier times an L² graph value. -/
theorem directionalGraph_mul (ω : d → ℝ) (B DB : BoundedTorusMultiplier d)
    (hB : InDirectionalGraph ω B.l2 DB.l2) {u du : TorusL2 d}
    (hu : InDirectionalGraph ω u du) :
    InDirectionalGraph ω (B.prodL2 u) (B.prodL2 du + DB.prodL2 u) := by
  intro n
  let A := (torusFourierCLM n).comp B.mulCLM
  let D := (torusFourierCLM n).comp DB.mulCLM
  have hA (v : TorusL2 d) : A v = mFourierCoeff (B.prodL2 v) n := by simp [A]
  have hD (v : TorusL2 d) : D v = mFourierCoeff (DB.prodL2 v) n := by simp [D]
  have h₁ := A.hasSum (hasSum_mFourier_series_L2 du)
  have h₂ := D.hasSum (hasSum_mFourier_series_L2 u)
  have h₃ := (A.hasSum (hasSum_mFourier_series_L2 u)).mul_left
    ((directionFrequency ω n : ℂ) * Complex.I)
  have hterm (j : d → ℤ) :
      A (mFourierCoeff du j • mFourierLp 2 j) +
        D (mFourierCoeff u j • mFourierLp 2 j) =
      ((directionFrequency ω n : ℂ)*Complex.I) *
        A (mFourierCoeff u j • mFourierLp 2 j) := by
    simp only [map_smul,smul_eq_mul]
    simp only [hA,hD,coeff_multiplier_character,hu j,hB (n-j),
      directionFrequency_sub,Complex.ofReal_sub]
    ring
  rw [torusFourier_add,← hA du,← hD u,← hA u]
  exact (HasSum.congr_fun (h₁.add h₂) (fun j => (hterm j).symm)).unique h₃

theorem directionalGraph_add (ω : d → ℝ) {u v du dv : TorusL2 d}
    (hu : InDirectionalGraph ω u du) (hv : InDirectionalGraph ω v dv) :
    InDirectionalGraph ω (u+v) (du+dv) := by
  intro n
  rw [torusFourier_add,torusFourier_add,hu n,hv n,mul_add]

theorem directionalGraph_sub (ω : d → ℝ) {u v du dv : TorusL2 d}
    (hu : InDirectionalGraph ω u du) (hv : InDirectionalGraph ω v dv) :
    InDirectionalGraph ω (u-v) (du-dv) := by
  intro n
  rw [torusFourier_sub,torusFourier_sub,hu n,hv n,mul_sub]

theorem directionalGraph_smul (ω : d → ℝ) (c : ℂ) {u du : TorusL2 d}
    (hu : InDirectionalGraph ω u du) :
    InDirectionalGraph ω (c • u) (c • du) := by
  intro n
  rw [torusFourier_smul,torusFourier_smul,hu n]
  ring


end PeriodicAcoustic.Remark053
