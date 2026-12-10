import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Compact weighted angular actions and determination by their moments. -/

noncomputable section

open MeasureTheory Polynomial
open scoped BoundedContinuousFunction

namespace PeriodicAcoustic.Remark079

private def integralOnCompact {X : Set ℝ} [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℝ) →L[ℝ] ℝ :=
  ({
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => integral_add
      ((ContinuousMap.equivBoundedOfCompact X ℝ f).integrable μ)
      ((ContinuousMap.equivBoundedOfCompact X ℝ g).integrable μ)
    map_smul' := fun r f => integral_smul r f
  } : C(X, ℝ) →ₗ[ℝ] ℝ).mkContinuous (μ.real Set.univ) fun f =>
    (ContinuousMap.equivBoundedOfCompact X ℝ f).norm_integral_le_mul_norm μ

/-- All moments, including the zeroth, determine the weighted law on a
compact range of the coefficient. -/
theorem measure_eq_of_moments_eq {X : Set ℝ} [CompactSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ n : ℕ, ∫ x, (x : ℝ)^n ∂μ = ∫ x, (x : ℝ)^n ∂ν) : μ = ν := by
  have hp (p : ℝ[X]) :
      ∫ x : X, p.eval (x : ℝ) ∂μ = ∫ x : X, p.eval (x : ℝ) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hi (τ : Measure X) [IsFiniteMeasure τ] (r : ℝ[X]) :
          Integrable (fun x : X => r.eval (x : ℝ)) τ :=
        (ContinuousMap.equivBoundedOfCompact X ℝ (r.toContinuousMapOn X)).integrable τ
      simp only [eval_add]
      rw [integral_add (hi μ p) (hi μ q), integral_add (hi ν p) (hi ν q), hp, hq]
    | monomial n c =>
      simp only [eval_monomial, integral_const_mul, hm n]
  let Z : Set C(X, ℝ) := {f | integralOnCompact μ f = integralOnCompact ν f}
  have hZ : IsClosed Z := isClosed_eq
    (integralOnCompact μ).continuous (integralOnCompact ν).continuous
  have hpoly : (polynomialFunctions X : Set C(X, ℝ)) ⊆ Z := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact hp p
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf : f.toContinuousMap ∈ closure (polynomialFunctions X : Set C(X, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
    trivial
  exact closure_minimal hpoly hZ hf

def angularAction (μ : Measure ℝ) (η u : ℝ) : ℝ :=
  ∫ a, Real.sqrt (η^2 + a*u^2) ∂μ

theorem angularAction_map {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (A : V → ℝ) (hA : Measurable A) (η u : ℝ) :
    angularAction (Measure.map A μ) η u =
      ∫ v, Real.sqrt (η^2 + A v*u^2) ∂μ := by
  have hf : Continuous (fun a : ℝ => Real.sqrt (η^2 + a*u^2)) := by fun_prop
  exact integral_map hA.aemeasurable hf.measurable.aestronglyMeasurable

theorem angularAction_scale (μ : Measure ℝ) (η u r : ℝ) (hr : 0 ≤ r) :
    angularAction μ (r*η) (r*u) = r * angularAction μ η u := by
  unfold angularAction
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [show (r*η)^2 + a*(r*u)^2 = r^2*(η^2+a*u^2) from by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- One positive oval fixes a positive, degree-one homogeneous action. -/
theorem action_eq_of_positive_level_oval {J K : (ℝ × ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hJ0 : J 0 = 0) (hK0 : K 0 = 0) (hJpos : ∀ p ≠ 0, 0 < J p)
    (hJ : ∀ p (r : ℝ), 0 ≤ r → J (r • p) = r * J p)
    (hK : ∀ p (r : ℝ), 0 ≤ r → K (r • p) = r * K p)
    (hLevel : ∀ p, J p = L ↔ K p = L) : J = K := by
  funext p
  obtain rfl | hp := eq_or_ne p 0
  · rw [hJ0, hK0]
  have hj := hJpos p hp
  let r := L / J p
  have hr : 0 < r := div_pos hL hj
  have hJR : J (r • p) = L := (hJ p r hr.le).trans (div_mul_cancel₀ L hj.ne')
  have hKR : K (r • p) = L := (hLevel (r • p)).mp hJR
  rw [hJ p r hr.le] at hJR
  rw [hK p r hr.le] at hKR
  exact mul_left_cancel₀ hr.ne' (hJR.trans hKR.symm)

end PeriodicAcoustic.Remark079
