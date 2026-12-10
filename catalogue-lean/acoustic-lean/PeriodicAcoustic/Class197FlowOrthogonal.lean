import PeriodicAcoustic.Class197FlowModes
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Orthogonality of the flow modes and a phase for a nonzero deck return. -/

noncomputable section

open MeasureTheory Set
open scoped Interval InnerProductSpace

namespace PeriodicAcoustic.Class197

private theorem flowPhase_conj (r : ℝ) : starRingEnd ℂ (flowPhase r) = flowPhase (-r) := by
  have hn : flowPhase r ≠ 0 := by unfold flowPhase; exact Complex.exp_ne_zero _
  apply mul_right_cancel₀ hn
  rw [mul_comm (starRingEnd ℂ (flowPhase r)) (flowPhase r), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_flowPhase, one_pow, Complex.ofReal_one,
    ← flowPhase_add, neg_add_cancel, flowPhase_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T θ : ℝ} (U : BlochReturnFlow H T θ)

/-- The period average has the exact orthogonal projection pairing with
every vector in its selected frequency space. -/
theorem inner_eigen_flowProjection (hT : 0 < T) (j : ℤ) (v u : H)
    (hv : ∀ a, U.action a v = flowPhase (flowFrequency T θ j*a) • v) :
    inner ℂ v (flowProjection U j u) = inner ℂ v u := by
  have hInner (a : ℝ) : inner ℂ v (flowOrbit U j u a) = inner ℂ v u := by
    have hh := (U.action a).inner_map_map v u
    rw [hv a,inner_smul_left,flowPhase_conj] at hh
    rw [flowOrbit,inner_smul_right,neg_mul]
    exact hh
  change (innerSL ℂ v) (((T⁻¹:ℝ):ℂ) • ∫ a in (0:ℝ)..T, flowOrbit U j u a) = inner ℂ v u
  rw [map_smul,← (innerSL ℂ v).intervalIntegral_comp_comm
    ((continuous_flowOrbit U j u).intervalIntegrable _ _)]
  simp_rw [innerSL_apply_apply,hInner]
  rw [intervalIntegral.integral_const,sub_zero,Complex.real_smul,
    smul_eq_mul,←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hT.ne',Complex.ofReal_one,one_mul]

theorem flowProjection_isSymmetric (hT : 0 < T) (j : ℤ) :
    (flowModeProjection U hT j).IsSymmetric := by
  intro u v
  change inner ℂ (flowProjection U j u) v = inner ℂ u (flowProjection U j v)
  have hU := inner_eigen_flowProjection U hT j (flowProjection U j u) v
    (flowProjection_eigen U hT j u)
  have hV := inner_eigen_flowProjection U hT j (flowProjection U j v) u
    (flowProjection_eigen U hT j v)
  rw [← hU]
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg (starRingEnd ℂ) hV).trans (inner_conj_symm _ _))

theorem flowProjections_distinct_orthogonal (hT : 0 < T) {i j : ℤ} (hij : i ≠ j) (u v : H) :
    inner ℂ (flowProjection U i u) (flowProjection U j v) = 0 := by
  let x := flowProjection U i u
  let y := flowProjection U j v
  have hdiff : flowFrequency T θ j-flowFrequency T θ i ≠ 0 := by
    intro h
    have hh := congrArg (fun r : ℝ => r*T) (sub_eq_zero.mp h)
    rw [flowFrequency_mul_period hT.ne',flowFrequency_mul_period hT.ne'] at hh
    have hh' := add_right_cancel hh
    have hj : (j : ℝ) = (i : ℝ) := (mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)) hh'
    exact hij ((Int.cast_injective hj).symm)
  let a := Real.pi/(flowFrequency T θ j-flowFrequency T θ i)
  have ha : (flowFrequency T θ j-flowFrequency T θ i)*a = Real.pi := by
    unfold a
    field_simp [hdiff]
  have harg : flowFrequency T θ j*a = flowFrequency T θ i*a+Real.pi := by
    rw [← ha]
    ring
  have hp : flowPhase Real.pi = -1 := Complex.exp_pi_mul_I
  have hh := (U.action a).inner_map_map x y
  change inner ℂ (U.action a x) (U.action a y) = inner ℂ x y at hh
  rw [show U.action a x = flowPhase (flowFrequency T θ i*a) • x from flowProjection_eigen U hT i u a,
    show U.action a y = flowPhase (flowFrequency T θ j*a) • y from flowProjection_eigen U hT j v a,
    inner_smul_left, inner_smul_right, flowPhase_conj, ← mul_assoc, ← flowPhase_add, harg] at hh
  rw [show -(flowFrequency T θ i*a)+(flowFrequency T θ i*a+Real.pi) = Real.pi by ring,
    hp,neg_one_mul] at hh
  change inner ℂ x y = 0
  linear_combination (-1/2:ℂ)*hh

theorem exists_antiperiodic_deck_phase {d : ℕ} (m : Fin d → ℤ)
    (hm : ∃ j, m j ≠ 0) : ∃ k : Fin d → ℝ, ∑ j, k j*(m j : ℝ) = Real.pi := by
  obtain ⟨i,hi⟩ := hm
  refine ⟨Pi.single i (Real.pi/(m i : ℝ)), ?_⟩
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,div_mul_cancel₀ _ (by exact_mod_cast hi)]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]
  · simp

end PeriodicAcoustic.Class197
