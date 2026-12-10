import PeriodicAcoustic.Class197FlowParseval
import PeriodicAcoustic.Class197FlowDerivativeTransfer

/-! The actual sign test on the form of the strong flow derivative. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class197

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ) (hT : 0 < T)

def finiteFlowSign (S : Finset ℤ) (u : H) : H := u-(2:ℂ) • ∑ j ∈ S, flowProjection U j u

include hT in
theorem flowProjection_finiteFlowSign (S : Finset ℤ) (u : H) (i : ℤ) :
    flowProjection U i (finiteFlowSign U S u) =
      if i ∈ S then -flowProjection U i u else flowProjection U i u := by
  classical
  let P := flowModeProjection U hT i
  change P (u-(2:ℂ) • ∑ j ∈ S, flowProjection U j u) = _
  rw [map_sub,map_smul,map_sum]
  have hOff (j : ℤ) (hj : j ≠ i) : P (flowProjection U j u) = 0 :=
    flowProjection_of_otherMode U hT (Ne.symm hj) ⟨_,flowProjection_mem_range U hT j u⟩
  by_cases hi : i ∈ S
  · simp only [hi,ite_true]
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => hOff j hj)]
    change flowProjection U i u-(2:ℂ) • flowProjection U i (flowProjection U i u) = _
    rw [flowProjection_idempotent U hT i,two_smul,sub_add_eq_sub_sub,sub_self,zero_sub]
  · simp only [hi,ite_false]
    rw [Finset.sum_eq_zero fun j hj => hOff j (ne_of_mem_of_not_mem hj hi),smul_zero,sub_zero]
    rfl

private theorem phase_derivative_norm_scalar (ω : ℝ) :
    starRingEnd ℂ ((ω : ℂ)*Complex.I)*((ω : ℂ)*Complex.I) = ((ω^2 : ℝ) : ℂ) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

include hT in
theorem flow_sign_form_mode (S : Finset ℤ) (u du ds : H) (μ : ℝ)
    (hS : ∀ i : ℤ, i ∈ S ↔ flowFrequency T θ i ^ 2 < μ)
    (hu : HasDerivAt (fun a => U.action a u) du 0)
    (hs : HasDerivAt (fun a => U.action a (finiteFlowSign U S u)) ds 0) (i : ℤ) :
    (inner ℂ (flowProjection U i ds) (flowProjection U i du) -
      (μ : ℂ)*inner ℂ (flowProjection U i (finiteFlowSign U S u)) (flowProjection U i u)).re =
      |flowFrequency T θ i ^ 2-μ| * ‖flowProjection U i u‖^2 := by
  rw [flowProjection_of_strongDerivative U hT i u du hu,
    flowProjection_of_strongDerivative U hT i (finiteFlowSign U S u) ds hs]
  rw [inner_smul_left,inner_smul_right,←mul_assoc,phase_derivative_norm_scalar,←sub_mul,
    ← Complex.ofReal_sub,Complex.re_ofReal_mul,flowProjection_finiteFlowSign U hT S u i]
  have hn : (inner ℂ (flowProjection U i u) (flowProjection U i u)).re = ‖flowProjection U i u‖^2 := by
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  by_cases hi : i ∈ S
  · simp only [hi,ite_true]
    rw [inner_neg_left,Complex.neg_re,hn,abs_of_neg (sub_neg.mpr ((hS i).mp hi))]
    ring
  · simp only [hi,ite_false]
    rw [hn,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt (fun hh => hi ((hS i).mpr hh))))]

include hT in
/-- A spectral gap on all modal squares gives the required sign lower bound
on the full strong-derivative form. -/
theorem flow_sign_form_gap (S : Finset ℤ) (u du ds : H) (μ δ : ℝ)
    (hS : ∀ i : ℤ, i ∈ S ↔ flowFrequency T θ i ^ 2 < μ)
    (hGap : ∀ i : ℤ, δ ≤ |flowFrequency T θ i ^ 2-μ|)
    (hu : HasDerivAt (fun a => U.action a u) du 0)
    (hs : HasDerivAt (fun a => U.action a (finiteFlowSign U S u)) ds 0) :
    δ*‖u‖^2 ≤ (inner ℂ ds du-(μ : ℂ)*inner ℂ (finiteFlowSign U S u) u).re := by
  have hD := hasSum_inner_flowProjections U hT ds du
  have hZ := hasSum_inner_flowProjections U hT (finiteFlowSign U S u) u
  have hUpper := Complex.reCLM.hasSum (hD.sub (hZ.mul_left (μ:ℂ)))
  change HasSum (fun i => (inner ℂ (flowProjection U i ds) (flowProjection U i du) -
      (μ : ℂ)*inner ℂ (flowProjection U i (finiteFlowSign U S u)) (flowProjection U i u)).re)
    (inner ℂ ds du-(μ : ℂ)*inner ℂ (finiteFlowSign U S u) u).re at hUpper
  simp_rw [flow_sign_form_mode U hT S u du ds μ hS hu hs] at hUpper
  have hNorm := Complex.reCLM.hasSum (hasSum_inner_flowProjections U hT u u)
  change HasSum (fun i => RCLike.re (inner ℂ (flowProjection U i u) (flowProjection U i u)))
    (RCLike.re (inner ℂ u u)) at hNorm
  simp only [← norm_sq_eq_re_inner] at hNorm
  have hLower := hNorm.mul_left δ
  have hle := hLower.summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (hGap i) (sq_nonneg _)) hUpper.summable
  rwa [hLower.tsum_eq,hUpper.tsum_eq] at hle

end PeriodicAcoustic.Class197
