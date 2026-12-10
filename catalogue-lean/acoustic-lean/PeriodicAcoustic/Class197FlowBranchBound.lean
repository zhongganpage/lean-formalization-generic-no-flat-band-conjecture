import PeriodicAcoustic.Class197FlowSign
import PeriodicAcoustic.Class197FlowSignTest

/-! The sign test for a rescaled elliptic branch with a flow stiffness. -/

noncomputable section

open scoped Interval InnerProductSpace

namespace PeriodicAcoustic.Class197

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ)

/-- On an exact normalized mode, a gap in the squared flow frequencies
forces the rescaled background-energy contribution to be large. -/
theorem flow_rescaled_energy_sign_bound (hT : 0 < T)
    (ι D : B →L[ℂ] H) (hD : ∀ u, HasDerivAt (fun a => U.action a (ι u)) (D u) 0)
    (V : ℝ → B →L[ℂ] B) (hIntertwine : ∀ a u, ι (V a u) = U.action a (ι u))
    (hCont : ∀ u, Continuous (fun a => V a u)) {M C c r μ δ : ℝ}
    (hM : 0 ≤ M) (hV : ∀ a ∈ Ι (0:ℝ) T, ‖V a‖ ≤ M)
    (hC : 0 ≤ C) (hc : 0 < c) (hr : 0 ≤ r)
    (F : B → B → ℂ) (hBound : ∀ u v, ‖F u v‖ ≤ C*‖u‖*‖v‖)
    (hCoerce : ∀ u, c*‖u‖^2 ≤ (F u u).re)
    (S : Finset ℤ) (hS : ∀ i : ℤ, i ∈ S ↔ flowFrequency T θ i ^ 2 < μ)
    (hGap : ∀ i : ℤ, δ ≤ |flowFrequency T θ i ^ 2-μ|)
    (u : B) (hnorm : ‖ι u‖ = 1)
    (heq : ∀ v : B, inner ℂ (D v) (D u)+(r : ℂ)*F v u = (μ : ℂ)*inner ℂ (ι v) (ι u)) :
    δ ≤ r*C*(1+2*(S.card : ℝ)*M)*((F u u).re/c) := by
  let v := liftedFiniteFlowSign (T := T) (θ := θ) V S u
  have hEmbed : ι v = finiteFlowSign U S (ι u) := by
    have h := embed_liftedFiniteFlowSign U ι V hIntertwine hCont S u
    change ι v = ι u-((2:ℝ):ℂ) • ∑ j ∈ S, flowProjection U j (ι u) at h
    simpa only [finiteFlowSign,Complex.ofReal_ofNat] using h
  have hDerivV : HasDerivAt (fun a => U.action a (finiteFlowSign U S (ι u))) (D v) 0 := by
    rw [←hEmbed]
    exact hD v
  have hTest := flow_sign_form_gap U hT S (ι u) (D u) (D v) μ δ hS hGap (hD u) hDerivV
  rw [←hEmbed,hnorm,one_pow,mul_one] at hTest
  have hRe : inner ℂ (D v) (D u)-(μ : ℂ)*inner ℂ (ι v) (ι u) = -(r : ℂ)*F v u := by
    linear_combination heq v
  rw [hRe] at hTest
  have hv : ‖v‖ ≤ (1+2*(S.card : ℝ)*M)*‖u‖ :=
    norm_liftedFiniteFlowSign_le (θ := θ) hT V hV S u
  have hFactor : 0 ≤ r*C*(1+2*(S.card : ℝ)*M) := by positivity
  have hf : ‖u‖^2 ≤ (F u u).re/c :=
    (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hCoerce u)
  calc
    δ ≤ (-(r : ℂ)*F v u).re := hTest
    _ ≤ ‖-(r : ℂ)*F v u‖ := Complex.re_le_norm _
    _ = r*‖F v u‖ := by rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    _ ≤ r*(C*‖v‖*‖u‖) := mul_le_mul_of_nonneg_left (hBound v u) hr
    _ ≤ r*(C*((1+2*(S.card : ℝ)*M)*‖u‖)*‖u‖) := by gcongr
    _ = r*C*(1+2*(S.card : ℝ)*M)*‖u‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf hFactor

end PeriodicAcoustic.Class197
