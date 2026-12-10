import PeriodicAcoustic.Class38LayeredReciprocalTail

/-! Assemble the layered bridge over orthogonal first-direction channels
and then sum the Fourier shifts in operator norm. -/

noncomputable section

open scoped ENNReal

namespace PeriodicAcoustic.Class38

open Class37

/-- Physical square-summable first-direction channels, each with state space `H`. -/
abbrev LayeredFirstChannels (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℤ => H) 2

section FirstChannels

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

omit [NormedSpace ℂ H] in
private theorem layeredChannel_normSq_hasSum (f : LayeredFirstChannels H) (q : ℤ) :
    HasSum (fun m : ℤ => ‖f (m-q)‖^2) (‖f‖^2) := by
  have hf := lp.hasSum_norm two_toReal_pos f
  have hs := (Equiv.addRight (-q)).hasSum_iff.mpr hf
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Function.comp_def,Equiv.coe_addRight,← sub_eq_add_neg]
    using hs

private theorem layeredChannelShift_memℓp (q : ℤ) (T : ℤ → H →L[ℂ] H) {C : ℝ}
    (hT : ∀ m, ‖T m‖ ≤ C) (f : LayeredFirstChannels H) :
    Memℓp (fun m : ℤ => T (m-q) (f (m-q))) 2 := by
  apply (memℓp_gen_iff two_toReal_pos).mpr
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
    ((layeredChannel_normSq_hasSum f q).summable.mul_left (C^2))
  intro m
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((T (m-q)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT (m-q)) (norm_nonneg _))) 2

private theorem layeredChannelShift_norm_le (q : ℤ) (T : ℤ → H →L[ℂ] H) {C : ℝ}
    (hT : ∀ m, ‖T m‖ ≤ C) (f : LayeredFirstChannels H) :
    ‖(⟨fun m : ℤ => T (m-q) (f (m-q)),layeredChannelShift_memℓp q T hT f⟩ : LayeredFirstChannels H)‖ ≤
      C*‖f‖ := by
  have hC : 0 ≤ C := (norm_nonneg (T 0)).trans (hT 0)
  apply lp.norm_le_of_tsum_le two_toReal_pos (mul_nonneg hC (norm_nonneg _))
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,mul_pow]
  rw [← (layeredChannel_normSq_hasSum f q).tsum_eq,← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ?_ ((layeredChannel_normSq_hasSum f q).summable.mul_left (C^2))
  · intro m
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((T (m-q)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT (m-q)) (norm_nonneg _))) 2
  · simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (memℓp_gen_iff two_toReal_pos).mp (layeredChannelShift_memℓp q T hT f)

/-- A fixed shift sends input channel `m` to output channel `m+q`.
Its norm uses the largest channel block norm, without summing over `m`. -/
def layeredFirstChannelShift (q : ℤ) (T : ℤ → H →L[ℂ] H) {C : ℝ}
    (hT : ∀ m, ‖T m‖ ≤ C) : LayeredFirstChannels H →L[ℂ] LayeredFirstChannels H :=
  ({ toFun f := ⟨fun m : ℤ => T (m-q) (f (m-q)),layeredChannelShift_memℓp q T hT f⟩
     map_add' f g := by
       apply lp.ext
       funext m
       exact (T (m-q)).map_add (f (m-q)) (g (m-q))
     map_smul' z f := by
       apply lp.ext
       funext m
       exact (T (m-q)).map_smul z (f (m-q)) } :
    LayeredFirstChannels H →ₗ[ℂ] LayeredFirstChannels H).mkContinuous C (layeredChannelShift_norm_le q T hT)

theorem layeredFirstChannelShift_apply (q : ℤ) (T : ℤ → H →L[ℂ] H) {C : ℝ}
    (hT : ∀ m, ‖T m‖ ≤ C) (f : LayeredFirstChannels H) (m : ℤ) :
    layeredFirstChannelShift q T hT f m = T (m-q) (f (m-q)) := rfl

theorem layeredFirstChannelShift_opNorm_le (q : ℤ) (T : ℤ → H →L[ℂ] H) {C : ℝ}
    (hT : ∀ m, ‖T m‖ ≤ C) : ‖layeredFirstChannelShift q T hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (T 0)).trans (hT 0))
    (layeredChannelShift_norm_le q T hT)

variable [CompleteSpace H]

/-- The complete bridge is the operator-norm sum of its channel shifts. -/
def layeredFirstChannelBridge (T : ℤ → ℤ → H →L[ℂ] H) {C : ℤ → ℝ}
    (hT : ∀ q m, ‖T q m‖ ≤ C q) : LayeredFirstChannels H →L[ℂ] LayeredFirstChannels H :=
  ∑' q : ℤ, layeredFirstChannelShift q (T q) (hT q)

omit [CompleteSpace H] in
theorem summable_norm_layeredFirstChannelShift (T : ℤ → ℤ → H →L[ℂ] H) {C : ℤ → ℝ}
    (hT : ∀ q m, ‖T q m‖ ≤ C q) (hC : Summable C) :
    Summable (fun q : ℤ => ‖layeredFirstChannelShift q (T q) (hT q)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => layeredFirstChannelShift_opNorm_le q (T q) (hT q)) hC

theorem hasSum_layeredFirstChannelBridge (T : ℤ → ℤ → H →L[ℂ] H) {C : ℤ → ℝ}
    (hT : ∀ q m, ‖T q m‖ ≤ C q) (hC : Summable C) :
    HasSum (fun q : ℤ => layeredFirstChannelShift q (T q) (hT q)) (layeredFirstChannelBridge T hT) :=
  (summable_norm_layeredFirstChannelShift T hT hC).of_norm.hasSum

/-- The sum gives the exact infinite Fourier convolution on every channel. -/
theorem hasSum_layeredFirstChannelBridge_apply (T : ℤ → ℤ → H →L[ℂ] H) {C : ℤ → ℝ}
    (hT : ∀ q m, ‖T q m‖ ≤ C q) (hC : Summable C) (f : LayeredFirstChannels H) (m : ℤ) :
    HasSum (fun q : ℤ => T q (m-q) (f (m-q))) (layeredFirstChannelBridge T hT f m) := by
  let E := (lp.evalCLM ℂ (fun _ : ℤ => H) 2 m).comp (ContinuousLinearMap.apply ℂ (LayeredFirstChannels H) f)
  have hE (S : LayeredFirstChannels H →L[ℂ] LayeredFirstChannels H) : E S = S f m := rfl
  simpa only [hE,layeredFirstChannelShift_apply] using E.hasSum (hasSum_layeredFirstChannelBridge T hT hC)

omit [CompleteSpace H] in
theorem layeredFirstChannelBridge_opNorm_le (T : ℤ → ℤ → H →L[ℂ] H) {C : ℤ → ℝ}
    (hT : ∀ q m, ‖T q m‖ ≤ C q) (hC : Summable C) :
    ‖layeredFirstChannelBridge T hT‖ ≤ ∑' q : ℤ, C q := by
  have hs := summable_norm_layeredFirstChannelShift T hT hC
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun q => layeredFirstChannelShift_opNorm_le q (T q) (hT q)) hC)

end FirstChannels

/-- The majorant for a Fourier shift in the high, reciprocal-weighted bridge. -/
def layeredFourierBridgeWeight (N : ℕ) (d μ : ℝ) (γ : LayeredCircleL2) (q : ℤ) : ℝ :=
  μ*(‖fourierBasis.repr γ q‖*layeredReciprocalTailWeight N d q)

theorem layeredFourierBridgeWeight_summable {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 2*|d| ≤ N)
    (μ : ℝ) (γ : LayeredCircleL2) : Summable (layeredFourierBridgeWeight N d μ γ) :=
  (layered_fourierReciprocal_tail_le hN hd γ).1.mul_left μ

/-- The complete layered bridge has the reciprocal-tail bound in operator
norm. An additional bounded bridge perturbation contributes its norm. -/
theorem layeredFirstChannelFourierBridge_add_opNorm_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {N : ℕ} (hN : 2 ≤ N) {d μ : ℝ} (hd : 2*|d| ≤ N) (hμ : 0 ≤ μ) (γ : LayeredCircleL2)
    (T : ℤ → ℤ → H →L[ℂ] H) (hT : ∀ q m, ‖T q m‖ ≤ layeredFourierBridgeWeight N d μ γ q)
    (U : LayeredFirstChannels H →L[ℂ] LayeredFirstChannels H) {ε : ℝ} (hU : ‖U‖ ≤ ε) :
    ‖layeredFirstChannelBridge T hT+U‖ ≤ μ*‖γ‖*Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹)+ε := by
  have hseries := layeredFirstChannelBridge_opNorm_le T hT (layeredFourierBridgeWeight_summable hN hd μ γ)
  have hmajorant := (layered_fourierReciprocal_tail_le hN hd γ).2
  apply (norm_add_le _ _).trans
  refine add_le_add (hseries.trans ?_) hU
  unfold layeredFourierBridgeWeight
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left hmajorant hμ

end PeriodicAcoustic.Class38
