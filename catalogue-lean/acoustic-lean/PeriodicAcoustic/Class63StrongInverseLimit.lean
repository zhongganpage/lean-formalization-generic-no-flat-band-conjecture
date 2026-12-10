import PeriodicAcoustic.Class63LiftReplaySoundness
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Uniformly invertible Fourier sections pass to a strong inverse
limit when their adjoints also converge. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem injective_of_norm_floor (T : H →L[ℂ] H) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ u, δ*‖u‖ ≤ ‖T u‖) : Function.Injective T := by
  apply (injective_iff_map_eq_zero T).mpr
  intro u hu
  have h' := h u
  rw [hu,norm_zero] at h'
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h' hδ) (norm_nonneg _))

/-- Uniform lower bounds for an operator and its adjoint give a
bounded inverse. -/
theorem bijective_of_norm_floor_and_adjoint (A : H →L[ℂ] H) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ u, δ*‖u‖ ≤ ‖A u‖) (ha : ∀ u, δ*‖u‖ ≤ ‖A.adjoint u‖) :
    Function.Bijective A := by
  have hAnti : AntilipschitzWith (δ⁻¹).toNNReal A := by
    refine ContinuousLinearMap.antilipschitz_of_bound A fun u => ?_
    simp only [Real.coe_toNNReal',max_eq_left_of_lt (inv_pos.mpr hδ)]
    calc
      ‖u‖ = δ⁻¹*(δ*‖u‖) := by rw [← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h u) (inv_nonneg.mpr hδ.le)
  have hClosed : IsClosed (A.range : Set H) := hAnti.isClosed_range A.uniformContinuous
  let _ : CompleteSpace A.range := hClosed.completeSpace_coe
  have hRange : A.range = ⊤ := by
    rw [← A.range.orthogonal_orthogonal,A.orthogonal_range,
      LinearMap.ker_eq_bot.mpr (injective_of_norm_floor A.adjoint δ hδ ha),Submodule.bot_orthogonal_eq_top]
  exact ⟨hAnti.injective,LinearMap.range_eq_top.mp hRange⟩

omit [CompleteSpace H] in
theorem norm_floor_of_inverse_bound (A : H ≃L[ℂ] H) (K : ℝ)
    (hK : 0 < K) (h : ‖A.symm.toContinuousLinearMap‖ ≤ K) (u : H) :
    K⁻¹*‖u‖ ≤ ‖A u‖ := by
  have hb := (A.symm.toContinuousLinearMap.le_opNorm (A u)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg (A u)))
  change ‖A.symm (A u)‖ ≤ K*‖A u‖ at hb
  rw [A.symm_apply_apply] at hb
  calc
    _ ≤ K⁻¹*(K*‖A u‖) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hK.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hK.ne',one_mul]

/-- The bounds on every finite inverse and its adjoint survive
pointwise convergence of the sections, on the same Hilbert space. -/
theorem bijective_of_strong_finite_section_limits {ι : Type*} (l : Filter ι) [l.NeBot]
    (A : H →L[ℂ] H) (F : ι → H →L[ℂ] H) (δ : ℝ) (hδ : 0 < δ)
    (hStrong : ∀ u, Tendsto (fun j => F j u) l (𝓝 (A u)))
    (hStrongAdj : ∀ u, Tendsto (fun j => (F j).adjoint u) l (𝓝 (A.adjoint u)))
    (hFloor : ∀ j u, δ*‖u‖ ≤ ‖F j u‖)
    (hFloorAdj : ∀ j u, δ*‖u‖ ≤ ‖(F j).adjoint u‖) :
    Function.Bijective A := by
  refine bijective_of_norm_floor_and_adjoint A δ hδ ?_ ?_
  · intro u
    have ht : Tendsto (fun j => ‖F j u‖) l (𝓝 ‖A u‖) := (hStrong u).norm
    exact ge_of_tendsto ht (Eventually.of_forall fun j => hFloor j u)
  · intro u
    have ht : Tendsto (fun j => ‖(F j).adjoint u‖) l (𝓝 ‖A.adjoint u‖) := (hStrongAdj u).norm
    exact ge_of_tendsto ht (Eventually.of_forall fun j => hFloorAdj j u)

omit [CompleteSpace H] in
/-- The inverse convergence only needs convergence on the fixed vector
given by the limiting inverse. -/
theorem tendsto_finiteSection_inverses {ι : Type*} (l : Filter ι) (A : H ≃L[ℂ] H)
    (F : ι → H ≃L[ℂ] H) (K : ℝ)
    (hStrong : ∀ u, Tendsto (fun j => F j u) l (𝓝 (A u)))
    (hInv : ∀ j, ‖(F j).symm.toContinuousLinearMap‖ ≤ K) (v : H) :
    Tendsto (fun j => (F j).symm v) l (𝓝 (A.symm v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hZ : Tendsto (fun j => K*‖v-F j (A.symm v)‖) l (𝓝 0) := by
    have hc : Tendsto (fun _ : ι => v) l (𝓝 v) := tendsto_const_nhds
    have h := (hc.sub (hStrong (A.symm v))).norm.const_mul K
    simpa only [A.apply_symm_apply,sub_self,norm_zero,mul_zero] using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hZ
  have h := ((F j).symm.toContinuousLinearMap.le_opNorm (v-F j (A.symm v))).trans
    (mul_le_mul_of_nonneg_right (hInv j) (norm_nonneg _))
  change ‖(F j).symm (v-F j (A.symm v))‖ ≤ _ at h
  simpa only [map_sub,ContinuousLinearEquiv.symm_apply_apply] using h

end PeriodicAcoustic.Class63
