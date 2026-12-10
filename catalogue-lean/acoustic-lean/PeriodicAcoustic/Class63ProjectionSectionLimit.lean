import PeriodicAcoustic.Class63StrongInverseLimit

/-! Orthogonal finite sections extended by the identity converge
strongly, including their adjoints and uniformly bounded inverses. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem tendsto_apply_of_strong_uniform_norm
    (l : Filter ι) (A : ι → X →L[ℂ] Y) (B : X →L[ℂ] Y) (b : ℝ)
    (hA : ∀ j, ‖A j‖ ≤ b) (hStrong : ∀ x, Tendsto (fun j => A j x) l (𝓝 (B x)))
    (x : ι → X) (u : X) (hx : Tendsto x l (𝓝 u)) :
    Tendsto (fun j => A j (x j)) l (𝓝 (B u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ : Tendsto (fun j => b*‖x j-u‖) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul b
  have h₂ : Tendsto (fun j => ‖A j u-B u‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hStrong u)
  have hC : Tendsto (fun j => b*‖x j-u‖+‖A j u-B u‖) l (𝓝 0) := by
    simpa only [zero_add] using h₁.add h₂
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hC
  have h := ((A j).le_opNorm (x j-u)).trans
    (mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _))
  calc
    _ = ‖A j (x j-u)+(A j u-B u)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖A j (x j-u)‖+‖A j u-B u‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h (le_refl _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def paddedSection (P A : H →L[ℂ] H) : H →L[ℂ] H :=
  P.comp (A.comp P)+(1-P)

theorem tendsto_paddedSection
    (l : Filter ι) (P : ι → H →L[ℂ] H) (A : H →L[ℂ] H)
    (hNorm : ∀ j, ‖P j‖ ≤ 1)
    (hStrong : ∀ x, Tendsto (fun j => P j x) l (𝓝 x)) (u : H) :
    Tendsto (fun j => paddedSection (P j) A u) l (𝓝 (A u)) := by
  have h₁ : Tendsto (fun j => A (P j u)) l (𝓝 (A u)) :=
    A.continuous.continuousAt.tendsto.comp (hStrong u)
  have h₂ : Tendsto (fun j => P j (A (P j u))) l (𝓝 (A u)) :=
    tendsto_apply_of_strong_uniform_norm l P 1 1 hNorm
      (fun x => by simpa only [one_apply_eq_self] using hStrong x) _ _ h₁
  have hc : Tendsto (fun _ : ι => u) l (𝓝 u) := tendsto_const_nhds
  simpa only [paddedSection,add_apply,sub_apply,ContinuousLinearMap.comp_apply,one_apply_eq_self,
    sub_self,add_zero] using h₂.add (hc.sub (hStrong u))

variable [CompleteSpace H]

theorem paddedSection_adjoint (P A : H →L[ℂ] H) (hP : P.adjoint = P) :
    (paddedSection P A).adjoint = paddedSection P A.adjoint := by
  simp only [paddedSection,map_add,map_sub,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_one,hP,ContinuousLinearMap.comp_assoc]

private theorem adjoint_floor_of_section_inverse (T : H ≃L[ℂ] H) (K : ℝ)
    (hK : 0 < K) (hInv : ‖T.symm.toContinuousLinearMap‖ ≤ K) (u : H) :
    K⁻¹*‖u‖ ≤ ‖T.toContinuousLinearMap.adjoint u‖ := by
  have hI : T.toContinuousLinearMap.comp T.symm.toContinuousLinearMap = 1 := by
    ext x
    exact T.apply_symm_apply x
  have hA := congrArg (fun F : H →L[ℂ] H => F.adjoint u) hI
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_one,one_apply_eq_self] at hA
  have hAdj : ‖T.symm.toContinuousLinearMap.adjoint‖ ≤ K := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hInv
  have hN := (T.symm.toContinuousLinearMap.adjoint.le_opNorm (T.toContinuousLinearMap.adjoint u)).trans
    (mul_le_mul_of_nonneg_right hAdj (norm_nonneg _))
  rw [hA] at hN
  calc
    _ ≤ K⁻¹*(K*‖T.toContinuousLinearMap.adjoint u‖) :=
      mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hK.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hK.ne',one_mul]

/-- Bounded inverses for the padded finite sections imply
invertibility of the full bounded normalization. -/
theorem bijective_of_paddedSection_inverses
    (l : Filter ι) [l.NeBot] (P : ι → H →L[ℂ] H) (A : H →L[ℂ] H)
    (T : ι → H ≃L[ℂ] H) (K : ℝ) (hK : 0 < K)
    (hNorm : ∀ j, ‖P j‖ ≤ 1) (hSelf : ∀ j, (P j).adjoint = P j)
    (hStrong : ∀ x, Tendsto (fun j => P j x) l (𝓝 x))
    (hT : ∀ j, (T j).toContinuousLinearMap = paddedSection (P j) A)
    (hInv : ∀ j, ‖(T j).symm.toContinuousLinearMap‖ ≤ K) :
    Function.Bijective A := by
  apply bijective_of_strong_finite_section_limits l A (fun j => (T j).toContinuousLinearMap)
    K⁻¹ (inv_pos.mpr hK)
  · intro u
    simpa only [hT] using tendsto_paddedSection l P A hNorm hStrong u
  · intro u
    have hEq : (fun j => (T j).toContinuousLinearMap.adjoint u) =
        fun j => paddedSection (P j) A.adjoint u := by
      funext j
      rw [hT,paddedSection_adjoint _ _ (hSelf j)]
    rw [hEq]
    exact tendsto_paddedSection l P A.adjoint hNorm hStrong u
  · exact fun j => norm_floor_of_inverse_bound (T j) K hK (hInv j)
  · exact fun j => adjoint_floor_of_section_inverse (T j) K hK (hInv j)

end PeriodicAcoustic.Class63
