import PeriodicAcoustic.ComplexSchurResidual
import PeriodicAcoustic.ExteriorFourierTrials
import PeriodicAcoustic.SchurTrialConvergence

/-! At any omitting complex phase, sufficiently accurate finite Fourier
trials certify omission in the fixed graph norms. -/

noncomputable section

open Filter UnitAddTorus ContinuousLinearMap
open scoped Topology

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

variable (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index)

/-- Both the right trial and the adjoint of the left trial use one finite
Fourier set, and the two-sided graph-norm inequalities hold with the chosen inverse bound. -/
def HasFinitePassingTrial (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (inverseBound : ℝ := ‖D.symm.toContinuousLinearMap‖) : Prop :=
    ∃ (F : Finset Index) (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
      (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (m : ℝ),
      (∀ v, ExteriorFourierSupported F (XR v)) ∧
      (∀ v, ExteriorFourierSupported F (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S)
        (F := lowGraph 0 S) XL v)) ∧ 0 < m ∧ Passes A hA E z S D XR XL m inverseBound

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Once the exterior is invertible, omission gives finite trials that
pass with any fixed inverse bound, including a bound uniform in energy. -/
theorem exists_finite_trial_with_inverse_bound_of_not_complexPresent
    (hO : ¬ ComplexPresent A hA E z)
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = complexExteriorCompression A hA E z S) (inverseBound : ℝ) :
    HasFinitePassingTrial A hA E z S D inverseBound := by
  let L := formGraphSplit 0 S
  let P := complexFormPencil A hA E z
  let Al := lowBlock A hA E z S
  let Bl := upperBlock A hA E z S
  let Cl := lowerBlock A hA E z S
  let nl : NormedSpace ℂ (lowGraph 0 S) := (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph 0 S) :=
    (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let M := @Schur.continuousBlock _ _ _ nl _ ne Al Bl Cl D
  have hM (v : lowGraph 0 S × exteriorGraph 0 S) : L.symm (P (L v)) = M v := by
    change L.symm (P (L v)) = (Al v.1 + Bl v.2, Cl v.1 + D v.2)
    have hDv : D v.2 = complexExteriorCompression A hA E z S v.2 := DFunLike.congr_fun hD v.2
    rw [hDv]
    apply Prod.ext <;>
      simp only [L, P, Al, Bl, Cl, lowBlock, upperBlock, lowerBlock, complexExteriorCompression,
        formGraphSplit_symm_fst, formGraphSplit_symm_snd, formGraphSplit_apply,
        comp_apply, Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  have hM_inj : Function.Injective M := by
    change Function.Injective M.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv₀
    apply hO
    refine ⟨L v, fun hz => hv₀ (L.map_eq_zero_iff.mp hz), ?_⟩
    apply L.symm.map_eq_zero_iff.mp
    exact (hM v).trans hv
  have hu := @Schur.isUnit_effective_of_block_injective _ _ _ nl _ ne _ Al Bl Cl D hM_inj
  let r := D.symm.toContinuousLinearMap.comp Cl
  let s := Bl.comp D.symm.toContinuousLinearMap
  obtain ⟨m,hm,hfinal⟩ := @Schur.eventually_passes_with_inverse_bound_of_tendsto _ _ _ nl _ ne _ _ Al Bl Cl D
    (rightFourierTrial r) (leftFourierTrial s) (tendsto_rightFourierTrial r) (tendsto_leftFourierTrial s) hu
    inverseBound
  obtain ⟨F,hF⟩ := hfinal.exists
  refine ⟨F, rightFourierTrial r F, leftFourierTrial s F, m, rightFourierTrial_supported r F,
    leftFourierTrial_adjoint_supported s F, hm, ?_⟩
  unfold Passes
  exact hF

/-- At the prescribed energy, use the norm of the actual exterior inverse. -/
theorem exists_finite_trial_of_not_complexPresent
    (hO : ¬ ComplexPresent A hA E z)
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = complexExteriorCompression A hA E z S) :
    HasFinitePassingTrial A hA E z S D :=
  exists_finite_trial_with_inverse_bound_of_not_complexPresent A hA E z S hO D hD _

set_option maxHeartbeats 1800000 in
/-- For every uniformly elliptic bounded field and every omitting complex
phase, there is an exterior Fourier cube and a finite two-sided trial
that certifies omission in the graph norms. -/
theorem exists_cube_finite_trial_of_not_complexPresent
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (hO : ¬ ComplexPresent A hA E z) :
    ∃ (K : ℕ) (D : exteriorGraph 0 (modeCube K) ≃L[ℂ] exteriorGraph 0 (modeCube K)),
    D.toContinuousLinearMap = complexExteriorCompression A hA E z (modeCube K) ∧
      HasFinitePassingTrial A hA E z (modeCube K) D := by
  let R := ∑ i, ‖z i‖
  obtain ⟨K, hK⟩ := exists_uniform_isUnit_complexExteriorCompression A hA a ha hell E R
  have hZ (i : Fin 3) : ‖z i‖ ≤ R := Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  obtain ⟨U,hU⟩ := hK z hZ E le_rfl
  let D := ContinuousLinearEquiv.ofUnit U
  have hD : D.toContinuousLinearMap = complexExteriorCompression A hA E z (modeCube K) := hU
  exact ⟨K, D, hD, exists_finite_trial_of_not_complexPresent A hA E z (modeCube K) hO D hD⟩

end PeriodicAcoustic.ComplexResidual
