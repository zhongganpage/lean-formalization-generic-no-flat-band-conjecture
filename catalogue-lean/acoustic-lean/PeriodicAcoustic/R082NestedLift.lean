import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-! Independence of the fast angular derivative in moving time coordinates. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace PeriodicAcoustic.R082

variable {P Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [CompleteSpace Ω]

def jointLift (L : P → Ω → ℝ ≃ ℝ) (p : P) (x : Ω × ℝ) : ℝ :=
  L p x.1 x.2

/-- Faster angular variables differentiated at fixed original time and
then expressed in the new time coordinate. -/
def angularProfile (L : P → Ω → ℝ ≃ ℝ) (p : P) (S : ℝ) (w₀ : Ω) : Ω →L[ℝ] ℝ :=
  (fderiv ℝ (jointLift L p) (w₀,(L p w₀).symm S)).comp (ContinuousLinearMap.inl ℝ Ω ℝ)

omit [CompleteSpace Ω] in
private theorem angularSlice_hasFDerivAt (L : P → Ω → ℝ ≃ ℝ)
    (hL : ∀ p, ContDiff ℝ 1 (jointLift L p)) (p : P) (w₀ : Ω) (s : ℝ) :
    HasFDerivAt (fun w => L p w s)
      ((fderiv ℝ (jointLift L p) (w₀,s)).comp (ContinuousLinearMap.inl ℝ Ω ℝ)) w₀ := by
  have hp := ((hL p).contDiffAt (x := (w₀,s))).differentiableAt (by norm_num)
  have harg : HasFDerivAt (fun w : Ω => (w,s)) (ContinuousLinearMap.inl ℝ Ω ℝ) w₀ :=
    (hasFDerivAt_id w₀).prodMk (hasFDerivAt_const s w₀)
  exact hp.hasFDerivAt.comp w₀ harg

private theorem inverseArgument_hasFDerivAt_zero (L : P → Ω → ℝ ≃ ℝ)
    (hL : ∀ p, ContDiff ℝ 1 (jointLift L p))
    (hpositive : ∀ p w₀ s, 0 < fderiv ℝ (jointLift L p) (w₀,s) (0,1))
    (p p₀ : P) (hprofile : ∀ S w₀, angularProfile L p S w₀ = angularProfile L p₀ S w₀)
    (s : ℝ) (w₀ : Ω) :
    HasFDerivAt (fun w => (L p₀ w).symm (L p w s)) (0 : Ω →L[ℝ] ℝ) w₀ := by
  let r := (L p₀ w₀).symm (L p w₀ s)
  let F (x : Ω × ℝ) := jointLift L p₀ x-L p x.1 s
  let D₀ := fderiv ℝ (jointLift L p₀) (w₀,r)
  let D := fderiv ℝ (jointLift L p) (w₀,s)
  let C := D₀-D.comp ((ContinuousLinearMap.fst ℝ Ω ℝ).prod 0)
  have hF : HasStrictFDerivAt F C (w₀,r) := by
    have h₀ := (hL p₀).contDiffAt (x := (w₀,r)) |>.hasStrictFDerivAt (by norm_num)
    have h₁ := (hL p).contDiffAt (x := (w₀,s)) |>.hasStrictFDerivAt (by norm_num)
    have harg := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (w₀,r))).prodMk
      (hasStrictFDerivAt_const s (w₀,r))
    exact h₀.sub (h₁.comp (w₀,r) harg)
  have hroot : F (w₀,r) = 0 := by
    change L p₀ w₀ ((L p₀ w₀).symm (L p w₀ s))-L p w₀ s = 0
    rw [Equiv.apply_symm_apply,sub_self]
  have hQ : D.comp (ContinuousLinearMap.inl ℝ Ω ℝ) =
      D₀.comp (ContinuousLinearMap.inl ℝ Ω ℝ) := by
    have he := hprofile (L p w₀ s) w₀
    simpa only [angularProfile,Equiv.symm_apply_apply,D,D₀,r] using he
  have hCang : C.comp (ContinuousLinearMap.inl ℝ Ω ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun hQ v
    change D₀ (v,0)-D (v,0) = 0
    exact sub_eq_zero.mpr h.symm
  let a := D₀ (0,1)
  have ha : 0 < a := hpositive p₀ w₀ r
  have hCtime : C.comp (ContinuousLinearMap.inr ℝ Ω ℝ) = a • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro u
    have hu : ((0,u) : Ω × ℝ) = u • ((0,1) : Ω × ℝ) := by
      simp [Prod.smul_mk,smul_eq_mul]
    change D₀ (0,u)-D (0,0) = a*u
    have hzero : D (0,0) = 0 := map_zero D
    rw [hzero,sub_zero,hu,map_smul]
    exact mul_comm _ _
  have hinv : (C.comp (ContinuousLinearMap.inr ℝ Ω ℝ)).IsInvertible := by
    rw [hCtime]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := a⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    · apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
  let f := hF.implicitFunctionOfProdDomain hinv
  have hf' := (hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt
  have hf : HasFDerivAt f (0 : Ω →L[ℝ] ℝ) w₀ := by
    simpa only [f,hCang,ContinuousLinearMap.comp_zero,neg_zero] using hf'
  have heq : f =ᶠ[𝓝 w₀] (fun w => (L p₀ w).symm (L p w s)) := by
    filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hinv] with w hw
    rw [hroot] at hw
    change L p₀ w (f w)-L p w s = 0 at hw
    exact (Equiv.eq_symm_apply (e := L p₀ w)).mpr (sub_eq_zero.mp hw)
  exact hf.congr_of_eventuallyEq heq.symm

/-- The new-time angular profiles are stationary in the slow arguments
exactly when the family is a slow inner change of the chosen outer lift. -/
theorem stationary_angularProfile_iff_nested (L : P → Ω → ℝ ≃ ℝ) (p₀ : P)
    (hL : ∀ p, ContDiff ℝ 1 (jointLift L p))
    (hpositive : ∀ p w₀ s, 0 < fderiv ℝ (jointLift L p) (w₀,s) (0,1)) :
    (∀ p S w₀, angularProfile L p S w₀ = angularProfile L p₀ S w₀) ↔
      ∃ F : P → ℝ → ℝ, ∀ p w₀ s, L p w₀ s = L p₀ w₀ (F p s) := by
  constructor
  · intro hstat
    refine ⟨fun p s => (L p₀ 0).symm (L p 0 s),fun p w₀ s => ?_⟩
    let f := fun w => (L p₀ w).symm (L p w s)
    have hf (w : Ω) : HasFDerivAt f 0 w :=
      inverseArgument_hasFDerivAt_zero L hL hpositive p p₀ (hstat p) s w
    have he : f w₀ = f 0 := is_const_of_fderiv_eq_zero
      (fun w => (hf w).differentiableAt) (fun w => (hf w).fderiv) w₀ 0
    calc
      L p w₀ s = L p₀ w₀ (f w₀) := (Equiv.apply_symm_apply _ _).symm
      _ = L p₀ w₀ (f 0) := congrArg (L p₀ w₀) he
  · rintro ⟨F,hF⟩ p S w₀
    let s := (L p w₀).symm S
    have hnext : F p s = (L p₀ w₀).symm S :=
      (Equiv.eq_symm_apply (e := L p₀ w₀)).mpr ((hF p w₀ s).symm.trans (Equiv.apply_symm_apply _ _))
    have h₁ := angularSlice_hasFDerivAt L hL p w₀ s
    have h₂ := angularSlice_hasFDerivAt L hL p₀ w₀ (F p s)
    have h₂' := h₂.congr_of_eventuallyEq (Eventually.of_forall fun w => hF p w s)
    rw [hnext] at h₂'
    exact h₁.unique h₂'

end PeriodicAcoustic.R082
