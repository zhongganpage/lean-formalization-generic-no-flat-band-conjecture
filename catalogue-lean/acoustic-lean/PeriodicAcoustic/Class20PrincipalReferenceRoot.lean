import PeriodicAcoustic.Class20JointHolomorphicRiccati
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The principal branch of the square root gives the positive
reference root on a complex collar of the layered symbol. -/

noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace PeriodicAcoustic.Class20

/-- The principal square root used for the layered reference. -/
def principalReferenceRoot (q : ℂ) : ℂ := q ^ (2⁻¹ : ℂ)

theorem principalReferenceRoot_square (q : ℂ) :
    (principalReferenceRoot q)^2 = q :=
  Complex.cpow_nat_inv_pow q (by decide : (2 : ℕ) ≠ 0)

theorem principalReferenceRoot_norm_le (q : ℂ) {B : ℝ} (hB : ‖q‖ ≤ B) :
    ‖principalReferenceRoot q‖ ≤ Real.sqrt B := by
  calc
    ‖principalReferenceRoot q‖ = Real.sqrt (‖principalReferenceRoot q‖^2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ‖q‖ := by rw [← norm_pow,principalReferenceRoot_square]
    _ ≤ _ := Real.sqrt_le_sqrt hB

theorem principalReferenceRoot_sqrt_le_re (q : ℂ) {a : ℝ} (ha : 0 < a) (hq : a ≤ q.re) :
    Real.sqrt a ≤ (principalReferenceRoot q).re := by
  have hq₀ : q ≠ 0 := by
    intro h
    rw [h,Complex.zero_re] at hq
    linarith
  have hNonneg : 0 ≤ (principalReferenceRoot q).re := by
    rw [principalReferenceRoot,Complex.cpow_def_of_ne_zero hq₀,Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hHalf : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    have hIm : (Complex.log q * (2⁻¹ : ℂ)).im = q.arg/2 := by
      rw [hHalf,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,zero_add,Complex.log_im]
      ring
    rw [hIm]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg q],by linarith [Complex.arg_le_pi q]⟩
  have hEq := congrArg Complex.re (principalReferenceRoot_square q)
  simp only [pow_two,Complex.mul_re] at hEq
  have hLo : a ≤ (principalReferenceRoot q).re^2 := by
    linarith only [hEq,hq,sq_nonneg (principalReferenceRoot q).im]
  calc
    Real.sqrt a ≤ Real.sqrt ((principalReferenceRoot q).re^2) := Real.sqrt_le_sqrt hLo
    _ = _ := Real.sqrt_sq hNonneg

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem analyticOnNhd_principalReferenceRoot {U : Set H} {q : H → ℂ}
    (hq : AnalyticOnNhd ℂ q U) (hRe : ∀ x ∈ U, 0 < (q x).re) :
    AnalyticOnNhd ℂ (fun x => principalReferenceRoot (q x)) U :=
  hq.cpow analyticOnNhd_const (fun x hx => Complex.mem_slitPlane_iff.mpr (Or.inl (hRe x hx)))

/-- A bounded periodic layered symbol with positive real part on its
complex collar yields a bounded jointly holomorphic reference root. -/
theorem exists_jointPrincipalReferenceRoot {U : Set H} {d : H}
    {hS : ∀ x ∈ U, ∀ t : ℝ, x+(t : ℂ) • d ∈ U}
    {q : H → ℂ} (hq : AnalyticOnNhd ℂ q U)
    (hPeriod : ∀ x ∈ U, q (x+d) = q x)
    {a B : ℝ} (ha : 0 < a) (hRe : ∀ x ∈ U, a ≤ (q x).re) (hBound : ∀ x ∈ U, ‖q x‖ ≤ B) :
    ∃ v : jointRiccatiAlgebra U d hS,
      ‖v‖ ≤ Real.sqrt B ∧ ∀ x : U,
        v.val x = principalReferenceRoot (q x) ∧
        (v.val x)^2 = q x ∧ Real.sqrt a ≤ (v.val x).re := by
  let F (x : H) := principalReferenceRoot (q x)
  have hF : DifferentiableOn ℂ F U :=
    (analyticOnNhd_principalReferenceRoot hq (fun x hx => ha.trans_le (hRe x hx))).differentiableOn
  have hN (x : U) : ‖F x‖ ≤ Real.sqrt B := principalReferenceRoot_norm_le _ (hBound x x.property)
  let f : U →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => F x)
    hF.continuousOn.domRestrict (Real.sqrt B) hN
  have hf : DifferentiableOn ℂ (parameterDomainExtension f) U := by
    refine hF.congr (fun x hx => ?_)
    rw [parameterDomainExtension_apply_mem _ hx]
    rfl
  let v : jointRiccatiAlgebra U d hS :=
    ⟨f,⟨hf,fun x => by
      change principalReferenceRoot (q (x.val+d)) = principalReferenceRoot (q x)
      rw [hPeriod x x.property]⟩⟩
  refine ⟨v,?_,fun x => ⟨rfl,principalReferenceRoot_square _,principalReferenceRoot_sqrt_le_re _ ha
    (hRe x x.property)⟩⟩
  exact (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg B)).mpr hN

end PeriodicAcoustic.Class20