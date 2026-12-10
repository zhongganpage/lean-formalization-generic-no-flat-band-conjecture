import PeriodicAcoustic.Class20PrincipalReferenceRoot
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-! Construct the periodic axial derivative datum of an analytic
reference and solve the Riccati equation for the layered symbol itself. -/

noncomputable section

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem parameter_fderiv_add_period
    {U : Set H} (hU : IsOpen U) {d : H}
    (hShift : ∀ x ∈ U, x+d ∈ U) {F : H → ℂ}
    (hF : DifferentiableOn ℂ F U) (hPeriod : ∀ x ∈ U, F (x+d) = F x)
    {x : H} (hx : x ∈ U) : fderiv ℂ F (x+d) = fderiv ℂ F x := by
  have hAt := ((hF (x+d) (hShift x hx)).differentiableAt (hU.mem_nhds (hShift x hx))).hasFDerivAt
  have hTranslate :
      HasFDerivAt (fun y => F (y+d)) (fderiv ℂ F (x+d)) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      hAt.comp x ((hasFDerivAt_id x).add_const d)
  have hEq : F =ᶠ[𝓝 x] (fun y => F (y+d)) := by
    filter_upwards [hU.mem_nhds hx] with y hy using (hPeriod y hy).symm
  exact (hTranslate.congr_of_eventuallyEq hEq).fderiv.symm

private theorem hasDerivAt_horizontal_at_zero {F : H → ℂ} {x d : H}
    (hF : DifferentiableAt ℂ F x) :
    HasDerivAt (fun t : ℝ => F (x+(t : ℂ) • d)) (fderiv ℂ F x d) 0 := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let _ : IsScalarTower ℝ ℂ H := ⟨fun a b u => by
    change (((a : ℂ)*b) • u : H) = (a : ℂ) • (b • u)
    exact mul_smul _ _ _⟩
  have hOf : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hLine : HasDerivAt (fun t : ℝ => x+(t : ℂ) • d) d 0 := by
    simpa only [one_smul] using (hOf.smul_const d).const_add x
  have hC := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hLine
    (by simp)
  exact hC

/-- The bounded axial derivative of an analytic periodic reference
is again an element of the joint periodic algebra. -/
theorem exists_jointReferenceAxialDerivative {U : Set H} (hU : IsOpen U) {d : H}
    {hS : ∀ x ∈ U, ∀ t : ℝ, x+(t : ℂ) • d ∈ U}
    (v : jointRiccatiAlgebra U d hS)
    (hV : AnalyticOnNhd ℂ (parameterDomainExtension v.val) U)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ U, ‖fderiv ℂ (parameterDomainExtension v.val) x d‖ ≤ M) :
    ∃ v' : jointRiccatiAlgebra U d hS, ‖v'‖ ≤ M ∧
      ∀ x : U, HasDerivAt (fun t : ℝ =>
        parameterDomainExtension v.val (x.val+(t : ℂ) • d)) (v'.val x) 0 := by
  let F := parameterDomainExtension v.val
  let G (x : H) := fderiv ℂ F x d
  have hShift (x : H) (hx : x ∈ U) : x+d ∈ U := by
    simpa only [Complex.ofReal_one,one_smul] using hS x hx 1
  have hP (x : H) (hx : x ∈ U) : F (x+d) = F x := by
    change parameterDomainExtension v.val (x+d) = parameterDomainExtension v.val x
    rw [parameterDomainExtension_apply_mem _ (hShift x hx),parameterDomainExtension_apply_mem _ hx]
    exact v.property.2 ⟨x,hx⟩
  have hG : AnalyticOnNhd ℂ G U := fun x hx =>
    ((ContinuousLinearMap.apply ℂ ℂ d).analyticAt _).comp (hV.fderiv x hx)
  have hConst (x : U) : ‖G x‖ ≤ M := hBound x x.property
  let w : U →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => G x)
    hG.differentiableOn.continuousOn.domRestrict M hConst
  have hw : DifferentiableOn ℂ (parameterDomainExtension w) U := by
    refine hG.differentiableOn.congr (fun x hx => ?_)
    rw [parameterDomainExtension_apply_mem _ hx]
    rfl
  let v' : jointRiccatiAlgebra U d hS := ⟨w,⟨hw,fun x => by
    change fderiv ℂ F (x.val+d) d = fderiv ℂ F x.val d
    rw [parameter_fderiv_add_period hU hShift hV.differentiableOn hP x.property]⟩⟩
  refine ⟨v',(BoundedContinuousFunction.norm_le hM).mpr hConst,fun x => ?_⟩
  exact hasDerivAt_horizontal_at_zero (hV x x.property).differentiableAt

private theorem reference_fderiv_mul_of_square {U : Set H} (hU : IsOpen U)
    {F q : H → ℂ} (hF : DifferentiableOn ℂ F U) (hSq : ∀ x ∈ U, (F x)^2 = q x)
    {x : H} (hx : x ∈ U) (d : H) :
    2*F x * fderiv ℂ F x d = fderiv ℂ q x d := by
  have hD := ((hF x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hEq : q =ᶠ[𝓝 x] (fun y => F y*F y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa only [pow_two] using (hSq y hy).symm
  have he := congrArg (fun L : H →L[ℂ] ℂ => L d) ((hD.mul hD).congr_of_eventuallyEq hEq).fderiv
  change fderiv ℂ q x d = F x*fderiv ℂ F x d+F x*fderiv ℂ F x d at he
  linear_combination -he

/-- Solve for the actual layered symbol on a positive complex collar.
The reference root and its axial derivative are both constructed from
the prescribed analytic periodic symbol. -/
theorem exists_jointRiccatiRoot_of_positiveSymbol [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {d : H} {hS : ∀ x ∈ U, ∀ t : ℝ, x+(t : ℂ) • d ∈ U}
    {q : H → ℂ} (hq : AnalyticOnNhd ℂ q U)
    (hPeriod : ∀ x ∈ U, q (x+d) = q x)
    {a B M h : ℝ} (ha : 0 < a) (hRe : ∀ x ∈ U, a ≤ (q x).re)
    (hBound : ∀ x ∈ U, ‖q x‖ ≤ B) (hM : 0 < M) (hh : 0 < h)
    (hQDeriv : ∀ x ∈ U, ‖fderiv ℂ q x d‖ ≤ 2*Real.sqrt a*M)
    (hSmall : 8*(1/(2*Real.sqrt a))^2*M*h ≤ 1) :
    ∃ v r : jointRiccatiAlgebra U d hS, ‖r-v‖ ≤ 2*(1/(2*Real.sqrt a))*M*h ∧
      ∀ x : U, v.val x = principalReferenceRoot (q x) ∧
        (r.val x)^2 - (h : ℂ) *
          deriv (fun t : ℝ => parameterDomainExtension r.val (x.val+(t : ℂ) • d)) 0 = q x := by
  obtain ⟨v,_,hv⟩ := exists_jointPrincipalReferenceRoot (hS := hS) hq hPeriod ha hRe hBound
  let F := parameterDomainExtension v.val
  have hVp (x : H) (hx : x ∈ U) : F x = principalReferenceRoot (q x) := by
    change parameterDomainExtension v.val x = _
    rw [parameterDomainExtension_apply_mem _ hx]
    exact (hv ⟨x,hx⟩).1
  have hV : AnalyticOnNhd ℂ F U := by
    intro x hx
    apply (analyticOnNhd_principalReferenceRoot hq (fun y hy => ha.trans_le (hRe y hy)) x hx).congr
    filter_upwards [hU.mem_nhds hx] with y hy using (hVp y hy).symm
  have hSq (x : H) (hx : x ∈ U) : (F x)^2 = q x := by
    rw [hVp x hx,principalReferenceRoot_square]
  have hC : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hM' (x : H) (hx : x ∈ U) : ‖fderiv ℂ F x d‖ ≤ M := by
    have hLe : Real.sqrt a ≤ ‖F x‖ := by
      rw [hVp x hx]
      exact (principalReferenceRoot_sqrt_le_re (q x) ha (hRe x hx)).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hCal := congrArg norm (reference_fderiv_mul_of_square hU hV.differentiableOn hSq hx d)
    simp only [norm_mul,Complex.norm_ofNat] at hCal
    have hLow := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe
      (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg (fderiv ℂ F x d))).trans
        (hCal.trans_le (hQDeriv x hx))
    exact le_of_mul_le_mul_left hLow (by positivity)
  obtain ⟨v',hV',hDeriv⟩ := exists_jointReferenceAxialDerivative hU v hV hM.le hM'
  obtain ⟨r,hClose,hR⟩ := exists_jointHolomorphicRiccatiRoot hU v v' hC hM hh
    (fun x => (hv x).2.2) hV' hSmall hDeriv
  exact ⟨v,r,hClose,fun x => ⟨(hv x).1,(hR x).trans (hv x).2.1⟩⟩

end PeriodicAcoustic.Class20