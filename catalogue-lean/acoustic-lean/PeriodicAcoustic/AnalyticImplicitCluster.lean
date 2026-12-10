import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Constructions

/-! An analytic implicit function with a Banach-space unknown, for the
invariant graph equation of a finite spectral cluster. -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace PeriodicAcoustic

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- An analytic equation F(x,y)=F(x₀,y₀) with an invertible partial y-derivative
has a locally unique analytic graph through (x₀,y₀). The unknown can be an operator. -/
theorem exists_analytic_implicit_cluster (F : X × Y → Y) (x₀ : X) (y₀ : Y)
    (hF : AnalyticAt 𝕜 F (x₀,y₀)) (T : X →L[𝕜] Y) (D : Y ≃L[𝕜] Y)
    (hd : HasFDerivAt F (T.coprod D.toContinuousLinearMap) (x₀,y₀)) :
    ∃ H : X → Y, H x₀ = y₀ ∧ AnalyticAt 𝕜 H x₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x,H x) = F (x₀,y₀)) ∧
      ∀ᶠ p in 𝓝 (x₀,y₀), F p = F (x₀,y₀) → p.2 = H p.1 := by
  let a : X × Y := (x₀, y₀)
  let g (p : X × Y) := (p.1, F p)
  let e := (ContinuousLinearEquiv.refl 𝕜 X).skewProd D T
  have he : e.toContinuousLinearMap = (ContinuousLinearMap.fst 𝕜 X Y).prod
      (T.coprod D.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro p
    exact Prod.ext rfl (add_comm _ _)
  have dg : HasFDerivAt g e.toContinuousLinearMap a := by
    rw [he]
    exact hasFDerivAt_fst.prodMk hd
  have ag : AnalyticAt 𝕜 g a := ((ContinuousLinearMap.fst 𝕜 X Y).analyticAt a).prod hF
  have cg : ContDiffAt 𝕜 ω g a := ag.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let r := cg.localInverse dg hn
  have ra : r (g a) = a := cg.localInverse_apply_image dg hn
  have ar : AnalyticAt 𝕜 r (g a) := (cg.to_localInverse dg hn).analyticAt
  let l (x : X) := (x, F a)
  have al : AnalyticAt 𝕜 l x₀ := analyticAt_id.prod analyticAt_const
  refine ⟨fun x => (r (l x)).2, congrArg Prod.snd ra,
    ((ContinuousLinearMap.snd 𝕜 X Y).analyticAt _).comp (ar.comp (f := l) al), ?_, ?_⟩
  · have hr : ∀ᶠ w in 𝓝 (g a), g (r w) = w :=
      (cg.hasStrictFDerivAt' dg hn).eventually_right_inverse
    have hr' : ∀ᶠ x in 𝓝 x₀, g (r (l x)) = l x := al.continuousAt.tendsto.eventually hr
    filter_upwards [hr'] with x hx
    have h₁ : (r (l x)).1 = x := congrArg Prod.fst hx
    have h₂ : F (r (l x)) = F a := congrArg Prod.snd hx
    have hp : (x, (r (l x)).2) = r (l x) := Prod.ext h₁.symm rfl
    exact (congrArg F hp).trans h₂
  · have hr : ∀ᶠ p in 𝓝 a, r (g p) = p :=
      (cg.hasStrictFDerivAt' dg hn).eventually_left_inverse
    filter_upwards [hr] with p hp hv
    have hgp : g p = l p.1 := Prod.ext rfl hv
    exact congrArg Prod.snd ((hgp ▸ hp).symm)

/-- At a reducing centre the frozen equation is affine in the operator unknown.
Only its frozen partial derivative needs to be supplied. -/
theorem exists_analytic_implicit_of_slice (F : X × Y → Y) (x₀ : X) (y₀ : Y)
    (hF : AnalyticAt 𝕜 F (x₀,y₀)) (D : Y ≃L[𝕜] Y)
    (hy : HasFDerivAt (fun y => F (x₀,y)) D.toContinuousLinearMap y₀) :
    ∃ H : X → Y, H x₀ = y₀ ∧ AnalyticAt 𝕜 H x₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x,H x) = F (x₀,y₀)) ∧
      ∀ᶠ p in 𝓝 (x₀,y₀), F p = F (x₀,y₀) → p.2 = H p.1 := by
  let d := fderiv 𝕜 F (x₀,y₀)
  have hd : HasFDerivAt F d (x₀,y₀) := hF.differentiableAt.hasFDerivAt
  have hright : d.comp (ContinuousLinearMap.inr 𝕜 X Y) = D.toContinuousLinearMap :=
    (hd.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)).unique hy
  apply exists_analytic_implicit_cluster F x₀ y₀ hF (d.comp (ContinuousLinearMap.inl 𝕜 X Y)) D
  rwa [← hright, ContinuousLinearMap.coprod_comp_inl_inr]

end PeriodicAcoustic
