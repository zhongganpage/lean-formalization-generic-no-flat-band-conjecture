import PeriodicAcoustic.Class47AnalyticSimpleEigenpair

/-! An analytic simple eigenbranch for a fixed-domain pencil with a
nontrivial mass operator. The mass may mix the central and outer blocks. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

private theorem analyticAt_apply_family
    {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {L : Z → X →L[ℂ] Y} {x : Z → X} {z : Z}
    (hL : AnalyticAt ℂ L z) (hx : AnalyticAt ℂ x z) :
    AnalyticAt ℂ (fun t => L t (x t)) z := by
  let eval : (X →L[ℂ] Y) →L[ℂ] X →L[ℂ] Y := (ContinuousLinearMap.apply ℂ Y).flip
  exact (eval.analyticAt_bilinear (L z,x z)).comp
    (f := fun t => (L t,x t)) (hL.prod hx)

/-- Near a simple zero of a holomorphic operator pencil, the eigenvector
and shifted eigenvalue are analytic. A nonzero central mass and a
bounded inverse on the complementary graph are sufficient. -/
theorem exists_analytic_simple_eigenpair_of_mass_blocks
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (A : ℂ → ℂ →L[ℂ] ℂ) (B : ℂ → Y →L[ℂ] ℂ) (C : ℂ → ℂ →L[ℂ] Y)
    (D : ℂ → Y →L[ℂ] Y) (m : ℂ) (M₀ : Y →L[ℂ] ℂ) (v : Y) (M₁ : Y →L[ℂ] Y) (s : ℂ)
    (hA : AnalyticAt ℂ A s) (hB : AnalyticAt ℂ B s)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s)
    (hA₀ : A s 1 = 0) (hB₀ : B s = 0) (hC₀ : C s = 0)
    (hm : m ≠ 0) (hUnit : IsUnit (D s)) :
    ∃ energy : ℂ → ℂ, ∃ w : ℂ → Y,
      energy s = 0 ∧ w s = 0 ∧ AnalyticAt ℂ energy s ∧ AnalyticAt ℂ w s ∧
      ∀ᶠ z in 𝓝 s, A z 1+B z (w z) = energy z*(m+M₀ (w z)) ∧
        C z 1+D z (w z) = energy z • (v+M₁ (w z)) := by
  let N (p : ℂ × Y) := A p.1 1+B p.1 p.2
  let W (p : ℂ × Y) := m+M₀ p.2
  let R (p : ℂ × Y) := N p/W p
  let F (p : ℂ × Y) := C p.1 1+D p.1 p.2-R p • (v+M₁ p.2)
  have hfst : AnalyticAt ℂ (fun p : ℂ × Y => p.1) (s,0) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : ℂ × Y => p.2) (s,0) := analyticAt_snd
  have hN : AnalyticAt ℂ N (s,0) :=
    (analyticAt_apply_family (hA.comp hfst) analyticAt_const).add
      (analyticAt_apply_family (hB.comp hfst) hsnd)
  have hW : AnalyticAt ℂ W (s,0) :=
    analyticAt_const.add ((M₀.analyticAt (0 : Y)).comp (f := fun p : ℂ × Y => p.2) hsnd)
  have hW₀ : W (s,0) = m := by simp [W]
  have hR : AnalyticAt ℂ R (s,0) := hN.div hW (hW₀.symm ▸ hm)
  have hF : AnalyticAt ℂ F (s,0) :=
    ((analyticAt_apply_family (hC.comp hfst) analyticAt_const).add
      (analyticAt_apply_family (hD.comp hfst) hsnd)).sub
      (hR.fun_smul (analyticAt_const.add
        ((M₁.analyticAt (0 : Y)).comp (f := fun p : ℂ × Y => p.2) hsnd)))
  let J : Y ≃L[ℂ] Y := ContinuousLinearEquiv.ofUnit hUnit.unit
  have hJ : J.toContinuousLinearMap = D s := hUnit.unit_spec
  have hSlice : (fun y : Y => F (s,y)) = J := by
    funext y
    change C s 1+D s y-R (s,y) • (v+M₁ y) = J.toContinuousLinearMap y
    rw [hJ]
    simp [R,N,hA₀,hB₀,hC₀]
  obtain ⟨w,hw₀,hw,hEq,_⟩ := exists_analytic_implicit_of_slice F s 0 hF J
    (by rw [hSlice]; exact J.toContinuousLinearMap.hasFDerivAt)
  let energy (z : ℂ) := R (z,w z)
  have hMap : AnalyticAt ℂ (fun z : ℂ => (z,w z)) s := analyticAt_id.prod hw
  have hMap₀ : (s,w s) = (s,0) := by rw [hw₀]
  have hR' : AnalyticAt ℂ R (s,w s) := hMap₀.symm ▸ hR
  have hW₁ : AnalyticAt ℂ W (s,w s) := hMap₀.symm ▸ hW
  have hEnergy : AnalyticAt ℂ energy s :=
    hR'.comp (f := fun z => (z,w z)) hMap
  have hW' : AnalyticAt ℂ (fun z : ℂ => W (z,w z)) s :=
    hW₁.comp (f := fun z => (z,w z)) hMap
  have hDenom : W (s,w s) ≠ 0 := by rwa [hw₀,hW₀]
  have hz : F (s,0) = 0 := by simp [F,R,N,hA₀,hB₀,hC₀]
  refine ⟨energy,w,by simp [energy,R,N,hA₀,hB₀],hw₀,hEnergy,hw,?_⟩
  filter_upwards [hEq,hW'.continuousAt.eventually_ne hDenom] with z he hd
  refine ⟨?_,sub_eq_zero.mp ?_⟩
  · change N (z,w z) = (N (z,w z)/W (z,w z))*W (z,w z)
    exact (div_mul_cancel₀ _ hd).symm
  · change F (z,w z) = 0
    exact he.trans hz

end PeriodicAcoustic.Class47
