import PeriodicAcoustic.Class47AnalyticSimplePencil
import PeriodicAcoustic.Class47CentralSchurPencilDerivative

/-! The implicit block construction for a physical graph pencil at a
simple kernel, expressed without a finite coordinate model. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class47

/-- A simple kernel of a symmetric graph pencil with closed range
continues analytically under a holomorphic phase. The mass need not be
the graph identity. The branch keeps its central graph coordinate. -/
theorem exists_analytic_mass_branch_of_simple_kernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℂ → H →L[ℂ] H) (M : H →L[ℂ] H) (s : ℂ) (u : H)
    (hP : AnalyticAt ℂ P s) (hSym : (P s).toLinearMap.IsSymmetric)
    (hClosed : IsClosed ((P s).range : Set H))
    (hSimple : (P s).ker = ℂ ∙ u) (hm : inner ℂ u (M u) ≠ 0) :
    ∃ energy : ℂ → ℂ, ∃ vector : ℂ → H,
      energy s = 0 ∧ vector s = u ∧ AnalyticAt ℂ energy s ∧ AnalyticAt ℂ vector s ∧
      ∀ᶠ z in 𝓝 s, inner ℂ u (vector z) = inner ℂ u u ∧
        P z (vector z) = energy z • M (vector z) := by
  let Y := (P s).kerᗮ
  let : CompleteSpace Y := (P s).ker.isClosed_orthogonal.completeSpace_coe
  let Q : H →L[ℂ] Y := Y.orthogonalProjectionOnto
  let p : H →L[ℂ] ℂ := innerSL ℂ u
  let J : ℂ →L[ℂ] H := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  let I : Y →L[ℂ] H := Y.subtypeL
  let A (z : ℂ) := p.comp ((P z).comp J)
  let B (z : ℂ) := p.comp ((P z).comp I)
  let C (z : ℂ) := Q.comp ((P z).comp J)
  let D (z : ℂ) := Q.comp ((P z).comp I)
  let m := p (M u)
  let M₀ := p.comp (M.comp I)
  let v := Q (M u)
  let M₁ := Q.comp (M.comp I)
  have hJu : J 1 = u := by simp [J]
  have hKu : P s u = 0 := by
    change u ∈ (P s).ker
    rw [hSimple]
    exact Submodule.mem_span_singleton_self u
  have hPs (x : H) : p (P s x) = 0 := by
    change inner ℂ u (P s x) = 0
    calc
      inner ℂ u (P s x) = inner ℂ (P s u) x := (hSym u x).symm
      _ = 0 := by rw [hKu,inner_zero_left]
  obtain ⟨energy,w,hEnergy₀,hw₀,hEnergy,hw,hEq⟩ :=
    exists_analytic_simple_eigenpair_of_mass_blocks A B C D m M₀ v M₁ s
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hP analyticAt_const))
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hP analyticAt_const))
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hP analyticAt_const))
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hP analyticAt_const))
      (by change p (P s (J 1)) = 0; rw [hJu]; exact hPs _)
      (by ext y; exact hPs (I y))
      (by
        apply ContinuousLinearMap.ext
        intro z
        change Q (P s (z • u)) = 0
        simp [hKu])
      hm (centralSchurExterior_isUnit (P s) hSym hClosed)
  let vector (z : ℂ) := u+I (w z)
  have hVector : AnalyticAt ℂ vector s :=
    analyticAt_const.add ((I.analyticAt (w s)).comp (f := w) hw)
  refine ⟨energy,vector,hEnergy₀,by simp [vector,hw₀],hEnergy,hVector,?_⟩
  filter_upwards [hEq] with z hz
  refine ⟨?_,?_⟩
  · have h : inner ℂ u (I (w z)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (show u ∈ (P s).ker from hKu) (w z).property
    rw [show vector z = u+I (w z) from rfl,inner_add_right,h,add_zero]
  · let r := P z (vector z)-energy z • M (vector z)
    have hp : p (P z (vector z)) = energy z * p (M (vector z)) := by
      simpa only [vector,A,B,m,M₀,ContinuousLinearMap.comp_apply,hJu,map_add]
        using hz.1
    have hQ : Q (P z (vector z)) = energy z • Q (M (vector z)) := by
      simpa only [vector,C,D,v,M₁,ContinuousLinearMap.comp_apply,hJu,map_add]
        using hz.2
    have hp₀ : inner ℂ u r = 0 := by
      change p r = 0
      rw [show r = _ from rfl, map_sub, map_smul, hp, smul_eq_mul, sub_self]
    have hQ₀ : Q r = 0 := by
      rw [show r = _ from rfl, map_sub, map_smul, hQ, sub_self]
    have hrY : r ∈ Y := by
      change r ∈ (P s).kerᗮ
      rw [hSimple]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp₀
    have hr : r = 0 := by
      have h := Y.orthogonalProjectionOnto_mem_subspace_eq_self (⟨r,hrY⟩ : Y)
      exact congrArg Subtype.val (h.symm.trans hQ₀)
    exact sub_eq_zero.mp hr

end PeriodicAcoustic.Class47
