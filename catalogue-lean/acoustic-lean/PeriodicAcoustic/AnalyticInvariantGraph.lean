import PeriodicAcoustic.AnalyticImplicitCluster
import PeriodicAcoustic.InvariantClusterGraph
import PeriodicAcoustic.ComplexAnalyticSchur
import Mathlib.Analysis.Normed.Operator.Banach

/-! Analytic reduction at a reducing eigenspace of a bounded-operator family. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Near a reducing eigenvalue with invertible shifted exterior there is an analytic
compressed operator. All nearby eigenvalues of the full physical block and of the
compression coincide. Eigenvalues may be repeated. -/
theorem exists_analytic_compressed_cluster_with_derivative
    (A : ℂ → X →L[ℂ] X) (B : ℂ → Y →L[ℂ] X) (C : ℂ → X →L[ℂ] Y) (D : ℂ → Y →L[ℂ] Y)
    (s μ : ℂ) (hA : AnalyticAt ℂ A s) (hB : AnalyticAt ℂ B s)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s)
    (ha : A s = μ • ContinuousLinearMap.id ℂ X) (hb : B s = 0) (hc : C s = 0)
    (hu : IsUnit (D s - μ • ContinuousLinearMap.id ℂ Y)) :
    ∃ M : ℂ → X →L[ℂ] X, M s = A s ∧ AnalyticAt ℂ M s ∧ HasDerivAt M (deriv A s) s ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ),
        (∃ x y, (x,y) ≠ (0,0) ∧ A p.1 x + B p.1 y = p.2 • x ∧ C p.1 x + D p.1 y = p.2 • y) ↔
        ∃ x ≠ 0, M p.1 x = p.2 • x := by
  let F (p : ℂ × (X →L[ℂ] Y)) :=
    C p.1 + (D p.1).comp p.2 - p.2.comp (A p.1 + (B p.1).comp p.2)
  let a : ℂ × (X →L[ℂ] Y) := (s,0)
  have hfst := (ContinuousLinearMap.fst ℂ ℂ (X →L[ℂ] Y)).analyticAt a
  have hsnd := (ContinuousLinearMap.snd ℂ ℂ (X →L[ℂ] Y)).analyticAt a
  have hF : AnalyticAt ℂ F a := ((hC.comp hfst).add (Schur.analyticAt_comp_complex
    (hD.comp hfst) hsnd)).sub (Schur.analyticAt_comp_complex hsnd
      ((hA.comp hfst).add (Schur.analyticAt_comp_complex (hB.comp hfst) hsnd)))
  let e : Y ≃L[ℂ] Y := ContinuousLinearEquiv.ofUnit hu.unit
  have he : e.toContinuousLinearMap = D s - μ • ContinuousLinearMap.id ℂ Y := hu.unit_spec
  let E := (ContinuousLinearEquiv.refl ℂ X).arrowCongr e
  have hFy : (fun H : X →L[ℂ] Y => F (s,H)) = E := by
    funext H
    apply ContinuousLinearMap.ext
    intro x
    change (C s x + D s (H x) - H (A s x + B s (H x))) = e (H x)
    rw [ha, hb, hc]
    change _ = e.toContinuousLinearMap (H x)
    rw [he]
    simp
  obtain ⟨H, hs, hH, hsolve, _⟩ := exists_analytic_implicit_of_slice F s 0 hF E
    (by rw [hFy]; exact E.toContinuousLinearMap.hasFDerivAt)
  let M (z : ℂ) := A z + (B z).comp (H z)
  have hdiff : HasDerivAt M (deriv A s) s := by
    have hd := hA.differentiableAt.hasDerivAt.add
      (hB.differentiableAt.hasDerivAt.clm_comp hH.differentiableAt.hasDerivAt)
    simp only [hs, hb, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero] at hd
    convert! hd
  refine ⟨M, by simp [M, hs], hA.add (Schur.analyticAt_comp_complex hB hH), hdiff, ?_⟩
  let K (p : ℂ × ℂ) := D p.1 - (H p.1).comp (B p.1) - p.2 • ContinuousLinearMap.id ℂ Y
  have hK : ContinuousAt K (s,μ) := by
    apply ContinuousAt.sub _ (continuousAt_snd.smul continuousAt_const)
    exact (hD.continuousAt.comp continuousAt_fst).sub
      ((hH.continuousAt.comp continuousAt_fst).clm_comp (hB.continuousAt.comp continuousAt_fst))
  have hKu : IsUnit (K (s,μ)) := by simpa [K, hs] using hu
  have hKnear : ∀ᶠ p in 𝓝 (s,μ), IsUnit (K p) := hK.tendsto (Units.isOpen.mem_nhds hKu)
  have hS : ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), F (p.1,H p.1) = F (s,0) :=
    (continuous_fst.tendsto (s,μ)).eventually (p := fun z => F (z,H z) = F (s,0)) hsolve
  filter_upwards [hKnear, hS] with p hp hsp
  have hi (x : X) : C p.1 x + D p.1 (H p.1 x) = H p.1 (A p.1 x + B p.1 (H p.1 x)) := by
    have hx := DFunLike.congr_fun hsp x
    change C p.1 x + D p.1 (H p.1 x) - H p.1 (A p.1 x + B p.1 (H p.1 x)) = _ at hx
    apply sub_eq_zero.mp
    simpa [F, hc] using hx
  have hout (y : Y) (hy : D p.1 y - H p.1 (B p.1 y) = p.2 • y) : y = 0 := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hp).injective
    rw [map_zero]
    exact sub_eq_zero.mpr hy
  exact invariantGraph_exists_eigenvector_iff (A p.1).toLinearMap (B p.1).toLinearMap (C p.1).toLinearMap
    (D p.1).toLinearMap (H p.1).toLinearMap hi p.2 hout

theorem exists_analytic_compressed_cluster
    (A : ℂ → X →L[ℂ] X) (B : ℂ → Y →L[ℂ] X) (C : ℂ → X →L[ℂ] Y) (D : ℂ → Y →L[ℂ] Y)
    (s μ : ℂ) (hA : AnalyticAt ℂ A s) (hB : AnalyticAt ℂ B s)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s)
    (ha : A s = μ • ContinuousLinearMap.id ℂ X) (hb : B s = 0) (hc : C s = 0)
    (hu : IsUnit (D s - μ • ContinuousLinearMap.id ℂ Y)) :
    ∃ M : ℂ → X →L[ℂ] X, M s = A s ∧ AnalyticAt ℂ M s ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ),
        (∃ x y, (x,y) ≠ (0,0) ∧ A p.1 x + B p.1 y = p.2 • x ∧ C p.1 x + D p.1 y = p.2 • y) ↔
        ∃ x ≠ 0, M p.1 x = p.2 • x := by
  obtain ⟨M, hm, hg, _, hspec⟩ := exists_analytic_compressed_cluster_with_derivative
    A B C D s μ hA hB hC hD ha hb hc hu
  exact ⟨M, hm, hg, hspec⟩

end PeriodicAcoustic
