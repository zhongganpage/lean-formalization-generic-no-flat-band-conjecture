import PeriodicAcoustic.CompactResolventCollisions
import PeriodicAcoustic.HolomorphicSpectralCollisionCounting

/-! In the closure of the physical affine resolvent curves, nonpersistence
is enough for a uniform bound on distinct real collision parameters. -/

noncomputable section

open Set Filter Module
open scoped Topology BoundedContinuousFunction ENat

namespace PeriodicAcoustic

/-- The conditional measurable-family collision bound on a compact
parameter and energy window. The compact family may be the joint closure
of the two curves with a shared bounded measurable tensor. -/
theorem uniform_physical_curve_collisions_of_nonpersistence
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i) (k l : Phase)
    {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    {D : Set ((K →ᵇ (CellL2 →L[ℂ] CellL2)) × (K →ᵇ (CellL2 →L[ℂ] CellL2)))}
    (hD : IsCompact D) (hDsub : D ⊆ closure (symmetricAffineResolventCurves B hB k K a) ×ˢ
      closure (symmetricAffineResolventCurves B hB l K a))
    {P : Set (ℝ × ℝ)} (hP : IsCompact P)
    (hPK : ∀ p ∈ P, (p.1 : ℂ) ∈ interior K) (μ : ℝ × ℝ → ℂ)
    (hμ : ∀ p ∈ P, ContinuousAt μ p ∧ μ p ≠ 0)
    (hnon : ∀ x : D, ∀ p ∈ P,
      End.HasEigenvalue (extendBoundedCurve x.1.1 p.1).toLinearMap (μ p) →
      End.HasEigenvalue (extendBoundedCurve x.1.2 p.1).toLinearMap (μ p) →
      ¬ (∀ V ∈ 𝓝 (μ p), ∀ᶠ t : ℝ in 𝓝 p.1, ∃ ν ∈ V, ν ≠ 0 ∧
        End.HasEigenvalue (extendBoundedCurve x.1.1 t).toLinearMap ν ∧
        End.HasEigenvalue (extendBoundedCurve x.1.2 t).toLinearMap ν)) :
    ∃ N : ℕ, ∀ x : D, {s | ∃ E, (s,E) ∈ P ∧
      End.HasEigenvalue (extendBoundedCurve x.1.1 s).toLinearMap (μ (s,E)) ∧
      End.HasEigenvalue (extendBoundedCurve x.1.2 s).toLinearMap (μ (s,E))}.encard ≤ N := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let T (x : D) := extendBoundedCurve x.1.1
  let U (x : D) := extendBoundedCurve x.1.2
  have hcT (x : D) (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry T) (x,z) := by
    have hc : Continuous (fun p : D × ℂ => (p.1.1.1,p.2)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.1 hz).tendsto.comp
      (hc.continuousAt (x := (x,z))).tendsto
  have hcU (x : D) (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry U) (x,z) := by
    have hc : Continuous (fun p : D × ℂ => (p.1.1.2,p.2)) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.2 hz).tendsto.comp
      (hc.continuousAt (x := (x,z))).tendsto
  have hprops (q : D × (ℝ × ℝ)) (hq : q.2 ∈ P) :=
    let hz := interior_subset (hPK q.2 hq)
    And.intro
      (real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure B hB hBs k ha
        (hDsub q.1.property).1 hz)
      (real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure B hB hBs l ha
        (hDsub q.1.property).2 hz)
  let Q := (univ : Set D) ×ˢ P
  let S := {q ∈ Q | End.HasEigenvalue (T q.1 q.2.1).toLinearMap (μ q.2) ∧
    End.HasEigenvalue (U q.1 q.2.1).toLinearMap (μ q.2)}
  have hh : Continuous (fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd))
  have hS : IsCompact S := by
    apply isCompact_common_nonzero_eigenvalue_relation (isCompact_univ.prod hP)
    · intro q hq
      exact ((hcT q.1 q.2.1 (hPK q.2 hq.2)).comp (f := fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ)))
        (hh.continuousAt (x := q))).continuousWithinAt
    · intro q hq
      exact ((hcU q.1 q.2.1 (hPK q.2 hq.2)).comp (f := fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ)))
        (hh.continuousAt (x := q))).continuousWithinAt
    · exact fun q hq => ((hμ q.2 hq.2).1.comp continuous_snd.continuousAt).continuousWithinAt
    · intro q hq
      obtain ⟨ht,hu⟩ := hprops q hq.2
      exact ⟨(hμ q.2 hq.2).2,ht.1,hu.1⟩
  obtain ⟨N,hN⟩ := uniform_common_eigenvalue_projection_encard_le_of_holomorphic_curves
    T U isOpen_interior hcT hcU
    (fun x => differentiableOn_symmetricAffineResolventCurves_closure B hB hBs k ha (hDsub x.property).1)
    (fun x => differentiableOn_symmetricAffineResolventCurves_closure B hB hBs l ha (hDsub x.property).2)
    S hS μ (fun q hq => ⟨hPK q.2 hq.1.2,hμ q.2 hq.1.2⟩)
    (fun q hq => by
      obtain ⟨ht,hu⟩ := hprops q hq.1.2
      exact ⟨ht.1,hu.1,ht.2.1,hu.2.1⟩)
    (fun _ hq => hq.2) (fun q hq => hnon q.1 q.2 hq.1.2 hq.2.1 hq.2.2)
  exact ⟨N, fun x => by simpa only [S,Q,mem_ofPred_eq,mem_prod,mem_univ,true_and,T,U] using hN x⟩

end PeriodicAcoustic
