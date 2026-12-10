import PeriodicAcoustic.HolomorphicCollisionCounting
import PeriodicAcoustic.HolomorphicCollisionResultant

/-! Uniform spectral collision counts from nonpersistence in a compact
family of holomorphic operator curves. -/

noncomputable section

open Set Filter Module
open scoped ENat Topology

namespace PeriodicAcoustic

/-- Consider a compact relation of common nonzero eigenvalues of two
operator curves. If each reference pair fails to have continuing common
eigenvalues arbitrarily close to its reference energy throughout an
adjustment neighborhood, the number of adjustment parameters per pair is
uniformly bounded. The curves can depend only continuously on their data. -/
theorem uniform_common_eigenvalue_projection_encard_le_of_holomorphic_curves
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T U : X → ℂ → H →L[ℂ] H)
    {V : Set ℂ} (hV : IsOpen V)
    (hcT : ∀ x z, z ∈ V → ContinuousAt (Function.uncurry T) (x,z))
    (hcU : ∀ x z, z ∈ V → ContinuousAt (Function.uncurry U) (x,z))
    (haT : ∀ x, DifferentiableOn ℂ (T x) V) (haU : ∀ x, DifferentiableOn ℂ (U x) V)
    (S : Set (X × (ℝ × ℝ))) (hS : IsCompact S) (μ : ℝ × ℝ → ℂ)
    (hcentre : ∀ p ∈ S, (p.2.1 : ℂ) ∈ V ∧ ContinuousAt μ p.2 ∧ μ p.2 ≠ 0)
    (hoperators : ∀ p ∈ S,
      IsCompactOperator (T p.1 p.2.1) ∧ IsCompactOperator (U p.1 p.2.1) ∧
      IsSelfAdjoint (T p.1 p.2.1) ∧ IsSelfAdjoint (U p.1 p.2.1))
    (hcoll : ∀ p ∈ S, End.HasEigenvalue (T p.1 p.2.1).toLinearMap (μ p.2) ∧
      End.HasEigenvalue (U p.1 p.2.1).toLinearMap (μ p.2))
    (hnon : ∀ p ∈ S, ¬ (∀ A ∈ 𝓝 (μ p.2), ∀ᶠ t : ℝ in 𝓝 p.2.1,
      ∃ ν ∈ A, ν ≠ 0 ∧ End.HasEigenvalue (T p.1 t).toLinearMap ν ∧
        End.HasEigenvalue (U p.1 t).toLinearMap ν)) :
    ∃ N : ℕ, ∀ x, {s | ∃ E, (x,s,E) ∈ S}.encard ≤ N := by
  apply uniform_collision_projection_encard_le_of_holomorphic S hS
  intro p hp
  obtain ⟨hs, hcμ, hμ⟩ := hcentre p hp
  obtain ⟨hkT, hkU, hsT, hsU⟩ := hoperators p hp
  obtain ⟨W, D, hW, hsw, hD, hconv, hforward, hreverse⟩ :=
    exists_holomorphic_collision_resultant_of_curves T U p.1 (p.2.1 : ℂ) (μ p.2) hμ hV hs
      (hcT p.1) (hcU p.1) (.of_forall haT) (.of_forall haU) hkT hkU hsT hsU
  refine ⟨W, D, hW, hsw, hD, hconv, ?_, ?_⟩
  · intro hzero
    apply hnon p hp
    intro A hA
    have hc : ContinuousAt (fun t : ℝ => (p.1,(t : ℂ))) p.2.1 :=
      continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually hzero,
      hc.tendsto.eventually (hreverse A hA)] with t ht hspec using hspec ht
  · let Y (q : X × (ℝ × ℝ)) := ((q.1,(q.2.1 : ℂ)),μ q.2)
    have hc : ContinuousAt Y p := (continuousAt_fst.prodMk
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.comp continuousAt_snd))).prodMk
      (hcμ.comp continuousAt_snd)
    filter_upwards [hc.tendsto.eventually hforward] with q hq hqS
    exact hq (hcoll q hqS).1 (hcoll q hqS).2

end PeriodicAcoustic
