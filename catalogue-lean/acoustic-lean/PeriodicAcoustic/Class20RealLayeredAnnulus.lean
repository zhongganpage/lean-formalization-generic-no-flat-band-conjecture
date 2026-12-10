import PeriodicAcoustic.Class20LayeredRiccatiRoot

/-! Compact real transverse annuli are valid inputs to the literal
layered Riccati construction under a uniform ellipticity bound. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

/-- Coordinatewise embedding of the real transverse momentum plane. -/
def realLayeredMomentum (ξ : Fin 2 → ℝ) : LayeredMomentum :=
  fun i => (ξ i : ℂ)

/-- The compact real annulus considered as a subset of the complex
momentum space. -/
def realLayeredAnnulus (r R : ℝ) : Set LayeredMomentum :=
  realLayeredMomentum '' {ξ | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}

theorem isCompact_realLayeredAnnulus (r R : ℝ) : IsCompact (realLayeredAnnulus r R) := by
  have hEmbedding : Continuous (realLayeredMomentum) :=
    continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have hReal : IsCompact {ξ : Fin 2 → ℝ | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R} := by
    apply (isCompact_closedBall (0 : Fin 2 → ℝ) R).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro ξ hξ
      simpa only [mem_closedBall, dist_zero_right] using hξ.2
  exact hReal.image hEmbedding

theorem realLayeredMomentum_mem_neighborhood {r R δ : ℝ} (hδ : 0 < δ)
    {ξ : Fin 2 → ℝ} (hξ : r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) (t : ℝ) :
    ((t : ℂ), realLayeredMomentum ξ) ∈
      periodicSymbolNeighborhood δ (realLayeredAnnulus r R) := by
  apply mem_thickening_iff.mpr
  refine ⟨((t : ℂ), realLayeredMomentum ξ), ⟨⟨t,mem_univ _,rfl⟩, ⟨ξ,hξ,rfl⟩⟩, ?_⟩
  simpa only [dist_self] using hδ

/-- Uniform ellipticity on the real plane supplies the positive lower
bound on a nonzero real annulus. -/
theorem layeredQuadratic_re_ge_on_annulus {G : ℂ → Fin 2 → Fin 2 → ℂ}
    {r R a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hElliptic : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : Fin 2 → ℝ,
      a*‖ξ‖^2 ≤ (layeredQuadratic G ((t : ℂ), realLayeredMomentum ξ)).re) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ realLayeredAnnulus r R,
      a*r^2 ≤ (layeredQuadratic G ((t : ℂ), z)).re := by
  intro t ht z hz
  obtain ⟨ξ,hξ,rfl⟩ := hz
  have hξr : r ≤ ‖ξ‖ := hξ.1
  have hSq : r^2 ≤ ‖ξ‖^2 := by nlinarith [sq_nonneg (‖ξ‖-r)]
  exact (mul_le_mul_of_nonneg_left hSq ha.le).trans (hElliptic t ht ξ)

/-- The exact layered Riccati equation is solvable uniformly on a
single open complex neighborhood of the whole real transverse annulus. -/
theorem exists_realAnnulus_layeredRiccatiRoot
    {G : ℂ → Fin 2 → Fin 2 → ℂ} {ε a r R : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hr : 0 < r)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε))
    (hGP : Function.Periodic G 1)
    (hElliptic : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : Fin 2 → ℝ,
      a*‖ξ‖^2 ≤ (layeredQuadratic G ((t : ℂ), realLayeredMomentum ξ)).re) :
    ∃ δ hmax C : ℝ, 0 < δ ∧ 0 < hmax ∧ 0 < C ∧
    ∀ h ∈ Ioc (0 : ℝ) hmax,
      ∃ v root : jointRiccatiAlgebra (periodicSymbolNeighborhood δ (realLayeredAnnulus r R))
          axialUnit (periodicSymbolNeighborhood_axialShift δ (realLayeredAnnulus r R)),
        ‖root-v‖ ≤ C*h ∧
        ∀ x : periodicSymbolNeighborhood δ (realLayeredAnnulus r R),
          v.val x = principalReferenceRoot (layeredQuadratic G x) ∧
          (root.val x)^2-(h : ℂ)*
            deriv (fun t : ℝ => parameterDomainExtension root.val
              (x.val+(t : ℂ) • axialUnit)) 0 = layeredQuadratic G x :=
  exists_layeredRiccatiRoot (isCompact_realLayeredAnnulus r R) hε (a := a*r^2)
    (by positivity) hG hGP (layeredQuadratic_re_ge_on_annulus hr ha hElliptic)

end PeriodicAcoustic.Class20
