import PeriodicAcoustic.Class20LayeredQuadraticCollar

/-! The layered transverse symbol has periodic analytic Riccati
roots throughout one fixed complex momentum collar. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

/-- The exact scalar Riccati root for the literal layered matrix
symbol and its order-h correction to the principal square root. -/
theorem exists_layeredRiccatiRoot {K : Set LayeredMomentum} (hK : IsCompact K)
    {G : ℂ → Fin 2 → Fin 2 → ℂ} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε))
    (hGP : Function.Periodic G 1)
    (hPositive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, a ≤ (layeredQuadratic G ((t : ℂ), z)).re) :
    ∃ δ hmax C : ℝ, 0 < δ ∧ 0 < hmax ∧ 0 < C ∧
    ∀ h ∈ Ioc (0 : ℝ) hmax,
      ∃ v r : jointRiccatiAlgebra (periodicSymbolNeighborhood δ K) axialUnit
          (periodicSymbolNeighborhood_axialShift δ K),
        ‖r-v‖ ≤ C*h ∧
        ∀ x : periodicSymbolNeighborhood δ K,
          v.val x = principalReferenceRoot (layeredQuadratic G x) ∧
          (r.val x)^2-(h : ℂ)*
            deriv (fun t : ℝ => parameterDomainExtension r.val
              (x.val+(t : ℂ) • axialUnit)) 0 = layeredQuadratic G x := by
  obtain ⟨δ,B,M,hδ,_,hM,hQ,hBounds⟩ := exists_layeredQuadraticCollar hK hε ha hG hGP hPositive
  let s := Real.sqrt (a/2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  let m := M/(2*s)
  have hm : 0 < m := by dsimp [m]; positivity
  let Λ := 8*(1/(2*s))^2*m
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  refine ⟨δ,1/Λ,2*(1/(2*s))*m,hδ,by positivity,by positivity,fun h hh => ?_⟩
  have hSmall : 8*(1/(2*Real.sqrt (a/2)))^2*m*h ≤ 1 := by
    change Λ*h ≤ 1
    simpa only [mul_comm] using (le_div_iff₀ hΛ).mp hh.2
  have hD (x : ℂ × LayeredMomentum) (hx : x ∈ periodicSymbolNeighborhood δ K) :
      ‖fderiv ℂ (layeredQuadratic G) x axialUnit‖ ≤ 2*Real.sqrt (a/2)*m := by
    calc
      _ ≤ M := (hBounds x hx).2.2
      _ = _ := by change M = 2*s*(M/(2*s)); field_simp [hs.ne']
  exact exists_jointRiccatiRoot_of_positiveSymbol
    (isOpen_periodicSymbolNeighborhood δ K) (hS := periodicSymbolNeighborhood_axialShift δ K)
    hQ (fun x _ => periodic_layeredQuadratic hGP x) (a := a/2) (by positivity)
    (fun x hx => (hBounds x hx).1) (fun x hx => (hBounds x hx).2.1)
    hm hh.1 hD hSmall

end PeriodicAcoustic.Class20
