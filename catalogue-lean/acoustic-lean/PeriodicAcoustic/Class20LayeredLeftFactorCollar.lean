import PeriodicAcoustic.Class20LayeredReferenceReal
import PeriodicAcoustic.Class20PositiveLeftCollar

/-! The compact real oval of the literal layered matrix provides
a fixed complex collar for the positive left factor. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

/-- Real transverse momenta with unit averaged reference norm. -/
def layeredCharacteristicMomenta (a b c : ℝ → ℝ) : Set LayeredMomentum :=
  (fun x : ℝ × ℝ => realLayeredMomentum ![x.1,x.2]) ''
    {x | averagedTransverseNorm a b c x = 1}

/-- The actual complex reference coefficient of the left factor is
uniformly positive on a neighborhood of the whole real oval. -/
theorem exists_layeredLeftFactorCollar
    (G : ℂ → Fin 2 → Fin 2 → ℂ) (hGP : Function.Periodic G 1)
    {ε A B : ℝ} (hε : 0 < ε) (hA : 0 < A) (hB : 0 < B)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε))
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h00 : ∀ t : ℝ, G (t : ℂ) 0 0 = (a t : ℂ))
    (h01 : ∀ t : ℝ, G (t : ℂ) 0 1 = (b t : ℂ))
    (h10 : ∀ t : ℝ, G (t : ℂ) 1 0 = (b t : ℂ))
    (h11 : ∀ t : ℝ, G (t : ℂ) 1 1 = (c t : ℂ))
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t*c t-(b t)^2)
    (hNonneg : ∀ t : ℝ, ∀ x : ℝ × ℝ, 0 ≤ transverseQuadratic (a t) (b t) (c t) x)
    (hElliptic : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ,
      A*‖x‖^2 ≤ transverseQuadratic (a t) (b t) (c t) x ∧
        transverseQuadratic (a t) (b t) (c t) x ≤ B*‖x‖^2) :
    ∃ ρ c₀ B₀ : ℝ, 0 < ρ ∧ 0 < c₀ ∧ 0 ≤ B₀ ∧
      ∀ x ∈ periodicSymbolNeighborhood ρ (layeredCharacteristicMomenta a b c),
        c₀ ≤ (jointRiccatiLeftCoefficient axialUnit
          (fun y => principalReferenceRoot (layeredQuadratic G y)) x).re ∧
        ‖jointRiccatiLeftCoefficient axialUnit
          (fun y => principalReferenceRoot (layeredQuadratic G y)) x‖ ≤ B₀ := by
  let K := layeredCharacteristicMomenta a b c
  let F (x : ℂ × LayeredMomentum) := principalReferenceRoot (layeredQuadratic G x)
  have hEmbed : Continuous (fun x : ℝ × ℝ => realLayeredMomentum ![x.1,x.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_ofReal.comp continuous_fst
    · exact Complex.continuous_ofReal.comp continuous_snd
  have hOval := isCompact_characteristicOval a b c ha hb hc hA hB hDet hElliptic
  have hK : IsCompact K := hOval.1.image hEmbed
  let c₁ := A*(1/Real.sqrt B)^2
  have hC₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hMatrix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : LayeredMomentum) (hz : z ∈ K) :
      c₁ ≤ (layeredQuadratic G ((t : ℂ),z)).re := by
    obtain ⟨x,hx,rfl⟩ := hz
    have hRadius := (hOval.2 x hx).1
    have hScale := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1/Real.sqrt B) hRadius 2) hA.le
    have hEntry : layeredQuadratic G ((t : ℂ), realLayeredMomentum ![x.1,x.2]) =
        (transverseQuadratic (a t) (b t) (c t) x : ℂ) :=
      layeredQuadratic_real_symmetric G a b c t x (h00 t) (h01 t) (h10 t) (h11 t)
    rw [hEntry,Complex.ofReal_re]
    exact hScale.trans (hElliptic t ht x).1
  obtain ⟨δ,_,_,hδ,_,_,hQ,hBounds⟩ :=
    exists_layeredQuadraticCollar hK hε hC₁ hG hGP hMatrix
  let S := periodicSymbolNeighborhood δ K
  have hS : IsOpen S := isOpen_periodicSymbolNeighborhood δ K
  have hShift : ∀ x ∈ S, ∀ t : ℝ, x+(t : ℂ) • axialUnit ∈ S :=
    periodicSymbolNeighborhood_axialShift δ K
  have hF : DifferentiableOn ℂ F S :=
    (analyticOnNhd_principalReferenceRoot hQ (fun x hx =>
      (by positivity : 0 < c₁/2).trans_le (hBounds x hx).1)).differentiableOn
  have hFP : Function.Periodic F axialUnit := fun x =>
    congrArg principalReferenceRoot (periodic_layeredQuadratic hGP x)
  have hCore (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (z : LayeredMomentum) (hz : z ∈ K) :
      ((t : ℂ),z) ∈ S := by
    exact mem_thickening_iff.mpr ⟨((t : ℂ),z),⟨⟨t,mem_univ t,rfl⟩,hz⟩,by simpa using hδ⟩
  let c₀ := Real.sqrt (c₁/2)
  have hC₀ : 0 < c₀ := Real.sqrt_pos.2 (by positivity)
  have hRoot (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : LayeredMomentum) (hz : z ∈ K) :
      c₀ ≤ (F ((t : ℂ),z)).re :=
    principalReferenceRoot_sqrt_le_re _ (by positivity) (hBounds _ (hCore t ht z hz)).1
  have hMean (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (z : LayeredMomentum) (hz : z ∈ K) :
      jointAxialMean axialUnit F ((t : ℂ),z) = 1 := by
    obtain ⟨x,hx,rfl⟩ := hz
    have he := jointAxialMean_layeredReference_eq_averagedTransverseNorm
      G hGP a b c h00 h01 h10 h11 hNonneg x t
    change averagedTransverseNorm a b c x = 1 at hx
    rw [hx,Complex.ofReal_one] at he
    exact he
  obtain ⟨ρ,B₀,hρ,hB₀,_,he⟩ :=
    exists_positiveReferenceLeftCoefficientCollar hK hS hShift hF hFP hC₀ hCore hRoot hMean
  exact ⟨ρ,c₀,B₀,hρ,hC₀,hB₀,he⟩

end PeriodicAcoustic.Class20
