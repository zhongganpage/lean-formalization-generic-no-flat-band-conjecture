import PeriodicAcoustic.Class20LayeredReferenceReal
import PeriodicAcoustic.Class20TwoTangencies

/-! The actual real reference norm inherits differentiability from
the literal complex matrix symbol on a collar of each nonzero ray. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

/-- The real characteristic norm of the literal layered matrix is
differentiable at every nonzero transverse momentum. -/
theorem differentiableAt_literalAveragedTransverseNorm
    (G : ℂ → Fin 2 → Fin 2 → ℂ) (hGP : Function.Periodic G 1)
    {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε))
    (a b c : ℝ → ℝ)
    (h00 : ∀ t : ℝ, G (t : ℂ) 0 0 = (a t : ℂ))
    (h01 : ∀ t : ℝ, G (t : ℂ) 0 1 = (b t : ℂ))
    (h10 : ∀ t : ℝ, G (t : ℂ) 1 0 = (b t : ℂ))
    (h11 : ∀ t : ℝ, G (t : ℂ) 1 1 = (c t : ℂ))
    (hLower : ∀ t : ℝ, ∀ x : ℝ × ℝ, A*‖x‖^2 ≤ transverseQuadratic (a t) (b t) (c t) x)
    {x : ℝ × ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (averagedTransverseNorm a b c) x := by
  let e (y : ℝ × ℝ) := realLayeredMomentum ![y.1,y.2]
  let E (y : ℝ × ℝ) : ℂ × LayeredMomentum := (0,e y)
  let q := layeredQuadratic G
  let v (z : ℂ × LayeredMomentum) := principalReferenceRoot (q z)
  let M := jointAxialMean axialUnit v
  let A₀ := A*‖x‖^2
  have hA₀ : 0 < A₀ := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hK : IsCompact ({e x} : Set LayeredMomentum) := isCompact_singleton
  have hReal (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (z : LayeredMomentum) (hz : z ∈ ({e x} : Set LayeredMomentum)) :
      A₀ ≤ (q ((t : ℂ), z)).re := by
    rw [Set.mem_singleton_iff.mp hz]
    have he : q ((t : ℂ), e x) = (transverseQuadratic (a t) (b t) (c t) x : ℂ) :=
      layeredQuadratic_real_symmetric G a b c t x (h00 t) (h01 t) (h10 t) (h11 t)
    rw [he,Complex.ofReal_re]
    exact hLower t x
  obtain ⟨δ,_,_,hδ,_,_,hQ,hB⟩ := exists_layeredQuadraticCollar hK hε hA₀ hG hGP hReal
  let S := periodicSymbolNeighborhood δ ({e x} : Set LayeredMomentum)
  have hS : IsOpen S := isOpen_periodicSymbolNeighborhood _ _
  have hShift : ∀ z ∈ S, ∀ s : ℝ, z+(s : ℂ) • axialUnit ∈ S :=
    periodicSymbolNeighborhood_axialShift _ _
  have hV : AnalyticOnNhd ℂ v S := analyticOnNhd_principalReferenceRoot hQ
    (fun z hz => (by positivity : 0 < A₀/2).trans_le (hB z hz).1)
  have hM : DifferentiableOn ℂ M S :=
    differentiableOn_jointAxialMean hS hShift hV.differentiableOn
  have hxS : E x ∈ S := mem_thickening_iff.mpr
    ⟨E x, ⟨⟨0,mem_univ _,Complex.ofReal_zero⟩,mem_singleton (e x)⟩, by simpa using hδ⟩
  have hE₁ : Differentiable ℝ e := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · exact Complex.ofRealCLM.differentiable.comp differentiable_fst
    · exact Complex.ofRealCLM.differentiable.comp differentiable_snd
  have hZero : Differentiable ℝ (fun _ : ℝ × ℝ => (0 : ℂ)) := differentiable_const _
  have hE : Differentiable ℝ E := hZero.prodMk hE₁
  have hD := ((hM.differentiableAt (hS.mem_nhds hxS)).restrictScalars ℝ).comp x (hE x)
  have hRe : DifferentiableAt ℝ (fun y => (M (E y)).re) x :=
    (Complex.reCLM.differentiableAt (x := M (E x))).comp x hD
  have hEq : (fun y => (M (E y)).re) = averagedTransverseNorm a b c := by
    funext y
    have he := jointAxialMean_layeredReference_eq_averagedTransverseNorm
      G hGP a b c h00 h01 h10 h11
      (fun t z => (mul_nonneg hA.le (sq_nonneg _)).trans (hLower t z)) y 0
    have hy : M (E y) = (averagedTransverseNorm a b c y : ℂ) := by
      simpa only [E,e,Complex.ofReal_zero] using he
    rw [hy,Complex.ofReal_re]
  rwa [hEq] at hRe

/-- The exact opposite pair for the literal layered matrix, without
a separate differentiability assumption on the averaged real norm. -/
theorem exists_literalLayeredOppositeTangencies
    (G : ℂ → Fin 2 → Fin 2 → ℂ) (hGP : Function.Periodic G 1)
    {ε A B D : ℝ} (hε : 0 < ε) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε))
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h00 : ∀ t : ℝ, G (t : ℂ) 0 0 = (a t : ℂ))
    (h01 : ∀ t : ℝ, G (t : ℂ) 0 1 = (b t : ℂ))
    (h10 : ∀ t : ℝ, G (t : ℂ) 1 0 = (b t : ℂ))
    (h11 : ∀ t : ℝ, G (t : ℂ) 1 1 = (c t : ℂ))
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, D ≤ a t*c t-(b t)^2)
    (hElliptic : ∀ t : ℝ, ∀ x : ℝ × ℝ,
      A*‖x‖^2 ≤ transverseQuadratic (a t) (b t) (c t) x ∧
        transverseQuadratic (a t) (b t) (c t) x ≤ B*‖x‖^2)
    {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∃ p : ℝ × ℝ, p ≠ -p ∧ ∀ y : ℝ × ℝ,
      (averagedTransverseNorm a b c y = 1 ∧ opticalDirectionalDerivative a b c y u = 0) ↔
        y = p ∨ y = -p := by
  let x : ℝ × ℝ := (-u.2,u.1)
  have hCross : x.1*u.2-x.2*u.1 ≠ 0 := by
    intro he
    change -u.2*u.2-u.1*u.1 = 0 at he
    have h1 : u.1^2 = 0 := by nlinarith [sq_nonneg u.2]
    have h2 : u.2^2 = 0 := by nlinarith [sq_nonneg u.1]
    exact hu (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
  exact exists_characteristicOval_opposite_tangencies a b c ha hb hc hA hB hD
    (fun t z hz => (mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hz))).trans_le (hElliptic t z).1)
    hDet (fun t _ z => hElliptic t z)
    (fun _ hz => differentiableAt_literalAveragedTransverseNorm
      G hGP hε hA hG a b c h00 h01 h10 h11 (fun t z => (hElliptic t z).1) hz) hu hCross

end PeriodicAcoustic.Class20
