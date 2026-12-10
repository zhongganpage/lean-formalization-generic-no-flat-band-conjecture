import PeriodicAcoustic.Class66MatchedHighEnergy
import PeriodicAcoustic.Class66LiteralGaugeBudget
import PeriodicAcoustic.Class66NormalizedGauge
import PeriodicAcoustic.Class66MaterialTolerance
import PeriodicAcoustic.Class66GraphOmission

/-! Uniform physical high-energy exclusion for the literal matched
family. The two smallness conditions accommodate new Fourier modes. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class39 Class43 Class60

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1800000 in
/-- The threshold is common to the family. Ordinary coefficient, first
and second derivative caps control the physical gauge; axial derivatives
through order four control the signed material error. -/
theorem exists_literal_matchedField_isUnit_highEnergy
    (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hPos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ c c₀ δ M D F : ℝ) (hθ₀ : 0 < θ₀) (hc : 0 < c) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hF : 0 ≤ F) (hCM : ∀ i j, |C i j| ≤ M)
    (href : SmoothPeriodicScalar (fun x => (A.field x 0 0 : ℂ)))
    (hMat : ∀ x, c ≤ A.field x 0 0) (hFloor : ∀ n : ℤ, c₀ ≤ |axialMomentum a n|)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (G : Finset Index) (u : Index → ℂ),
        δ*(∑ n ∈ G, ‖u n‖^2) ≤ stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ G u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (G : Finset Index) (u : Index → ℂ),
        δ*(∑ n ∈ G, ‖u n‖^2) ≤ stationarySignedFiniteForm A a θ₀ G u) :
    ∃ d₀ > 0, ∃ γ₀ > 0, ∃ e₀ > 0,
      ∀ (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (γ : ℝ),
        γ ∈ Icc 0 γ₀ → (∀ x, 0 < α x) → (∀ x, |α x| ≤ M) →
        (∀ i x, |realCoordinateDeriv i α x| ≤ D) →
        (∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j α) x| ≤ D) →
        AxialDerivativesBounded 4 F α →
        AxialDerivativesBounded 4 d₀ (α-(fun x => A.field x 0 0)) →
        ∀ ell > 0, RealElliptic (matchedField α C γ) ell →
        ∀ e ≥ e₀, ∀ β : Fin 2 → ℝ,
          IsUnit (complexFormPencil (matchedField α C γ)
            (matchedField_bounded α (Complex.reCLM.continuous.comp hs.continuous) C γ)
            (Class56.physicalScale*e)
            (complexLinkedPhase (fun j => 2*Real.pi*β j) 0
              (((2*Real.pi : ℝ) : ℂ)*((a : ℂ)+Complex.I*(matchedHeight θ₀ γ e : ℂ))))) := by
  let W₀ := matchedGaugeUniformCap M D
  have hW₀ : 0 ≤ W₀ := matchedGaugeUniformCap_nonneg hM hD
  obtain ⟨ε,hε,γs,hγs,e₀,he₀,hHigh⟩ :=
    exists_uniform_matchedStationaryGraphPencil_injective A C hC hPos a θ₀ c c₀ δ M D W₀
      hθ₀ hc hc₀ hδ hMat hFloor hline hzero
  obtain ⟨d₀,hd₀,γm,hγm,hMaterial⟩ :=
    exists_matchedCoefficient_fullSignedError_tolerance a c₀ θ₀ F ε hc₀ hθ₀ hF hε hFloor
  let q := Class56.physicalScale
  have hq : 0 < q := by unfold q Class56.physicalScale; positivity
  let γw := θ₀*c₀*q*ε/(1+W₀)
  have hγw : 0 < γw := by dsimp only [γw]; positivity
  let γ₀ := min γs (min γm γw)
  have hγ₀ : 0 < γ₀ := lt_min hγs (lt_min hγm.1 hγw)
  refine ⟨d₀,hd₀,γ₀,hγ₀,e₀,he₀,?_⟩
  intro α hs γ hγ hα hSize hGrad hHess hDerivs hDiff ell hEllPos hEll e he β
  have hγs' : γ ∈ Icc 0 γs := ⟨hγ.1,hγ.2.trans (min_le_left _ _)⟩
  have hγm' : γ ∈ Icc 0 γm := ⟨hγ.1,hγ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hγw' : γ ≤ γw := hγ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ1 : γ ≤ 1 := hγm'.2.trans hγm.2
  have he' : 0 ≤ e := he₀.le.trans he
  let θ := matchedHeight θ₀ γ e
  have hθ : θ₀ ≤ θ := matchedHeight_ge hθ₀.le hγ.1 he'
  let b := fun x => matchedAxialCoefficient (α x) γ
  let hb := matchedAxialCoefficient_smooth α γ hα hγ.1 hs
  let hbc : Continuous b := Complex.reCLM.continuous.comp hb.continuous
  let Q := stationaryField b (fun _ => C) 0
  let hQ := continuous_boundedField (stationaryField_continuous b (fun _ => C) 0 hbc
    (fun _ _ => continuous_const))
  let hZero : BoundedField (stationaryField 0 (fun _ => C) 0) :=
    continuous_boundedField (stationaryField_continuous 0 (fun _ => C) 0 continuous_const
      (fun _ _ => continuous_const))
  obtain ⟨W,J,hJ,hEq,hSym⟩ := exists_literal_normalized_matchedPencil_congruence
    α C γ hα hγ.1 hC hs β a θ₀ e he'
  obtain ⟨hMb,hDb⟩ := matchedLiteral_profile_opNorm_bounds
    α γ M D hα hγ.1 hs hM hD hSize hGrad
  have hW : ‖W‖ ≤ γ*W₀ := by
    apply opNorm_le_of_ae_gauge_symbol W _ (mul_nonneg hγ.1 hW₀) _ hSym
    exact norm_literal_matchedGaugePotential_le α C γ M D hα hγ.1 hγ1 hs hM hD hCM
      hSize hGrad hHess
  have hWScale : γ*W₀ ≤ W₀ := by
    have h := mul_le_mul_of_nonneg_right hγ1 hW₀
    simpa only [one_mul] using h
  have hW' : ‖W‖ ≤ W₀ := hW.trans hWScale
  have hPot : ‖W‖/(θ₀*c₀) ≤ q*ε := by
    apply (div_le_iff₀ (mul_pos hθ₀ hc₀)).mpr
    have hγCap := (le_div_iff₀ (show 0 < 1+W₀ from by positivity)).mp hγw'
    change γ*(1+W₀) ≤ θ₀*c₀*q*ε at hγCap
    nlinarith only [hW,hγCap,hγ.1]
  obtain ⟨hDiffC,hError⟩ := hMaterial α (fun x => A.field x 0 0) γ hγm'
    (fun x => (hα x).le) hs href hDerivs hDiff
  have hInj := hHigh b hbc hb hDiffC hQ hZero W hMb hDb hW' hPot γ hγs' e he β
    (hError θ hθ)
  exact isUnit_complexFormPencil_of_graph_congruence _ _ ell hEllPos hEll _ _ J _ hJ hInj hEq

end PeriodicAcoustic.Class66
