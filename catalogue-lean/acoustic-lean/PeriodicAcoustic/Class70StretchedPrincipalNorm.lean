import PeriodicAcoustic.Class70StretchedPrincipalReal
import PeriodicAcoustic.Class70PhysicalScalarFourier

/-! The actual normalized principal perturbation from the weak transverse
construction is of order d in the anisotropic Fourier norm. -/

noncomputable section

open UnitAddTorus Set Matrix

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

theorem exists_normalizedLayeredCorrection_anisotropic_bound
    (α : (Fin 3 → ℂ) → ℂ) (J : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (αreal : Cell → ℝ) (areal : UnitAddCircle → ℝ)
    (vreal : UnitAddCircle → Fin 2 → ℝ) (ψreal : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ)
    (P T m : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (hm : 0 < m)
    (u w ρ : Fin 3 → ℝ) (h₀ : u 0 ≤ w 0) (hWidth : ∀ j : Fin 2, u j.succ < w j.succ)
    (hψ : ∀ j, AnalyticOnNhd ℂ (ψ j) {t | |t.im| < u 0})
    (hψB : ∀ j t, |t.im| < u 0 → ‖ψ j t‖ ≤ P)
    (hψP : ∀ j t, |t.im| < u 0 → ∀ n : ℤ, ψ j (t+(n : ℂ)) = ψ j t)
    (hψR : ∀ j (t : ℝ), ψ j t = (ψreal j t : ℂ))
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hRe : ∀ z ∈ coordinateStrip w, m ≤ (α z).re)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hJ : ∀ i j, AnalyticOnNhd ℂ (fun z => J z i j) (coordinateStrip w))
    (hJB : ∀ z ∈ coordinateStrip w, ∀ i j, ‖J z i j‖ ≤ T)
    (hJP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → J (z+(fun i => (n i : ℂ))) = J z)
    (hJR : ∀ x : Phase, ∀ i j, J (complexPhasePoint x) i j =
      (layeredShearMatrix (fun k => c k-vreal (torusProjection x 0) k/areal (torusProjection x 0)) i j : ℂ))
    (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ i, 0 ≤ ρ i) (hρu : ∀ i, ρ i < u i)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ d₀ > 0, ∃ K ≥ 0, ∀ d ∈ Icc 0 d₀, ∀ ν ε a : ℝ, 0 ≤ ν → 0 ≤ ε → ν+ε ≤ a*d →
      ∀ (Rreal : Field) (R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ),
        (∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip w)) →
        (∀ z ∈ coordinateStrip w, ∀ i j, ‖R z i j‖ ≤ ε) →
        (∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → R (z+(fun i => (n i : ℂ))) = R z) →
        (∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ)) →
        ∀ i j, let V (x : Cell) := (normalizedLayeredCorrection αreal areal vreal ψreal c d ν Rreal x i j : ℂ)
          Continuous V ∧ Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff V n‖) ∧
            anisotropicAnalyticNorm η₀ η (mFourierCoeff V) ≤ K*a*d := by
  obtain ⟨d₀,hd₀,hMap⟩ := exists_small_inverseStretchedShear_strip ψ P hP u w h₀ hWidth hψB
  obtain ⟨L,hL,hFourier⟩ := exists_physicalScalar_anisotropicNorm_bound u ρ η₀ η δ hδ hρ hρu hη₀ hη
  refine ⟨d₀,hd₀,(9*T^2/m)*L,by positivity,fun d hd ν ε a hν hε hSmall Rreal R hR hRB hRP hRR i j => ?_⟩
  let S (z : Fin 3 → ℂ) := normalizedStretchedPerturbation α J R ψ d ν z i j
  let V (x : Cell) := (normalizedLayeredCorrection αreal areal vreal ψreal c d ν Rreal x i j : ℂ)
  let M := (9*T^2/m)*(ν+ε)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hS : AnalyticOnNhd ℂ S (coordinateStrip u) :=
    analyticOnNhd_normalizedStretchedPerturbation_entry α J R ψ d ν u w (hMap d hd) hψ hα
      (fun z hz => hm.trans_le (hRe z hz)) hν hJ hR i j
  have hSP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip u) :
      S (z+(fun k => (n k : ℂ))) = S z :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j)
      (normalizedStretchedPerturbation_lattice_add α J R ψ d ν u w hψP
        (hMap d hd) hαP hJP hRP z n hz)
  have hSR (x : Phase) : S (complexPhasePoint x) = V (torusProjection x) :=
    normalizedStretchedPerturbation_agrees_real α J R ψ αreal areal vreal ψreal c d ν Rreal
      hψR hαR hJR hRR x i j
  have hBound (z : Fin 3 → ℂ) (hz : ∀ i, |(z i).im| ≤ ρ i) : ‖S z‖ ≤ M := by
    have hu : z ∈ coordinateStrip u := fun i => (hz i).trans_lt (hρu i)
    have hw := hMap d hd hu
    exact norm_normalizedStretchedPerturbation_entry_le α J R ψ d ν ε T m z hν hε hT hm
      (hRe _ hw) (hJB _ hw) (hRB _ hw) i j
  obtain ⟨hV,hSum,hWeighted⟩ := hFourier S V M hM hS hSP hSR hBound
  refine ⟨hV,hSum,hWeighted.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by positivity)) hL).trans_eq
    (by ring)

end PeriodicAcoustic.Class70
