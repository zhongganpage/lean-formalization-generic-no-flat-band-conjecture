import PeriodicAcoustic.Class71OpticalAxialSupply
import PeriodicAcoustic.Class71OpticalAxialPullback

/-! The harmonic-coordinate half-density preserves the stationary
mass, so the Fourier sign gives the axial supply in physical variables. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class66

attribute [local instance] circleHaarMeasureSpace

theorem opticalWeightedMass_halfDensity_pullback
    {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ)
    (hInt : ∀ f : Cell → ℂ, (∫ x, f x) = ∫ x, (J x : ℂ)*f (F x))
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (g b b' : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (hgJ : ∀ x, (g x)^2 = J x) (hbf : ∀ x, b x = b' (F x))
    (u : formGraph 0) :
    opticalWeightedMass b (formGraphValue 0 (opticalHalfDensityPullback P g hg u)) =
      opticalWeightedMass b' (formGraphValue 0 u) := by
  apply Complex.ofReal_injective
  rw [← inner_realProfileMul_self,← inner_realProfileMul_self,L2.inner_def,L2.inner_def]
  conv_rhs => rw [hInt]
  apply integral_congr_ae
  let V := formGraphValue 0
  let U := opticalHalfDensityPullback P g hg
  filter_upwards [realProfileMul_ae b (V (U u)),hF.ae (realProfileMul_ae b' (V u)),
    opticalHalfDensityPullback_value_ae P g hg u,P.phase_unit] with x hB hB' hU hZ
  change inner ℂ (V (U u) x) (realProfileMul b (V (U u)) x) =
    (J x : ℂ)*inner ℂ (V u (F x)) (realProfileMul b' (V u) (F x))
  change V (U u) x = _ at hU
  change realProfileMul b' (V u) (F x) = (b' (F x) : ℂ)*V u (F x) at hB'
  rw [hB,hB',hU,hbf]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  have hJ : (g x : ℂ)^2 = (J x : ℂ) := by exact_mod_cast hgJ x
  calc
    _ = (conj (P.phase x)*P.phase x)*(g x : ℂ)^2*(b' (F x):ℂ)*
        (V u (F x)*conj (V u (F x))) := by ring
    _ = _ := by rw [hZ,hJ]; ring

/-- Apply the axial Fourier sign in the harmonic coordinate.
The axial supply has the literal factor (2\pi) and the physical
stationary harmonic-mean mass. -/
theorem opticalAxialSupply_of_conjugateSign
    {F : Cell → Cell} {D : Field}
    (P : FibreCoordinatePullback F D opticalHalfPeriodPhase opticalHalfPeriodPhase)
    (J : Cell → ℝ) (hD : ∀ x i, D x i 0 = if i = 0 then J x else 0)
    (hInt : ∀ f : Cell → ℂ, (∫ x, f x) = ∫ x, (J x : ℂ)*f (F x))
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (g b bbar bbar' : C(Cell,ℝ)) (hg : ContDiff ℝ ∞ (g ∘ torusProjection))
    (hgJ : ∀ x, (g x)^2 = J x) (hbJ : ∀ x, b x*J x = bbar' (F x))
    (hbar : ∀ x, bbar x = bbar' (F x))
    (hbar' : AxiallyStationary bbar') (hpos : ∀ x, 0 ≤ bbar' x)
    (JG : formGraph 0 →L[ℂ] formGraph 0)
    (hU : Function.Surjective (opticalHalfDensityPullback P g hg))
    (hCov : ∀ u, JG (opticalHalfDensityPullback P g hg u) =
      opticalHalfDensityPullback P g hg (matchedAxialGraphSign (1/2) u))
    (u : formGraph 0) :
    2*Real.pi*opticalWeightedMass bbar (formGraphValue 0 u) ≤
      (opticalAxialTransportPairing b (JG u) u).re := by
  obtain ⟨v,rfl⟩ := hU u
  rw [hCov,opticalAxialTransportPairing_halfDensity_pullback P J hD hInt hF g b bbar' hg hgJ hbJ,
    opticalWeightedMass_halfDensity_pullback P J hInt hF g bbar bbar' hg hgJ hbar]
  exact opticalAxialTransportPairing_fourierSign_lower bbar' hbar' hpos v

end PeriodicAcoustic.Class71
