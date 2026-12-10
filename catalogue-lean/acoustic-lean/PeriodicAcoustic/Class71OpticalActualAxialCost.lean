import PeriodicAcoustic.Class71OpticalTorusSign
import PeriodicAcoustic.Class71OpticalAxialQuadraticPullback
import PeriodicAcoustic.Class71OpticalAxialQuadraticBudget
import PeriodicAcoustic.Class71OpticalLowerCosts
import PeriodicAcoustic.Class71OpticalFactors

/-! A smooth positive axial coefficient has a bounded real quadratic
cost for its own harmonic optical sign. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class66

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 900000 in
theorem HarmonicAxialOpticalSignData.exists_axialQuadraticCost
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ u : formGraph 0,
      |(inner ℂ (opticalAxialMomentum (opticalConjugatedSignGraph D.UG u))
        (realProfileMul b (opticalAxialMomentum u))).im| ≤
      Ca*opticalWeightedMass (opticalHarmonicTorusProfile b hb hbpos) (formGraphValue 0 u) := by
  let V := formGraphValue 0
  let bbar := opticalHarmonicTorusProfile b hb hbpos
  have hbar (x : Cell) : 0 < bbar x := opticalHarmonicTorus_pos b hb hbpos x
  have hbarS : AxiallyStationary bbar := opticalHarmonicTorus_stationary b
  let J := stationaryOpticalWeight bbar b hbpos
  have hJ (x : Cell) : 0 < J x := stationaryOpticalWeight_pos bbar b hbar hbpos x
  have hJs : ContDiff ℝ ∞ (J ∘ torusProjection) :=
    stationaryOpticalWeight_contDiff bbar b (opticalHarmonicTorus_contDiff b hb hbpos) hb hbpos
  let gp := realProfileDerivative D.g D.hg 0
  have hGps : ContDiff ℝ ∞ (gp ∘ torusProjection) := realProfileDerivative_smooth D.g D.hg 0
  let a := D.transportedProfile (b*J*J)
  let l := D.transportedProfile (b*D.g*gp)
  let n := D.transportedProfile ((b*gp*gp)*opticalInvProfile J (fun x => (hJ x).ne'))
  have hAs : ContDiff ℝ ∞ (a ∘ torusProjection) :=
    D.transportedProfile_contDiff _ ((hb.mul hJs).mul hJs)
  have hLs : ContDiff ℝ ∞ (l ∘ torusProjection) :=
    D.transportedProfile_contDiff _ ((hb.mul D.hg).mul hGps)
  have hA (x : Cell) : J x*a (displacementMap D.forward x) = b x*(D.g x*J x)^2 := by
    rw [D.transportedProfile_at_forward]
    change J x*(b x*J x*J x) = _
    have h := D.hgSq x
    change D.g x^2 = J x at h
    rw [mul_pow,h]
    ring
  have hL (x : Cell) : J x*l (displacementMap D.forward x) = b x*(D.g x*J x)*gp x := by
    rw [D.transportedProfile_at_forward]
    change J x*(b x*D.g x*gp x) = _
    ring
  have hN (x : Cell) : J x*n (displacementMap D.forward x) = b x*(gp x)^2 := by
    rw [D.transportedProfile_at_forward]
    change J x*(b x*gp x*gp x*(J x)⁻¹) = _
    rw [show J x*(b x*gp x*gp x*(J x)⁻¹) = J x*(J x)⁻¹*(b x*(gp x)^2) by ring,
      mul_inv_cancel₀ (hJ x).ne',one_mul]
  obtain ⟨Cq,hCq,hQuad⟩ := exists_opticalAxialQuadratic_fourierSign_im_bound_smooth a
    (realComplexProfile_smooth a hAs)
  obtain ⟨Cn,hCn,hn⟩ := exists_opticalScalarSignCost bbar n hbar opticalFourierSignL2
    (fun f => (opticalFourierSignL2_norm f).le)
  obtain ⟨Cl,hCl,hl⟩ := exists_opticalScalarSignCost bbar (realProfileDerivative l hLs 0) hbar
    opticalFourierSignL2 (fun f => (opticalFourierSignL2_norm f).le)
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    bbar.continuous.continuousOn
  let m := bbar x₀
  have hm : 0 < m := hbar x₀
  let C := Cq/m
  have hC : 0 ≤ C := div_nonneg hCq hm.le
  refine ⟨C+Cn+Cl,add_nonneg (add_nonneg hC hCn) hCl,fun u => ?_⟩
  obtain ⟨v,rfl⟩ := D.UG.surjective u
  have hMass := opticalWeightedMass_halfDensity_pullback D.P J D.hInt D.hF D.g bbar bbar D.hg
    D.hgSq (fun x => (D.stationary_value bbar hbarS x).symm) v
  let z := matchedAxialGraphSign (1/2) v
  have hPull := opticalAxialQuadraticPairing_halfDensity_pullback D.P J D.hColumn D.hInt D.hF D.g b
    a l n D.hg hLs hA hL hN z v
  change |(opticalAxialQuadraticPairing b (opticalConjugatedSignGraph D.UG (D.UG v)) (D.UG v)).im| ≤ _
  rw [opticalConjugatedSignGraph_apply_equiv,D.hUG,D.hUG,hPull,hMass]
  let M := opticalWeightedMass bbar (V v)
  have hF := opticalWeightedMass_floor bbar m (fun x => hmin (mem_univ x)) (V v)
  have hMq : Cq*‖V v‖^2 ≤ C*M := by
    have h := mul_le_mul_of_nonneg_left hF hC
    change C*(m*‖V v‖^2) ≤ C*M at h
    rw [← mul_assoc] at h
    dsimp only [C] at h
    rwa [div_mul_cancel₀ _ hm.ne'] at h
  have hN' : |(inner ℂ (V z) (realProfileMul n (V v))).im| ≤ Cn*M := by
    change |(inner ℂ (formGraphValue 0 (matchedAxialGraphSign (1/2) v))
      (realProfileMul n (formGraphValue 0 v))).im| ≤ Cn*M
    rw [opticalFourierSign_matches_value]
    exact hn (V v)
  have hL' : |(inner ℂ (V z) (realProfileMul (realProfileDerivative l hLs 0) (V v))).im| ≤ Cl*M := by
    change |(inner ℂ (formGraphValue 0 (matchedAxialGraphSign (1/2) v))
      (realProfileMul (realProfileDerivative l hLs 0) (formGraphValue 0 v))).im| ≤ Cl*M
    rw [opticalFourierSign_matches_value]
    exact hl (V v)
  simp only [Complex.sub_im,Complex.add_im]
  calc
    _ ≤ |(opticalAxialQuadraticPairing a z v).im| +
      |(inner ℂ (V z) (realProfileMul n (V v))).im| +
      |(inner ℂ (V z) (realProfileMul (realProfileDerivative l hLs 0) (V v))).im| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C*M+Cn*M+Cl*M := add_le_add (add_le_add ((hQuad v).trans hMq) hN') hL'
    _ = _ := by change C*M+Cn*M+Cl*M = (C+Cn+Cl)*M; ring

end PeriodicAcoustic.Class71

