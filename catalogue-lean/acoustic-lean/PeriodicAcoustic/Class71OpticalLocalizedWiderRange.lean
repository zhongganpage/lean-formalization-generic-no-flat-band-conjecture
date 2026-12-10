import PeriodicAcoustic.Class71OpticalLocalizedProfile
import PeriodicAcoustic.Class71OpticalSeparatedDensityHarmonic
import PeriodicAcoustic.Class71OpticalSeparatedDensityVanishing
import PeriodicAcoustic.Class71OpticalSliceEnvelopeBound
import PeriodicAcoustic.Class71OpticalScaleUniform
import PeriodicAcoustic.Class71OpticalWeightedAdvantage

/-! A smooth matched physical tensor has a strictly wider weighted
range because its stationary density increases off the commutator support. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

def localizedOpticalMetric (_ : TransverseCell) (i j : Fin 2) : ℝ :=
  if i = j then 1 else 0

theorem localizedOpticalMetric_continuous (i j : Fin 2) :
    Continuous (fun y => localizedOpticalMetric y i j) := continuous_const

theorem localizedOpticalMetric_symmetric (y : TransverseCell) (i j : Fin 2) :
    localizedOpticalMetric y i j = localizedOpticalMetric y j i := by
  simp only [localizedOpticalMetric,eq_comm]

theorem localizedOpticalMetric_pos (y : TransverseCell) (z : Fin 2 → ℝ) (hz : z ≠ 0) :
    0 < ∑ i, ∑ j, localizedOpticalMetric y i j*(z i*z j) := by
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two,localizedOpticalMetric]
  norm_num
  by_cases h : z 0 = 0
  · have h₁ : z 1 ≠ 0 := by
      intro h1
      apply hz
      funext i
      fin_cases i <;> assumption
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h₁)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem localizedOpticalMetric_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ ((opticalTransverseProfile localizedOpticalMetric localizedOpticalMetric_continuous i j) ∘
      torusProjection) := contDiff_const

theorem localizedOpticalMetric_cholesky (y : TransverseCell) (i j : Fin 2) :
    opticalSliceCholesky localizedOpticalMetric localizedOpticalMetric_continuous localizedOpticalMetric_pos y i j =
      if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · change Real.sqrt (if (0:Fin 2) = 0 then 1 else 0) = _
    norm_num
  · change (if (0:Fin 2) = 1 then 1 else 0) / Real.sqrt (if (0:Fin 2) = 0 then 1 else 0) = _
    norm_num
  · rfl
  · change Real.sqrt ((if (1:Fin 2) = 1 then 1 else 0) -
      ((if (0:Fin 2) = 1 then 1 else 0) / Real.sqrt (if (0:Fin 2) = 0 then 1 else 0)) *
      ((if (0:Fin 2) = 1 then 1 else 0) / Real.sqrt (if (0:Fin 2) = 0 then 1 else 0))) = _
    norm_num

def localizedOpticalStationaryDensity (L : ℝ) : C(Cell,ℝ) :=
  ⟨fun x => 2+L*localizedOpticalOffSupport (transversePoint x), by
    change Continuous (fun x : Cell => 2+L*Real.smoothTransition (-(fourier 1 (x 1)).re))
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hc : Continuous (fun x : Cell => (fourier 1 (x 1)).re) :=
      Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply 1))
    exact continuous_const.add (continuous_const.mul (hs.continuous.comp hc.neg))⟩

theorem localizedOpticalStationaryDensity_smooth (L : ℝ) :
    ContDiff ℝ ∞ (localizedOpticalStationaryDensity L ∘ torusProjection) := by
  change ContDiff ℝ ∞ (fun p : Phase => 2+L*Real.smoothTransition (-(fourier 1 (p 1:UnitAddCircle)).re))
  simp only [localizedOptical_fourier_re_lift,Int.cast_one,mul_one]
  have hCos : ContDiff ℝ ∞ (fun p : Phase => Real.cos (2*Real.pi*p 1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ (1:Fin 3)))
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp hCos.neg))

theorem localizedOpticalStationaryDensity_stationary (L : ℝ) :
    AxiallyStationary (localizedOpticalStationaryDensity L) := by
  intro x t
  have h : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext j
    simp [transversePoint,coordinateShift]
  change 2+L*localizedOpticalOffSupport (transversePoint (x+coordinateShift 0 t)) =
    2+L*localizedOpticalOffSupport (transversePoint x)
  rw [h]

private theorem localizedOpticalStationaryDensity_ge_two (L : ℝ) (hL : 0 ≤ L) (x : Cell) :
    2 ≤ localizedOpticalStationaryDensity L x :=
  le_add_of_nonneg_right (mul_nonneg hL (localizedOpticalOffSupport_nonneg _))

def localizedOpticalC (D : HarmonicAxialOpticalSignData localizedOpticalAxialProfile) : TransverseCell → ℝ :=
  opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D 0) (opticalHorizontalDensityCoefficient D 0)
    (opticalSliceCholesky localizedOpticalMetric localizedOpticalMetric_continuous localizedOpticalMetric_pos)
    (opticalHorizontalCoefficients_summable D 0)

theorem localizedOpticalC_pos (D : HarmonicAxialOpticalSignData localizedOpticalAxialProfile) :
    0 < localizedOpticalC D 0 := by
  have h := harmonicOptical_second_harmonic_nonzero D localizedOpticalAmplitudeLift localizedOpticalDensity_formula
    0 localizedOpticalAmplitudeLift_zero 0 (Real.pi/2) (by positivity) localizedOpticalAmplitudeLift_deriv
  have h0 : (fun j : Fin 2 => (((0:TransversePhase) j):UnitAddCircle)) = 0 := by
    funext j
    simp
  rw [h0] at h
  exact opticalPointwiseSliceNorm_pos_of_second_harmonic _ _ _ _ 0 0 (localizedOpticalMetric_cholesky 0 0) h

theorem localizedOpticalC_zero_on_offSupport
    (D : HarmonicAxialOpticalSignData localizedOpticalAxialProfile)
    (y : TransverseCell) (hy : 0 < localizedOpticalOffSupport y) :
    localizedOpticalC D y = 0 := by
  choose p hp using (fun i : Fin 2 => Quotient.exists_rep (y i))
  have hp' : (fun i : Fin 2 => ((p i:ℝ):UnitAddCircle)) = y := funext hp
  have h : ∀ j, ∀ᶠ s in 𝓝 (0:ℝ), localizedOpticalAmplitudeLift (p+s • Pi.single j 1) = 0 := by
    intro j
    exact localizedOpticalAmplitudeLift_eventually_zero p (hp'.symm ▸ hy) j
  have h0 : localizedOpticalAmplitudeLift p = 0 := by
    have hM := mem_of_mem_nhds (h 0)
    simpa using hM
  rw [← hp']
  exact harmonicOptical_sliceNorm_eq_zero_of_locally_zero D localizedOpticalAmplitudeLift
    (fun t => Real.sin (4*Real.pi*t)/(4*Real.pi)) _ opticalHarmonicPrimitive_deriv
    (by simp) localizedOpticalDensity_formula p h0 h _

theorem localizedOpticalC_has_bound (D : HarmonicAxialOpticalSignData localizedOpticalAxialProfile) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y, localizedOpticalC D y ≤ C₀ := by
  let a := opticalHorizontalAxialCoefficient D 0
  let q := opticalHorizontalDensityCoefficient D 0
  let H := opticalSliceCholesky localizedOpticalMetric localizedOpticalMetric_continuous localizedOpticalMetric_pos
  let C₀ := Real.sqrt (∑ i : Fin 2, (∑ j : Fin 2, (1:ℝ)*(∑' k, opticalAxialSliceCommEnvelope (a j) (q j) k))^2)
  refine ⟨C₀,Real.sqrt_nonneg _,fun y => ?_⟩
  exact opticalPointwiseSliceNorm_le_envelopes a q H (opticalHorizontalCoefficients_summable D 0)
    (fun _ _ => 1) y (fun i j => by
      dsimp only [H]
      rw [localizedOpticalMetric_cholesky]
      split <;> norm_num)

set_option maxHeartbeats 600000 in
theorem exists_localizedOptical_wider_physical_scale_interval :
    ∃ D : HarmonicAxialOpticalSignData localizedOpticalAxialProfile,
      ∃ L d₀ d₁ E₀ : ℝ, 0 ≤ L ∧ 0 < d₀ ∧ d₀ < d₁ ∧ 0 ≤ E₀ ∧
        (∀ x, 0 < localizedOpticalStationaryDensity L x-localizedOpticalAxialProfile x) ∧
        ∀ d ∈ Icc d₀ d₁,
          NoFlatOn (opticalPhysicalField localizedOpticalAxialProfile (localizedOpticalStationaryDensity L)
            localizedOpticalMetric 0 d 1) (Ici E₀) ∧
          ∀ Cmax Rmax : ℝ, (∀ y, localizedOpticalC D y ≤ Cmax) →
            (∀ y, localizedOpticalStationaryDensity L (axialCirclePoint 0 y) ≤ Rmax) →
            2*Real.pi < d*Cmax*Real.sqrt Rmax := by
  obtain ⟨D⟩ := exists_harmonicAxialOpticalSign localizedOpticalAxialProfile
    localizedOpticalAxialProfile_smooth localizedOpticalAxialProfile_pos
  obtain ⟨C₀,hC₀,hCb⟩ := localizedOpticalC_has_bound D
  let K := Real.sqrt 2 * C₀
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hC₀
  let d₁ := Real.pi/(K+1)
  let d₀ := d₁/2
  have hd₁ : 0 < d₁ := div_pos Real.pi_pos (by linarith)
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  have hD : d₀ < d₁ := by unfold d₀; linarith
  have hGap : d₁*K < 2*Real.pi*Real.sqrt 1 := by
    rw [Real.sqrt_one,mul_one]
    unfold d₁
    have hP : 0 < K+1 := by linarith
    rw [div_mul_eq_mul_div,div_lt_iff₀ hP]
    nlinarith only [mul_nonneg Real.pi_pos.le hK,Real.pi_pos]
  let q := localizedOpticalOffSupport
  let C := localizedOpticalC D
  have hSupp (y : TransverseCell) (hy : C y ≠ 0) : q y = 0 :=
    le_antisymm (le_of_not_gt (fun hp => hy (localizedOpticalC_zero_on_offSupport D y hp)))
      (localizedOpticalOffSupport_nonneg y)
  obtain ⟨L,hL,_,hCost,hBad⟩ := exists_opticalUnweightedCost_ge_of_off_support
    (fun _ => 1) (fun _ => 2) C q (fun _ => by norm_num) localizedOpticalOffSupport_nonneg hSupp
    (fun _ => ((1/2:ℝ):UnitAddCircle)) 0 localizedOpticalOffSupport_positive_at_half
    (localizedOpticalC_pos D) d₀ (2*Real.pi+1) hd₀ (by positivity)
  let ρ := localizedOpticalStationaryDensity L
  have hρ (x : Cell) : 0 < ρ x := (by norm_num : 0 < (2:ℝ)).trans_le
    (localizedOpticalStationaryDensity_ge_two L hL x)
  have hR (y : TransverseCell) : ρ (axialCirclePoint 0 y) = 2+L*q y := by
    change 2+L*q (transversePoint (axialCirclePoint 0 y)) = _
    rw [show transversePoint (axialCirclePoint 0 y) = y from rfl]
  have hDensity (x : Cell) : 0 < ρ x-1*localizedOpticalAxialProfile x := by
    rw [one_mul,sub_pos]
    exact (localizedOpticalAxialProfile_lt_two x).trans_le (localizedOpticalStationaryDensity_ge_two L hL x)
  have hPoint (y : TransverseCell) :
      (C y)^2 * ρ (axialCirclePoint 0 y) /
        (opticalHarmonicTorusProfile localizedOpticalAxialProfile localizedOpticalAxialProfile_smooth
          localizedOpticalAxialProfile_pos (axialCirclePoint 0 y))^2 ≤ K^2 := by
    change (C y)^2*ρ (axialCirclePoint 0 y)/(opticalHarmonicTorusValue localizedOpticalAxialProfile
      (axialCirclePoint 0 y))^2 ≤ K^2
    rw [localizedOpticalHarmonicMean_eq_one,hR]
    refine (hCost y).trans_le ?_
    have h := pow_le_pow_left₀ (show 0 ≤ C y from norm_nonneg _) (hCb y) 2
    simp only [one_pow,div_one,K,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  obtain ⟨E₀,hE₀,hExcluded⟩ := exists_optical_physical_uniform_highEnergy_of_strict_margin
    localizedOpticalAxialProfile ρ localizedOpticalAxialProfile_smooth localizedOpticalAxialProfile_pos
    (localizedOpticalStationaryDensity_smooth L) hρ (localizedOpticalStationaryDensity_stationary L)
    localizedOpticalMetric localizedOpticalMetric_continuous localizedOpticalMetric_symmetric
    localizedOpticalMetric_pos localizedOpticalMetric_smooth 0 d₁ 1 K (by norm_num) hK hDensity D hGap hPoint
  refine ⟨D,L,d₀,d₁,E₀,hL,hd₀,hD,hE₀,fun x => by simpa only [one_mul] using hDensity x,?_⟩
  intro d hd
  refine ⟨hExcluded d (hd₀.trans_le hd.1) hd.2,?_⟩
  intro Cmax Rmax hC hRmax
  have hBad' := hBad Cmax Rmax hC (fun y => (hR y) ▸ hRmax y)
  have hCmax : 0 ≤ Cmax := (localizedOpticalC_pos D).le.trans (hC 0)
  calc
    2*Real.pi < 2*Real.pi+1 := lt_add_of_pos_right _ (by norm_num)
    _ ≤ d₀*Cmax*Real.sqrt Rmax := hBad'
    _ ≤ d*Cmax*Real.sqrt Rmax :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.1 hCmax) (Real.sqrt_nonneg _)

end PeriodicAcoustic.Class71
