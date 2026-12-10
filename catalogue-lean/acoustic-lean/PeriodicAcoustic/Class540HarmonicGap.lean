import PeriodicAcoustic.Class540PeriodicLower

/-! The pointwise parallel resistance, integrated before taking the Rayleigh
quotient, gives a stronger lower bound for the odd part of the periodic
Class 540 comparison. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic

theorem intervalResistance_add {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) (l s r : ℝ) :
    intervalResistance a l s + intervalResistance a s r = intervalResistance a l r := by
  have hi : Continuous (fun t => (a t)⁻¹) := ha.inv₀ fun t => (hpos t).ne'
  exact intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable l s)
    (hi.intervalIntegrable s r)

theorem intervalResistance_left_continuous {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) (l : ℝ) : Continuous (intervalResistance a l) := by
  have hi : Continuous (fun t => (a t)⁻¹) := ha.inv₀ fun t => (hpos t).ne'
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable l t)
    hi.stronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).continuousAt

theorem intervalResistance_right_continuous {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) (r : ℝ) :
    Continuous (fun t => intervalResistance a t r) := by
  have he (t : ℝ) :
      intervalResistance a t r = intervalResistance a r r - intervalResistance a r t :=
    eq_sub_of_add_eq' (intervalResistance_add ha hpos r t r)
  rw [show (fun t => intervalResistance a t r) =
    (fun t => intervalResistance a r r - intervalResistance a r t) from funext he]
  exact continuous_const.sub (intervalResistance_left_continuous ha hpos r)

theorem intervalResistance_pos {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) {l r : ℝ} (hlr : l < r) :
    0 < intervalResistance a l r := by
  have hi : Continuous (fun t => (a t)⁻¹) := ha.inv₀ fun t => (hpos t).ne'
  exact intervalIntegral.intervalIntegral_pos_of_pos (hi.intervalIntegrable l r)
    (fun t => inv_pos.mpr (hpos t)) hlr

/-- Parallel resistance of the two paths from `t` to the ends of one interval. -/
def intervalHarmonicDensity (a : ℝ → ℝ) (l r t : ℝ) : ℝ :=
  intervalResistance a l t * intervalResistance a t r / intervalResistance a l r

/-- Integral of the parallel resistance over the interval. -/
def intervalHarmonicResistance (a : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ t in l..r, intervalHarmonicDensity a l r t

theorem intervalHarmonicDensity_continuous {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) (l r : ℝ) :
    Continuous (intervalHarmonicDensity a l r) :=
  ((intervalResistance_left_continuous ha hpos l).mul
    (intervalResistance_right_continuous ha hpos r)).div_const _

theorem intervalHarmonicDensity_eq_parallel {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) (l r t : ℝ) :
    intervalHarmonicDensity a l r t = intervalResistance a l t * intervalResistance a t r /
      (intervalResistance a l t + intervalResistance a t r) := by
  rw [intervalResistance_add ha hpos]
  rfl

theorem intervalHarmonicDensity_nonneg {a : ℝ → ℝ} (hpos : ∀ t, 0 ≤ a t)
    {l r t : ℝ} (hlt : l ≤ t) (htr : t ≤ r) :
    0 ≤ intervalHarmonicDensity a l r t :=
  div_nonneg (mul_nonneg (intervalResistance_nonneg hpos hlt)
    (intervalResistance_nonneg hpos htr)) (intervalResistance_nonneg hpos (hlt.trans htr))

theorem intervalHarmonicResistance_pos {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) {l r : ℝ} (hlr : l < r) :
    0 < intervalHarmonicResistance a l r := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalHarmonicDensity_continuous ha hpos l r).intervalIntegrable l r) _ hlr
  intro t ht
  exact div_pos (mul_pos (intervalResistance_pos ha hpos ht.1)
    (intervalResistance_pos ha hpos ht.2)) (intervalResistance_pos ha hpos hlr)

theorem intervalHarmonicDensity_deficit {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) {l r : ℝ} (hlr : l < r) (t : ℝ) :
    intervalHarmonicDensity a l r t = intervalResistance a l r / 4 -
      (intervalResistance a l t - intervalResistance a t r)^2 / (4 * intervalResistance a l r) := by
  dsimp [intervalHarmonicDensity]
  have hsum := intervalResistance_add ha hpos l t r
  have hn := (intervalResistance_pos ha hpos hlr).ne'
  field_simp
  rw [← hsum]
  ring

theorem intervalHarmonicDensity_le_quarter {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) {l r : ℝ} (hlr : l < r) (t : ℝ) :
    intervalHarmonicDensity a l r t ≤ intervalResistance a l r / 4 := by
  rw [intervalHarmonicDensity_deficit ha hpos hlr]
  have hR := intervalResistance_pos ha hpos hlr
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

/-- Integrating the exact parallel resistance strictly improves the uniform
quarter-resistance estimate on any interval of positive length. -/
theorem intervalHarmonicResistance_lt_quarter {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ t, 0 < a t) {l r : ℝ} (hlr : l < r) :
    intervalHarmonicResistance a l r < (r-l) * (intervalResistance a l r / 4) := by
  have hR := intervalResistance_pos ha hpos hlr
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hlr (intervalHarmonicDensity_continuous ha hpos l r).continuousOn
    (continuousOn_const (c := intervalResistance a l r / 4))
    (fun t _ => intervalHarmonicDensity_le_quarter ha hpos hlr t)
    (by
      refine ⟨l,⟨le_rfl,hlr.le⟩,?_⟩
      simp only [intervalHarmonicDensity, show intervalResistance a l l = 0 by
        simp [intervalResistance],zero_mul,zero_div]
      positivity)
  simpa only [intervalHarmonicResistance,intervalIntegral.integral_const,smul_eq_mul] using h

/-- The integrated pointwise Dirichlet bound with the exact parallel
resistance, valid for arbitrary endpoints. -/
theorem intervalWeighted_dirichlet_harmonic_mass (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) {l r : ℝ} (hlr : l ≤ r)
    (hFl : F l = 0) (hFr : F r = 0) :
    (∫ t in l..r, ‖F t‖^2) ≤
      intervalHarmonicResistance a l r * intervalWeightedEnergy a D l r := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  calc
    _ ≤ ∫ t in l..r, intervalHarmonicDensity a l r t * intervalWeightedEnergy a D l r :=
      intervalIntegral.integral_mono_on hlr ((hF.norm.pow 2).intervalIntegrable l r)
        (((intervalHarmonicDensity_continuous ha hpos l r).mul continuous_const).intervalIntegrable l r)
        fun t ht => (intervalWeighted_dirichlet_pointwise a F D ha hpos hD hder ht.1 ht.2 hFl hFr).1
    _ = _ := intervalIntegral.integral_mul_const _ _

theorem intervalResistance_reflect (a : ℝ → ℝ) (hreflect : ∀ t, a (1-t) = a t)
    (l r : ℝ) : intervalResistance a (1-r) (1-l) = intervalResistance a l r := by
  simpa only [hreflect,intervalResistance] using
    (intervalIntegral.integral_comp_sub_left (a := l) (b := r) (fun t => (a t)⁻¹) 1).symm

theorem intervalHarmonicResistance_reflect (a : ℝ → ℝ) (hreflect : ∀ t, a (1-t) = a t)
    (l r : ℝ) : intervalHarmonicResistance a (1-r) (1-l) =
      intervalHarmonicResistance a l r := by
  unfold intervalHarmonicResistance
  rw [← intervalIntegral.integral_comp_sub_left
    (a := l) (b := r) (intervalHarmonicDensity a (1-r) (1-l)) 1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [intervalHarmonicDensity,intervalResistance_reflect a hreflect,mul_comm]

/-- The full-period mass of a profile vanishing at the two ends and the
midpoint, with matching parallel-resistance integrals on its two halves. -/
theorem intervalWeighted_harmonic_two_halves (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t)
    (hH : intervalHarmonicResistance a (1/2) 1 = intervalHarmonicResistance a 0 (1/2))
    (hF₀ : F 0 = 0) (hFm : F (1/2) = 0) (hF₁ : F 1 = 0) :
    (∫ t in (0:ℝ)..1, ‖F t‖^2) ≤
      intervalHarmonicResistance a 0 (1/2) * intervalWeightedEnergy a D 0 1 := by
  have hm := add_le_add
    (intervalWeighted_dirichlet_harmonic_mass a F D ha hpos hD hder (by norm_num) hF₀ hFm)
    (intervalWeighted_dirichlet_harmonic_mass a F D ha hpos hD hder (by norm_num) hFm hF₁)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hMass : (∫ t in (0:ℝ)..1/2, ‖F t‖^2) + (∫ t in (1/2:ℝ)..1, ‖F t‖^2) =
      ∫ t in (0:ℝ)..1, ‖F t‖^2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hF.norm.pow 2).intervalIntegrable _ _) ((hF.norm.pow 2).intervalIntegrable _ _)
  have hEnergy : intervalWeightedEnergy a D 0 (1/2) + intervalWeightedEnergy a D (1/2) 1 =
      intervalWeightedEnergy a D 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals ((ha.mul (hD.norm.pow 2)).intervalIntegrable _ _)
      ((ha.mul (hD.norm.pow 2)).intervalIntegrable _ _)
  rwa [hMass,hH,← mul_add,hEnergy] at hm

namespace Class540

/-- Exact half-cell parallel resistance for the Class 540 lower weight. -/
def harmonicResistance (ε δ : ℝ) : ℝ :=
  intervalHarmonicResistance (lowerAxialConductivity ε δ) 0 (1/2)

/-- The odd-sector harmonic bound and the even-sector cut bound
together give a periodic lower bound. -/
def harmonicPeriodicGap (ε δ : ℝ) : ℝ :=
  min (harmonicResistance ε δ)⁻¹ (Real.pi^2/4)

theorem harmonicResistance_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < harmonicResistance ε δ :=
  intervalHarmonicResistance_pos (continuous_lowerAxialConductivity ε δ)
    (lowerAxialConductivity_pos hε hδ) (by norm_num)

theorem harmonicPeriodicGap_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < harmonicPeriodicGap ε δ :=
  lt_min (inv_pos.mpr (harmonicResistance_pos hε hδ)) (by positivity)

theorem harmonicPeriodicGap_le_cutoff (ε δ : ℝ) :
    harmonicPeriodicGap ε δ ≤ Real.pi^2/4 :=
  min_le_right _ _

theorem harmonicResistance_lt_periodicResistance_div_sixteen {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) :
    harmonicResistance ε δ < periodicResistance ε δ / 16 := by
  let a := lowerAxialConductivity ε δ
  have ha : Continuous a := continuous_lowerAxialConductivity ε δ
  have hp := lowerAxialConductivity_pos hε hδ
  have hH := intervalHarmonicResistance_lt_quarter ha hp (by norm_num : (0:ℝ) < 1/2)
  have hs := intervalResistance_add ha hp 0 (1/2) 1
  rw [← intervalResistance_half_circuits_eq a (lowerAxialConductivity_reflect ε δ)] at hs
  have hI : intervalResistance a 0 1 = periodicResistance ε δ :=
    lowerAxialConductivity_resistance hε hδ hδ₁
  change intervalHarmonicResistance a 0 (1/2) < periodicResistance ε δ / 16
  linarith only [hH,hs,hI]

theorem periodicLower_lt_harmonicOddLower {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) :
    periodicLower ε δ < (harmonicResistance ε δ)⁻¹ := by
  have hH := harmonicResistance_pos hε hδ
  have h := inv_lt_inv₀ (hH.trans (harmonicResistance_lt_periodicResistance_div_sixteen hε hδ hδ₁))
    hH |>.mpr (harmonicResistance_lt_periodicResistance_div_sixteen hε hδ hδ₁)
  simpa only [periodicLower,inv_div] using h

theorem oldPeriodicGap_le_harmonicPeriodicGap {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) :
    min (periodicLower ε δ) (Real.pi^2/4) ≤ harmonicPeriodicGap ε δ :=
  min_le_min (periodicLower_lt_harmonicOddLower hε hδ hδ₁).le le_rfl

theorem oldPeriodicGap_lt_harmonicPeriodicGap {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hcap : periodicLower ε δ < Real.pi^2/4) :
    min (periodicLower ε δ) (Real.pi^2/4) < harmonicPeriodicGap ε δ := by
  rw [min_eq_left hcap.le]
  exact lt_min (periodicLower_lt_harmonicOddLower hε hδ hδ₁) hcap

theorem lowerAxialConductivity_harmonic_odd_gap {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (F D : ℝ → ℂ) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t)
    (hF₀ : F 0 = 0) (hFm : F (1/2) = 0) (hF₁ : F 1 = 0) :
    (harmonicResistance ε δ)⁻¹ * (∫ t in (0:ℝ)..1, ‖F t‖^2) ≤
      intervalWeightedEnergy (lowerAxialConductivity ε δ) D 0 1 := by
  let a := lowerAxialConductivity ε δ
  have hH : intervalHarmonicResistance a (1/2) 1 = intervalHarmonicResistance a 0 (1/2) := by
    simpa only [sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] using
      intervalHarmonicResistance_reflect a (lowerAxialConductivity_reflect ε δ) 0 (1/2)
  have h := intervalWeighted_harmonic_two_halves a F D (continuous_lowerAxialConductivity ε δ)
    (lowerAxialConductivity_pos hε hδ) hD hder hH hF₀ hFm hF₁
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ (harmonicResistance_pos hε hδ)).mpr
  change (∫ t in (0:ℝ)..1, ‖F t‖^2) ≤
    intervalWeightedEnergy a D 0 1 * intervalHarmonicResistance a 0 (1/2)
  rw [mul_comm (intervalWeightedEnergy a D 0 1)]
  exact h

/-- Reflection combines the exact odd Dirichlet bound and the even cut
estimate for the periodic axial weight. -/
theorem harmonicAxialPeriodicLowerBound {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    AxialPeriodicLowerBound ε δ (harmonicPeriodicGap ε δ) := by
  intro F D hD hder hends hmean
  exact lowerAxialConductivity_periodic_gap_of_odd hε hδ
    (lowerAxialConductivity_harmonic_odd_gap hε hδ) F D hD hder hends hmean

/-- The exact harmonic periodic estimate for a weak-fibre vector with
mean zero, under the lower material comparison. -/
theorem periodicLower_of_material_harmonic (A : Field) (hA : BoundedField A)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (u : FormVector 0) (hu : mFourierCoeff u.val 0 = 0) :
    harmonicPeriodicGap ε δ * ‖u.val‖^2 ≤ (weakForm A u u).re :=
  periodicLower_of_material_of_axial_gap A hA hε hδ (harmonicPeriodicGap_pos hε hδ).le
    (harmonicPeriodicGap_le_cutoff ε δ) (harmonicAxialPeriodicLowerBound hε hδ) hcmp u hu

end Class540

end PeriodicAcoustic
