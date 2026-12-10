import PeriodicAcoustic.HalfTwistResistance

/-! Weighted Dirichlet bounds from the two endpoint resistances of a
compact interval. The odd periodic sector with two equally resistant
half-circuits has the factor sixteen used in Class 540. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PeriodicAcoustic

/-- The integral of the reciprocal weight along an interval. -/
def intervalResistance (a : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ t in l..r, (a t)⁻¹

/-- The weighted derivative energy along an interval. -/
def intervalWeightedEnergy (a : ℝ → ℝ) (D : ℝ → ℂ) (l r : ℝ) : ℝ :=
  ∫ t in l..r, a t * ‖D t‖^2

theorem intervalResistance_nonneg {a : ℝ → ℝ} (hpos : ∀ t, 0 ≤ a t)
    {l r : ℝ} (hlr : l ≤ r) : 0 ≤ intervalResistance a l r :=
  intervalIntegral.integral_nonneg_of_forall hlr fun t => inv_nonneg.mpr (hpos t)

theorem intervalWeightedEnergy_nonneg {a : ℝ → ℝ} (hpos : ∀ t, 0 ≤ a t)
    (D : ℝ → ℂ) {l r : ℝ} (hlr : l ≤ r) : 0 ≤ intervalWeightedEnergy a D l r :=
  intervalIntegral.integral_nonneg_of_forall hlr fun t => mul_nonneg (hpos t) (sq_nonneg _)

private theorem continuous_memLp_interval (f : ℝ → ℝ) (hf : Continuous f) (l r : ℝ) :
    MemLp f 2 (volume.restrict (Ioc l r)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hf.norm).bddAbove
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc l r))] with x hx
  exact hC ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩

/-- A weighted Cauchy–Schwarz estimate for the increment across one
interval. -/
theorem intervalWeighted_increment (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) {l r : ℝ} (hlr : l ≤ r) :
    ‖F r - F l‖^2 ≤ intervalResistance a l r * intervalWeightedEnergy a D l r := by
  let p (t : ℝ) := (Real.sqrt (a t))⁻¹
  let q (t : ℝ) := Real.sqrt (a t) * ‖D t‖
  have hp : Continuous p := (Real.continuous_sqrt.comp ha).inv₀ fun t => (Real.sqrt_pos.mpr (hpos t)).ne'
  have hq : Continuous q := (Real.continuous_sqrt.comp ha).mul hD.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := (volume : Measure ℝ).restrict (Ioc l r)) Real.HolderConjugate.two_two (f := p) (g := q)
    (Eventually.of_forall fun t => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by simpa using continuous_memLp_interval p hp l r)
    (by simpa using continuous_memLp_interval q hq l r)
  have hpq (t : ℝ) : p t * q t = ‖D t‖ := by
    dsimp [p,q]
    rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos t)).ne',one_mul]
  have hp2 (t : ℝ) : p t ^ (2 : ℝ) = (a t)⁻¹ := by
    dsimp [p]
    rw [Real.rpow_two,inv_pow,Real.sq_sqrt (hpos t).le]
  have hq2 (t : ℝ) : q t ^ (2 : ℝ) = a t*‖D t‖^2 := by
    dsimp [q]
    rw [Real.rpow_two,mul_pow,Real.sq_sqrt (hpos t).le]
  simp only [hpq,hp2,hq2,← Real.sqrt_eq_rpow,← intervalIntegral.integral_of_le hlr] at hcs
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (fun t _ => hder t) (hD.intervalIntegrable _ _)
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hlr
  rw [hFTC] at hnorm
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
    (hnorm.trans hcs)
  have hres : 0 ≤ ∫ t in l..r, (a t)⁻¹ :=
    intervalResistance_nonneg (fun t => (hpos t).le) hlr
  have henergy : 0 ≤ ∫ t in l..r, a t * ‖D t‖^2 :=
    intervalWeightedEnergy_nonneg (fun t => (hpos t).le) D hlr
  simpa only [mul_pow,Real.sq_sqrt hres,Real.sq_sqrt henergy,intervalResistance,intervalWeightedEnergy] using hs

/-- Combine the two endpoint estimates by the parallel-resistance
factor. The second conclusion replaces that factor by a quarter of the
total resistance. -/
theorem harmonicResistance_bound {L R P Q m : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hl : m ≤ L*P) (hr : m ≤ R*Q) :
    m ≤ (L*R/(L+R))*(P+Q) ∧ m ≤ ((L+R)/4)*(P+Q) := by
  by_cases hs : L+R = 0
  · have hL₀ : L = 0 := by linarith
    have hR₀ : R = 0 := by linarith
    have hm : m ≤ 0 := by simpa [hL₀] using hl
    simpa [hL₀,hR₀] using And.intro hm hm
  · have hpos : 0 < L+R := lt_of_le_of_ne (add_nonneg hL hR) (Ne.symm hs)
    have hm : m*(L+R) ≤ (L*R)*(P+Q) := by
      nlinarith only [mul_le_mul_of_nonneg_right hl hR,mul_le_mul_of_nonneg_right hr hL]
    have hfirst : m ≤ (L*R/(L+R))*(P+Q) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hpos).mpr hm
    refine ⟨hfirst,hfirst.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hP hQ))⟩
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [sq_nonneg (L-R)]

/-- If both endpoint values vanish, the pointwise squared norm is bounded
by the parallel resistance and total energy. -/
theorem intervalWeighted_dirichlet_pointwise (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) {l r t : ℝ} (hlt : l ≤ t) (htr : t ≤ r)
    (hFl : F l = 0) (hFr : F r = 0) :
    ‖F t‖^2 ≤ (intervalResistance a l t * intervalResistance a t r / intervalResistance a l r) *
      intervalWeightedEnergy a D l r ∧
    ‖F t‖^2 ≤ (intervalResistance a l r / 4)*intervalWeightedEnergy a D l r := by
  have hl := intervalWeighted_increment a F D ha hpos hD hder hlt
  have hr := intervalWeighted_increment a F D ha hpos hD hder htr
  rw [hFl,sub_zero] at hl
  rw [hFr,zero_sub,norm_neg] at hr
  have hnonneg (x : ℝ) := (hpos x).le
  have hI : intervalResistance a l t+intervalResistance a t r = intervalResistance a l r := by
    have hc := ha.inv₀ fun x => (hpos x).ne'
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have hE : intervalWeightedEnergy a D l t+intervalWeightedEnergy a D t r =
      intervalWeightedEnergy a D l r := by
    have hc := ha.mul (hD.norm.pow 2)
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have h := harmonicResistance_bound (intervalResistance_nonneg hnonneg hlt)
    (intervalResistance_nonneg hnonneg htr) (intervalWeightedEnergy_nonneg hnonneg D hlt)
    (intervalWeightedEnergy_nonneg hnonneg D htr) hl hr
  rwa [hI,hE] at h

/-- Integrated Dirichlet norm estimate on an arbitrary compact interval. -/
theorem intervalWeighted_dirichlet_mass (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) {l r : ℝ} (hlr : l ≤ r)
    (hFl : F l = 0) (hFr : F r = 0) :
    (∫ t in l..r, ‖F t‖^2) ≤
      (r-l)*(intervalResistance a l r / 4)*intervalWeightedEnergy a D l r := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  calc
    _ ≤ ∫ _t in l..r, (intervalResistance a l r / 4)*intervalWeightedEnergy a D l r :=
      intervalIntegral.integral_mono_on hlr ((hF.norm.pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht =>
          (intervalWeighted_dirichlet_pointwise a F D ha hpos hD hder ht.1 ht.2 hFl hFr).2
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_assoc]

/-- Two Dirichlet half-circuits with the same resistance have the
full-circuit mass estimate with constant sixteen. -/
theorem intervalWeighted_two_half_circuits (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t)
    (hr : intervalResistance a 0 (1/2) = intervalResistance a (1/2) 1)
    (h₀ : F 0 = 0) (hmid : F (1/2) = 0) (h₁ : F 1 = 0) :
    16*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤ intervalResistance a 0 1 * intervalWeightedEnergy a D 0 1 := by
  have hL := intervalWeighted_dirichlet_mass a F D ha hpos hD hder (by norm_num : (0:ℝ) ≤ 1/2) h₀ hmid
  have hR := intervalWeighted_dirichlet_mass a F D ha hpos hD hder (by norm_num : (1/2:ℝ) ≤ 1) hmid h₁
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hmass : (∫ t in (0:ℝ)..1/2, ‖F t‖^2) + (∫ t in (1/2:ℝ)..1, ‖F t‖^2) =
      ∫ t in (0:ℝ)..1, ‖F t‖^2 :=
    intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
    (a := (0:ℝ)) (b := 1/2) (c := 1)
    ((hF.norm.pow 2).intervalIntegrable _ _) ((hF.norm.pow 2).intervalIntegrable _ _)
  have hww := ha.inv₀ fun t => (hpos t).ne'
  have hrr : intervalResistance a 0 (1/2)+intervalResistance a (1/2) 1 = intervalResistance a 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals (hww.intervalIntegrable _ _) (hww.intervalIntegrable _ _)
  have hE : intervalWeightedEnergy a D 0 (1/2)+intervalWeightedEnergy a D (1/2) 1 =
      intervalWeightedEnergy a D 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals ((ha.mul (hD.norm.pow 2)).intervalIntegrable _ _)
      ((ha.mul (hD.norm.pow 2)).intervalIntegrable _ _)
  have hsum := add_le_add hL hR
  rw [hmass,← hr] at hsum
  rw [← hrr,← hE,← hr]
  nlinarith only [hsum]

/-- Reflection symmetry makes the two half-circuit resistances equal. -/
theorem intervalResistance_half_circuits_eq (a : ℝ → ℝ) (hreflect : ∀ t, a (1-t) = a t) :
    intervalResistance a 0 (1/2) = intervalResistance a (1/2) 1 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1/2)
    (fun t => (a t)⁻¹) 1
  simpa only [hreflect,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num,intervalResistance] using h

/-- Odd unit-periodic smooth profiles obey the full weighted Dirichlet
mass estimate when their positive weight is reflection symmetric. -/
theorem intervalWeighted_odd_periodic (a : ℝ → ℝ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (hreflect : ∀ t, a (1-t) = a t)
    (hD : Continuous D) (hder : ∀ t, HasDerivAt F (D t) t)
    (hper : Function.Periodic F 1) (hodd : Function.Odd F) :
    16*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤ intervalResistance a 0 1 * intervalWeightedEnergy a D 0 1 := by
  have hzero (z : ℂ) (h : z = -z) : z = 0 := by linear_combination (1/2 : ℂ)*h
  have h₀ : F 0 = 0 := hzero _ (by simpa only [neg_zero] using hodd 0)
  have hmid : F (1/2) = 0 := hzero _ (by
    have h := hper (-(1/2))
    rw [show -(1/2 : ℝ)+1=1/2 by norm_num,hodd] at h
    exact h)
  have h₁ : F 1 = 0 := by simpa only [zero_add,h₀] using hper 0
  exact intervalWeighted_two_half_circuits a F D ha hpos hD hder
    (intervalResistance_half_circuits_eq a hreflect) h₀ hmid h₁

end PeriodicAcoustic
