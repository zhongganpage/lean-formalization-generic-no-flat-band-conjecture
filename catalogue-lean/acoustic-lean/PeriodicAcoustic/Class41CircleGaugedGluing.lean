import PeriodicAcoustic.Class41CircleGaugedRestriction

/-! A locally smooth zero-trace trial on an interval extends by zero
to a physical shifted Fourier graph vector on the full circle. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Interval

namespace PeriodicAcoustic.Class41

local instance circleOnePosGluing : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Extend real interval data by zero in the marked period-one cell. -/
def circleZeroLift (a c : ℝ) (u : ℝ → ℂ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc (1 : ℝ) 0 ((Ioc a c).indicator u)

theorem circleZeroLift_memLp {a c : ℝ} {u : ℝ → ℂ} (hu : Continuous u)
    {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) :
    MemLp (circleZeroLift a c u) 2 (@AddCircle.haarAddCircle 1 circleOnePosGluing) := by
  have hv : MemLp ((Ioc a c).indicator u) 2 (volume.restrict (Ioc (0 : ℝ) (0+1))) := by
    apply MemLp.of_bound (hu.aestronglyMeasurable.indicator measurableSet_Ioc) M
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioc a c
    · simpa only [indicator_of_mem ht] using hM t
    · simpa only [indicator_of_notMem ht,norm_zero] using (norm_nonneg (u t)).trans (hM t)
  exact hv.memLp_liftIoc.haarAddCircle

theorem circleZeroLift_weighted_integral {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a ≤ c)
    (u : ℝ → ℂ) (w : AddCircle (1 : ℝ) → ℂ) :
    (∫ z, w z*circleZeroLift a c u z ∂(@AddCircle.haarAddCircle 1 circleOnePosGluing)) =
      ∫ t in a..c, w (t : AddCircle (1 : ℝ))*u t := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one,one_smul]
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0,zero_add]
  calc
    _ = ∫ t in (0 : ℝ)..1, (Ioc a c).indicator (fun t => w (t : AddCircle (1 : ℝ))*u t) t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le zero_le_one]
      apply Filter.Eventually.of_forall
      intro t ht
      have h0 : t ∈ Ioc (0 : ℝ) (0+1) := by simpa only [zero_add] using ht
      rw [circleZeroLift,AddCircle.liftIoc_coe_apply h0]
      by_cases hin : t ∈ Ioc a c <;> simp [hin]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one,integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hc),intervalIntegral.integral_of_le hac]

theorem circleZeroLift_sq_mass {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a ≤ c)
    (u : ℝ → ℂ) :
    (∫ z, ‖circleZeroLift a c u z‖^2 ∂(@AddCircle.haarAddCircle 1 circleOnePosGluing)) =
      ∫ t in a..c, ‖u t‖^2 := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one,one_smul]
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0,zero_add]
  calc
    _ = ∫ t in (0 : ℝ)..1, (Ioc a c).indicator (fun t => ‖u t‖^2) t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le zero_le_one]
      apply Filter.Eventually.of_forall
      intro t ht
      have h0 : t ∈ Ioc (0 : ℝ) (0+1) := by simpa only [zero_add] using ht
      rw [circleZeroLift,AddCircle.liftIoc_coe_apply h0]
      by_cases hin : t ∈ Ioc a c <;> simp [hin]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one,integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hc),intervalIntegral.integral_of_le hac]

/-- A locally smooth periodic trial vanishing at its one endpoint node
can be extended by zero after restoring the original real phase. -/
theorem circleFourier_zeroLift_gauged {T : ℝ} [hT : Fact (0 < T)] (a β : ℝ)
    (ha : 0 ≤ a) (hEnd : a+T ≤ 1) (U V : C(AddCircle T,ℂ))
    (hU : U (a : AddCircle T) = 0)
    (hder : ∀ t ∈ Ioo a (a+T),
      HasDerivAt (fun s : ℝ => U (s : AddCircle T)) (Complex.I*V (t : AddCircle T)) t) :
    let f := circleZeroLift a (a+T) (fun t : ℝ => circleLocalGauge (-β) t*U (t : AddCircle T))
    let g := circleZeroLift a (a+T) (fun t : ℝ => circleLocalGauge (-β) t*V (t : AddCircle T))
    MemLp f 2 (@AddCircle.haarAddCircle 1 circleOnePosGluing) ∧
    MemLp g 2 (@AddCircle.haarAddCircle 1 circleOnePosGluing) ∧
      ∀ n : ℤ, fourierCoeff g n = ((2*Real.pi*(n:ℝ)+β : ℝ) : ℂ)*fourierCoeff f n := by
  dsimp only
  let f (t : ℝ) := circleLocalGauge (-β) t*U (t : AddCircle T)
  let g (t : ℝ) := circleLocalGauge (-β) t*V (t : AddCircle T)
  have hfc : Continuous f := (circleLocalGauge_continuous (-β)).mul
    ((map_continuous U).comp (AddCircle.continuous_mk' T))
  have hgc : Continuous g := (circleLocalGauge_continuous (-β)).mul
    ((map_continuous V).comp (AddCircle.continuous_mk' T))
  have hfM (t : ℝ) : ‖f t‖ ≤ ‖U‖ := by
    simpa only [f,norm_mul,circleLocalGauge_norm,one_mul] using U.norm_coe_le_norm (t : AddCircle T)
  have hgM (t : ℝ) : ‖g t‖ ≤ ‖V‖ := by
    simpa only [g,norm_mul,circleLocalGauge_norm,one_mul] using V.norm_coe_le_norm (t : AddCircle T)
  refine ⟨circleZeroLift_memLp hfc hfM,circleZeroLift_memLp hgc hgM,fun n => ?_⟩
  have hder' (t : ℝ) (ht : t ∈ Ioo a (a+T)) :
      HasDerivAt f (Complex.I*(g t-(β:ℂ)*f t)) t := by
    have h := (circleLocalGauge_hasDerivAt (-β) t).mul (hder t ht)
    change HasDerivAt f
      ((Complex.I*((-β:ℝ):ℂ)*circleLocalGauge (-β) t)*U (t : AddCircle T)+
        circleLocalGauge (-β) t*(Complex.I*V (t : AddCircle T))) t at h
    convert h using 1
    simp only [g,f,Complex.ofReal_neg]
    ring
  have hac : a ≤ a+T := by linarith [hT.out]
  have hb := interval_shiftedMomentum_fourierBoundary (T := 1) hac β n f g hfc.continuousOn
    (hgc.intervalIntegrable _ _) hder'
  change Complex.I*((∫ t in a..a+T, fourier (-n) (t : AddCircle (1 : ℝ))*g t)-
    ((2*Real.pi*(n:ℝ)/1+β : ℝ) : ℂ)*(∫ t in a..a+T, fourier (-n) (t : AddCircle (1 : ℝ))*f t)) =
      fourier (-n) ((a+T : ℝ) : AddCircle (1 : ℝ))*f (a+T)-
        fourier (-n) (a : AddCircle (1 : ℝ))*f a at hb
  have hf0 : f a = 0 := by simp only [f,hU,mul_zero]
  have hf1 : f (a+T) = 0 := by simp only [f,AddCircle.coe_add_period,hU,mul_zero]
  simp only [hf0,hf1,mul_zero,sub_zero,div_one] at hb
  have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left Complex.I_ne_zero)
  simp only [fourierCoeff,smul_eq_mul,circleZeroLift_weighted_integral ha hEnd hac]
  exact hEq

end PeriodicAcoustic.Class41
