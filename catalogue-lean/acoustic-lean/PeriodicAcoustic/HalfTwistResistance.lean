import PeriodicAcoustic.TwistedAxialResistance

/-! The two half-circuits of an antiperiodic profile have increments
whose squared norms add by the parallelogram identity. -/

noncomputable section
open Set MeasureTheory Filter UnitAddTorus
open scoped BigOperators Topology
namespace PeriodicAcoustic.AxialResistance
local notation "μ₁" => (AddCircle.haarAddCircle : Measure Circle1)

private theorem interval_memLp (f : ℝ → ℝ) (hf : Continuous f) (l h : ℝ) :
    MemLp f 2 (volume.restrict (Ioc l h)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hf.norm).bddAbove
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc : MeasurableSet (Ioc l h))] with x hx
  exact hC ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩

private theorem arc_bound (a : ℝ → ℝ) (F D : ℝ → ℂ) (ha : Continuous a) (hpos : ∀ t, 0 < a t)
    (hD : Continuous D) (hder : ∀ t, HasDerivAt F (D t) t) {l h : ℝ} (hlh : l ≤ h) :
    ‖F h - F l‖^2 ≤ (∫t in l..h, (a t)⁻¹) * ∫t in l..h, a t * ‖D t‖^2 := by
  let p (t : ℝ) := (Real.sqrt (a t))⁻¹
  let q (t : ℝ) := Real.sqrt (a t) * ‖D t‖
  have hp : Continuous p := (Real.continuous_sqrt.comp ha).inv₀ fun t => (Real.sqrt_pos.mpr (hpos t)).ne'
  have hq : Continuous q := (Real.continuous_sqrt.comp ha).mul hD.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℝ).restrict (Ioc l h))
    Real.HolderConjugate.two_two (f := p) (g := q)
    (Eventually.of_forall fun t => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by simpa using interval_memLp p hp l h) (by simpa using interval_memLp q hq l h)
  have hprod (t : ℝ) : p t * q t = ‖D t‖ := by
    dsimp [p,q]; rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos t)).ne', one_mul]
  have h1 (t : ℝ) : p t ^ (2 : ℝ) = (a t)⁻¹ := by
    dsimp [p]; rw [Real.rpow_two, inv_pow, Real.sq_sqrt (hpos t).le]
  have h2 (t : ℝ) : q t ^ (2 : ℝ) = a t * ‖D t‖^2 := by
    dsimp [q]; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hpos t).le]
  simp only [hprod,h1,h2,← Real.sqrt_eq_rpow,← intervalIntegral.integral_of_le hlh] at hcs
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := h)
    (fun t _ => hder t) (hD.intervalIntegrable _ _)
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hlh
  rw [hFTC] at hnorm
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (hnorm.trans hcs)
  have hr : 0 ≤ ∫t in l..h, (a t)⁻¹ := intervalIntegral.integral_nonneg hlh (fun t _ => inv_nonneg.mpr (hpos t).le)
  have he : 0 ≤ ∫t in l..h, a t * ‖D t‖^2 := intervalIntegral.integral_nonneg hlh (fun t _ => mul_nonneg (hpos t).le (sq_nonneg ‖D t‖))
  simpa only [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt he] using hs

private theorem circle_integral (f : Circle1 → ℝ) :
    (∫t in (0:ℝ)..1, f t) = ∫ t, f t ∂μ₁ := by
  simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using
    AddCircle.intervalIntegral_preimage (1:ℝ) 0 f

/-- A profile with multiplier −1 receives a factor of two from the two
half-arcs when the coefficient has period one-half. -/
theorem half_twisted_circuit (a : Circle1 → ℝ) (g : Circle1 → ℂ) (F D : ℝ → ℂ)
    (ha : Continuous a) (hpos : ∀t, 0 < a t) (hper : ∀t, a (t+half) = a t)
    (hD : Continuous D) (hder : ∀t, HasDerivAt F (D t) t) (hDnorm : ∀t : ℝ, ‖D t‖ = ‖g t‖)
    (hend : F 1 = -F 0) :
    4 * (‖F 0‖^2 + ‖F (1/2)‖^2) ≤ resistance a * energy a g := by
  let A (t : ℝ) := a t
  let W (t : ℝ) := (A t)⁻¹
  let Q (t : ℝ) := A t * ‖D t‖^2
  have hA : Continuous A := ha.comp (AddCircle.continuous_mk' 1)
  have hW : Continuous W := hA.inv₀ fun t => (hpos _).ne'
  have hQ : Continuous Q := hA.mul (hD.norm.pow 2)
  have hcut (H : ℝ → ℝ) (hH : Continuous H) :
      (∫t in (0:ℝ)..1/2,H t) + (∫t in (1/2:ℝ)..1,H t) = ∫t in (0:ℝ)..1,H t :=
    intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _)
  have hhalf : (∫t in (0:ℝ)..1/2,W t) = ∫t in (1/2:ℝ)..1,W t := by
    have ht := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1/2) W (1/2)
    have hh (t : ℝ) : W (t+1/2) = W t := by
      unfold W A
      rw [AddCircle.coe_add, show ((1/2:ℝ):Circle1) = half from rfl, hper]
    simpa only [hh,zero_add,show (1/2:ℝ)+1/2 = 1 by norm_num] using ht
  have hr : (∫t in (0:ℝ)..1,W t) = resistance a := circle_integral (fun t => (a t)⁻¹)
  have he : (∫t in (0:ℝ)..1,Q t) = energy a g := by
    unfold Q A
    simp_rw [hDnorm]
    exact circle_integral (fun t => a t * ‖g t‖^2)
  have h₁ := arc_bound A F D hA (fun t => hpos _) hD hder (by norm_num : (0:ℝ) ≤ 1/2)
  have h₂ := arc_bound A F D hA (fun t => hpos _) hD hder (by norm_num : (1/2:ℝ) ≤ 1)
  change _ ≤ (∫t in (0:ℝ)..1/2,W t) * ∫t in (0:ℝ)..1/2,Q t at h₁
  change _ ≤ (∫t in (1/2:ℝ)..1,W t) * ∫t in (1/2:ℝ)..1,Q t at h₂
  have hres₁ : (∫t in (0:ℝ)..1/2,W t) = resistance a/2 := by linarith only [hcut W hW,hhalf,hr]
  rw [← hhalf,hres₁,hend,sub_eq_add_neg,← neg_add,norm_neg] at h₂
  rw [hres₁,norm_sub_rev] at h₁
  have hsum := add_le_add h₂ h₁
  rw [← mul_add, add_comm (∫t in (1/2:ℝ)..1,Q t), hcut Q hQ, he] at hsum
  have hpara := parallelogram_law_with_norm ℂ (F 0) (F (1/2))
  linarith only [hsum,hpara]

section Fibre

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Half-periodic arbitrary positive conductivity, antiperiodic axial twist,
and arbitrary transverse twists. -/
theorem half_twisted_weak_fibre (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hper : ∀ x t, a (orbit x (t+half)) = a (orbit x t)) (hR : ∀ x, resistance (fun t => a (orbit x t)) ≤ R)
    (k : Phase) (hk : k 0 = Real.pi) (u : FormVector k) :
    8 * ‖u.val‖^2 ≤ R * ∫ x, a x * ‖u.grad 0 x‖^2 := by
  apply twisted_weak_of_polynomial a ha hpos R 8 k _ u
  intro S c
  let f := scalarFourierValue S c
  let g := scalarFourierValue S (shiftedCoeff k c)
  have hf : Continuous f := scalarFourierValue_continuous S c
  have hg : Continuous g := scalarFourierValue_continuous S _
  have hx (x : Cell) : 4*(‖f x‖^2+‖f (orbit x half)‖^2) ≤ R*∫t, a (orbit x t)*‖g (orbit x t)‖^2 ∂μ₁ := by
    obtain ⟨F,D,hD,hd,hn,hgD,h0,h1⟩ := lift_polynomial k S c x
    rw [hk, Complex.exp_pi_mul_I, neg_one_mul] at h1
    have h := half_twisted_circuit (fun t => a (orbit x t)) (fun t => g (orbit x t)) F D
      (ha.comp (orbit_continuous_right x)) (fun t => hpos _) (hper x) hD hd hgD h1
    rw [h0,hn] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hR x) (integral_nonneg fun t => mul_nonneg (hpos _).le (sq_nonneg _)))
  have hF : Continuous (fun x => ‖f x‖^2) := hf.norm.pow 2
  have hG : Continuous (fun x => a x*‖g x‖^2) := ha.mul (hg.norm.pow 2)
  have hI (v : Cell → ℝ) (hv : Continuous v) : Integrable v volume :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ := hI _ hF
  have h₂ := hI (fun x => ‖f (orbit x half)‖^2) (hF.comp (continuous_id.add continuous_const))
  have h := integral_mono ((h₁.add h₂).const_mul 4) ((orbit_average_int _ hG).const_mul R) hx
  change (∫ x, 4*(‖f x‖^2 + ‖f (orbit x half)‖^2)) ≤ ∫x : Cell,R*∫t,a (orbit x t)*‖g (orbit x t)‖^2 ∂μ₁ at h
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, orbit_average (fun x => a x*‖g x‖^2) hG] at h
  have ht := integral_add_right_eq_self (μ := (volume : Measure Cell)) (fun x => ‖f x‖^2) (Pi.single 0 half)
  change (∫ x, ‖f (orbit x half)‖^2) = ∫x, ‖f x‖^2 at ht
  rw [ht] at h
  linarith only [h]

end Fibre

end PeriodicAcoustic.AxialResistance
