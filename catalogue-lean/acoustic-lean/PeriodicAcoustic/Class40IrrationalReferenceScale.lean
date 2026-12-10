import PeriodicAcoustic.Class37SchrodingerBadPhaseMeasure

/-! Uniform zero-row good-phase measure when the transverse conductivity
and its half-density potential are scaled together. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem transverseWeakForm_scale (C : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ)
    {b : TransversePhase} (v u : TransverseFormVector b) :
    transverseWeakForm (fun _ => R • C) v u = (R : ℂ)*transverseWeakForm (fun _ => C) v u := by
  unfold transverseWeakForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (∑ i, ∑ j, ((R • C) i j : ℂ)*inner ℂ (v.grad i y) (u.grad j y)) =
    (R : ℂ)*(∑ i, ∑ j, (C i j : ℂ)*inner ℂ (v.grad i y) (u.grad j y))
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

private theorem transversePotential_pairing_scale (V : TransverseCell → ℝ) (hV : Continuous V) (R : ℝ)
    (v u : TransverseL2) :
    inner ℂ v (transversePotential (fun y => R*V y) (continuous_const.mul hV) u) =
      (R : ℂ)*inner ℂ v (transversePotential V hV u) := by
  rw [inner_transversePotential,inner_transversePotential,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [RCLike.inner_apply,Complex.ofReal_mul]
  ring

/-- Scaling both transverse terms rescales the energy and leaves the
quasimomentum and every weak eigenvector unchanged. -/
theorem transverseSchrodingerPresent_scale_iff
    (C : Matrix (Fin 2) (Fin 2) ℝ) (V : TransverseCell → ℝ) (hV : Continuous V)
    {R : ℝ} (hR : 0 < R) (b : TransversePhase) (E : ℝ) :
    TransverseSchrodingerPresent (R • C) (fun y => R*V y) (continuous_const.mul hV) b E ↔
      TransverseSchrodingerPresent C V hV b (E/R) := by
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hE : ((E / R : ℝ) : ℂ) = (E : ℂ)/(R : ℂ) := Complex.ofReal_div _ _
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun v => ?_⟩
    rw [hE]
    apply mul_left_cancel₀ hR₀
    rw [mul_add,show (R : ℂ)*((E : ℂ)/(R : ℂ)*inner ℂ v.val u.val) =
      (E : ℂ)*inner ℂ v.val u.val by field_simp]
    simpa only [transverseWeakForm_scale,transversePotential_pairing_scale V hV R v.val u.val] using h v
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun v => ?_⟩
    rw [transverseWeakForm_scale,transversePotential_pairing_scale V hV R v.val u.val,← mul_add,h v,hE]
    field_simp

/-- One positive closed radius gives uniformly small bad-phase volume at
every energy and every scale bounded below by a fixed positive `R₀`. -/
theorem exists_uniform_schrodingerBadPhases_measure_lt_above_scale
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a) (hC : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (V : TransverseCell → ℝ) (hV : Continuous V) {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) :
    ∃ g > 0, ∀ (R : ℝ), R₀ ≤ R → ∀ E : ℝ,
      volume (schrodingerBadPhases (R • C) (fun y => R*V y) (continuous_const.mul hV) E g) < ENNReal.ofReal ε := by
  obtain ⟨d,hd,hBad⟩ := exists_uniform_schrodingerBadPhases_measure_lt C hCsym ha hC V hV hε
  refine ⟨R₀*d,mul_pos hR₀ hd,fun R hR E => ?_⟩
  have hR' : 0 < R := hR₀.trans_le hR
  have hwidth : R₀*d ≤ R*d := mul_le_mul_of_nonneg_right hR hd.le
  apply lt_of_le_of_lt (measure_mono ?_) (hBad (E/R) d ⟨hd.le,le_rfl⟩)
  rintro b ⟨hb,F,hF,hp⟩
  refine ⟨hb,F/R,⟨?_,?_⟩,(transverseSchrodingerPresent_scale_iff C V hV hR' b F).mp hp⟩
  · apply (le_div_iff₀ hR').mpr
    rw [sub_mul,div_mul_cancel₀ _ hR'.ne']
    linarith only [hF.1,hwidth]
  · apply (div_le_iff₀ hR').mpr
    rw [add_mul,div_mul_cancel₀ _ hR'.ne']
    linarith only [hF.2,hwidth]

end PeriodicAcoustic.Class40
