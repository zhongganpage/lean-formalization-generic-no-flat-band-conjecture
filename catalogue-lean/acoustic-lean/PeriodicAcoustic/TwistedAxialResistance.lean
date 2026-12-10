import PeriodicAcoustic.AxialResistanceFibre
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A resistance inequality obtained from the monodromy of a twisted
function over one full axial circuit. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.AxialResistance

local notation "μ₁" => (AddCircle.haarAddCircle : Measure Circle1)

/-- Squared displacement of the boundary multiplier from the identity. -/
def twistGap (s : ℝ) : ℝ := ‖Complex.exp ((s : ℂ) * Complex.I) - 1‖^2

@[simp] theorem twistGap_pi : twistGap Real.pi = 4 := by
  rw [twistGap, Complex.exp_pi_mul_I, show (-1 : ℂ)-1 = -2 by norm_num, norm_neg]
  norm_num

private theorem cs_norm (a : Circle1 → ℝ) (g : Circle1 → ℂ)
    (ha : Continuous a) (hpos : ∀t, 0 < a t) (hg : Continuous g) :
    (∫ t, ‖g t‖ ∂μ₁)^2 ≤ resistance a * energy a g := by
  have h := weighted_coefficient_bound a (fun t => (‖g t‖ : ℂ)) ha hpos
    (Complex.continuous_ofReal.comp hg.norm) 0
  have h₀ : fourierCoeff (fun t => (‖g t‖ : ℂ)) 0 = ((∫ t, ‖g t‖ ∂μ₁ : ℝ) : ℂ) := by
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, integral_complex_ofReal]
  rw [h₀, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg (g t))] at h
  simpa only [energy, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using h

/-- A twisted circle profile with boundary jump determined by its initial
value is controlled by the resistance and the weighted derivative energy. -/
theorem twisted_circuit (a : Circle1 → ℝ) (g : Circle1 → ℂ) (F D : ℝ → ℂ) (s : ℝ)
    (ha : Continuous a) (hpos : ∀t, 0 < a t) (hg : Continuous g) (hD : Continuous D)
    (hder : ∀ t, HasDerivAt F (D t) t) (hnorm : ∀ t : ℝ, ‖D t‖ = ‖g t‖)
    (hF : F 1 = Complex.exp ((s:ℂ)*Complex.I) * F 0) :
    twistGap s * ‖F 0‖^2 ≤ resistance a * energy a g := by
  have hjump := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hder t) (hD.intervalIntegrable _ _)
  have h := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  rw [hjump, hF, ← sub_one_mul, norm_mul] at h
  simp_rw [hnorm] at h
  have hu := AddCircle.intervalIntegral_preimage (1:ℝ) 0 (fun t : Circle1 => ‖g t‖)
  simp only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hu
  rw [hu] at h
  have hh := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (integral_nonneg fun t => norm_nonneg (g t))).mpr h
  exact (by simpa only [twistGap, mul_pow] using hh : twistGap s * ‖F 0‖^2 ≤ _).trans (cs_norm a g ha hpos hg)

section Fibre

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def shiftedCoeff (k : Phase) (c : Index → ℂ) (n : Index) : ℂ :=
  (momentum k n 0 : ℂ) * c n

/-- Smooth gauge lift of a finite Fourier profile and its shifted gradient. -/
theorem lift_polynomial (k : Phase) (S : Finset Index) (c : Index → ℂ) (x : Cell) :
    ∃ F D : ℝ → ℂ, Continuous D ∧ (∀ t, HasDerivAt F (D t) t) ∧
      (∀ t : ℝ, ‖F t‖ = ‖scalarFourierValue S c (orbit x t)‖) ∧
      (∀ t : ℝ, ‖D t‖ = ‖scalarFourierValue S (shiftedCoeff k c) (orbit x t)‖) ∧
      F 0 = scalarFourierValue S c x ∧ F 1 = Complex.exp ((k 0:ℂ)*Complex.I)*F 0 := by
  let f := scalarFourierValue S c
  let g := scalarFourierValue S (shiftedCoeff k c)
  have hg : Continuous g := scalarFourierValue_continuous S _
  let J := (k 0 : ℂ) * Complex.I
  let phase (t : ℝ) := Complex.exp (J*t)
  have ph (t : ℝ) : HasDerivAt phase (J * phase t) t := by
    have hbase : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
    simpa only [phase, mul_one, one_mul, mul_comm] using (hbase.const_mul J).cexp
  have hpc : Continuous phase := continuous_iff_continuousAt.mpr fun t => (ph t).continuousAt
  let F := fun t : ℝ => phase t * f (orbit x t)
  let D := fun t : ℝ => phase t * (Complex.I * g (orbit x t))
  have gD : Continuous D := hpc.mul (continuous_const.mul ((hg.comp (orbit_continuous_right x)).comp (AddCircle.continuous_mk' 1)))
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have hp := HasDerivAt.fun_sum (u := S) (fun n _ => (wave_translation_deriv n 0 x t).const_mul (c n))
    apply ((ph t).mul hp).congr_deriv
    dsimp [D, f, g, scalarFourierValue, shiftedCoeff, momentum, orbit, coordinateShift, J]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_add]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have he (t : ℝ) : ‖phase t‖ = 1 := by
    rw [show phase t = Complex.exp (((k 0*t : ℝ):ℂ)*Complex.I) by dsimp [phase,J]; push_cast; ring_nf]
    exact Complex.norm_exp_ofReal_mul_I _
  exact ⟨F,D,gD,hd,fun t => by simp [F,f,he],fun t => by simp [D,g,he],
    by simp [F,f,phase,orbit],by simp [F,phase,J,orbit,AddCircle.coe_period]⟩

private theorem twist_polynomial (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hR : ∀ x, resistance (fun t => a (orbit x t)) ≤ R) (k : Phase) (S : Finset Index) (c : Index → ℂ) :
    twistGap (k 0) * (∫ x, ‖scalarFourierValue S c x‖^2) ≤ R * ∫ x, a x * ‖scalarFourierValue S (shiftedCoeff k c) x‖^2 := by
  let f := scalarFourierValue S c
  let g := scalarFourierValue S (shiftedCoeff k c)
  have hf : Continuous f := scalarFourierValue_continuous S c
  have hg : Continuous g := scalarFourierValue_continuous S _
  have hx (x : Cell) : twistGap (k 0) * ‖f x‖^2 ≤ R * ∫ t, a (orbit x t) * ‖g (orbit x t)‖^2 ∂μ₁ := by
    obtain ⟨F,D,gD,hd,_,hng,hf0,hend⟩ := lift_polynomial k S c x
    have h := twisted_circuit (fun t => a (orbit x t)) (fun t => g (orbit x t)) F D (k 0)
      (ha.comp (orbit_continuous_right x)) (fun t => hpos _) (hg.comp (orbit_continuous_right x)) gD hd hng hend
    rw [hf0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hR x) (integral_nonneg fun t => mul_nonneg (hpos _).le (sq_nonneg _)))
  have henergy : Continuous (fun x => a x*‖g x‖^2) := ha.mul (hg.norm.pow 2)
  have h := integral_mono (((hf.norm.pow 2).integrable_of_hasCompactSupport
    (μ := (volume : Measure Cell)) (HasCompactSupport.of_compactSpace _)).const_mul (twistGap (k 0)))
    ((orbit_average_int _ henergy).const_mul R) hx
  change (∫ x : Cell, twistGap (k 0) * ‖f x‖^2) ≤
    ∫ x : Cell, R * ∫ t, a (orbit x t) * ‖g (orbit x t)‖^2 ∂μ₁ at h
  simpa only [integral_const_mul, orbit_average (fun x => a x*‖g x‖^2) henergy] using h

/-- Transfer a homogeneous finite-polynomial estimate to the shifted graph. -/
theorem twisted_weak_of_polynomial (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x)
    (R C : ℝ) (k : Phase) (hp : ∀ (S : Finset Index) (c : Index → ℂ),
      C * (∫ x, ‖scalarFourierValue S c x‖^2) ≤ R * ∫ x, a x * ‖scalarFourierValue S (shiftedCoeff k c) x‖^2)
    (u : FormVector k) : C * ‖u.val‖^2 ≤ R * ∫ x, a x * ‖u.grad 0 x‖^2 := by
  let c := mFourierCoeff u.val
  have hg : mFourierCoeff (u.grad 0) = shiftedCoeff k c := funext (fun n => u.grad_coeff 0 n)
  have hs (S : Finset Index) : C * ‖(truncateFormVector k S u).val‖^2 ≤
      R * ‖sqrtMul a ha ((truncateFormVector k S u).grad 0)‖^2 := by
    rw [norm_sq_physical, sqrtMul_norm a ha hpos]
    change C * (∫ x, ‖fourierPolynomial S c x‖^2) ≤ R * ∫ x, a x * ‖fourierPolynomial S (mFourierCoeff (u.grad 0)) x‖^2
    rw [hg]
    rw [integral_congr_ae ((polynomial_ae S c).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx),
      integral_congr_ae ((polynomial_ae S (shiftedCoeff k c)).mono fun x hx => congrArg (fun z : ℂ => a x * ‖z‖^2) hx)]
    exact hp S c
  rw [← sqrtMul_norm a ha hpos]
  exact le_of_tendsto_of_tendsto' (((tendsto_truncate_val k u).norm.pow 2).const_mul _)
    (((((sqrtMul a ha).continuous.tendsto _).comp (tendsto_truncate_grad k u 0)).norm.pow 2).const_mul R) hs

/-- Arbitrary Bloch twist, with no restriction on the mean. -/
theorem twisted_weak_fibre (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hR : ∀ x, resistance (fun t => a (orbit x t)) ≤ R) (k : Phase) (u : FormVector k) :
    twistGap (k 0) * ‖u.val‖^2 ≤ R * ∫ x, a x * ‖u.grad 0 x‖^2 := by
  exact twisted_weak_of_polynomial a ha hpos R _ k (twist_polynomial a ha hpos R hR k) u

end Fibre

end PeriodicAcoustic.AxialResistance
