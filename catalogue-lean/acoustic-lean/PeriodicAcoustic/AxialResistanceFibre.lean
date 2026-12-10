import PeriodicAcoustic.AxialResistance
import PeriodicAcoustic.ScalarFourierReality
import PeriodicAcoustic.ScalarLimits
import PeriodicAcoustic.FourierDifferentiation

/-! The one-dimensional resistance inequality on three-dimensional weak
fibres, by integrating periodic axial translates of finite Fourier sums. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped Topology BigOperators

namespace PeriodicAcoustic.AxialResistance

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local notation "μ₁" => (AddCircle.haarAddCircle : Measure Circle1)

/-- The axial orbit through a base point of the 3D torus. -/
def orbit (x : Cell) (t : Circle1) : Cell := x + Pi.single 0 t

private theorem orbit_continuous : Continuous (fun p : Cell × Circle1 => orbit p.1 p.2) := by
  apply continuous_fst.add
  apply continuous_pi
  intro j
  by_cases hj : j = 0
  · subst j; simpa only [Pi.single_eq_same] using (continuous_snd : Continuous (Prod.snd : Cell × Circle1 → Circle1))
  · simpa only [Pi.single_eq_of_ne hj] using (continuous_const : Continuous (fun _ : Cell × Circle1 => (0 : Circle1)))

theorem orbit_continuous_right (x : Cell) : Continuous (orbit x) :=
  orbit_continuous.comp (continuous_const.prodMk continuous_id)

theorem mode_orbit (n : Index) (x : Cell) (t : Circle1) :
    mFourier n (orbit x t) = mFourier n x * fourier (n 0) t := by
  rw [orbit, mFourier_eval_add]
  congr 1
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single 0 (fun i _ hi => by rw [Pi.single_eq_of_ne hi, fourier_eval_zero])
    (fun hh => (hh (Finset.mem_univ _)).elim), Pi.single_eq_same]

theorem coeff_orbit (S : Finset Index) (c : Index → ℂ) (x : Cell) (j : ℤ) :
    fourierCoeff (fun t => scalarFourierValue S c (orbit x t)) j =
      ∑ n ∈ S, (c n * mFourier n x) * ((Pi.single (n 0) 1 : ℤ → ℂ) j) := by
  have hx : (fun t => scalarFourierValue S c (orbit x t)) =
      ∑ n ∈ S, fun t => (c n * mFourier n x) * fourier (n 0) t := by
    funext t
    simp only [scalarFourierValue, Finset.sum_apply, mode_orbit, mul_assoc]
  rw [hx, fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier]
  · intro n _
    exact (continuous_const.mul (fourier (T := (1 : ℝ)) (n 0)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem orbit_average_int (F : Cell → ℝ) (hF : Continuous F) :
    Integrable (fun x : Cell => ∫ t, F (orbit x t) ∂μ₁) volume :=
  ((hF.comp orbit_continuous).integrable_of_hasCompactSupport
    (μ := (volume : Measure Cell).prod μ₁) (HasCompactSupport.of_compactSpace _)).integral_prod_left

theorem orbit_average (F : Cell → ℝ) (hF : Continuous F) :
    (∫ x : Cell, ∫ t, F (orbit x t) ∂μ₁) = ∫ x, F x := by
  have h := integral_integral_swap (μ := (volume : Measure Cell)) (ν := μ₁)
    (f := fun x t => F (orbit x t)) ((hF.comp orbit_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [h]
  simp only [orbit, integral_add_right_eq_self, integral_const, probReal_univ, one_smul]

/-- Average a family of one-dimensional orbital inequalities over the Haar
measure on the full torus. -/
theorem integrate_orbit_bound (F G : Cell → ℝ) (hF : Continuous F) (hG : Continuous G)
    (C R : ℝ) (h : ∀ x : Cell, C * (∫ t, F (orbit x t) ∂μ₁) ≤ R * ∫ t, G (orbit x t) ∂μ₁) :
    C * (∫ x, F x) ≤ R * ∫ x, G x := by
  have hh := integral_mono ((orbit_average_int F hF).const_mul C) ((orbit_average_int G hG).const_mul R) h
  simpa only [integral_const_mul, orbit_average F hF, orbit_average G hG] using hh

/-- Finite Fourier polynomials at zero axial twist, with arbitrary transverse
variables in the coefficient. The common slice resistance is R. -/
theorem polynomial_fibre (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hp : ∀ x t, a (orbit x (t+half)) = a (orbit x t))
    (hR : ∀ x, resistance (fun t => a (orbit x t)) = R) (S : Finset Index) (c : Index → ℂ)
    (h0 : ∀ n ∈ S, n 0 = 0 → c n = 0) :
    16 * (∫ x, ‖scalarFourierValue S c x‖^2) ≤
      R * ∫ x, a x * ‖scalarFourierValue S (scalarDCoeff c 0) x‖^2 := by
  let f := scalarFourierValue S c
  let d := scalarFourierValue S (scalarDCoeff c 0)
  have hf : Continuous f := scalarFourierValue_continuous S c
  have hd : Continuous d := scalarFourierValue_continuous S (scalarDCoeff c 0)
  have hx (x : Cell) : 16 * (∫ t, ‖f (orbit x t)‖^2 ∂μ₁) ≤
      R * ∫ t, a (orbit x t) * ‖d (orbit x t)‖^2 ∂μ₁ := by
    let g : Circle1 → ℂ := fun t => f (orbit x t)
    have hg : Continuous g := hf.comp (orbit_continuous_right x)
    let v := (hg.memLp_of_hasCompactSupport (μ := μ₁) (p := 2) (HasCompactSupport.of_compactSpace _)).toLp g
    have hv : v =ᵐ[μ₁] g := MemLp.coeFn_toLp _
    have hc : fourierCoeff v = fourierCoeff g := fourierCoeff_congr_ae hv
    have hm : fourierCoeff v 0 = 0 := by
      rw [hc, show fourierCoeff g 0 = _ from coeff_orbit S c x 0]
      apply Finset.sum_eq_zero
      intro n hn
      by_cases h : n 0 = 0
      · simp [h0 n hn h]
      · simp [Pi.single_eq_of_ne (Ne.symm h)]
    have hder (j : ℤ) : fourierCoeff (fun t => d (orbit x t)) j =
        ((2*Real.pi*j : ℝ) : ℂ) * fourierCoeff v j := by
      rw [hc, show fourierCoeff g j = _ from coeff_orbit S c x j, Finset.mul_sum]
      rw [show fourierCoeff (fun t => d (orbit x t)) j = _ from coeff_orbit S _ x j]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : j = n 0
      · subst j; simp [scalarDCoeff]; ring
      · simp only [Pi.single_eq_of_ne h, mul_zero]
    have h := resistance_mean_zero (fun t => a (orbit x t)) (fun t => d (orbit x t)) v
      (ha.comp (orbit_continuous_right x)) (fun t => hpos _) (hd.comp (orbit_continuous_right x))
      (hp x) hm (fun j => by simp only [hder, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hnorm : (∫ t, ‖v t‖^2 ∂μ₁) = (∫ t, ‖g t‖^2 ∂μ₁) :=
      integral_congr_ae (hv.mono fun t ht => congrArg (fun z : ℂ => ‖z‖^2) ht)
    rwa [hnorm, hR] at h
  have h₁ : Continuous (fun x => ‖f x‖^2) := hf.norm.pow 2
  have h₂ : Continuous (fun x => a x * ‖d x‖^2) := ha.mul (hd.norm.pow 2)
  exact integrate_orbit_bound _ _ h₁ h₂ 16 R hx

theorem norm_sq_physical (w : CellL2) : ‖w‖^2 = ∫ x, ‖w x‖^2 :=
  (mass_eq_norm w).symm.trans (mass_fourierCoeff w)

theorem polynomial_ae (S : Finset Index) (c : Index → ℂ) :
    (fourierPolynomial S c : Cell → ℂ) =ᵐ[volume] scalarFourierValue S c := by
  have hterm (n : Index) : ∀ᵐ x ∂(volume : Measure Cell),
      (c n • mFourierBasis n : CellL2) x = c n * mFourier n x := by
    filter_upwards [Lp.coeFn_smul (c n) (mFourierBasis (d := Fin 3) n), coeFn_mFourierLp 2 n]
      with x hx hb
    rw [hx]
    simpa only [Pi.smul_apply, smul_eq_mul, coe_mFourierBasis] using
      congrArg (fun z : ℂ => c n * z) hb
  filter_upwards [Lp.coeFn_finsetSum S (fun n => (c n • mFourierBasis n : CellL2)), ae_all_iff.mpr hterm]
    with x hx hm
  change (∑ n ∈ S, (c n • mFourierBasis n : CellL2)) x = _
  simp only [hx, Finset.sum_apply, hm, scalarFourierValue]

def sqrtMul (a : Cell → ℝ) (ha : Continuous a) : CellL2 →L[ℂ] CellL2 :=
  continuousScalarL2Mul ⟨fun x => (Real.sqrt (a x) : ℂ), Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp ha)⟩

theorem sqrtMul_norm (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x)
    (w : CellL2) : ‖sqrtMul a ha w‖^2 = ∫ x, a x * ‖w x‖^2 := by
  rw [norm_sq_physical]
  apply integral_congr_ae
  let s : C(Cell,ℂ) := ⟨fun x => (Real.sqrt (a x) : ℂ), Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp ha)⟩
  filter_upwards [continuousScalarL2Mul_ae s w] with x hx
  change ‖continuousScalarL2Mul s w x‖^2 = _
  rw [hx, norm_mul, mul_pow]
  change ‖((Real.sqrt (a x) : ℝ) : ℂ)‖^2 * _ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hpos x).le]

/-- Transfer a common finite-Fourier resistance estimate by graph density. -/
theorem weak_fibre_of_polynomial (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hpoly : ∀ (S : Finset Index) (c : Index → ℂ), (∀ n ∈ S, n 0 = 0 → c n = 0) →
      16 * (∫ x, ‖scalarFourierValue S c x‖^2) ≤ R * ∫ x, a x * ‖scalarFourierValue S (scalarDCoeff c 0) x‖^2)
    (k : Phase) (hk : k 0 = 0) (u : FormVector k)
    (h0 : ∀ n : Index, n 0 = 0 → mFourierCoeff u.val n = 0) :
    16 * ‖u.val‖^2 ≤ R * ∫ x, a x * ‖u.grad 0 x‖^2 := by
  let c := mFourierCoeff u.val
  have hg : mFourierCoeff (u.grad 0) = scalarDCoeff c 0 := by
    funext n
    rw [u.grad_coeff]
    simp only [scalarDCoeff, momentum, hk, add_zero, c, mul_comm]
  have hs (S : Finset Index) :
      16 * ‖(truncateFormVector k S u).val‖^2 ≤
        R * ‖sqrtMul a ha ((truncateFormVector k S u).grad 0)‖^2 := by
    rw [norm_sq_physical, sqrtMul_norm a ha hpos]
    change 16 * (∫ x, ‖fourierPolynomial S c x‖^2) ≤
      R * ∫ x, a x * ‖fourierPolynomial S (mFourierCoeff (u.grad 0)) x‖^2
    rw [hg]
    have hm := integral_congr_ae ((polynomial_ae S c).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
    have hd := integral_congr_ae ((polynomial_ae S (scalarDCoeff c 0)).mono fun x hx =>
      congrArg (fun z : ℂ => a x * ‖z‖^2) hx)
    rw [hm, hd]
    exact hpoly S c fun n _ => h0 n
  rw [← sqrtMul_norm a ha hpos]
  exact le_of_tendsto_of_tendsto' (((tendsto_truncate_val k u).norm.pow 2).const_mul 16)
    (((((sqrtMul a ha).continuous.tendsto _).comp (tendsto_truncate_grad k u 0)).norm.pow 2).const_mul R) hs

/-- The axial resistance bound on the full three-dimensional weak fibre.
The transverse twist is unrestricted and the axial mean vanishes on each
transverse Fourier label. -/
theorem weak_fibre (a : Cell → ℝ) (ha : Continuous a) (hpos : ∀ x, 0 < a x) (R : ℝ)
    (hp : ∀ x t, a (orbit x (t+half)) = a (orbit x t))
    (hR : ∀ x, resistance (fun t => a (orbit x t)) = R)
    (k : Phase) (hk : k 0 = 0) (u : FormVector k)
    (h0 : ∀ n : Index, n 0 = 0 → mFourierCoeff u.val n = 0) :
    16 * ‖u.val‖^2 ≤ R * ∫ x, a x * ‖u.grad 0 x‖^2 :=
  weak_fibre_of_polynomial a ha hpos R (polynomial_fibre a ha hpos R hp hR) k hk u h0

end PeriodicAcoustic.AxialResistance
