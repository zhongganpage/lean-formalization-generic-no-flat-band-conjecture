import PeriodicAcoustic.BalancedVelocityCore

/-! The unused energy in the balanced velocity estimate and its coercive Fourier reserve. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic.Remark158

open Inertia.R159
open private cosWeight cosWeight_ae weakForm_eta_sum from PeriodicAcoustic.BalancedVelocityCore
attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1200000

private abbrev r : Index := Class49.g 1 0 0

private theorem balanced_square_decomposition (p q : ℝ) (h : p + q = 2) (a b : ℂ) :
    p * ‖a‖ ^ 2 + q * ‖b‖ ^ 2 - ‖(p : ℂ) * a + (q : ℂ) * b‖ ^ 2 / 2 =
      (p * q / 2) * ‖a - b‖ ^ 2 := by
  have hq : q = 2 - p := by linarith only [h]
  subst q
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private theorem weight_bound (η : ℝ) (x : Cell) : |η * Class49.cosine r x| ≤ |η| := by
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg η)
  exact (Complex.abs_re_le_norm _).trans ((mFourier r).norm_coe_le_norm x |>.trans_eq mFourier_norm)

private theorem norm_eq_integral (f : CellL2) : ‖f‖^2 = ∫ x, ‖f x‖^2 :=
  (mass_eq_norm f).symm.trans (mass_fourierCoeff f)

private theorem re_weighted_inner (W : CellL2 →L[ℂ] CellL2) (f : CellL2) (w : Cell → ℝ)
    (hae : ∀ᵐ x ∂(volume : Measure Cell), W f x = (w x : ℂ) * f x) :
    (inner ℂ f (W f)).re = ∫ x, w x * ‖f x‖^2 := by
  rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner f (W f))]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  have hi : inner ℂ (f x) ((w x : ℂ) * f x) = (w x : ℂ) * inner ℂ (f x) (f x) :=
    inner_smul_right (f x) (f x) (w x : ℂ)
  rw [hx, hi, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  exact congrArg (w x * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

private theorem velocity_ae (η : ℝ) (negative : Bool) {k : Phase} (u : FormVector k) :
    ∀ᵐ x ∂(volume : Measure Cell), etaBalancedVelocity η negative u x =
      (2 : ℂ) * (((1 + η * Class49.cosine r x : ℝ) : ℂ) * u.grad 1 x +
        ((1 - η * Class49.cosine r x : ℝ) : ℂ) *
          ((etaBalancedSign negative : ℂ) * u.grad 2 x)) := by
  let c : ℂ := (etaBalancedSign negative : ℂ)
  let a := cosWeight η (u.grad 1)
  let b := cosWeight (-η) (u.grad 2)
  have hvel : etaBalancedVelocity η negative u = (2 : ℂ) • (a + c • b) := by
    cases negative <;> rfl
  filter_upwards [cosWeight_ae η (u.grad 1), cosWeight_ae (-η) (u.grad 2),
    Lp.coeFn_smul (2 : ℂ) (a + c • b), Lp.coeFn_add a (c • b), Lp.coeFn_smul c b]
    with x ha hb h₂ hsum hc
  rw [hvel, h₂, Pi.smul_apply, smul_eq_mul, hsum, Pi.add_apply, hc, Pi.smul_apply, smul_eq_mul,
    show a x = _ from ha, show b x = _ from hb]
  rw [show 1 + -η * Class49.cosine r x = 1 - η * Class49.cosine r x by ring]
  ring

private theorem difference_ae (negative : Bool) {k : Phase} (u : FormVector k) :
    ∀ᵐ x ∂(volume : Measure Cell), etaAngularDifference negative u x =
      u.grad 1 x - (etaBalancedSign negative : ℂ) * u.grad 2 x := by
  let c : ℂ := (etaBalancedSign negative : ℂ)
  filter_upwards [Lp.coeFn_sub (u.grad 1) (c • u.grad 2), Lp.coeFn_smul c (u.grad 2)] with x hx hx'
  change ((u.grad 1 - c • u.grad 2) : CellL2) x = _
  rw [hx, Pi.sub_apply, hx', Pi.smul_apply, smul_eq_mul]

theorem etaBalancedVelocity_reserve (η : ℝ) (hη : |η| ≤ 1) (negative : Bool) {k : Phase}
    (u : FormVector k) :
    (weakForm (etaField η) u u).re - ‖etaBalancedVelocity η negative u‖ ^ 2 / 8 =
      (∫ x, Class49.alpha x * ‖u.grad 0 x‖^2) +
      ∫ x, ((1 - (η * Class49.cosine r x)^2) / 2) * ‖etaAngularDifference negative u x‖^2 := by
  let M := fieldEntryCLM (etaField η) (etaField_bounded η)
  rw [weakForm_eta_sum, Complex.add_re, Complex.add_re]
  have h₀ := re_weighted_inner (M 0 0) (u.grad 0) Class49.alpha (by
    simpa [M, etaField] using fieldEntryCLM_ae (etaField η) (etaField_bounded η) 0 0 (u.grad 0))
  rw [h₀, re_weighted_inner _ _ _ (cosWeight_ae η _), re_weighted_inner _ _ _ (cosWeight_ae (-η) _),
    norm_eq_integral]
  let xterm (x : Cell) := (1 + η * Class49.cosine r x) * ‖u.grad 1 x‖^2
  let zterm (x : Cell) := (1 + (-η) * Class49.cosine r x) * ‖u.grad 2 x‖^2
  let vterm (x : Cell) := (1 / 8 : ℝ) * ‖etaBalancedVelocity η negative u x‖^2
  have xI : Integrable xterm := by
    apply ((Lp.memLp (u.grad 1)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul (c := 2)
      ((continuous_const.add ((Complex.continuous_re.comp (mFourier r).continuous).const_mul η)).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |(1 : ℝ)| + |η * Class49.cosine r x| := abs_add_le _ _
      _ ≤ _ := by have hx := (weight_bound η x).trans hη; simp only [abs_one]; linarith only [hx]
  have zI : Integrable zterm := by
    apply ((Lp.memLp (u.grad 2)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul (c := 2)
      ((continuous_const.add ((Complex.continuous_re.comp (mFourier r).continuous).const_mul (-η))).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |(1 : ℝ)| + |(-η) * Class49.cosine r x| := abs_add_le _ _
      _ ≤ _ := by have hx := (weight_bound (-η) x).trans (by simpa using hη); simp only [abs_one]; linarith only [hx]
  have vI : Integrable vterm :=
    ((Lp.memLp (etaBalancedVelocity η negative u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _
  have hI : (∫ x, xterm x) + (∫ x, zterm x) - (∫ x, vterm x) =
      ∫ x, ((1 - (η * Class49.cosine r x)^2) / 2) * ‖etaAngularDifference negative u x‖^2 := by
    rw [← integral_add xI zI, ← integral_sub (f := fun x => xterm x + zterm x) (xI.add zI) vI]
    apply integral_congr_ae
    filter_upwards [velocity_ae η negative u, difference_ae negative u] with x hv hd
    dsimp only [xterm, zterm, vterm]
    rw [hv, hd, norm_mul, mul_pow]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    let p : ℝ := 1 + η * Class49.cosine r x
    let q : ℝ := 1 - η * Class49.cosine r x
    let b : ℂ := (etaBalancedSign negative : ℂ) * u.grad 2 x
    have hb : ‖b‖ = ‖u.grad 2 x‖ := by cases negative <;> simp [b, etaBalancedSign]
    have hq : 1 + -η * Class49.cosine r x = q := by dsimp [q]; ring
    rw [hq, ← hb]
    have h := balanced_square_decomposition p q (by dsimp [p, q]; ring) (u.grad 1 x) b
    change _ = ((1 - (η * Class49.cosine r x)^2) / 2) * ‖u.grad 1 x - b‖^2
    have hpq : (1 - (η * Class49.cosine r x)^2) / 2 = p * q / 2 := by dsimp [p, q]; ring
    rw [hpq]
    change p * ‖u.grad 1 x‖^2 + q * ‖b‖^2 -
      (1 / 8 : ℝ) * ((2 : ℝ)^2 * ‖(p : ℂ) * u.grad 1 x + (q : ℂ) * b‖^2) = _
    linarith only [h]
  rw [integral_const_mul] at hI
  dsimp only [xterm, zterm] at hI
  linarith only [hI]


def etaBalancedAxialFloor : ℝ := sInf (range Class49.alpha)

private theorem axial_floor_positive (x : Cell) : (1/50 : ℝ) ≤ Class49.alpha x := by
  have h := etaField_elliptic 0 x (![1,0,0] : Phase)
  rw [show min (1/50 : ℝ) (1-|0|) = 1/50 by norm_num] at h
  simpa [Fin.sum_univ_three, etaField] using h

theorem etaBalancedAxialFloor_pos : 0 < etaBalancedAxialFloor := by
  apply (show (0 : ℝ) < 1/50 by norm_num).trans_le
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact axial_floor_positive x)

private theorem axial_floor_le (x : Cell) : etaBalancedAxialFloor ≤ Class49.alpha x :=
  csInf_le ⟨1/50, by rintro _ ⟨y, rfl⟩; exact axial_floor_positive y⟩ (mem_range_self x)

theorem etaBalancedVelocity_reserve_lower (η : ℝ) (hη : |η| ≤ 1) (negative : Bool) {k : Phase}
    (u : FormVector k) :
    etaBalancedAxialFloor * ‖u.grad 0‖^2 + (1 - η^2) / 2 * ‖etaAngularDifference negative u‖^2 ≤
      (weakForm (etaField η) u u).re - ‖etaBalancedVelocity η negative u‖ ^ 2 / 8 := by
  rw [etaBalancedVelocity_reserve η hη negative u, norm_eq_integral, norm_eq_integral,
    ← integral_const_mul, ← integral_const_mul]
  apply add_le_add
  · let g := u.grad 0
    obtain ⟨B, hB⟩ := (etaField_bounded η).bound
    have hI : Integrable (fun x => Class49.alpha x * ‖g x‖^2) := by
      apply ((Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul (c := B)
      · exact (etaField_bounded η).measurable 0 0
      · exact hB 0 0
    exact integral_mono
      (((Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _) hI
      (fun x => mul_le_mul_of_nonneg_right (axial_floor_le x) (sq_nonneg _))
  · let g := etaAngularDifference negative u
    have hI : Integrable (fun x => ((1 - (η * Class49.cosine r x)^2) / 2) * ‖g x‖^2) := by
      apply ((Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul (c := 1)
      · exact ((continuous_const.sub (((Complex.continuous_re.comp (mFourier r).continuous).const_mul η).pow 2)).div_const 2).aestronglyMeasurable
      · apply Eventually.of_forall
        intro x
        have hsq : (η * Class49.cosine r x)^2 ≤ 1 := by
          rw [← sq_abs]
          simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr ((weight_bound η x).trans hη)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hsq] : 0 ≤ (1 - (η * Class49.cosine r x)^2) / 2)]
        nlinarith only [sq_nonneg (η * Class49.cosine r x)]
    apply integral_mono
      (((Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _) hI
    intro x
    have hsq : (η * Class49.cosine r x)^2 ≤ η^2 := by
      rw [← sq_abs (η * Class49.cosine r x), ← sq_abs η]
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (weight_bound η x)
    exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (sq_nonneg _)


end PeriodicAcoustic.Remark158
