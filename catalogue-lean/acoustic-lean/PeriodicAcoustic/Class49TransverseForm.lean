import PeriodicAcoustic.Class49Transverse
import PeriodicAcoustic.Class49
import PeriodicAcoustic.ScalarLeibniz

/-! A positive Fourier weight estimates the physical transverse Rayleigh
form. Infinite Fourier tails are kept by summing the two weighted ends of
each edge using Parseval. -/

noncomputable section
open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class49.Transverse

attribute [local instance] circleHaarMeasureSpace

private def ρ (n : Index) : ℝ := weight (n 1) (n 2)

private theorem rho_pos (n : Index) : 0 < ρ n := by
  unfold ρ
  exact_mod_cast (show 0 < weight (n 1) (n 2) by linarith [(weight_bounds (n 1) (n 2)).1])

private def endpoint (c : Index → ℂ) (r n : Index) : ℝ := ρ (n+r)/ρ n * ‖c n‖^2

private theorem endpoint_summable (c : Index → ℂ) (hc : Summable (fun n => ‖c n‖^2))
    (r : Index) : Summable (endpoint c r) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (div_nonneg (rho_pos _).le (rho_pos _).le)
    (sq_nonneg _)) (fun n => ?_) (hc.mul_left 5769)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (div_le_iff₀ (rho_pos n)).mpr
  have h1 : (1 : ℝ) ≤ ρ n := by unfold ρ; exact_mod_cast (weight_bounds (n 1) (n 2)).1
  have h2 : ρ (n+r) ≤ 5769 := by unfold ρ; exact_mod_cast (weight_bounds ((n+r) 1) ((n+r) 2)).2
  linarith

private theorem double_edge (c : Index → ℂ) (r n : Index) :
    2*(conj (c n)*c (n-r)).re ≤ endpoint c (-r) n + endpoint c r (n-r) := by
  have hp := rho_pos n
  have hq := rho_pos (n-r)
  have h := Complex.re_le_norm (conj (c n) * c (n-r))
  simp only [norm_mul, Complex.norm_conj] at h
  unfold endpoint
  simp only [← sub_eq_add_neg, sub_add_cancel]
  field_simp [hp, hq]
  nlinarith only [sq_nonneg (ρ (n-r)*‖c n‖ - ρ n*‖c (n-r)‖),
    mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)]

theorem cross_sum (f : CellL2) (r : Index) :
    HasSum (fun n => (conj (mFourierCoeff f n)*mFourierCoeff f (n-r)).re)
       ((inner ℂ f (characterL2Mul r f)).re) := by
  have h := RCLike.hasSum_re ℂ (hasSum_prod_mFourierCoeff f (characterL2Mul r f))
  simpa only [RCLike.re_eq_complex_re, characterL2Mul_coeff, L2.inner_def, RCLike.inner_apply'] using h

private theorem sum_mono {v w : Index → ℝ} {V W : ℝ}
    (hv : HasSum v V) (hw : HasSum w W) (h : ∀ n, v n ≤ w n) : V ≤ W := by
  rw [← hv.tsum_eq, ← hw.tsum_eq]
  exact hv.summable.tsum_le_tsum h hw.summable

private theorem edge_bound (f : CellL2) (r : Index) :
    2*(inner ℂ f (characterL2Mul r f)).re ≤
      (∑' n, endpoint (mFourierCoeff f) (-r) n) + (∑' n, endpoint (mFourierCoeff f) r n) := by
  let c := mFourierCoeff f
  have he (s : Index) := (endpoint_summable c (hasSum_sq_mFourierCoeff f).summable s).hasSum
  have hh : HasSum (fun n => endpoint c r (n-r)) (∑' n, endpoint c r n) := by
    simpa [sub_eq_add_neg, Function.comp_def] using ((Equiv.addRight (-r)).hasSum_iff.mpr (he r))
  exact sum_mono ((cross_sum f r).mul_left 2) ((he (-r)).add hh) (fun n => double_edge c r n)

private def kineticFactor (n : Index) : ℝ := (2*(n 1 : ℝ)+1)^2+(2*(n 2 : ℝ)+1)^2

private theorem row_real (c : Index → ℂ) (n : Index) :
    (467/200)*‖c n‖^2 ≤ (kineticFactor n + 3/5)*‖c n‖^2 -
      (endpoint c (g 0 1 0) n + endpoint c (-(g 0 1 0)) n)/5 -
      (endpoint c (g 0 1 1) n + endpoint c (-(g 0 1 1)) n)/10 := by
  have hr := row_passes (n 1) (n 2)
  unfold rowTest at hr
  have hcast : (467:ℝ)*weight (n 1) (n 2) ≤
      (200*kineticFactor n+120)*weight (n 1) (n 2) -
      40*((weight (n 1+1) (n 2):ℝ)+weight (n 1-1) (n 2)) -
      20*((weight (n 1+1) (n 2+1):ℝ)+weight (n 1-1) (n 2-1)) := by
    unfold kineticFactor
    exact_mod_cast hr
  unfold endpoint
  have hp := rho_pos n
  field_simp [hp]
  simp only [ρ, Pi.add_apply, Pi.neg_apply, show g 0 1 0 1 = 1 from rfl,
    show g 0 1 0 2 = 0 from rfl, show g 0 1 1 1 = 1 from rfl,
    show g 0 1 1 2 = 1 from rfl, add_zero, neg_zero, ← sub_eq_add_neg]
  nlinarith only [mul_le_mul_of_nonneg_right hcast (sq_nonneg ‖c n‖)]

theorem sq_sum (f : CellL2) : HasSum (fun n => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
  have h := hasSum_sq_mFourierCoeff f
  rwa [← mass_fourierCoeff, mass_eq_norm] at h

private theorem kinetic_sum (k : Phase) (hk₁ : k 1 = Real.pi) (hk₂ : k 2 = Real.pi) (u : FormVector k) :
    HasSum (fun n => kineticFactor n * ‖mFourierCoeff u.val n‖^2)
      ((1/Real.pi^2)*(‖u.grad 1‖^2+‖u.grad 2‖^2)) := by
  apply (((sq_sum (u.grad 1)).add (sq_sum (u.grad 2))).mul_left (1/Real.pi^2)).congr_fun
  intro n
  simp only [u.grad_coeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    momentum, hk₁, hk₂, kineticFactor]
  field_simp

/-- Full infinite-dimensional transverse form estimate. The real inner products
are expectations of the two torus characters, whose real parts are cosines.
The axial phase and all axial Fourier coefficients are arbitrary. -/
theorem transverse_fourier_floor (k : Phase) (hk₁ : k 1 = Real.pi) (hk₂ : k 2 = Real.pi)
    (u : FormVector k) :
    (467/200)*Real.pi^2*‖u.val‖^2 ≤ ‖u.grad 1‖^2+‖u.grad 2‖^2 +
      Real.pi^2*((3/5)*‖u.val‖^2 - (2/5)*(inner ℂ u.val (characterL2Mul (g 0 1 0) u.val)).re -
        (1/5)*(inner ℂ u.val (characterL2Mul (g 0 1 1) u.val)).re) := by
  let c := mFourierCoeff u.val
  have endSum (r : Index) := (endpoint_summable c (sq_sum u.val).summable r).hasSum
  have kin := kinetic_sum k hk₁ hk₂ u
  have summed := ((kin.add ((sq_sum u.val).mul_left (3/5:ℝ))).sub
    (((endSum (g 0 1 0)).add (endSum (-(g 0 1 0)))).mul_left (1/5:ℝ))).sub
    (((endSum (g 0 1 1)).add (endSum (-(g 0 1 1)))).mul_left (1/10:ℝ))
  have hr := sum_mono ((sq_sum u.val).mul_left (467/200:ℝ)) summed (fun n => by
    dsimp only [c]
    convert row_real (mFourierCoeff u.val) n using 1
    ring)
  have h1 := edge_bound u.val (g 0 1 0)
  have h2 := edge_bound u.val (g 0 1 1)
  dsimp only [c] at hr
  have hv : (467/200)*‖u.val‖^2 ≤ (1/Real.pi^2)*(‖u.grad 1‖^2+‖u.grad 2‖^2) +
      (3/5)*‖u.val‖^2 - (2/5)*(inner ℂ u.val (characterL2Mul (g 0 1 0) u.val)).re -
      (1/5)*(inner ℂ u.val (characterL2Mul (g 0 1 1) u.val)).re := by linarith only [hr,h1,h2]
  have hm := mul_le_mul_of_nonneg_left hv (sq_nonneg Real.pi)
  field_simp [Real.pi_ne_zero] at hm
  nlinarith only [hm]

theorem char_inner (f : CellL2) (r : Index) :
    (inner ℂ f (characterL2Mul r f)).re = ∫ x, cosine r x * ‖f x‖^2 := by
  change RCLike.re (∫ x, inner ℂ (f x) (characterL2Mul r f x)) = _
  rw [← integral_re (L2.integrable_inner f (characterL2Mul r f))]
  apply integral_congr_ae
  filter_upwards [characterL2Mul_ae r f] with x hx
  change (inner ℂ (f x) (characterL2Mul r f x)).re = _
  rw [hx, ← smul_eq_mul, inner_smul_right]
  simp [cosine, Complex.mul_re, ← Complex.ofReal_pow]

theorem cos_integrable (r : Index) (f : CellL2) :
    Integrable (fun x => cosine r x * ‖f x‖^2) := by
  apply ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul (c := 1)
  · exact (Complex.continuous_re.comp (mFourier r).continuous).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (Complex.abs_re_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)

/-- The literal transverse potential in Class 49, in units of π². -/
def potential (x : Cell) : ℝ := 4*((1-cosine (g 0 1 0) x)/10 + (1-cosine (g 0 1 1) x)/20)

/-- The full physical lower bound for the comparison potential, on the
original unit torus with unrestricted axial Fourier dependence. -/
theorem transverse_physical_floor (k : Phase) (hk₁ : k 1 = Real.pi) (hk₂ : k 2 = Real.pi)
    (u : FormVector k) :
    (467/200)*Real.pi^2*‖u.val‖^2 ≤ ‖u.grad 1‖^2 + ‖u.grad 2‖^2 +
      Real.pi^2 * ∫ x, potential x * ‖u.val x‖^2 := by
  have hr := transverse_fourier_floor k hk₁ hk₂ u
  rw [char_inner, char_inner] at hr
  have hi := (Lp.memLp u.val).integrable_norm_pow (by decide : 2 ≠ 0)
  have hnorm := (mass_fourierCoeff u.val).symm.trans (mass_eq_norm u.val)
  have pot : (∫ x, potential x * ‖u.val x‖^2) =
      (3/5)*‖u.val‖^2 - (2/5)*(∫ x, cosine (g 0 1 0) x * ‖u.val x‖^2) -
        (1/5)*(∫ x, cosine (g 0 1 1) x * ‖u.val x‖^2) := by
    let a := fun x : Cell => (3/5:ℝ)*‖u.val x‖^2
    let b := fun x : Cell => (2/5:ℝ)*(cosine (g 0 1 0) x*‖u.val x‖^2)
    let d := fun x : Cell => (1/5:ℝ)*(cosine (g 0 1 1) x*‖u.val x‖^2)
    have ha : Integrable a := hi.const_mul _
    have hb : Integrable b := (cos_integrable _ _).const_mul _
    have hd : Integrable d := (cos_integrable _ _).const_mul _
    have hab : Integrable (fun x => a x - b x) := ha.sub hb
    calc
      _ = ∫ x, (a x-b x)-d x := integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp [a,b,d,potential]; ring)
      _ = (∫ x, a x-b x) - ∫ x, d x := integral_sub hab hd
      _ = _ := by rw [integral_sub ha hb]; simp only [a,b,d, integral_const_mul, hnorm]
  rwa [pot]

end PeriodicAcoustic.Class49.Transverse
