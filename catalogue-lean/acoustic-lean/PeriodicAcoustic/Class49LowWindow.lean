import PeriodicAcoustic.Class49TransverseForm
import Mathlib.Analysis.Real.Pi.Bounds

/-! The transverse comparison and a periodic axial gap exclude an interval
for the literal Class 49 tensor. Its axial-zero slice is exactly free.
All energy bounds in this module are in physical units. -/

noncomputable section
open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class49

attribute [local instance] circleHaarMeasureSpace

def sidePhase : Phase := ![0,Real.pi,Real.pi]

def ZeroAxialMean (f : CellL2) : Prop := ∀ n : Index, n 0 = 0 → mFourierCoeff f n = 0

private theorem norm_int (f : CellL2) : ‖f‖^2 = ∫ x, ‖f x‖^2 :=
  (mass_eq_norm f).symm.trans (mass_fourierCoeff f)

private theorem axial_gap (f G : CellL2) (hm : ZeroAxialMean f)
    (hd : ∀ n, mFourierCoeff G n = ((2*Real.pi*(n 0 : ℝ) : ℝ):ℂ) * mFourierCoeff f n) :
    4*Real.pi^2*‖f‖^2 ≤ ‖G‖^2 := by
  rw [← mass_eq_norm, ← mass_eq_norm, mass, mass, ← tsum_mul_left]
  apply ((hasSum_sq_mFourierCoeff f).summable.mul_left _).tsum_le_tsum _ (hasSum_sq_mFourierCoeff G).summable
  intro n
  rw [hd]
  by_cases hn : n 0 = 0
  · simp [hm n hn]
  have hi : (1:ℤ) ≤ (n 0)^2 := by have h := sq_pos_of_ne_zero hn; omega
  have hr : (1:ℝ) ≤ (n 0 : ℝ)^2 := by exact_mod_cast hi
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg Real.pi)]

private def diff (r : Index) (f : CellL2) := f-characterL2Mul r f

private theorem diff_coeff (r n : Index) (f : CellL2) :
    mFourierCoeff (diff r f) n = mFourierCoeff f n - mFourierCoeff f (n-r) := by
  rw [diff, ← coefficientCLM_apply n (_-_ ), map_sub]
  simp only [coefficientCLM_apply,characterL2Mul_coeff]

private theorem actual_deriv (u : FormVector sidePhase) (n : Index) :
    mFourierCoeff (u.grad 0) n = ((2*Real.pi*(n 0 : ℝ) : ℝ):ℂ)*mFourierCoeff u.val n := by
  simpa [momentum,sidePhase] using u.grad_coeff 0 n

private theorem sq_diff (r : Index) (f : CellL2) :
    ‖diff r f‖^2 = 2 * ∫ x, (1-cosine r x)*‖f x‖^2 := by
  rw [norm_int, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (characterL2Mul r f), characterL2Mul_ae r f] with x hx hg
  change ‖(f-characterL2Mul r f : CellL2) x‖^2 = _
  rw [hx, Pi.sub_apply, hg, ← one_sub_mul, norm_mul, mul_pow]
  have hunit : ‖mFourier r x‖ = 1 := by
    simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe, Finset.prod_const_one]
  have hsq := congrArg (fun a : ℝ => a^2) hunit
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at hsq
  have h : ‖1-mFourier r x‖^2 = 2*(1-cosine r x) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, zero_sub, cosine]
    nlinarith only [hsq]
  rw [h]; ring

private def H (r : Index) (f : CellL2) (x : Cell) := (1-cosine r x)*‖f x‖^2

private theorem hint (r : Index) (f : CellL2) : Integrable (H r f) := by
  apply ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul (c := 2)
  · exact (continuous_const.sub (Complex.continuous_re.comp (mFourier r).continuous)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have hh := (Complex.abs_re_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)
    change |1 - (mFourier r x).re| ≤ 2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).2], by linarith [(abs_le.mp hh).1]⟩

/-- Multiplication by 1−χ preserves the axial mean-zero condition and
commutes with the axial derivative whenever the character is transverse. -/
theorem weighted_axial_gap (u : FormVector sidePhase) (hm : ZeroAxialMean u.val)
    (r : Index) (hr : r 0 = 0) :
    4*Real.pi^2*(∫ x, (1-cosine r x)*‖u.val x‖^2) ≤ ∫ x, (1-cosine r x)*‖u.grad 0 x‖^2 := by
  have hm' : ZeroAxialMean (diff r u.val) := by
    intro n hn
    rw [diff_coeff, hm n hn, hm (n-r) (by simp [hn,hr]), sub_zero]
  have hg (n : Index) : mFourierCoeff (diff r (u.grad 0)) n =
      ((2*Real.pi*(n 0 : ℝ) : ℝ):ℂ)*mFourierCoeff (diff r u.val) n := by
    rw [diff_coeff,diff_coeff,actual_deriv,actual_deriv]
    simp only [Pi.sub_apply, hr, sub_zero, mul_sub]
  have h := axial_gap _ _ hm' hg
  rw [sq_diff,sq_diff] at h
  linarith

private theorem axial_zero_test (u : FormVector sidePhase) (n : Index) (hn : n 0 = 0) :
    weakForm tensor.field (modeVector sidePhase n) u =
      (modeWeight sidePhase n : ℂ) * inner ℂ (modeVector sidePhase n).val u.val := by
  rw [← weakForm_mode_left]
  have hg : (modeVector sidePhase n).grad 0 = 0 := by simp [modeVector,momentum,sidePhase,hn]
  apply integral_congr_ae
  have hz : ∀ᵐ x ∂(volume : Measure Cell), ((modeVector sidePhase n).grad 0) x = 0 := by
    rw [hg]; exact Lp.coeFn_zero ..
  filter_upwards [hz] with x hx
  simp [pairing, Fin.sum_univ_three, field_eq, identityField, hx, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem axial_zero_shell (n : Index) (hn : n 0 = 0) :
    modeWeight sidePhase n = 2*Real.pi^2 ∨ 3*Real.pi^2 ≤ modeWeight sidePhase n := by
  have id : modeWeight sidePhase n = Real.pi^2 * (((2*n 1+1)^2+(2*n 2+1)^2 : ℤ):ℝ) := by
    simp [modeWeight,momentum,sidePhase,Fin.sum_univ_three,hn]
    ring
  have odd (a : ℤ) : 1 ≤ (2*a+1)^2 := by
    have hp := sq_pos_of_ne_zero (show 2*a+1 ≠ 0 by omega); omega
  by_cases h : (2*n 1+1)^2+(2*n 2+1)^2 = 2
  · left; rw [id,h]; norm_num; ring
  · right
    have hs : (3:ℤ) ≤ (2*n 1+1)^2 + (2*n 2+1)^2 := by have := odd (n 1); have := odd (n 2); omega
    rw [id,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (sq_nonneg _)

/-- Possible low-energy eigenvectors off the first free shell have no
axial-zero coefficient, since the two transverse diagonal entries are 1. -/
theorem axial_mean_of_eigen (u : FormVector sidePhase) (E : ℝ) (hE : E < 3*Real.pi^2)
    (hne : E ≠ 2*Real.pi^2)
    (hw : ∀ v, weakForm tensor.field v u = (E:ℂ)*inner ℂ v.val u.val) : ZeroAxialMean u.val := by
  intro n hn
  have h := hw (modeVector sidePhase n)
  rw [axial_zero_test u n hn] at h
  change _ * inner ℂ (mFourierBasis n) u.val = _ * inner ℂ (mFourierBasis n) u.val at h
  rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at h
  by_contra hc
  have he := Complex.ofReal_injective (mul_right_cancel₀ hc h)
  rcases axial_zero_shell n hn with hl|hh
  · exact hne (he.symm.trans hl)
  · linarith

private theorem alpha_integrable (f : CellL2) : Integrable (fun x => alpha x*‖f x‖^2) := by
  obtain ⟨b,hb⟩ := tensor.boundedField.bound
  apply ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul (c := b)
  · simpa only [field_axial] using tensor.boundedField.measurable 0 0
  · simpa only [field_axial, Real.norm_eq_abs] using hb 0 0

theorem diagonal_energy {k : Phase} (u : FormVector k) :
    (weakForm tensor.field u u).re = (∫ x, alpha x*‖u.grad 0 x‖^2) + ‖u.grad 1‖^2 + ‖u.grad 2‖^2 := by
  have he (x : Cell) (v : Fin 3 → ℂ) : pairing tensor.field x v v =
      ((alpha x*‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 : ℝ):ℂ) := by
    simp [pairing, field_eq, Fin.sum_univ_three, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      Complex.mul_conj']
  have h₁ := (Lp.memLp (u.grad 1)).integrable_norm_pow (by decide : 2 ≠ 0)
  have h₂ := (Lp.memLp (u.grad 2)).integrable_norm_pow (by decide : 2 ≠ 0)
  have h01 : Integrable (fun x => alpha x*‖u.grad 0 x‖^2+‖u.grad 1 x‖^2) :=
    (alpha_integrable _).add h₁
  unfold weakForm
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.ofReal_re,integral_add h01 h₂,integral_add (alpha_integrable _) h₁,
    norm_int (u.grad 1),norm_int (u.grad 2)]

private theorem potential_integral (f : CellL2) :
    (∫ x, Transverse.potential x*‖f x‖^2) =
      (4/10)*(∫ x, H (g 0 1 0) f x) + (4/20)*(∫ x, H (g 0 1 1) f x) := by
  let a := fun x => (4/10:ℝ)*H (g 0 1 0) f x
  let b := fun x => (4/20:ℝ)*H (g 0 1 1) f x
  have ha : Integrable a := (hint _ _).const_mul _
  have hb : Integrable b := (hint _ _).const_mul _
  calc
    _ = ∫ x, a x+b x := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp [a,b,H,Transverse.potential]; ring)
    _ = _ := by rw [integral_add ha hb]; simp only [a,b,integral_const_mul]

/-- An axial estimate carrying a separate physical-energy offset and the
entire transverse potential. A stronger resistance proof can replace
the elementary periodic Poincaré offset in this interface. -/
def AxialBudget (c : ℝ) : Prop := ∀ u : FormVector sidePhase, ZeroAxialMean u.val →
  c*‖u.val‖^2+Real.pi^2*(∫ x, Transverse.potential x*‖u.val x‖^2) ≤ ∫ x, alpha x*‖u.grad 0 x‖^2

def alpha2 (x : Cell) : ℝ := 1+(49/50)*cosine (g 2 0 1) x

theorem alpha2_floor (x : Cell) : 1/50 ≤ alpha2 x := by
  have h : |cosine (g 2 0 1) x| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (((mFourier _).norm_coe_le_norm x).trans_eq mFourier_norm)
  unfold alpha2
  linarith [(abs_le.mp h).1]

theorem alpha_retained (x : Cell) :
    alpha2 x + (1-cosine (g 0 1 0) x)/10 + (1-cosine (g 0 1 1) x)/20 ≤ alpha x := by
  have hc (r : Index) : |cosine r x| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)
  have hs : |sine (g 1 1 1) x| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (((mFourier _).norm_coe_le_norm x).trans_eq mFourier_norm)
  have hmix : -(1/2:ℝ) ≤ (3/10)*cosine (g 1 1 0) x+(1/5)*sine (g 1 1 1) x := by
    linarith [(abs_le.mp (hc (g 1 1 0))).1,(abs_le.mp hs).1]
  unfold alpha2 alpha
  nlinarith only [mul_le_mul_of_nonneg_left hmix (sub_nonneg.mpr (abs_le.mp (hc (g 0 1 0))).2)]

theorem alpha2_integrable (f : CellL2) : Integrable (fun x => alpha2 x*‖f x‖^2) := by
  apply ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul (c := 2)
  · exact (continuous_const.add (continuous_const.mul (Complex.continuous_re.comp
      (mFourier (g 2 0 1)).continuous))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have hc : |cosine (g 2 0 1) x| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (((mFourier _).norm_coe_le_norm x).trans_eq mFourier_norm)
    change |1+(49/50)*cosine (g 2 0 1) x| ≤ 2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1],by linarith [(abs_le.mp hc).2]⟩

theorem axial_budget_of_alpha2 (c : ℝ) (hα : ∀ u : FormVector sidePhase, ZeroAxialMean u.val →
    c*‖u.val‖^2 ≤ ∫ x, alpha2 x*‖u.grad 0 x‖^2) : AxialBudget c := by
  intro u hm
  have base := hα u hm
  have w1 := weighted_axial_gap u hm (g 0 1 0) rfl
  have w2 := weighted_axial_gap u hm (g 0 1 1) rfl
  change 4*Real.pi^2*(∫ x, H (g 0 1 0) u.val x) ≤ ∫ x, H (g 0 1 0) (u.grad 0) x at w1
  change 4*Real.pi^2*(∫ x, H (g 0 1 1) u.val x) ≤ ∫ x, H (g 0 1 1) (u.grad 0) x at w2
  let a := fun x => alpha2 x*‖u.grad 0 x‖^2
  let b := fun x => (1/10:ℝ)*H (g 0 1 0) (u.grad 0) x
  let d := fun x => (1/20:ℝ)*H (g 0 1 1) (u.grad 0) x
  have ha : Integrable a := alpha2_integrable _
  have hb : Integrable b := (hint _ _).const_mul _
  have hd : Integrable d := (hint _ _).const_mul _
  have hab : Integrable (fun x => a x+b x) := ha.add hb
  have hpoint (x : Cell) : a x + b x + d x ≤ alpha x*‖u.grad 0 x‖^2 := by
    dsimp [a,b,d,H]
    nlinarith only [mul_le_mul_of_nonneg_right (alpha_retained x) (sq_nonneg ‖u.grad 0 x‖)]
  have h := integral_mono (hab.add hd) (alpha_integrable _) hpoint
  change (∫ x, (a x+b x)+d x) ≤ _ at h
  rw [integral_add hab hd, integral_add ha hb] at h
  simp only [a,b,d,integral_const_mul] at h
  rw [potential_integral]
  linarith only [base,w1,w2,h]

theorem basic_axial_budget : AxialBudget ((4/50)*Real.pi^2) := by
  apply axial_budget_of_alpha2
  intro u hm
  have h := axial_gap u.val (u.grad 0) hm (actual_deriv u)
  rw [norm_int (u.grad 0)] at h
  have hpoint (x : Cell) := mul_le_mul_of_nonneg_right (alpha2_floor x) (sq_nonneg ‖u.grad 0 x‖)
  have hh := integral_mono
    (((Lp.memLp (u.grad 0)).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (1/50:ℝ))
    (alpha2_integrable _) hpoint
  rw [integral_const_mul] at hh
  linarith

/-- A lower estimate on the mean-zero axial sector plus the explicitly
known free zero-axial shell yields two actual omission phases. -/
theorem noFlat_of_axial_budget (c : ℝ) (hc : AxialBudget c) :
    NoFlatOn tensor.field (Set.Iio (min (3*Real.pi^2) (c+(467/200)*Real.pi^2))) := by
  intro E hE
  change E < min (3*Real.pi^2) (c+(467/200)*Real.pi^2) at hE
  have h₃ := lt_of_lt_of_le hE (min_le_left _ _)
  have hlim := lt_of_lt_of_le hE (min_le_right _ _)
  by_cases hfirst : E = 2*Real.pi^2
  · refine ⟨corner,?_⟩
    rw [hfirst,show 2*Real.pi^2 = energy (1/2) by unfold energy; ring]
    exact omitted_corner (1/2) (by norm_num)
  refine ⟨sidePhase,?_⟩
  rintro ⟨u,hu,hw⟩
  have hm := axial_mean_of_eigen u E h₃ hfirst hw
  have hb := hc u hm
  have ht := Transverse.transverse_physical_floor sidePhase rfl rfl u
  have en := diagonal_energy u
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at en
  have hh : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hh] at en
  nlinarith only [hb,ht,en,mul_lt_mul_of_pos_right hlim (show 0 < ‖u.val‖^2 by positivity)]

/-- Unconditional omission for the complete, three-dimensional original
Class 49 tensor. In normalized 4π² units the upper endpoint is 483/800. -/
theorem noFlat_low_483 : NoFlatOn tensor.field (Set.Iio ((483/200)*Real.pi^2)) := by
  have h := noFlat_of_axial_budget _ basic_axial_budget
  have he : min (3*Real.pi^2) ((4/50)*Real.pi^2+(467/200)*Real.pi^2) = (483/200)*Real.pi^2 := by
    rw [min_eq_right (by nlinarith only [sq_nonneg Real.pi])]
    ring
  rwa [he] at h

theorem original_window_of_resistance (hα : ∀ u : FormVector sidePhase, ZeroAxialMean u.val →
    (16*Real.sqrt 99/50)*‖u.val‖^2 ≤ ∫ x, alpha2 x*‖u.grad 0 x‖^2) :
    NoFlatOn tensor.field (Set.Icc 0 (7*Real.pi^2/3+16*Real.sqrt 99/50)) := by
  intro E hE
  apply noFlat_of_axial_budget _ (axial_budget_of_alpha2 _ hα) E
  change E < min _ _
  apply lt_min
  · have hs : Real.sqrt 99 < 10 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 99)]
    have hp : 9 < Real.pi^2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
    linarith [hE.2]
  · nlinarith only [hE.2,sq_pos_of_pos Real.pi_pos]

end PeriodicAcoustic.Class49
