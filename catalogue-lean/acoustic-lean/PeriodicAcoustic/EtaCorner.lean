import PeriodicAcoustic.InertiaRelative
import PeriodicAcoustic.ScalarLeibniz

/-! A phase-corner estimate for the trace-free transverse perturbation.
The two-mode square factor of the transverse weight is independent of
the differentiated coordinate, so the weighted Poincaré estimate has
the same constant as the unweighted one. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

private theorem cosine_bound (r : Index) (x : Cell) : |Class49.cosine r x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)

private theorem alpha_min (x : Cell) : (1:ℝ)/50 ≤ Class49.alpha x := by
  have h1 := (abs_le.mp (cosine_bound (Class49.g 0 1 0) x)).2
  have h2 := (abs_le.mp (cosine_bound (Class49.g 0 1 1) x)).2
  linarith [Class49.alpha_floor x]

/-- A uniform lower ellipticity constant, positive whenever |η| < 1. -/
theorem etaField_elliptic (η : ℝ) : RealElliptic (etaField η) (min (1/50) (1-|η|)) := by
  intro x v
  have hc : |η * Class49.cosine (Class49.g 1 0 0) x| ≤ |η| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (cosine_bound _ x) (abs_nonneg η)
  have h0 := (min_le_left (1/50 : ℝ) (1-|η|)).trans (alpha_min x)
  have h1 : min (1/50 : ℝ) (1-|η|) ≤ 1+η*Class49.cosine (Class49.g 1 0 0) x := by
    exact (min_le_right _ _).trans (by linarith [(abs_le.mp hc).1])
  have h2 : min (1/50 : ℝ) (1-|η|) ≤ 1-η*Class49.cosine (Class49.g 1 0 0) x := by
    exact (min_le_right _ _).trans (by linarith [(abs_le.mp hc).2])
  norm_num [etaField, Fin.sum_univ_three, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  nlinarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (v 1)), mul_le_mul_of_nonneg_right h2 (sq_nonneg (v 2))]

private theorem char_unit (r : Index) (x : Cell) : ‖mFourier r x‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private theorem norm_integral (f : CellL2) : ‖f‖^2 = ∫ x, ‖f x‖^2 :=
  (mass_eq_norm f).symm.trans (mass_fourierCoeff f)

private theorem gap (u : FormVector corner) (j : Fin 3) :
    Real.pi^2 * ‖u.val‖^2 ≤ ‖u.grad j‖^2 := by
  have hg (n : Index) : Real.pi^2 ≤ momentum corner n j^2 := by
    have hi : (1 : ℤ) ≤ (2*n j+1)^2 := by
      have hp := sq_pos_of_ne_zero (show 2*n j+1 ≠ 0 by omega)
      omega
    have hr : (1 : ℝ) ≤ (2*(n j : ℝ)+1)^2 := by exact_mod_cast hi
    have h := mul_le_mul_of_nonneg_left hr (sq_nonneg Real.pi)
    unfold momentum corner
    nlinarith only [h]
  rw [← mass_eq_norm, ← mass_eq_norm, mass, mass, ← tsum_mul_left]
  exact ((hasSum_sq_mFourierCoeff u.val).summable.mul_left _).tsum_le_tsum (fun n => by
    simp only [u.grad_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (hg n) (sq_nonneg _)) (hasSum_sq_mFourierCoeff _).summable

private theorem square_factor (η : ℝ) (hη : |η| ≤ 1) :
    ∃ p q : ℝ, p^2+q^2 = 1 ∧ 2*p*q = η := by
  obtain ⟨hl, hu⟩ := abs_le.mp hη
  have h1 := Real.sq_sqrt (show 0 ≤ 1+η by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1-η by linarith)
  exact ⟨(Real.sqrt (1+η)+Real.sqrt (1-η))/2, (Real.sqrt (1+η)-Real.sqrt (1-η))/2,
    by nlinarith only [h1,h2], by nlinarith only [h1,h2]⟩

private def mulTwo (r : Index) (p q : ℝ) (f : CellL2) : CellL2 :=
  (p:ℂ) • f + (q:ℂ) • characterL2Mul r f

private theorem sq_factor (r : Index) (p q : ℝ) (x : Cell) :
    ‖(p:ℂ) + (q:ℂ)*mFourier r x‖^2 = (p^2+q^2) + 2*p*q*Class49.cosine r x := by
  have hz := congrArg (fun a : ℝ => a^2) (char_unit r x)
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    zero_add, sub_zero, Class49.cosine]
  nlinarith only [congrArg (fun a : ℝ => q^2 * a) hz]

private theorem mulTwo_sq_ae (r : Index) (p q : ℝ) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), ‖mulTwo r p q f x‖^2 =
      ((p^2+q^2)+2*p*q*Class49.cosine r x)*‖f x‖^2 := by
  filter_upwards [Lp.coeFn_add ((p:ℂ) • f) ((q:ℂ) • characterL2Mul r f),
    Lp.coeFn_smul (p:ℂ) f, Lp.coeFn_smul (q:ℂ) (characterL2Mul r f), characterL2Mul_ae r f]
    with x h₁ h₂ h₃ h₄
  change ‖((p:ℂ) • f + (q:ℂ) • characterL2Mul r f : CellL2) x‖^2 = _
  rw [h₁]
  simp only [Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, h₄, ← mul_assoc, ← add_mul,
    norm_mul, mul_pow, sq_factor]

private theorem weighted_integrable (η : ℝ) (hη : |η| ≤ 1) (r : Index) (f : CellL2) :
    Integrable (fun x => (1+η*Class49.cosine r x)*‖f x‖^2) := by
  obtain ⟨p,q,hp,hq⟩ := square_factor η hη
  exact ((Lp.memLp (mulTwo r p q f)).integrable_norm_pow (by decide : 2 ≠ 0)).congr
    (by simpa only [Filter.EventuallyEq, hp,hq] using mulTwo_sq_ae r p q f)

/-- A one-harmonic nonnegative weight independent of direction j preserves
the sharp antiperiodic Poincaré constant in that direction. -/
theorem weighted_corner_gap (η : ℝ) (hη : |η| ≤ 1) (r : Index) (j : Fin 3) (hj : r j = 0)
    (u : FormVector corner) :
    Real.pi^2 * (∫ x, (1+η*Class49.cosine r x)*‖u.val x‖^2) ≤
      ∫ x, (1+η*Class49.cosine r x)*‖u.grad j x‖^2 := by
  obtain ⟨p,q,hp,hq⟩ := square_factor η hη
  let G := (formGraphEquiv corner).symm u
  let w := (p:ℂ) • G + (q:ℂ) • characterGraphMul corner r G
  have h := gap (formGraphEquiv corner w) j
  change Real.pi^2 * ‖formGraphValue corner w‖^2 ≤ ‖formGraphGrad corner j w‖^2 at h
  simp only [w, map_add, map_smul, characterGraphMul_value, characterGraphMul_grad,
    hj, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_smul, add_zero] at h
  change Real.pi^2 * ‖mulTwo r p q u.val‖^2 ≤ ‖mulTwo r p q (u.grad j)‖^2 at h
  have heq (f : CellL2) : ‖mulTwo r p q f‖^2 = ∫ x, (1+η*Class49.cosine r x)*‖f x‖^2 :=
    (norm_integral _).trans (integral_congr_ae (by simpa only [Filter.EventuallyEq, hp,hq] using mulTwo_sq_ae r p q f))
  simpa only [heq] using h

private theorem pairing_eta_floor (η : ℝ) (x : Cell) (a : ℝ) (ha : a ≤ Class49.alpha x) (v : Fin 3 → ℂ) :
    a*‖v 0‖^2 + (1+η*Class49.cosine (Class49.g 1 0 0) x)*‖v 1‖^2 +
      (1+(-η)*Class49.cosine (Class49.g 1 0 0) x)*‖v 2‖^2 ≤
      (pairing (etaField η) x v v).re := by
  have h : ∀ (a : ℝ) (z : ℂ), ((a : ℂ)*inner ℂ z z).re = a*‖z‖^2 := by
    intro a z
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  simp only [pairing, Fin.sum_univ_three, Complex.add_re, h]
  norm_num [etaField, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v 0‖)]

/-- Any lower estimate on the axial energy adds to the exact pair of
transverse corner gaps throughout the shear interval. -/
theorem etaField_corner_floor_of_axial (η : ℝ) (hη : |η| ≤ 1) (u : FormVector corner)
    (a : Cell → ℝ) (hfloor : ∀ x, a x ≤ Class49.alpha x)
    (ha : Integrable (fun x => a x * ‖u.grad 0 x‖^2)) (c : ℝ)
    (h0 : c*‖u.val‖^2 ≤ ∫ x, a x * ‖u.grad 0 x‖^2) :
    (2*Real.pi^2+c)*‖u.val‖^2 ≤ (weakForm (etaField η) u u).re := by
  let r := Class49.g 1 0 0
  let w (s : ℝ) (f : CellL2) := fun x => (1+s*Class49.cosine r x)*‖f x‖^2
  have hnη : |-η| ≤ 1 := by simpa using hη
  have hp := weighted_corner_gap η hη r 1 (by decide +kernel) u
  have hm := weighted_corner_gap (-η) hnη r 2 (by decide +kernel) u
  change Real.pi^2 * (∫ x, w η u.val x) ≤ ∫ x, w η (u.grad 1) x at hp
  change Real.pi^2 * (∫ x, w (-η) u.val x) ≤ ∫ x, w (-η) (u.grad 2) x at hm
  have ht : (∫ x, w η u.val x) + (∫ x, w (-η) u.val x) = 2 * ‖u.val‖^2 := by
    rw [← integral_add (weighted_integrable η hη r _) (weighted_integrable (-η) hnη r _),
      norm_integral, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [w]; ring
  have h1 := weighted_integrable η hη r (u.grad 1)
  have h2 := weighted_integrable (-η) hnη r (u.grad 2)
  have hpair : Integrable (fun x => pairing (etaField η) x (fun i => u.grad i x) (fun i => u.grad i x)) := by
    obtain ⟨b, hb⟩ := (etaField_bounded η).bound
    apply integrable_finsetSum _; intro i _
    apply integrable_finsetSum _; intro j _
    apply (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable ((etaField_bounded η).measurable i j)
    · simpa using hb i j
  have he := integral_mono ((ha.add h1).add h2) hpair.re
    (fun x => pairing_eta_floor η x (a x) (hfloor x) (fun i => u.grad i x))
  change (∫ x, a x*‖u.grad 0 x‖^2 + w η (u.grad 1) x + w (-η) (u.grad 2) x) ≤ _ at he
  rw [integral_add (f := fun x => a x*‖u.grad 0 x‖^2 + w η (u.grad 1) x)
      (g := w (-η) (u.grad 2)) (ha.add h1) h2,
    integral_add (f := fun x => a x*‖u.grad 0 x‖^2) (g := w η (u.grad 1)) ha h1,
    integral_re hpair] at he
  change _ ≤ (weakForm (etaField η) u u).re at he
  nlinarith only [hp, hm, h0, he, congrArg (fun s : ℝ => Real.pi^2*s) ht]

/-- The uniform common corner floor using the pointwise axial minimum. -/
theorem etaField_corner_floor (η : ℝ) (hη : |η| ≤ 1) (u : FormVector corner) :
    (101/50)*Real.pi^2*‖u.val‖^2 ≤ (weakForm (etaField η) u u).re := by
  have ha : Integrable (fun x => (1/50:ℝ) * ‖u.grad 0 x‖^2) :=
    ((Lp.memLp (u.grad 0)).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _
  have h0 := gap u 0
  have h := etaField_corner_floor_of_axial η hη u (fun _ => 1/50) alpha_min ha ((1/50)*Real.pi^2)
    (by rw [integral_const_mul, ← norm_integral]; nlinarith only [h0])
  linarith only [h]

/-- Omission in physical energy for every |η|≤1, witnessed by the same phase. -/
theorem etaField_omitted_corner (η : ℝ) (hη : |η| ≤ 1) (e : ℝ) (he : e < 101/200) :
    ¬ Present (etaField η) corner (Class49.energy e) := by
  rintro ⟨u, hu, hw⟩
  have hb := etaField_corner_floor η hη u
  have hi : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hi] at hb
  have hmass : 0 < Real.pi^2*‖u.val‖^2 := by positivity
  unfold Class49.energy at hb
  nlinarith only [hb, mul_lt_mul_of_pos_right he hmass]

end PeriodicAcoustic.Inertia.R159
