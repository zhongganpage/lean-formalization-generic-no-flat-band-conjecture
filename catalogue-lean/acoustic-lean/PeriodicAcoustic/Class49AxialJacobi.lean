import PeriodicAcoustic.Class49LowWindow

/-! The half-period harmonic shifts the axial Fourier label by two.
An oriented Young inequality for those edges gives a quantitative
axial gap directly on the full three-dimensional weak fibre. -/

noncomputable section
open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class49.Jacobi

attribute [local instance] circleHaarMeasureSpace

private def d := g 2 0 1

-- The two edge costs at label a. Zero edges disappear after differentiation.
private def down (a : ℤ) : ℝ :=
  if a=0 ∨ a=2 then 0 else if a=1 then 1 else if a<0 then 4323/5000 else 5000/4323

private def up (a : ℤ) := down (-a)

private theorem bounds (a : ℤ) : 0 ≤ down a ∧ down a ≤ 2 := by
  unfold down
  split_ifs <;> norm_num

private theorem inverse (a : ℤ) (h0 : a ≠ 0) (h2 : a ≠ 2) : down a * up (a-2) = 1 := by
  unfold up down
  split_ifs <;> first | omega | norm_num

private theorem row (a : ℤ) (ha : a ≠ 0) :
    (17269/200000 : ℝ) ≤ (1-(49/100)*(down a+up a))*(a:ℝ)^2 := by
  by_cases h : -2 ≤ a ∧ a ≤ 2
  · obtain ⟨hl,hr⟩ := h
    interval_cases a <;> norm_num [down,up] at *
  · have hs : (9:ℝ) ≤ (a:ℝ)^2 := by
      have hI : (9:ℤ) ≤ a^2 := by
        rcases (show a ≤ -3 ∨ 3 ≤ a by omega) with hn | hp
        · nlinarith only [mul_nonneg (show 0 ≤ -a-3 by omega) (show 0 ≤ -a+3 by omega)]
        · nlinarith only [mul_nonneg (show 0 ≤ a-3 by omega) (show 0 ≤ a+3 by omega)]
      exact_mod_cast hI
    have ht : down a + up a = 4323/5000 + 5000/4323 := by
      unfold up down
      split_ifs <;> first | omega | norm_num
    rw [ht]
    linarith only [hs]

private theorem sum_mono {v w : Index → ℝ} {V W : ℝ}
    (hv : HasSum v V) (hw : HasSum w W) (h : ∀ n, v n ≤ w n) : V ≤ W := by
  rw [← hv.tsum_eq, ← hw.tsum_eq]
  exact hv.summable.tsum_le_tsum h hw.summable

private theorem part_sum (b : ℤ → ℝ) (hb : ∀ a, 0 ≤ b a ∧ b a ≤ 2) (f : CellL2) :
    Summable (fun n : Index => b (n 0)*‖mFourierCoeff f n‖^2) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hb (n 0)).1 (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (hb (n 0)).2 (sq_nonneg _))
    ((Transverse.sq_sum f).summable.mul_left 2)

private theorem neg_edge (F : Index → ℂ) (hz : ∀ n, n 0 = 0 → F n = 0) (n : Index) :
    -2*(conj (F n)*F (n-d)).re ≤ down (n 0)*‖F n‖^2 + up ((n-d) 0)*‖F (n-d)‖^2 := by
  have hd : (n-d) 0 = n 0 - 2 := rfl
  have hh : -(conj (F n)*F (n-d)).re ≤ ‖F n‖*‖F (n-d)‖ := by
    have z := (abs_le.mp (Complex.abs_re_le_norm (conj (F n)*F (n-d)))).1
    simpa [norm_mul] using neg_le_neg z
  by_cases h0 : n 0 = 0
  · rw [hz n h0]
    simp only [map_zero,zero_mul,Complex.zero_re,mul_zero,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_add]
    exact mul_nonneg (bounds _).1 (sq_nonneg _)
  by_cases h2 : n 0 = 2
  · rw [hz (n-d) (by rw [hd,h2]; decide)]
    simp only [mul_zero,Complex.zero_re,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    exact mul_nonneg (bounds _).1 (sq_nonneg _)
  rw [hd]
  have inv := inverse (n 0) h0 h2
  have hp : 0 < down (n 0) := lt_of_le_of_ne (bounds _).1 (by intro h; rw [← h,zero_mul] at inv; norm_num at inv)
  have hq : up (n 0-2) = 1/down (n 0) := (eq_div_iff hp.ne').mpr (by rwa [mul_comm])
  rw [hq]
  field_simp [hp]
  nlinarith only [mul_le_mul_of_nonneg_left hh hp.le,sq_nonneg (down (n 0)*‖F n‖-‖F (n-d)‖)]

private theorem integrated_edge (f : CellL2) (hz : ZeroAxialMean f) :
    -2*(inner ℂ f (characterL2Mul d f)).re ≤
      (∑' n : Index, down (n 0)*‖mFourierCoeff f n‖^2) + (∑' n : Index, up (n 0)*‖mFourierCoeff f n‖^2) := by
  have hd := (part_sum down bounds f).hasSum
  have hu := (part_sum up (fun a => bounds (-a)) f).hasSum
  have hs : HasSum (fun n : Index => up ((n-d) 0)*‖mFourierCoeff f (n-d)‖^2)
      (∑' n : Index, up (n 0)*‖mFourierCoeff f n‖^2) := by
    simpa [Function.comp_def,sub_eq_add_neg] using ((Equiv.addRight (-d)).hasSum_iff.mpr hu)
  exact sum_mono ((Transverse.cross_sum f d).mul_left (-2)) (hd.add hs) (neg_edge _ hz)

private theorem deriv (u : FormVector sidePhase) (n : Index) : mFourierCoeff (u.grad 0) n =
    ((2*Real.pi*(n 0 : ℝ) : ℝ):ℂ) * mFourierCoeff u.val n := by
  simpa [momentum,sidePhase] using u.grad_coeff 0 n

/-- The true axial coefficient α₂ recovers more than the half-period
resistance constant, for all transverse Fourier labels simultaneously. -/
theorem alpha2_energy_refined (u : FormVector sidePhase) (hm : ZeroAxialMean u.val) :
    ((17269/200000)*4*Real.pi^2)*‖u.val‖^2 ≤ ∫ x, alpha2 x*‖u.grad 0 x‖^2 := by
  let G := u.grad 0
  have hG (n : Index) : mFourierCoeff G n = ((2*Real.pi*(n 0 : ℝ) : ℝ):ℂ)*mFourierCoeff u.val n :=
    deriv u n
  have hg : ZeroAxialMean G := fun n hn => by simp [hG,hn]
  have hD := (part_sum down bounds G).hasSum
  have hU := (part_sum up (fun a => bounds (-a)) G).hasSum
  have hs := (Transverse.sq_sum G).sub ((hD.add hU).mul_left (49/100:ℝ))
  have hq := sum_mono ((Transverse.sq_sum u.val).mul_left ((17269/200000)*4*Real.pi^2)) hs (fun n => by
    by_cases hn : n 0 = 0
    · simp [hm n hn,hg n hn]
    rw [hG]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right (row _ hn)
      (show 0 ≤ Real.pi^2*‖mFourierCoeff u.val n‖^2 by positivity)])
  have he := integrated_edge G hg
  have hp : (∫ x, alpha2 x*‖G x‖^2) = ‖G‖^2 + (49/50)*(inner ℂ G (characterL2Mul d G)).re := by
    rw [Transverse.char_inner]
    have hi := (Lp.memLp G).integrable_norm_pow (by decide : 2 ≠ 0)
    have hn := (mass_fourierCoeff G).symm.trans (mass_eq_norm G)
    calc
      _ = ∫ x, ‖G x‖^2+(49/50)*(cosine d x*‖G x‖^2) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by unfold alpha2 d; ring)
      _ = _ := by rw [integral_add hi ((Transverse.cos_integrable d G).const_mul _),integral_const_mul,hn]
  change _ ≤ ∫ x, alpha2 x*‖G x‖^2
  rw [hp]
  linarith only [hq,he]

theorem alpha2_energy (u : FormVector sidePhase) (hm : ZeroAxialMean u.val) :
    ((1723/20000)*4*Real.pi^2)*‖u.val‖^2 ≤ ∫ x, alpha2 x*‖u.grad 0 x‖^2 := by
  apply le_trans _ (alpha2_energy_refined u hm)
  nlinarith only [mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖u.val‖)]

theorem offset_exceeds_resistance :
    16*Real.sqrt 99/50 < (1723/20000)*4*Real.pi^2 := by
  have hs : Real.sqrt 99 < 10 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 99)]
  have hp : (3.14:ℝ)^2 < Real.pi^2 := by
    nlinarith only [Real.pi_gt_d2, sq_nonneg (Real.pi-3.14)]
  linarith

/-- All physical energies e=E/(4π²)<0.6699 are omitted by one of two
explicit real phases. -/
theorem noFlat_low_6699 : NoFlatOn tensor.field (Set.Iio ((6699/2500)*Real.pi^2)) := by
  have h := noFlat_of_axial_budget _ (axial_budget_of_alpha2 _ alpha2_energy)
  have he : min (3*Real.pi^2) ((1723/20000)*4*Real.pi^2+(467/200)*Real.pi^2) =
      (6699/2500)*Real.pi^2 := by
    rw [min_eq_right (by nlinarith only [sq_nonneg Real.pi])]
    ring
  rwa [he] at h

/-- In particular the stated closed Class 49 lower window is certified,
including its endpoint with the half-period resistance constant. -/
theorem original_window : NoFlatOn tensor.field (Set.Icc 0 (7*Real.pi^2/3+16*Real.sqrt 99/50)) := by
  apply original_window_of_resistance
  intro u hm
  exact (mul_le_mul_of_nonneg_right offset_exceeds_resistance.le (sq_nonneg _)).trans (alpha2_energy u hm)

/-- The refined row comparison gives e < 134019/200000 = 0.670095
in normalized units e=E/(4π²). -/
theorem noFlat_refined : NoFlatOn tensor.field (Set.Iio ((134019/50000)*Real.pi^2)) := by
  have h := noFlat_of_axial_budget _ (axial_budget_of_alpha2 _ alpha2_energy_refined)
  have he : min (3*Real.pi^2) ((17269/200000)*4*Real.pi^2+(467/200)*Real.pi^2) =
      (134019/50000)*Real.pi^2 := by
    rw [min_eq_right (by nlinarith only [sq_nonneg Real.pi])]
    ring
  rwa [he] at h

/-- A closed, round-number window e∈[0,0.67] for the literal tensor. -/
theorem noFlat_closed_067 : NoFlatOn tensor.field (Set.Icc 0 (energy (67/100))) := by
  intro E hE
  apply noFlat_refined E
  change E < (134019/50000)*Real.pi^2
  have he := hE.2
  unfold energy at he
  nlinarith only [he,sq_pos_of_pos Real.pi_pos]

end PeriodicAcoustic.Class49.Jacobi
