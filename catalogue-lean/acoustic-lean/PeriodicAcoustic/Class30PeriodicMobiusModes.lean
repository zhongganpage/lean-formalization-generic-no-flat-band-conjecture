import PeriodicAcoustic.Class30UpperFourier

/-! Nonnegative Fourier support of the literal Möbius-transformed modes. -/

noncomputable section

open Set Complex

namespace PeriodicAcoustic.Class30

def holomorphicAxialCharacter (z : ℂ) : ℂ := Complex.exp ((2*Real.pi*Complex.I)*z)

theorem holomorphicAxialCharacter_add_one (z : ℂ) :
    holomorphicAxialCharacter (z+1) = holomorphicAxialCharacter z := by
  have hPhase : Complex.exp (2*Real.pi*Complex.I) = 1 := by
    simpa only [Int.cast_one,one_mul] using Complex.exp_int_mul_two_pi_mul_I (1 : ℤ)
  simp only [holomorphicAxialCharacter,mul_add,mul_one,Complex.exp_add,hPhase]

theorem norm_holomorphicAxialCharacter (z : ℂ) :
    ‖holomorphicAxialCharacter z‖ = Real.exp (-(2*Real.pi*z.im)) := by
  unfold holomorphicAxialCharacter
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

def mobiusPeriodicFactor (r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (holomorphicAxialCharacter z+(r : ℂ))^n/(1+(r : ℂ)*holomorphicAxialCharacter z)^(n+1)

theorem mobiusPeriodicFactor_add_one (r : ℝ) (n : ℕ) (z : ℂ) :
    mobiusPeriodicFactor r n (z+1) = mobiusPeriodicFactor r n z := by
  simp only [mobiusPeriodicFactor,holomorphicAxialCharacter_add_one]

private theorem exists_mobiusLowerStrip (r : ℝ) (hr : |r| < 1) :
    ∃ ε > 0, |r| * Real.exp (2*Real.pi*ε) < 1 := by
  let f : ℝ → ℝ := fun ε => |r| * Real.exp (2*Real.pi*ε)
  have hc : Continuous f := by unfold f; fun_prop
  have ho : IsOpen {ε : ℝ | f ε < 1} := isOpen_lt hc continuous_const
  have h0 : (0 : ℝ) ∈ {ε : ℝ | f ε < 1} := by simpa [f] using hr
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨δ/2,by positivity,hball ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg (by positivity)]
  linarith

theorem differentiableOn_mobiusPeriodicFactor (r : ℝ) (n : ℕ) (ε : ℝ)
    (hε : |r| * Real.exp (2*Real.pi*ε) < 1) :
    DifferentiableOn ℂ (mobiusPeriodicFactor r n) {z | -ε < z.im} := by
  let P : ℂ → ℂ := fun z => (holomorphicAxialCharacter z+(r : ℂ))^n
  let Q : ℂ → ℂ := fun z => (1+(r : ℂ)*holomorphicAxialCharacter z)^(n+1)
  have hP : Differentiable ℂ P := by unfold P holomorphicAxialCharacter; fun_prop
  have hQ : Differentiable ℂ Q := by unfold Q holomorphicAxialCharacter; fun_prop
  intro z hz
  have hz' : -(2*Real.pi*z.im) ≤ 2*Real.pi*ε := by
    change -ε < z.im at hz
    nlinarith only [mul_pos (show 0 < 2*Real.pi by positivity) (show 0 < z.im+ε by linarith)]
  have hsmall : ‖(r : ℂ)*holomorphicAxialCharacter z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_holomorphicAxialCharacter]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz') (abs_nonneg r)).trans_lt hε
  have hn : 1+(r : ℂ)*holomorphicAxialCharacter z ≠ 0 := by
    intro h
    have hmul : (r : ℂ)*holomorphicAxialCharacter z = -1 := by
      calc
        _ = (1+(r : ℂ)*holomorphicAxialCharacter z)-1 := by ring
        _ = _ := by rw [h,zero_sub]
    rw [hmul,norm_neg,norm_one] at hsmall
    exact (lt_irrefl _ hsmall)
  exact ((hP z).div (hQ z) (pow_ne_zero _ hn)).differentiableWithinAt

theorem norm_mobiusPeriodicFactor_le_upper (r : ℝ) (n : ℕ) (hr : |r| < 1)
    (z : ℂ) (hz : 0 ≤ z.im) :
    ‖mobiusPeriodicFactor r n z‖ ≤ (1+|r|)^n/(1-|r|)^(n+1) := by
  let u := holomorphicAxialCharacter z
  have hu : ‖u‖ ≤ 1 := by
    change ‖holomorphicAxialCharacter z‖ ≤ 1
    rw [norm_holomorphicAxialCharacter]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hz))
  have hrU : ‖(r : ℂ)*u‖ ≤ |r| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (abs_nonneg r)
  have hDen : 1-|r| ≤ ‖1+(r : ℂ)*u‖ := by
    have h := norm_sub_le (1+(r : ℂ)*u) ((r : ℂ)*u)
    rw [add_sub_cancel_right,norm_one] at h
    linarith only [h,hrU]
  have hNum : ‖u+(r : ℂ)‖ ≤ 1+|r| := by
    have h := add_le_add hu (le_refl ‖(r : ℂ)‖)
    exact (norm_add_le _ _).trans (by simpa only [Complex.norm_real,Real.norm_eq_abs] using h)
  have hd : 0 < 1-|r| := sub_pos.mpr hr
  change ‖(u+(r : ℂ))^n/(1+(r : ℂ)*u)^(n+1)‖ ≤ _
  rw [norm_div,norm_pow,norm_pow]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hNum _) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd _)
    (pow_le_pow_left₀ hd.le hDen _)

/-- The periodic factor of every transformed positive half-integer
mode has no negative integer Fourier coefficients. -/
theorem stripFourierIntegral_mobiusPeriodicFactor_eq_zero_of_negative
    (r : ℝ) (hr : |r| < 1) (n : ℕ) (k : ℤ) (hk : k < 0) :
    Class70.stripFourierIntegral (mobiusPeriodicFactor r n) k = 0 := by
  obtain ⟨ε,hε,hSmall⟩ := exists_mobiusLowerStrip r hr
  have hM : 0 ≤ (1+|r|)^n/(1-|r|)^(n+1) := by
    exact div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hr.le) _)
  exact stripFourierIntegral_eq_zero_of_negative _ ε _ hε hM
    (differentiableOn_mobiusPeriodicFactor r n ε hSmall)
    (fun z _ => mobiusPeriodicFactor_add_one r n z) (norm_mobiusPeriodicFactor_le_upper r n hr) k hk

end PeriodicAcoustic.Class30
