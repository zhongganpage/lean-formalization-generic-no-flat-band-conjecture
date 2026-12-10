import PeriodicAcoustic.R090TimeOrbit

/-! The native active primitive divides only retained, genuinely rapid
physical longitude frequencies. -/

noncomputable section

open scoped BigOperators Interval

namespace PeriodicAcoustic.R093

open R090

def activeLongitudeIndex (Q N : ℤ) (l : ℤ × ℤ) : ℤ := l.1*Q+l.2*N

theorem activeLongitudeDivisor_lower {Q N : ℤ} (hN : 0 < N) (l : ℤ × ℤ)
    (hActive : l.2 ≠ 0) (hSide : |(l.1 : ℝ)*(Q : ℝ)| ≤ |(l.2 : ℝ)| * (N : ℝ)/2) :
    Real.pi*(N : ℝ) ≤ ‖timeDivisor (activeLongitudeIndex Q N l)‖ := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hunit : (1 : ℝ) ≤ |(l.2 : ℝ)| := by
    exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr hActive)
  have hNorm : ‖timeDivisor (activeLongitudeIndex Q N l)‖ =
      2*Real.pi*|(l.1 : ℝ)*(Q : ℝ)+(l.2 : ℝ)*(N : ℝ)| := by
    unfold timeDivisor
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
    norm_num [activeLongitudeIndex]
    ring
  have hTri := norm_sub_le ((l.1 : ℝ)*(Q : ℝ)+(l.2 : ℝ)*(N : ℝ)) ((l.1 : ℝ)*(Q : ℝ))
  rw [add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul (l.2 : ℝ),
    abs_of_pos hNR] at hTri
  have hth : (N : ℝ)/2 ≤ |(l.1 : ℝ)*(Q : ℝ)+(l.2 : ℝ)*(N : ℝ)| := by
    have hprod := mul_le_mul_of_nonneg_right hunit hNR.le
    linarith only [hTri,hSide,hprod]
  rw [hNorm]
  calc
    _ = (2*Real.pi)*((N : ℝ)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hth (by positivity)

theorem activePrimitiveCoeff_norm_le {Q N : ℤ} (hN : 0 < N) (l : ℤ × ℤ)
    (hActive : l.2 ≠ 0) (hSide : |(l.1 : ℝ)*(Q : ℝ)| ≤ |(l.2 : ℝ)| * (N : ℝ)/2) (a : ℂ) :
    ‖centeredPrimitiveCoeff a (activeLongitudeIndex Q N l)‖ ≤ ‖a‖/(Real.pi*(N : ℝ)) := by
  have hp : 0 < Real.pi*(N : ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hN)
  have hLow := activeLongitudeDivisor_lower hN l hActive hSide
  have hne : activeLongitudeIndex Q N l ≠ 0 := by
    intro hz
    simp [hz,timeDivisor] at hLow
    exact not_le_of_gt hp hLow
  simp only [centeredPrimitiveCoeff,hne,ite_false,norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hp hLow

/-- Retaining only active rapid labels produces an exact primitive of
the retained source, with the quantitative inverse-`N` coefficient budget. -/
theorem retainedActivePrimitive (S : Finset (ℤ × ℤ)) {Q N : ℤ} (hN : 0 < N)
    (hActive : ∀ l ∈ S, l.2 ≠ 0)
    (hSide : ∀ l ∈ S, |(l.1 : ℝ)*(Q : ℝ)| ≤ |(l.2 : ℝ)| * (N : ℝ)/2)
    (a : ℤ × ℤ → ℂ) (x : ℝ) :
    let primitive := timeOrbitPolynomial S (activeLongitudeIndex Q N)
      (fun l => centeredPrimitiveCoeff (a l) (activeLongitudeIndex Q N l))
    HasDerivAt primitive (timeOrbitPolynomial S (activeLongitudeIndex Q N) a x) x ∧
      ‖primitive x‖ ≤ (∑ l ∈ S, ‖a l‖)/(Real.pi*(N : ℝ)) := by
  dsimp only
  have hNonzero (l : ℤ × ℤ) (hl : l ∈ S) : activeLongitudeIndex Q N l ≠ 0 := by
    intro h
    have hh := activeLongitudeDivisor_lower hN l (hActive l hl) (hSide l hl)
    rw [h] at hh
    simp [timeDivisor] at hh
    have hp : 0 < Real.pi*(N : ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hN)
    exact not_le_of_gt hp hh
  have hRes : resonantMean S (activeLongitudeIndex Q N) a = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp [hNonzero l hl]
  constructor
  · simpa only [hRes,sub_zero] using timeOrbit_centeredPrimitive_derivative S (activeLongitudeIndex Q N) a x
  · unfold timeOrbitPolynomial
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro l hl
    have hwave : ‖timeWave (activeLongitudeIndex Q N l) x‖ = 1 := by
      rw [timeWave_eq_fourier,fourier_apply]
      exact Circle.norm_coe _
    rw [norm_mul,hwave,mul_one]
    exact activePrimitiveCoeff_norm_le hN l (hActive l hl) (hSide l hl) (a l)

/-- Discarded active modes have a large intermediate label. Their total
coefficient norm is controlled by the exponentially weighted budget. -/
theorem discardedActiveCoeff_sum_le (S : Finset (ℤ × ℤ)) {Q N : ℤ}
    (hQ : 0 < Q) (hN : 0 < N) {σ : ℝ} (hσ : 0 ≤ σ)
    (hActive : ∀ l ∈ S, l.2 ≠ 0)
    (hDiscard : ∀ l ∈ S, |(l.2 : ℝ)| * (N : ℝ)/2 ≤ |(l.1 : ℝ)*(Q : ℝ)|)
    (a : ℤ × ℤ → ℂ) :
    (∑ l ∈ S, ‖a l‖) ≤ Real.exp (-σ*((N : ℝ)/(2*(Q : ℝ)))) *
      ∑ l ∈ S, Real.exp (σ*|(l.1 : ℝ)|)*‖a l‖ := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have hunit : (1 : ℝ) ≤ |(l.2 : ℝ)| := by
    exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr (hActive l hl))
  have hlarge := hDiscard l hl
  rw [abs_mul,abs_of_pos hQr] at hlarge
  have hsize : (N : ℝ)/(2*(Q : ℝ)) ≤ |(l.1 : ℝ)| := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hlarge,mul_le_mul_of_nonneg_right hunit hNr.le]
  have hExp : 1 ≤ Real.exp (-σ*((N : ℝ)/(2*(Q : ℝ)))+σ*|(l.1 : ℝ)|) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hsize hσ])
  calc
    ‖a l‖ = 1*‖a l‖ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
    _ = _ := by rw [Real.exp_add,mul_assoc]

/-- Changing to the prepared longitude cancels the native medium factor
in the primitive derivative at the actual inverse point. -/
theorem preparedPrimitive_deriv_of_inverse (F : ℝ → ℂ) (g : ℝ → ℝ)
    (x t m : ℝ) (hmt : m ≠ 0) (ht : g t = x) (P μ : ℂ)
    (hF : HasDerivAt F ((m : ℂ)*(P-μ)) x) (hg : HasDerivAt g m⁻¹ t) :
    HasDerivAt (fun s => F (g s)) (P-μ) t := by
  rw [← ht] at hF
  have h := hF.scomp t hg
  have hCancel : m⁻¹ • ((m : ℂ)*(P-μ)) = P-μ := by
    rw [Complex.real_smul,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hmt),one_mul]
  simpa only [Function.comp_def,hCancel] using h

/-- The inverse medium derivative scales the omitted native contribution
by exactly the reciprocal medium factor. -/
theorem preparedPrimitive_deriv_with_tail (F : ℝ → ℂ) (g : ℝ → ℝ)
    (x t m : ℝ) (hm : m ≠ 0) (ht : g t = x) (P μ ε : ℂ)
    (hF : HasDerivAt F ((m : ℂ)*(P-μ)+ε) x) (hg : HasDerivAt g m⁻¹ t) :
    HasDerivAt (fun s => F (g s)) (P-μ+ε/(m : ℂ)) t := by
  rw [← ht] at hF
  have h := hF.scomp t hg
  have hCancel : m⁻¹ • ((m : ℂ)*(P-μ)+ε) = P-μ+ε/(m : ℂ) := by
    rw [Complex.real_smul,Complex.ofReal_inv,mul_add,← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hm),one_mul,div_eq_mul_inv,mul_comm (m : ℂ)⁻¹ ε]
  simpa only [Function.comp_def,hCancel] using h

theorem preparedActiveDeterminant (P : ℝ → ℂ) {b m : ℝ} (hm : m ≠ 0) (dP : ℂ)
    (hP : HasDerivAt P dP b) :
    HasDerivAt (fun b => ((m : ℂ)*P b)/(m : ℂ)) dP b := by
  have h := (hP.const_mul (m : ℂ)).div_const (m : ℂ)
  simpa only [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hm)] using h

end PeriodicAcoustic.R093
