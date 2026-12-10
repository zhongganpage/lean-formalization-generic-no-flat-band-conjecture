import PeriodicAcoustic.PassiveSliceRayleigh

/-! The zero-mean Poincaré estimate on the passive torus, in its actual
normalized L² Fourier form domain. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus Set
open scoped BigOperators InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev PassiveCoordinate (P : Finset (Fin 3)) := {i : Fin 3 // i ∈ P}
abbrev PassiveIndex (P : Finset (Fin 3)) := PassiveCoordinate P → ℤ
abbrev PassiveL2 (P : Finset (Fin 3)) := Lp ℂ 2 (volume : Measure (PassiveCell P))

def passiveMomentum {P : Finset (Fin 3)} (n : PassiveIndex P) (i : PassiveCoordinate P) : ℝ :=
  2*Real.pi*(n i : ℝ)

/-- Physical unshifted periodic form domain on the passive torus. -/
structure PassiveSobolevVector (P : Finset (Fin 3)) where
  val : PassiveL2 P
  grad : PassiveCoordinate P → PassiveL2 P
  grad_coeff : ∀ i n, mFourierCoeff (grad i) n = (passiveMomentum n i : ℂ)*mFourierCoeff val n

theorem passiveL2_integral_norm_sq {P : Finset (Fin 3)} (f : PassiveL2 P) :
    (∫ y, ‖f y‖^2) = ‖f‖^2 := by
  calc
    _ = ∫ y, RCLike.re (inner ℂ (f y) (f y)) := by
      simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
    _ = RCLike.re (∫ y, inner ℂ (f y) (f y)) := integral_re (L2.integrable_inner f f)
    _ = _ := by
      rw [← L2.inner_def]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

/-- Mean-zero Poincaré inequality on a unit-period passive torus of any of
the allowed dimensions. -/
theorem passiveSobolev_poincare {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (hmean : mFourierCoeff u.val 0 = 0) :
    (2*Real.pi)^2 * ‖u.val‖^2 ≤ ∑ i, ‖u.grad i‖^2 := by
  have hmass := (hasSum_sq_mFourierCoeff u.val).mul_left ((2*Real.pi)^2)
  have hgrad : HasSum (fun n : PassiveIndex P => ∑ i, ‖mFourierCoeff (u.grad i) n‖^2)
      (∑ i, ‖u.grad i‖^2) := by
    simp only [← passiveL2_integral_norm_sq]
    exact hasSum_sum fun i _ => hasSum_sq_mFourierCoeff (u.grad i)
  rw [← passiveL2_integral_norm_sq u.val,← hmass.tsum_eq,← hgrad.tsum_eq]
  apply hmass.summable.tsum_le_tsum _ hgrad.summable
  intro n
  by_cases hn : n = 0
  · rw [hn,hmean,norm_zero,zero_pow two_ne_zero,mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hex : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i,hi⟩ := hex
    have habs : (1 : ℝ) ≤ |(n i : ℝ)| := by
      have hz : (1 : ℤ) ≤ |n i| := Int.add_one_le_iff.mpr (abs_pos.mpr hi)
      exact_mod_cast hz
    have hmul : 2*Real.pi ≤ |passiveMomentum n i| := by
      rw [passiveMomentum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2*Real.pi)
    calc
      _ ≤ ‖mFourierCoeff (u.grad i) n‖^2 := by
        simp only [u.grad_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
        simpa only [mul_pow] using mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hmul 2) (sq_nonneg ‖mFourierCoeff u.val n‖)
      _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg ‖mFourierCoeff (u.grad j) n‖) (Finset.mem_univ i)

/-- Restriction of an ambient reciprocal-lattice index to passive coordinates. -/
def restrictedPassiveIndex (P : Finset (Fin 3)) (n : Index) : PassiveIndex P := fun i => n i

def passiveFourierPolynomial (P : Finset (Fin 3)) (s : PassiveSliceTrialData) : PassiveL2 P :=
  ∑ n ∈ s.1, s.2 n • mFourierBasis (restrictedPassiveIndex P n)

theorem passiveFourierPolynomial_coeff (P : Finset (Fin 3)) (s : PassiveSliceTrialData)
    (r : PassiveIndex P) : mFourierCoeff (passiveFourierPolynomial P s) r =
      ∑ n ∈ s.1, if r = restrictedPassiveIndex P n then s.2 n else 0 := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply]
  simp only [passiveFourierPolynomial,inner_sum,inner_smul_right,
    orthonormal_iff_ite.mp mFourierBasis.orthonormal,mul_ite,mul_one,mul_zero]

theorem passiveFourierPolynomial_ae (P : Finset (Fin 3)) (s : PassiveSliceTrialData) :
    ∀ᵐ y ∂(volume : Measure (PassiveCell P)),
      passiveFourierPolynomial P s y = ∑ n ∈ s.1, s.2 n*mFourier (restrictedPassiveIndex P n) y := by
  have hm (n : Index) : ∀ᵐ y ∂(volume : Measure (PassiveCell P)),
      (s.2 n • (mFourierBasis (restrictedPassiveIndex P n)) : PassiveL2 P) y =
        s.2 n*mFourier (restrictedPassiveIndex P n) y := by
    filter_upwards [Lp.coeFn_smul (s.2 n) (mFourierBasis (restrictedPassiveIndex P n)),
      coeFn_mFourierLp 2 (restrictedPassiveIndex P n)] with y hy hz
    rw [hy,Pi.smul_apply,coe_mFourierBasis,hz,smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s.1 (fun n => s.2 n • mFourierBasis (restrictedPassiveIndex P n)),
    ae_all_iff.mpr hm] with y hy hz
  unfold passiveFourierPolynomial
  rw [hy,Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => hz n

theorem passiveTrialValue_pure (P : Finset (Fin 3)) (s : PassiveSliceTrialData) (y : PassiveCell P) :
    passiveTrialValue P s y = ∑ n ∈ s.1, s.2 n*mFourier (restrictedPassiveIndex P n) y := by
  unfold passiveTrialValue classicalFourierPolynomial
  apply Finset.sum_congr rfl
  intro n _
  rw [mFourier_passiveSliceChart]
  have hzero : mFourier (fun i : {i : Fin 3 // i ∉ P} => n i) (0 : ActiveCell P) = 1 := by
    simp [mFourier]
  rw [hzero,mul_one]
  rfl

def passiveTrialSobolev (P : Finset (Fin 3)) (s : PassiveSliceTrialData) : PassiveSobolevVector P where
  val := passiveFourierPolynomial P s
  grad i := passiveFourierPolynomial P (s.1,fun n => (passiveMomentum (restrictedPassiveIndex P n) i : ℂ)*s.2 n)
  grad_coeff i r := by
    rw [passiveFourierPolynomial_coeff,passiveFourierPolynomial_coeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hr : r = restrictedPassiveIndex P n
    · simp [hr]
    · simp [hr]

theorem passiveTrialSobolev_ae_value (P : Finset (Fin 3)) (s : PassiveSliceTrialData) :
    ∀ᵐ y ∂(volume : Measure (PassiveCell P)),
      (passiveTrialSobolev P s).val y = passiveTrialValue P s y := by
  filter_upwards [passiveFourierPolynomial_ae P s] with y hy
  rw [passiveTrialValue_pure]
  exact hy

theorem passiveTrialSobolev_ae_grad (P : Finset (Fin 3)) (s : PassiveSliceTrialData) (i : PassiveCoordinate P) :
    ∀ᵐ y ∂(volume : Measure (PassiveCell P)),
      (passiveTrialSobolev P s).grad i y = passiveTrialGradient P s y i := by
  let g : PassiveSliceTrialData := (s.1,fun n => (passiveMomentum (restrictedPassiveIndex P n) i : ℂ)*s.2 n)
  filter_upwards [passiveFourierPolynomial_ae P g] with y hy
  have he : passiveTrialGradient P s y i = passiveTrialValue P g y := by
    simp [passiveTrialGradient,classicalFourierGradient,passiveTrialValue,g,momentum,passiveMomentum,restrictedPassiveIndex]
  rw [he,passiveTrialValue_pure]
  exact hy

theorem passiveTrialSobolev_mass (P : Finset (Fin 3)) (s : PassiveSliceTrialData) :
    ‖(passiveTrialSobolev P s).val‖^2 = passiveTrialMass P s := by
  rw [← passiveL2_integral_norm_sq]
  exact integral_congr_ae ((passiveTrialSobolev_ae_value P s).mono
    fun y hy => congrArg (fun z : ℂ => ‖z‖^2) hy)

theorem passiveTrialSobolev_zero_mean (P : Finset (Fin 3)) (s : PassiveRayleighTrial P) :
    mFourierCoeff (passiveTrialSobolev P s.1).val 0 = 0 := by
  simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
  exact (integral_congr_ae (passiveTrialSobolev_ae_value P s.1)).trans s.2.1

end PeriodicAcoustic
