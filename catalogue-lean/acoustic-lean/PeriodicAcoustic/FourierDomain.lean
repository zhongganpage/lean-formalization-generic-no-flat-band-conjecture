import PeriodicAcoustic.WeakFibre

/-! Fourier synthesis for the form domain, including density of finite
Fourier polynomials in the joint topology of the value and shifted gradients. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Reconstruct an L² function from its square-summable complex coefficients. -/
def synthesizeL2 (c : Index → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2) : CellL2 :=
  mFourierBasis.repr.symm ⟨c, memℓp_gen (by simpa using hc)⟩

theorem fourierCoeff_synthesizeL2 (c : Index → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2)
    (n : Index) : mFourierCoeff (synthesizeL2 c hc) n = c n := by
  rw [← mFourierBasis_repr, synthesizeL2, LinearIsometryEquiv.apply_symm_apply]

/-- Synthesize the value and all three shifted gradients in the same fibre. -/
def formVectorOfFourier (k : Phase) (c : Index → ℂ)
    (hc : Summable fun n => ‖c n‖ ^ 2)
    (hg : ∀ j, Summable fun n => ‖(momentum k n j : ℂ) * c n‖ ^ 2) : FormVector k where
  val := synthesizeL2 c hc
  grad j := synthesizeL2 _ (hg j)
  grad_coeff j n := by simp only [fourierCoeff_synthesizeL2]

theorem formVectorOfFourier_val_coeff (k : Phase) (c : Index → ℂ) (hc hg) (n : Index) :
    mFourierCoeff (formVectorOfFourier k c hc hg).val n = c n :=
  fourierCoeff_synthesizeL2 c hc n

theorem formVectorOfFourier_grad_coeff (k : Phase) (c : Index → ℂ) (hc hg) (j : Fin 3)
    (n : Index) : mFourierCoeff ((formVectorOfFourier k c hc hg).grad j) n =
      (momentum k n j : ℂ) * c n := fourierCoeff_synthesizeL2 _ (hg j) n

/-- The Fourier form domain is exactly the class with finite mass and finite
shifted kinetic energy. -/
theorem exists_formVector_iff (k : Phase) (c : Index → ℂ) :
    (∃ u : FormVector k, ∀ n, mFourierCoeff u.val n = c n) ↔
      (Summable fun n => ‖c n‖ ^ 2) ∧
        (Summable fun n => modeWeight k n * ‖c n‖ ^ 2) := by
  constructor
  · rintro ⟨u, hu⟩
    have h : mFourierCoeff u.val = c := funext hu
    exact ⟨h ▸ (hasSum_sq_mFourierCoeff u.val).summable,
      h ▸ (gradient_parseval k u.val u.grad u.grad_coeff).summable⟩
  · rintro ⟨hc, hkin⟩
    have hg (j : Fin 3) : Summable fun n => ‖(momentum k n j : ℂ) * c n‖ ^ 2 := by
      apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hkin
      intro n
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (fun i _ => sq_nonneg (momentum k n i)) (Finset.mem_univ j)) (sq_nonneg _)
    exact ⟨formVectorOfFourier k c hc hg, formVectorOfFourier_val_coeff k c hc hg⟩

/-- The finite polynomial on S with coefficients c. -/
def fourierPolynomial (S : Finset Index) (c : Index → ℂ) : CellL2 :=
  ∑ n ∈ S, c n • mFourierBasis n

theorem fourierCoeff_polynomial (S : Finset Index) (c : Index → ℂ) (n : Index) :
    mFourierCoeff (fourierPolynomial S c) n = if n ∈ S then c n else 0 := by
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  simp only [fourierPolynomial, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp mFourierBasis.orthonormal, mul_ite]
  simp

/-- Truncate the value and every shifted gradient on the same finite set. -/
def truncateFormVector (k : Phase) (S : Finset Index) (u : FormVector k) : FormVector k where
  val := fourierPolynomial S (mFourierCoeff u.val)
  grad j := fourierPolynomial S (mFourierCoeff (u.grad j))
  grad_coeff j n := by
    by_cases hn : n ∈ S <;> simp [fourierCoeff_polynomial, u.grad_coeff, hn]

private theorem tendsto_polynomial (f : CellL2) :
    Tendsto (fun S => fourierPolynomial S (mFourierCoeff f)) atTop (𝓝 f) := by
  change HasSum (fun n => mFourierCoeff f n • mFourierBasis n) f
  simpa only [mFourierBasis_repr] using mFourierBasis.hasSum_repr f

theorem tendsto_truncate_val (k : Phase) (u : FormVector k) :
    Tendsto (fun S => (truncateFormVector k S u).val) atTop (𝓝 u.val) :=
  tendsto_polynomial _

theorem tendsto_truncate_grad (k : Phase) (u : FormVector k) (j : Fin 3) :
    Tendsto (fun S => (truncateFormVector k S u).grad j) atTop (𝓝 (u.grad j)) :=
  tendsto_polynomial _

/-- One net of finite polynomials approximates the value and all three
gradients jointly, in the product of their L² norm topologies. -/
theorem tendsto_truncate_graph (k : Phase) (u : FormVector k) :
    Tendsto (fun S => ((truncateFormVector k S u).val, (truncateFormVector k S u).grad))
      atTop (𝓝 (u.val, u.grad)) :=
  (tendsto_truncate_val k u).prodMk_nhds
    (tendsto_pi_nhds.mpr (tendsto_truncate_grad k u))

end PeriodicAcoustic
