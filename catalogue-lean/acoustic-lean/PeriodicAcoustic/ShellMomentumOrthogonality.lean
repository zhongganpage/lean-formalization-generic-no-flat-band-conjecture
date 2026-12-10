import PeriodicAcoustic.FiniteFourierConjugation
import PeriodicAcoustic.ContrastJoin22

/-! Material eigenspace separation in physical space forces momentum
orthogonality across finite Bloch shells. The two inequalities come from
ordinary and conjugated bilinear products. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- For real symmetric coefficients, gradients with different material
eigenvalues are also orthogonal after conjugating the first gradient. -/
theorem ae_material_gradients_hermitian_orthogonal {A : Field}
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (hab : a ≠ b)
    {k l : Phase} (u : FormVector k) (v : FormVector l)
    (hu : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ j, (A x i j : ℂ) * u.grad j x) = (a : ℂ) * u.grad i x)
    (hv : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ j, (A x i j : ℂ) * v.grad j x) = (b : ℂ) * v.grad i x) :
    ∀ᵐ x ∂(volume : Measure Cell), ∑ i, conj (u.grad i x) * v.grad i x = 0 := by
  filter_upwards [hu,hv] with x hxu hxv
  refine material_eigenvectors_bilinear_orthogonal hsym x hab
    (fun i => conj (u.grad i x)) (fun i => v.grad i x) ?_ hxv
  intro i
  simpa only [map_sum,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) (hxu i)

private theorem momentum_dot_zero_of_unique_pair {k l : Phase} (u : FormVector k) (v : FormVector l)
    (S T : Finset Index) (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0)
    (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0)
    (horth : ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0)
    {n m : Index} (hn : n ∈ S) (hm : m ∈ T)
    (hnc : mFourierCoeff u.val n ≠ 0) (hmc : mFourierCoeff v.val m ≠ 0)
    (hunique : ∀ i ∈ S, ∀ j ∈ T, i+j = n+m → i = n ∧ j = m) :
    ∑ i, momentum k n i * momentum l m i = 0 := by
  have hP : pairedFourierPolynomial S T (shiftedGradientDotCoefficient u v) = 0 := by
    apply Lp.ext
    filter_upwards [shiftedGradientDot_pairedFourierPolynomial_ae u v S T hS hT,horth,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx ho hz
    exact hx.trans (ho.trans hz.symm)
  have hc := pairedFourierPolynomial_coeff_unique S T (shiftedGradientDotCoefficient u v)
    hn hm hunique
  rw [hP,← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply] at hc
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_right hmc)).resolve_right hnc

/-- Orthogonality and an exposed right mode bound each left momentum dot
product above by zero, when the height is compatible with that dot product. -/
theorem momentum_dot_nonpos_of_ae_orthogonal_of_exposed_right {k l : Phase}
    (u : FormVector k) (v : FormVector l) (S T : Finset Index)
    (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0)
    (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0)
    (horth : ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0)
    {m : Index} (hm : m ∈ T) (hmc : mFourierCoeff v.val m ≠ 0)
    (height : Index →+ ℤ)
    (hexposed : ∀ j ∈ T, j ≠ m → height j < height m)
    (hmono : ∀ n n', height n ≤ height n' →
      (∑ i, momentum k n i * momentum l m i) ≤ (∑ i, momentum k n' i * momentum l m i))
    {n : Index} (hnc : mFourierCoeff u.val n ≠ 0) :
    ∑ i, momentum k n i * momentum l m i ≤ 0 := by
  classical
  let S₀ := S.filter fun n => mFourierCoeff u.val n ≠ 0
  have hn : n ∈ S₀ := Finset.mem_filter.mpr ⟨by_contra fun h => hnc (hS n h),hnc⟩
  have hs (j : Index) (hj : j ∉ S₀) : mFourierCoeff u.val j = 0 := by
    by_contra h
    exact hj (Finset.mem_filter.mpr ⟨by_contra fun hjS => h (hS j hjS),h⟩)
  obtain ⟨n₀,hn₀,hmax⟩ := S₀.exists_max_image height ⟨n,hn⟩
  have hunique (i : Index) (hi : i ∈ S₀) (j : Index) (hj : j ∈ T)
      (he : i+j = n₀+m) : i = n₀ ∧ j = m := by
    have hjm : j = m := by
      by_contra hne
      have hh := congrArg height he
      simp only [map_add] at hh
      have hlt := hexposed j hj hne
      have hi' := hmax i hi
      omega
    subst j
    exact ⟨add_right_cancel he,rfl⟩
  have hz := momentum_dot_zero_of_unique_pair u v S₀ T hs hT horth hn₀ hm
    (Finset.mem_filter.mp hn₀).2 hmc hunique
  exact (hmono n n₀ (hmax n hn)).trans_eq hz

private theorem halfShiftMomentum_dot_affine_height (k : Phase)
    (axes : Finset (Fin 3)) (n m : Index) :
    (∑ i, momentum k n i * momentum (halfShiftAxesPhase axes) m i) =
      (2*Real.pi^2)*(halfShiftMomentumHeight axes m n : ℝ) +
        ∑ i, k i * momentum (halfShiftAxesPhase axes) m i := by
  change _ = (2*Real.pi^2) * ((∑ i, halfShiftMomentumIndex axes m i * n i : ℤ) : ℝ) + _
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [halfShiftAxes_momentum]
  simp only [momentum]
  ring

private theorem momentum_dot_nonpos_of_halfShift_orthogonal {k : Phase}
    {axes : Finset (Fin 3)} {s : ℤ}
    (u : FormVector k) (v : FormVector (halfShiftAxesPhase axes)) (S T : Finset Index)
    (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0) (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0)
    (hShell : ∀ m ∈ T, halfShiftAxesFreeLevel axes m = s)
    (horth : ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0)
    {n m : Index} (hnc : mFourierCoeff u.val n ≠ 0) (hmc : mFourierCoeff v.val m ≠ 0) :
    ∑ i, momentum k n i * momentum (halfShiftAxesPhase axes) m i ≤ 0 := by
  have hm : m ∈ T := by by_contra h; exact hmc (hT m h)
  apply momentum_dot_nonpos_of_ae_orthogonal_of_exposed_right
    u v S T hS hT horth hm hmc (halfShiftMomentumHeight axes m) ?_ ?_ hnc
  · intro j hj hjm
    exact halfShiftMomentumHeight_lt_of_same_level ((hShell j hj).trans (hShell m hm).symm) hjm
  · intro p q hpq
    rw [halfShiftMomentum_dot_affine_height,halfShiftMomentum_dot_affine_height]
    gcongr

/-- Two finite waves admitting both bilinear and Hermitian orthogonality
have perpendicular momenta in every pair of their nonzero Fourier modes,
provided the right wave lies on one half-shift shell. -/
theorem momentum_dot_eq_zero_of_halfShift_finite_orthogonality {k : Phase}
    {axes : Finset (Fin 3)} {s : ℤ}
    (u : FormVector k) (v : FormVector (halfShiftAxesPhase axes)) (S T : Finset Index)
    (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0) (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0)
    (hShell : ∀ m ∈ T, halfShiftAxesFreeLevel axes m = s)
    (hbil : ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0)
    (hherm : ∀ᵐ x ∂(volume : Measure Cell), ∑ i, conj (u.grad i x) * v.grad i x = 0)
    {n m : Index} (hnc : mFourierCoeff u.val n ≠ 0) (hmc : mFourierCoeff v.val m ≠ 0) :
    ∑ i, momentum k n i * momentum (halfShiftAxesPhase axes) m i = 0 := by
  let w := finiteFourierConjugateFormVector u S
  have horth' : ∀ᵐ x ∂(volume : Measure Cell), ∑ i, w.grad i x * v.grad i x = 0 := by
    filter_upwards [ae_all_iff.mpr (finiteFourierConjugateFormVector_grad_ae u S hS),hherm]
      with x hx hh
    simp only [w,hx,neg_mul,Finset.sum_neg_distrib,hh,neg_zero]
  have hn : n ∈ S := by by_contra h; exact hnc (hS n h)
  have hnc' : mFourierCoeff w.val (-n) ≠ 0 := by
    rw [show w = finiteFourierConjugateFormVector u S from rfl,
      finiteFourierConjugateFormVector_coeff_neg u S hn]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hnc
  have hneg := momentum_dot_nonpos_of_halfShift_orthogonal w v (reflectedFourierSupport S) T
    (finiteFourierConjugateFormVector_support u S) hT hShell horth' hnc' hmc
  simp only [momentum_neg_phase_neg_index,neg_mul,Finset.sum_neg_distrib,neg_nonpos] at hneg
  exact le_antisymm
    (momentum_dot_nonpos_of_halfShift_orthogonal u v S T hS hT hShell hbil hnc hmc) hneg

/-- Distinct material saturation values give perpendicular momenta in
every nonzero mode pair, with one wave on a single half-shift shell. -/
theorem momentum_dot_eq_zero_of_halfShift_material_shells {A : Field}
    {k : Phase} {axes : Finset (Fin 3)} {s : ℤ} {a b : ℝ}
    (u : FormVector k) (v : FormVector (halfShiftAxesPhase axes)) (S T : Finset Index)
    (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0) (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0)
    (hShell : ∀ m ∈ T, halfShiftAxesFreeLevel axes m = s)
    (hsym : ∀ x i j, A x i j = A x j i) (hab : a ≠ b)
    (hu : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ j, (A x i j : ℂ) * u.grad j x) = (a : ℂ) * u.grad i x)
    (hv : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ j, (A x i j : ℂ) * v.grad j x) = (b : ℂ) * v.grad i x)
    {n m : Index} (hnc : mFourierCoeff u.val n ≠ 0) (hmc : mFourierCoeff v.val m ≠ 0) :
    ∑ i, momentum k n i * momentum (halfShiftAxesPhase axes) m i = 0 :=
  momentum_dot_eq_zero_of_halfShift_finite_orthogonality u v S T hS hT hShell
    (ae_material_gradients_bilinear_orthogonal hsym hab u v hu hv)
    (ae_material_gradients_hermitian_orthogonal hsym hab u v hu hv) hnc hmc

end PeriodicAcoustic
