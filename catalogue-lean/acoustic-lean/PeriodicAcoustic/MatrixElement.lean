import PeriodicAcoustic.FreeFibre
import PeriodicAcoustic.TrigTensor

/-! Fourier coefficients of finite conductivities and matrix elements of the weak fibre. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem integral_character (g : Index) :
    (∫ x, mFourier g x) = if g = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3)) (0 : Index) g
  simpa [ContinuousMap.inner_toLp, mFourierLp, mFourier_zero, eq_comm] using h

private theorem integrable_character_multiple (z : ℂ) (g : Index) :
    Integrable (fun x => z * mFourier g x) :=
  (continuous_const.mul (mFourier g).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Total coefficient at a displacement, adding both signs of each stored
mode. This also handles repeated displacements and the zero mode. -/
def TrigTensor.coefficient (A : TrigTensor) (h : Index) (i j : Fin 3) : ℂ :=
  (if h = 0 then (A.background i j : ℂ) else 0) +
    ∑ g ∈ A.frequencies, ((if g = h then A.amplitude g i j else 0) +
      (if -g = h then conj (A.amplitude g i j) else 0))

/-- Opposite Fourier displacements have conjugate matrix entries. -/
theorem TrigTensor.coefficient_neg (A : TrigTensor) (h : Index) (i j : Fin 3) :
    A.coefficient (-h) i j = conj (A.coefficient h i j) := by
  classical
  simp only [coefficient, neg_eq_zero, map_add, map_sum, apply_ite, map_zero,
    Complex.conj_ofReal, Complex.conj_conj, neg_inj]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [neg_eq_iff_eq_neg]
  split_ifs <;> simp [add_comm]

/-- The possible displacements lie in zero and the two signs of the input support. -/
theorem TrigTensor.coefficient_eq_zero_of_outside (A : TrigTensor) (h : Index) (i j : Fin 3)
    (hz : h ≠ 0) (hp : h ∉ A.frequencies) (hn : -h ∉ A.frequencies) :
    A.coefficient h i j = 0 := by
  classical
  simp only [coefficient, ite_eq_right hz, zero_add]
  apply Finset.sum_eq_zero
  intro g hg
  have h₁ : g ≠ h := fun e => hp (e ▸ hg)
  have h₂ : -g ≠ h := fun e => hn (neg_eq_iff_eq_neg.mp e ▸ hg)
  simp [h₁, h₂]

/-- The finite coefficient data agree with the Fourier integral of the materialized tensor. -/
theorem TrigTensor.coefficient_eq_integral (A : TrigTensor) (h : Index) (i j : Fin 3) :
    mFourierCoeff (fun x => (A.field x i j : ℂ)) h = A.coefficient h i j := by
  classical
  simp only [mFourierCoeff, smul_eq_mul]
  simp_rw [mul_comm (mFourier (-h) _) _, A.field_mul_mode]
  let F (g : Index) (x : UnitAddTorus (Fin 3)) :=
    A.amplitude g i j * mFourier (g + -h) x +
    conj (A.amplitude g i j) * mFourier (-g + -h) x
  have hF (g : Index) : Integrable (F g) :=
    (integrable_character_multiple (A.amplitude g i j) (g + -h)).add
      (integrable_character_multiple (conj (A.amplitude g i j)) (-g + -h))
  change (∫ x, (A.background i j : ℂ) * mFourier (-h) x +
    ∑ g ∈ A.frequencies, F g x) = _
  rw [integral_add (integrable_character_multiple _ _) (integrable_finsetSum _ (fun g _ => hF g)),
    integral_finsetSum _ (fun g _ => hF g)]
  dsimp only [F]
  simp_rw [integral_add (integrable_character_multiple _ _) (integrable_character_multiple _ _),
    integral_const_mul, integral_character]
  simp only [add_neg_eq_zero, neg_eq_zero]
  simp [TrigTensor.coefficient, mul_ite]

private theorem mode_pairing_integral (A : TrigTensor) (k : Phase) (m n : Index)
    (v u : FormVector k)
    (hv : ∀ j, ∀ᵐ x ∂(volume : Measure Cell),
      v.grad j x = (momentum k m j : ℂ) * mFourier m x)
    (hu : ∀ j, ∀ᵐ x ∂(volume : Measure Cell),
      u.grad j x = (momentum k n j : ℂ) * mFourier n x) :
    weakForm A.field v u =
      ∑ i, ∑ j, (momentum k m i : ℂ) * A.coefficient (m - n) i j * (momentum k n j : ℂ) := by
  classical
  let P (i j : Fin 3) : ℂ := (momentum k m i : ℂ) * (momentum k n j : ℂ)
  let F (i j : Fin 3) (x : Cell) := P i j * (mFourier (-(m - n)) x * (A.field x i j : ℂ))
  have hF (i j : Fin 3) : Integrable (F i j) :=
    (continuous_const.mul ((mFourier (-(m - n))).continuous.mul
      (Complex.continuous_ofReal.comp (A.field_continuous i j)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hchar : -(m - n) = -m + n := by abel
  calc
    weakForm A.field v u = ∫ x, ∑ i, ∑ j, F i j x := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hv, ae_all_iff.mpr hu] with x hm hn
      unfold pairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [hm, hn, F, P, hchar, mFourier_add, mFourier_neg, RCLike.inner_apply,
        map_mul, Complex.conj_ofReal]
      ring
    _ = ∑ i, ∑ j, ∫ x, F i j x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hF i j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← A.coefficient_eq_integral]
      simp only [F, P, integral_const_mul, mFourierCoeff, smul_eq_mul]
      ring

private theorem modeVector_grad_ae (k : Phase) (n : Index) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell), (modeVector k n).grad j x =
      (momentum k n j : ℂ) * mFourier n x := by
  have hb : ∀ᵐ x ∂(volume : Measure Cell), mFourierBasis (d := Fin 3) n x = mFourier n x := by
    filter_upwards [coeFn_mFourierLp 2 n] with x hx
    simpa only [coe_mFourierBasis] using hx
  filter_upwards [Lp.coeFn_smul (momentum k n j : ℂ) (mFourierBasis (d := Fin 3) n), hb]
    with x h hx
  change ((momentum k n j : ℂ) • mFourierBasis (d := Fin 3) n : CellL2) x = _
  simpa only [Pi.smul_apply, smul_eq_mul, hx] using h

/-- The weak Bloch fibre couples the input mode n to the tested mode m by the
total coefficient at m−n, contracted with their two physical momenta. -/
theorem weakForm_matrix_element (A : TrigTensor) (k : Phase) (m n : Index) :
    weakForm A.field (modeVector k m) (modeVector k n) =
      ∑ i, ∑ j, (momentum k m i : ℂ) * A.coefficient (m - n) i j * (momentum k n j : ℂ) :=
  mode_pairing_integral A k m n _ _ (modeVector_grad_ae k m) (modeVector_grad_ae k n)

end PeriodicAcoustic
