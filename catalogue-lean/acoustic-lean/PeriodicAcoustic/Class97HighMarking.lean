import PeriodicAcoustic.Class35AxialSectors
import PeriodicAcoustic.Class97ReflectionDenominators
import PeriodicAcoustic.GenericMeanPath
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Exact separated carrier coefficients in every lattice marking. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open Class31
open private coeff_mul_axial_character coeff_add_continuous from PeriodicAcoustic.Class35AxialSectors

attribute [local instance] circleHaarMeasureSpace

def markingCarrier (M : ℤ) (i : Fin 3) : Index := Pi.single i M

def markingMultiplier (M : ℤ) (ε : ℝ) (x : Cell) : ℝ :=
  1 + ε * ∑ i : Fin 3, (mFourier (markingCarrier M i) x).re

theorem markingMultiplier_finiteRealFourier (M : ℤ) (ε : ℝ) :
    FiniteRealFourier (markingMultiplier M ε) := by
  change FiniteRealFourier (fun x => 1 + ε * ∑ i : Fin 3, (mFourier (markingCarrier M i) x).re)
  have h : FiniteRealFourier (fun x => ∑ i : Fin 3, (mFourier (markingCarrier M i) x).re) := by
    simp only [Fin.sum_univ_three]
    exact ((FiniteRealFourier.cosMode _).add (FiniteRealFourier.cosMode _)).add
      (FiniteRealFourier.cosMode _)
  exact (FiniteRealFourier.const 1).add ((FiniteRealFourier.const ε).mul h)

theorem markingMultiplier_positive (M : ℤ) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1/3)
    (x : Cell) : 0 < markingMultiplier M ε x := by
  have h (i : Fin 3) : -1 ≤ (mFourier (markingCarrier M i) x).re := by
    have hm : ‖mFourier (markingCarrier M i) x‖ = 1 := by
      simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
        Finset.prod_const_one]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hm)).1
  have hs : -(3 : ℝ) ≤ ∑ i : Fin 3, (mFourier (markingCarrier M i) x).re := by
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]
  have hp := mul_le_mul_of_nonneg_left hs hε
  unfold markingMultiplier
  linarith

private theorem coeff_const_mul (F : Cell → ℂ) (c : ℂ) (g : Index) :
    mFourierCoeff (fun x => c * F x) g = c * mFourierCoeff F g := by
  unfold mFourierCoeff
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [smul_eq_mul]
  ring

private theorem shifted_real_character_coeff (F : Cell → ℂ) (hF : Continuous F)
    (n g : Index) :
    mFourierCoeff (fun x => ((mFourier n x).re : ℂ) * F x) g =
      (1/2 : ℂ) * (mFourierCoeff F (g-n) + mFourierCoeff F (g+n)) := by
  have he : (fun x => ((mFourier n x).re : ℂ) * F x) =
      fun x => (1/2 : ℂ) * (F x * mFourier n x + F x * mFourier (-n) x) := by
    funext x
    rw [Complex.re_eq_add_conj, mFourier_neg]
    ring
  have h₁ : Continuous (fun x => F x * mFourier n x) := hF.mul (mFourier n).continuous
  have h₂ : Continuous (fun x => F x * mFourier (-n) x) := hF.mul (mFourier (-n)).continuous
  rw [he, coeff_const_mul, coeff_add_continuous _ _ h₁ h₂,
    coeff_mul_axial_character, coeff_mul_axial_character]
  simp only [sub_neg_eq_add]

private theorem coeff_markingMultiplier (M : ℤ) (ε : ℝ) (F : Cell → ℂ)
    (hF : Continuous F) (g : Index) :
    mFourierCoeff (fun x => (markingMultiplier M ε x : ℂ) * F x) g =
      mFourierCoeff F g + (ε : ℂ) * ∑ i : Fin 3, (1/2 : ℂ) *
        (mFourierCoeff F (g-markingCarrier M i) + mFourierCoeff F (g+markingCarrier M i)) := by
  let f (i : Fin 3) (x : Cell) : ℂ := ((mFourier (markingCarrier M i) x).re : ℂ) * F x
  have hf (i : Fin 3) : Continuous (f i) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (mFourier (markingCarrier M i)).continuous)).mul hF
  have he : (fun x => (markingMultiplier M ε x : ℂ) * F x) =
      fun x => F x + (ε : ℂ) * (f 0 x + f 1 x + f 2 x) := by
    funext x
    simp only [markingMultiplier, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, f]
    ring
  have h₀₁ : Continuous (fun x => f 0 x + f 1 x) := (hf 0).add (hf 1)
  have hSum : Continuous (fun x => f 0 x + f 1 x + f 2 x) := h₀₁.add (hf 2)
  have hScale : Continuous (fun x => (ε : ℂ) * (f 0 x + f 1 x + f 2 x)) :=
    continuous_const.mul hSum
  rw [he, coeff_add_continuous _ _ hF hScale, coeff_const_mul,
    coeff_add_continuous _ _ h₀₁ (hf 2), coeff_add_continuous _ _ (hf 0) (hf 1)]
  simp only [f, shifted_real_character_coeff _ hF, Fin.sum_univ_three]

/-- A carrier above the whole Fourier support isolates exactly the original
constant coefficient, with no cross-carrier contamination. -/
theorem markingMultiplier_coeff_carrier (M R : ℤ) (hR : 0 ≤ R) (hM : R < M)
    (ε : ℝ) (F : Cell → ℂ) (hF : Continuous F)
    (hS : ∀ n : Index, (∃ i, R < |n i|) → mFourierCoeff F n = 0) (j : Fin 3) :
    mFourierCoeff (fun x => (markingMultiplier M ε x : ℂ) * F x) (markingCarrier M j) =
      (ε : ℂ) / 2 * mFourierCoeff F 0 := by
  have hm : 0 < M := hR.trans_lt hM
  rw [coeff_markingMultiplier _ _ _ hF]
  rw [hS (markingCarrier M j) ⟨j, by simpa [markingCarrier, abs_of_pos hm] using hM⟩, zero_add]
  have H (i : Fin 3) : mFourierCoeff F (markingCarrier M j + markingCarrier M i) = 0 := by
    apply hS
    refine ⟨j, ?_⟩
    by_cases h : j = i
    · subst i
      simp only [Pi.add_apply, markingCarrier, Pi.single_eq_same, abs_of_pos (add_pos hm hm)]
      omega
    · simpa only [Pi.add_apply, markingCarrier, Pi.single_eq_same, Pi.single_eq_of_ne h,
        add_zero, abs_of_pos hm] using hM
  have H' (i : Fin 3) (h : i ≠ j) : mFourierCoeff F (markingCarrier M j - markingCarrier M i) = 0 := by
    apply hS
    exact ⟨j, by simpa only [Pi.sub_apply, markingCarrier, Pi.single_eq_same,
      Pi.single_eq_of_ne h.symm, sub_zero, abs_of_pos hm] using hM⟩
  rw [Finset.sum_eq_single j]
  · rw [H, sub_self, add_zero]
    ring
  · intro i _ hi
    rw [H, H' i hi, add_zero, mul_zero]
  · simp

/-- Every nonzero integral axial functional sees at least one of the
three separated carriers. -/
theorem exists_detected_markingCarrier {M : ℤ} (hM : M ≠ 0)
    (axial : Index →ₗ[ℤ] ℤ) (haxial : axial ≠ 0) :
    ∃ i, axial (markingCarrier M i) ≠ 0 := by
  by_contra! h
  apply haxial
  apply LinearMap.ext
  intro x
  change axial x = 0
  have hrepr : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℤ) := by
    ext i
    simp [Pi.single_apply]
  rw [hrepr, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : M • Pi.single i (1 : ℤ) = markingCarrier M i := by
    ext j
    by_cases h : j = i <;> simp [markingCarrier, h]
  have he : M * axial (Pi.single i (1 : ℤ)) = 0 := by
    have hz := h i
    rw [← hi, map_smul] at hz
    exact hz
  rw [map_smul, (mul_eq_zero.mp he).resolve_left hM, smul_zero]


theorem markingMultiplier_carrier_is_nonsingular (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a)
    (M R : ℤ) (hR : 0 ≤ R) (hM : R < M) (ε : ℝ) (hε : 0 < ε)
    (hS : ∀ n : Index, (∃ k, R < |n k|) → ∀ i j, A.coefficient n i j = 0) (k : Fin 3) :
    (Matrix.of fun i j => mFourierCoeff
      (fun x => (markingMultiplier M ε x : ℂ) * (A.field x i j : ℂ))
      (markingCarrier M k)).det ≠ 0 := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := A.meanMatrix
  have hN : N.det ≠ 0 := by
    intro hz
    obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hq := A.meanMatrix_elliptic hell 0 v
    have hvp (i : Fin 3) : ∑ j, N i j * v j = 0 := congrFun hzv i
    have hqp : (∑ i, ∑ j, N i j * (v i * v j)) = 0 := by
      calc
        _ = ∑ i, v i * ∑ j, N i j * v j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by simp [hvp]
    change a * (∑ i, v i ^ 2) ≤ _ at hq
    rw [hqp] at hq
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    have hsum : 0 < ∑ j, v j ^ 2 := by
      refine (sq_pos_of_ne_zero hi).trans_le ?_
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    exact (not_lt_of_ge hq) (mul_pos ha hsum)
  have hform : (Matrix.of fun i j => mFourierCoeff
      (fun x => (markingMultiplier M ε x : ℂ) * (A.field x i j : ℂ))
      (markingCarrier M k)) =
      ((ε : ℂ)/2) • (N.map Complex.ofReal) := by
    ext i j
    change mFourierCoeff (fun x => (markingMultiplier M ε x : ℂ) * (A.field x i j : ℂ))
      (markingCarrier M k) = ((ε : ℂ)/2) * (N i j : ℂ)
    have hcont : Continuous (fun x => (A.field x i j : ℂ)) :=
      Complex.continuous_ofReal.comp (A.field_continuous i j)
    have hS' (n : Index) (hn : ∃ g, R < |n g|) :
        mFourierCoeff (fun x => (A.field x i j : ℂ)) n = 0 :=
      (A.coefficient_eq_integral n i j).trans (hS n hn i j)
    rw [markingMultiplier_coeff_carrier M R hR hM ε _ hcont hS',
      A.coefficient_eq_integral, A.coefficient_zero_eq_meanMatrix]
  rw [hform, Matrix.det_smul]
  change ((ε : ℂ) / 2) ^ Fintype.card (Fin 3) * _ ≠ 0
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') (by norm_num)))
    (fun hz => hN (Complex.ofReal_eq_zero.mp ((Complex.ofRealHom.map_det N).trans hz)))

end PeriodicAcoustic.Class97
