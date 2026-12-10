import PeriodicAcoustic.Class37StrongTransverse

/-! A smooth periodic transverse shear preserves the axial Fourier degree
and gives a common physical multiplier bound for the transported profile. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance axialDegreeShear_isAddHaarMeasure : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
local instance axialDegreeShear_isProbabilityMeasure : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem shearMap_axialOrbit {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (x : Cell) (t : UnitAddCircle) :
    displacementMap (shearDisplacement ψ) (AxialResistance.orbit x t) =
      AxialResistance.orbit (displacementMap (shearDisplacement ψ) x) t := by
  have hψ : ψ (AxialResistance.orbit x t) = ψ x := by
    apply hp
    intro j hj
    simp [AxialResistance.orbit,Pi.single_eq_of_ne hj]
  have he : (fun i => shearDisplacement ψ i (AxialResistance.orbit x t)) =
      fun i => shearDisplacement ψ i x := by
    funext i
    by_cases hi : i = 0 <;> simp [shearDisplacement,hi,hψ]
  simp only [displacementMap,he]
  simp only [AxialResistance.orbit]
  abel

private theorem shearCharacter_coeff_zero {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (n m : Index) (hnm : n 0 ≠ m 0) :
    (∫ x : Cell, mFourier (-m) x * mFourier n (displacementMap (shearDisplacement ψ) x)) = 0 := by
  let k : ℤ := n 0-m 0
  have hk : k ≠ 0 := sub_ne_zero.mpr hnm
  let t : UnitAddCircle := ((1/2/(k : ℝ) : ℝ) : UnitAddCircle)
  have ht : fourier k t = -1 := by
    simpa only [zero_add,fourier_eval_zero,t] using
      fourier_add_half_inv_index hk (by norm_num : (0 : ℝ) < 1) 0
  have hchar : fourier ((-m) 0) t * fourier (n 0) t = -1 := by
    rw [← fourier_add]
    simpa only [Pi.neg_apply,k,sub_eq_add_neg,add_comm] using ht
  let F (x : Cell) := mFourier (-m) x * mFourier n (displacementMap (shearDisplacement ψ) x)
  have hshift : (∫ x : Cell, F (x+Pi.single 0 t)) = ∫ x : Cell, -F x := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change mFourier (-m) (AxialResistance.orbit x t) *
      mFourier n (displacementMap (shearDisplacement ψ) (AxialResistance.orbit x t)) = -(F x)
    rw [shearMap_axialOrbit hp,AxialResistance.mode_orbit,AxialResistance.mode_orbit]
    calc
      _ = F x * (fourier ((-m) 0) t * fourier (n 0) t) := by dsimp [F]; ring
      _ = _ := by rw [hchar,mul_neg,mul_one]
  rw [integral_add_right_eq_self,integral_neg] at hshift
  change (∫ x, F x) = 0
  linear_combination hshift / 2

private def transportedCoefficientLinear (F : Cell → Cell) (hF : Continuous F) (m : Index) :
    C(Cell,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, mFourier (-m) x * f (F x)
  map_add' f g := by
    change (∫ x, mFourier (-m) x * (f (F x)+g (F x))) = _
    simp only [mul_add]
    exact integral_add
      (((mFourier (-m)).continuous.mul (f.continuous.comp hF)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((mFourier (-m)).continuous.mul (g.continuous.comp hF)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' z f := by
    change (∫ x, mFourier (-m) x * (z*f (F x))) =
      z*(∫ x, mFourier (-m) x * f (F x))
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    ring

private def transportedCoefficientCLM (F : Cell → Cell) (hF : Continuous F) (m : Index) :
    C(Cell,ℂ) →L[ℂ] ℂ :=
  (transportedCoefficientLinear F hF m).mkContinuous 1 fun f => by
    rw [one_mul]
    have hh : ∀ᵐ x : Cell, ‖mFourier (-m) x * f (F x)‖ ≤ ‖f‖ := by
      apply Eventually.of_forall
      intro x
      rw [norm_mul]
      have hn : ‖mFourier (-m) x‖ ≤ 1 :=
        ((mFourier (-m)).norm_coe_le_norm x).trans_eq mFourier_norm
      exact (mul_le_mul hn (f.norm_coe_le_norm (F x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    change ‖∫ x, mFourier (-m) x * f (F x)‖ ≤ ‖f‖
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const hh)

/-- A smooth transverse shear may create new angular Fourier modes.
Every axial label of the transported coefficient is already present in
the original axial support band. -/
theorem transportedAxialProfile_degree {M : ℕ} {α ψ : Cell → ℝ}
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hdegree : AxialProfileDegree M α) :
    AxialProfileDegree M (transportedAxialProfile α ψ) := by
  intro m hm
  let f : C(Cell,ℂ) := ⟨fun x => (α x : ℂ),hs.continuous⟩
  let F := displacementMap (shearDisplacement ψ)
  let hF := (smooth_shearDisplacement hψ).map_continuous
  let T := transportedCoefficientCLM F hF m
  have hsum : Summable (mFourierCoeff f) :=
    (hs.summable_fourierCoeff_of_lattice 4 (fourierIndex_summable_real_norm_inv_pow 4 (by decide))).of_norm
  have hTerm (n : Index) : T (mFourierCoeff f n • mFourier n) = 0 := by
    rw [map_smul]
    by_cases hn : (M : ℤ) < |n 0|
    · have hz : mFourierCoeff f n = 0 := hdegree n hn
      rw [hz,zero_smul]
    · have hnm : n 0 ≠ m 0 := by
        intro he
        apply hn
        rw [he]
        exact hm
      have hz : T (mFourier n) = 0 := shearCharacter_coeff_zero hp n m hnm
      rw [hz,smul_zero]
  have hh := (T.hasSum (hasSum_mFourier_series_of_summable hsum)).tsum_eq
  change T f = 0
  simpa only [hTerm,tsum_zero] using hh.symm

/-- The original physical supremum bounds the transported multiplication
operator uniformly over all periodic transverse shears. -/
theorem transportedAxialProfile_multiplier_opNorm_le_sup (α ψ : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ‖axialProfileMultiplier (transportedAxialProfile α ψ)
      (transportedAxialProfile_continuous α ψ hs hψ)‖ ≤
      ‖(⟨fun x => (α x : ℂ),hs.continuous⟩ : C(Cell,ℂ))‖ := by
  let f : C(Cell,ℂ) := ⟨fun x => (α x : ℂ),hs.continuous⟩
  let β := transportedAxialProfile α ψ
  let hsβ := transportedAxialProfile_periodicSmooth α ψ hs hψ
  rw [axialProfileMultiplier_eq_smooth β _ hsβ]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousScalarL2Mul_ae ⟨fun x => (β x : ℂ),hsβ.continuous⟩ u] with x hx
  change ‖continuousScalarL2Mul ⟨fun x => (β x : ℂ),hsβ.continuous⟩ u x‖ ≤ ‖f‖*‖u x‖
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (displacementMap (shearDisplacement ψ) x))
    (norm_nonneg _)

/-- The maximum absolute axial coordinate among the stored Fourier
frequencies of a trigonometric tensor. -/
def trigTensorAxialDegree (A : TrigTensor) : ℕ :=
  A.frequencies.sup fun n => (n 0).natAbs

/-- Every literal finite-Fourier tensor entry has finite axial degree,
including the constant coefficient and both conjugate frequency signs. -/
theorem trigTensor_entry_axialProfileDegree (A : TrigTensor) (i j : Fin 3) :
    AxialProfileDegree (trigTensorAxialDegree A) (fun x => A.field x i j) := by
  intro n hn
  change mFourierCoeff (fun x => (A.field x i j : ℂ)) n = 0
  rw [A.coefficient_eq_integral]
  have hle (q : Index) (hq : q ∈ A.frequencies) : |q 0| ≤ (trigTensorAxialDegree A : ℤ) := by
    have ht : (q 0).natAbs ≤ trigTensorAxialDegree A :=
      Finset.le_sup (f := fun p : Index => (p 0).natAbs) hq
    rw [← Int.natCast_natAbs]
    exact_mod_cast ht
  apply A.coefficient_eq_zero_of_outside
  · intro he
    simp only [he,Pi.zero_apply,abs_zero] at hn
    exact hn.not_ge (Nat.cast_nonneg _)
  · exact fun h => hn.not_ge (hle n h)
  · intro h
    have hh := hle (-n) h
    rw [Pi.neg_apply,abs_neg] at hh
    exact hn.not_ge hh

end PeriodicAcoustic.Class37
