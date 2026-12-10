import PeriodicAcoustic.Class41FastWindingApproximation
import PeriodicAcoustic.Class41LayeredShellMatrix
import PeriodicAcoustic.Class41LayeredShellCommutator

/-! Uniform approximation of the original winding family descends to
each axial slice coefficient with the same error. Axial slicing retains
exactly the matching axial label of each winding character. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Classical ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem continuous_axial_parameter (y : TransverseCell) :
    Continuous (fun t : UnitAddCircle => axialCirclePoint t y) := by
  apply continuous_pi
  intro i
  exact Fin.cases continuous_id (fun _ => continuous_const) i

private theorem winding_axial_slice_character (N : ℕ) (n : Fin 4 → ℤ)
    (t : UnitAddCircle) (y : TransverseCell) :
    mFourier (windingCharacterIndex N n) (axialCirclePoint t y) =
      fourier (n 1) t * (fourier (windingCharacterIndex N n 1) (y 0)*fourier (n 3) (y 1)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
  have hlast : windingCharacterIndex N n 2 = n 3 := by simp [windingCharacterIndex]
  have hfirst : windingCharacterIndex N n 0 = n 1 := by simp [windingCharacterIndex]
  change fourier (windingCharacterIndex N n 0) t *
    fourier (windingCharacterIndex N n 1) (y 0) *
    fourier (windingCharacterIndex N n 2) (y 1) = _
  rw [hfirst, hlast, mul_assoc]

private theorem winding_axial_slice_integral (N : ℕ) (n : Fin 4 → ℤ) (j : ℤ) (c : ℂ)
    (y : TransverseCell) :
    (∫ t : UnitAddCircle, fourier (-j) t * (c*mFourier (windingCharacterIndex N n) (axialCirclePoint t y)) ∂AddCircle.haarAddCircle) =
      if n 1 = j then c*fourier (windingCharacterIndex N n 1) (y 0)*fourier (n 3) (y 1) else 0 := by
  let C := c*fourier (windingCharacterIndex N n 1) (y 0)*fourier (n 3) (y 1)
  have h (t : UnitAddCircle) :
      fourier (-j) t * (c*mFourier (windingCharacterIndex N n) (axialCirclePoint t y)) =
        (fourier (-j) t*fourier (n 1) t)*C := by
    rw [winding_axial_slice_character]
    dsimp only [C]
    ring
  simp_rw [h]
  rw [integral_mul_const]
  have hcoeff := congrFun (fourierCoeff_fourier (T := 1) (n 1)) j
  have hInt : (∫ t : UnitAddCircle, fourier (-j) t*fourier (n 1) t ∂AddCircle.haarAddCircle) =
      if j = n 1 then 1 else 0 := by
    simpa only [fourierCoeff,smul_eq_mul,Pi.single_apply] using hcoeff
  rw [hInt]
  by_cases hn : n 1 = j
  · simp only [hn,ite_true,one_mul,C]
  · simp only [hn,Ne.symm hn,ite_false,zero_mul]

/-- Slicing a uniform approximation by winding characters preserves its
error bound. The surviving terms are transverse shifts with a single
vertical harmonic, so their envelope estimates are independent of the
winding degree. -/
theorem axialSliceFourierCoeff_approx_of_winding
    (α : Cell → ℝ) (hα : Continuous α) (N : ℕ)
    (S : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → ℂ) {ε : ℝ}
    (happrox : ∀ x : Cell,
      ‖(α x : ℂ)-∑ n ∈ S, a n*mFourier (windingCharacterIndex N n) x‖ ≤ ε)
    (j : ℤ) (y : TransverseCell) :
    ‖axialSliceFourierCoeff α y j -
        ∑ n ∈ S, if n 1 = j then
          a n*fourier (windingCharacterIndex N n 1) (y 0)*fourier (n 3) (y 1) else 0‖ ≤ ε := by
  let f (t : UnitAddCircle) := fourier (-j) t*(α (axialCirclePoint t y) : ℂ)
  let g (n : Fin 4 → ℤ) (t : UnitAddCircle) :=
    fourier (-j) t * (a n*mFourier (windingCharacterIndex N n) (axialCirclePoint t y))
  have hf : Integrable f AddCircle.haarAddCircle :=
    ((fourier (-j)).continuous.mul (Complex.continuous_ofReal.comp
      (hα.comp (continuous_axial_parameter y)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg (n : Fin 4 → ℤ) : Integrable (g n) AddCircle.haarAddCircle :=
    ((fourier (-j)).continuous.mul (((mFourier (windingCharacterIndex N n)).continuous.comp
      (continuous_axial_parameter y)).const_mul (a n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (t : UnitAddCircle) : ‖f t-∑ n ∈ S, g n t‖ ≤ ε := by
    simp only [f, g, ← Finset.mul_sum, ← mul_sub, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    exact happrox (axialCirclePoint t y)
  have hnorm := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Eventually.of_forall hbound)
  rw [integral_sub hf (integrable_finsetSum _ (fun n _ => hg n)),
    integral_finsetSum S (f := g) (fun n _ => hg n)] at hnorm
  simpa only [f,g,axialSliceFourierCoeff,fourierCoeff,smul_eq_mul,winding_axial_slice_integral,
    probReal_univ,mul_one] using hnorm

/-- The same winding with its axial label set to zero. -/
def windingTransverseIndex (N : ℕ) (n : Fin 4 → ℤ) : Index :=
  ![0, windingCharacterIndex N n 1, n 3]

theorem mFourier_windingTransverseIndex (N : ℕ) (n : Fin 4 → ℤ) (x : Cell) :
    mFourier (windingTransverseIndex N n) x =
      fourier (windingCharacterIndex N n 1) (x 1) * fourier (n 3) (x 2) := by
  simp [windingTransverseIndex, mFourier, Fin.prod_univ_three]

private theorem mFourier_firstChannelCharacter (q : ℤ) (x : Cell) :
    mFourier (firstChannelCharacter q) x = fourier q (x 1) := by
  simp [firstChannelCharacter, mFourier, Fin.prod_univ_three]

/-- The fixed last-coordinate character of a winding term. -/
def verticalWindingHarmonic (j : ℤ) (x : Cell) : ℂ := fourier j (x 2)

theorem verticalWindingHarmonic_smooth (j : ℤ) :
    SmoothPeriodicScalar (verticalWindingHarmonic j) := by
  change ContDiff ℝ ∞ (fun y : Phase => fourier j (y 2 : UnitAddCircle))
  simp only [fourier_coe_apply]
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 2))).div_const _)

/-- A retained winding shifts only the first transverse Fourier label.
Its remaining factor is a multiplier by a fixed vertical character. -/
theorem characterL2Mul_windingTransverseIndex_eq_shift (N : ℕ) (n : Fin 4 → ℤ) :
    characterL2Mul (windingTransverseIndex N n) =
      (smoothL2Mul (verticalWindingHarmonic (n 3)) (verticalWindingHarmonic_smooth (n 3))).comp
        (characterL2Mul (firstChannelCharacter (windingCharacterIndex N n 1))) := by
  ext u : 1
  apply Lp.ext
  let j := windingCharacterIndex N n 1
  let w := characterL2Mul (firstChannelCharacter j) u
  filter_upwards [characterL2Mul_ae (windingTransverseIndex N n) u,
    characterL2Mul_ae (firstChannelCharacter j) u,
    continuousScalarL2Mul_ae ⟨verticalWindingHarmonic (n 3),
      (verticalWindingHarmonic_smooth (n 3)).continuous⟩ w] with x h₁ h₂ h₃
  change characterL2Mul (windingTransverseIndex N n) u x =
    smoothL2Mul (verticalWindingHarmonic (n 3)) (verticalWindingHarmonic_smooth (n 3)) w x
  change w x = _ at h₂
  change smoothL2Mul (verticalWindingHarmonic (n 3)) (verticalWindingHarmonic_smooth (n 3)) w x =
    verticalWindingHarmonic (n 3) x * w x at h₃
  rw [h₁, h₃, h₂, mFourier_windingTransverseIndex, mFourier_firstChannelCharacter]
  unfold verticalWindingHarmonic
  ring

private def axialSliceSymbol (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) : C(Cell, ℂ) :=
  ⟨fun x => axialSliceFourierCoeff d (transversePoint x) j,
    (axialSliceFourierCoeff_continuous d hd j).comp (continuous_pi fun i => continuous_apply i.succ)⟩

private def windingSliceSymbol (N : ℕ) (S : Finset (Fin 4 → ℤ))
    (a : (Fin 4 → ℤ) → ℂ) (j : ℤ) : C(Cell, ℂ) :=
  ∑ n ∈ S, if n 1 = j then a n • mFourier (windingTransverseIndex N n) else 0

/-- The retained terms of the winding approximation at axial lag j,
acting on the physical L² space. -/
def windingSliceMultiplier (N : ℕ) (S : Finset (Fin 4 → ℤ))
    (a : (Fin 4 → ℤ) → ℂ) (j : ℤ) : CellL2 →L[ℂ] CellL2 :=
  ∑ n ∈ S, if n 1 = j then a n • characterL2Mul (windingTransverseIndex N n) else 0

private theorem continuousScalarL2Mul_windingSliceSymbol
    (N : ℕ) (S : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → ℂ) (j : ℤ) :
    continuousScalarL2Mul (windingSliceSymbol N S a j) = windingSliceMultiplier N S a j := by
  rw [windingSliceSymbol, windingSliceMultiplier, map_sum]
  exact Finset.sum_congr rfl fun n _ => by
    split_ifs <;> simp only [map_smul, continuousScalarL2Mul_character, map_zero]

private theorem continuousScalarL2Mul_opNorm_le_one : ‖continuousScalarL2Mul‖ ≤ 1 := by
  unfold continuousScalarL2Mul
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem axialSliceMultiplier_approx_of_winding
    (d : Cell → ℝ) (hd : Continuous d) (N : ℕ) (S : Finset (Fin 4 → ℤ))
    (a : (Fin 4 → ℤ) → ℂ) {ε : ℝ}
    (happrox : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (windingCharacterIndex N n) x‖ ≤ ε)
    (j : ℤ) :
    ‖continuousScalarL2Mul (axialSliceSymbol d hd j) - windingSliceMultiplier N S a j‖ ≤ ε := by
  have he : 0 ≤ ε := (norm_nonneg _).trans (happrox 0)
  have hPoint (x : Cell) :
      ‖(axialSliceSymbol d hd j - windingSliceSymbol N S a j) x‖ ≤ ε := by
    have hs : windingSliceSymbol N S a j x =
        ∑ n ∈ S, if n 1 = j then
          a n * fourier (windingCharacterIndex N n 1) (x 1) * fourier (n 3) (x 2) else 0 := by
      rw [windingSliceSymbol, ContinuousMap.sum_apply]
      exact Finset.sum_congr rfl fun n _ => by
        split_ifs <;> simp only [ContinuousMap.smul_apply, smul_eq_mul,
          mFourier_windingTransverseIndex, ← mul_assoc, ContinuousMap.zero_apply]
    rw [ContinuousMap.sub_apply, hs]
    exact axialSliceFourierCoeff_approx_of_winding d hd N S a happrox j (transversePoint x)
  let f := axialSliceSymbol d hd j - windingSliceSymbol N S a j
  rw [← continuousScalarL2Mul_windingSliceSymbol, ← map_sub]
  exact (continuousScalarL2Mul.le_opNorm f).trans
    (by simpa only [one_mul] using (mul_le_mul continuousScalarL2Mul_opNorm_le_one
      ((ContinuousMap.norm_le _ he).mpr hPoint) (norm_nonneg f) zero_le_one))

/-- The two truncated coefficients in a single omitted entry. -/
def layeredWindingEntryMultiplier (M N : ℕ) (s : ℂ)
    (S T : Finset (Fin 4 → ℤ)) (a c : (Fin 4 → ℤ) → ℂ) (r m : ℤ) :
    CellL2 →L[ℂ] CellL2 :=
  if IsOmittedAxialPair M r m then
    (class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) •
      windingSliceMultiplier N S a (r-m) + windingSliceMultiplier N T c (r-m)
  else 0

/-- For a fixed pair of axial labels the operator error is bounded by the
two coefficient approximation errors, with the exact momentum weights. -/
theorem layeredOmittedEntryMultiplier_approx_of_winding (M N : ℕ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (Fin 4 → ℤ)) (a c : (Fin 4 → ℤ) → ℂ) {εd εU : ℝ}
    (hapD : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (windingCharacterIndex N n) x‖ ≤ εd)
    (hapU : ∀ x : Cell,
      ‖(U x : ℂ) - ∑ n ∈ T, c n * mFourier (windingCharacterIndex N n) x‖ ≤ εU)
    (r m : ℤ) :
    ‖layeredOmittedEntryMultiplier M s d U hd hU r m -
        layeredWindingEntryMultiplier M N s S T a c r m‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU := by
  let p := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
  by_cases ho : IsOmittedAxialPair M r m
  · have hr :
        layeredOmittedEntryMultiplier M s d U hd hU r m =
          p • continuousScalarL2Mul (axialSliceSymbol d hd (r-m)) +
            continuousScalarL2Mul (axialSliceSymbol U hU (r-m)) := by
      rw [layeredOmittedEntryMultiplier, omittedShellMatrixEnvelope, ite_eq_left ho]
      change continuousScalarL2Mul
        (p • axialSliceSymbol d hd (r-m) + axialSliceSymbol U hU (r-m)) = _
      rw [map_add, map_smul]
    rw [hr, layeredWindingEntryMultiplier, ite_eq_left ho, add_sub_add_comm, ← smul_sub]
    exact (norm_add_le _ _).trans (add_le_add
      (by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          (axialSliceMultiplier_approx_of_winding d hd N S a hapD (r-m)) (norm_nonneg p))
      (axialSliceMultiplier_approx_of_winding U hU N T c hapU (r-m)))
  · rw [layeredWindingEntryMultiplier, ite_eq_right ho, layeredOmittedEntryMultiplier,
      omittedShellMatrixEnvelope, ite_eq_right ho]
    change ‖continuousScalarL2Mul 0 - 0‖ ≤ _
    simp only [map_zero, sub_zero, norm_zero]
    exact add_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hapD 0)))
      ((norm_nonneg _).trans (hapU 0))

/-- Compressing the difference between the physical and truncated entry
by contractions does not increase the approximation error. -/
theorem layeredOmittedEntryMultiplier_comp_approx_of_winding (M N : ℕ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (Fin 4 → ℤ)) (a c : (Fin 4 → ℤ) → ℂ) {εd εU : ℝ}
    (hapD : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (windingCharacterIndex N n) x‖ ≤ εd)
    (hapU : ∀ x : Cell,
      ‖(U x : ℂ) - ∑ n ∈ T, c n * mFourier (windingCharacterIndex N n) x‖ ≤ εU)
    (r m : ℤ) (P Q : CellL2 →L[ℂ] CellL2) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖P.comp ((layeredOmittedEntryMultiplier M s d U hd hU r m).comp Q) -
        P.comp ((layeredWindingEntryMultiplier M N s S T a c r m).comp Q)‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU := by
  let R := layeredOmittedEntryMultiplier M s d U hd hU r m -
    layeredWindingEntryMultiplier M N s S T a c r m
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  change ‖P.comp (R.comp Q)‖ ≤ _
  calc
    _ ≤ ‖P‖ * ‖R.comp Q‖ := P.opNorm_comp_le _
    _ ≤ ‖R.comp Q‖ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hP (norm_nonneg (R.comp Q))
    _ ≤ ‖R‖ * ‖Q‖ := R.opNorm_comp_le Q
    _ ≤ ‖R‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (norm_nonneg R)
    _ ≤ _ := layeredOmittedEntryMultiplier_approx_of_winding M N s d U hd hU S T a c hapD hapU r m

end PeriodicAcoustic.Class41
