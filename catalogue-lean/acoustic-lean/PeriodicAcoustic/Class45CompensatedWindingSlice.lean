import PeriodicAcoustic.Class45FastOpticalProfiles
import PeriodicAcoustic.Class41LayeredShellMatrix
import PeriodicAcoustic.Class41LayeredShellCommutator

/-! Axial slicing of a compensated two-fast approximation retains the matching
axial label, with the same physical L² multiplier error. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Classical ContDiff

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem continuous_axial_parameter (y : TransverseCell) :
    Continuous (fun t : UnitAddCircle => axialCirclePoint t y) := by
  apply continuous_pi
  intro i
  exact Fin.cases continuous_id (fun _ => continuous_const) i

private theorem compensated_axial_slice_character (N M : ℕ) (k : ℤ) (n : TransverseFastIndex)
    (t : UnitAddCircle) (y : TransverseCell) :
    mFourier (compensatedCharacterIndex N M k n) (axialCirclePoint t y) =
      fourier (n (Sum.inr 0)) t * (fourier (compensatedCharacterIndex N M k n 1) (y 0)*fourier (compensatedCharacterIndex N M k n 2) (y 1)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
  have hfirst : compensatedCharacterIndex N M k n 0 = n (Sum.inr 0) := by
    change n (Sum.inr 0)+0 = n (Sum.inr 0)
    simp
  change fourier (compensatedCharacterIndex N M k n 0) t *
    fourier (compensatedCharacterIndex N M k n 1) (y 0) *
    fourier (compensatedCharacterIndex N M k n 2) (y 1) = _
  rw [hfirst,mul_assoc]

private theorem compensated_axial_slice_integral (N M : ℕ) (k : ℤ) (n : TransverseFastIndex) (j : ℤ) (c : ℂ)
    (y : TransverseCell) :
    (∫ t : UnitAddCircle, fourier (-j) t * (c*mFourier (compensatedCharacterIndex N M k n) (axialCirclePoint t y)) ∂AddCircle.haarAddCircle) =
      if n (Sum.inr 0) = j then c*fourier (compensatedCharacterIndex N M k n 1) (y 0)*fourier (compensatedCharacterIndex N M k n 2) (y 1) else 0 := by
  let C := c*fourier (compensatedCharacterIndex N M k n 1) (y 0)*fourier (compensatedCharacterIndex N M k n 2) (y 1)
  have h (t : UnitAddCircle) :
      fourier (-j) t * (c*mFourier (compensatedCharacterIndex N M k n) (axialCirclePoint t y)) =
        (fourier (-j) t*fourier (n (Sum.inr 0)) t)*C := by
    rw [compensated_axial_slice_character]
    dsimp only [C]
    ring
  simp_rw [h]
  rw [integral_mul_const]
  have hcoeff := congrFun (fourierCoeff_fourier (T := 1) (n (Sum.inr 0))) j
  have hInt : (∫ t : UnitAddCircle, fourier (-j) t*fourier (n (Sum.inr 0)) t ∂AddCircle.haarAddCircle) =
      if j = n (Sum.inr 0) then 1 else 0 := by
    simpa only [fourierCoeff,smul_eq_mul,Pi.single_apply] using hcoeff
  rw [hInt]
  by_cases hn : n (Sum.inr 0) = j
  · simp only [hn,ite_true,one_mul,C]
  · simp only [hn,Ne.symm hn,ite_false,zero_mul]

/-- Slicing a uniform approximation by winding characters preserves its
error bound. The surviving terms retain both their compensated horizontal and
vertical winding frequencies. -/
theorem axialSliceFourierCoeff_approx_of_compensatedWinding
    (α : Cell → ℝ) (hα : Continuous α) (N M : ℕ) (k : ℤ)
    (S : Finset (TransverseFastIndex)) (a : (TransverseFastIndex) → ℂ) {ε : ℝ}
    (happrox : ∀ x : Cell,
      ‖(α x : ℂ)-∑ n ∈ S, a n*mFourier (compensatedCharacterIndex N M k n) x‖ ≤ ε)
    (j : ℤ) (y : TransverseCell) :
    ‖axialSliceFourierCoeff α y j -
        ∑ n ∈ S, if n (Sum.inr 0) = j then
          a n*fourier (compensatedCharacterIndex N M k n 1) (y 0)*fourier (compensatedCharacterIndex N M k n 2) (y 1) else 0‖ ≤ ε := by
  let f (t : UnitAddCircle) := fourier (-j) t*(α (axialCirclePoint t y) : ℂ)
  let g (n : TransverseFastIndex) (t : UnitAddCircle) :=
    fourier (-j) t * (a n*mFourier (compensatedCharacterIndex N M k n) (axialCirclePoint t y))
  have hf : Integrable f AddCircle.haarAddCircle :=
    ((fourier (-j)).continuous.mul (Complex.continuous_ofReal.comp
      (hα.comp (continuous_axial_parameter y)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg (n : TransverseFastIndex) : Integrable (g n) AddCircle.haarAddCircle :=
    ((fourier (-j)).continuous.mul (((mFourier (compensatedCharacterIndex N M k n)).continuous.comp
      (continuous_axial_parameter y)).const_mul (a n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (t : UnitAddCircle) : ‖f t-∑ n ∈ S, g n t‖ ≤ ε := by
    simp only [f, g, ← Finset.mul_sum, ← mul_sub, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    exact happrox (axialCirclePoint t y)
  have hnorm := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Eventually.of_forall hbound)
  rw [integral_sub hf (integrable_finsetSum _ (fun n _ => hg n)),
    integral_finsetSum S (f := g) (fun n _ => hg n)] at hnorm
  simpa only [f,g,axialSliceFourierCoeff,fourierCoeff,smul_eq_mul,compensated_axial_slice_integral,
    probReal_univ,mul_one] using hnorm

/-- The same winding with its axial label set to zero. -/
def compensatedTransverseIndex (N M : ℕ) (k : ℤ) (n : TransverseFastIndex) : Index :=
  ![0, compensatedCharacterIndex N M k n 1, compensatedCharacterIndex N M k n 2]

theorem mFourier_compensatedTransverseIndex (N M : ℕ) (k : ℤ) (n : TransverseFastIndex) (x : Cell) :
    mFourier (compensatedTransverseIndex N M k n) x =
      fourier (compensatedCharacterIndex N M k n 1) (x 1) * fourier (compensatedCharacterIndex N M k n 2) (x 2) := by
  simp [compensatedTransverseIndex, mFourier, Fin.prod_univ_three]

private def axialSliceSymbol (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) : C(Cell, ℂ) :=
  ⟨fun x => axialSliceFourierCoeff d (transversePoint x) j,
    (axialSliceFourierCoeff_continuous d hd j).comp (continuous_pi fun i => continuous_apply i.succ)⟩

private def compensatedSliceSymbol (N M : ℕ) (k : ℤ) (S : Finset (TransverseFastIndex))
    (a : (TransverseFastIndex) → ℂ) (j : ℤ) : C(Cell, ℂ) :=
  ∑ n ∈ S, if n (Sum.inr 0) = j then a n • mFourier (compensatedTransverseIndex N M k n) else 0

/-- The retained terms of the winding approximation at axial lag j,
acting on the physical L² space. -/
def compensatedSliceMultiplier (N M : ℕ) (k : ℤ) (S : Finset (TransverseFastIndex))
    (a : (TransverseFastIndex) → ℂ) (j : ℤ) : CellL2 →L[ℂ] CellL2 :=
  ∑ n ∈ S, if n (Sum.inr 0) = j then a n • characterL2Mul (compensatedTransverseIndex N M k n) else 0

private theorem continuousScalarL2Mul_compensatedSliceSymbol
    (N M : ℕ) (k : ℤ) (S : Finset (TransverseFastIndex)) (a : (TransverseFastIndex) → ℂ) (j : ℤ) :
    continuousScalarL2Mul (compensatedSliceSymbol N M k S a j) = compensatedSliceMultiplier N M k S a j := by
  rw [compensatedSliceSymbol, compensatedSliceMultiplier, map_sum]
  exact Finset.sum_congr rfl fun n _ => by
    split_ifs <;> simp only [map_smul, continuousScalarL2Mul_character, map_zero]

private theorem continuousScalarL2Mul_opNorm_le_one : ‖continuousScalarL2Mul‖ ≤ 1 := by
  unfold continuousScalarL2Mul
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem axialSliceMultiplier_approx_of_compensatedWinding
    (d : Cell → ℝ) (hd : Continuous d) (N M : ℕ) (k : ℤ) (S : Finset (TransverseFastIndex))
    (a : (TransverseFastIndex) → ℂ) {ε : ℝ}
    (happrox : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (compensatedCharacterIndex N M k n) x‖ ≤ ε)
    (j : ℤ) :
    ‖continuousScalarL2Mul (axialSliceSymbol d hd j) - compensatedSliceMultiplier N M k S a j‖ ≤ ε := by
  have he : 0 ≤ ε := (norm_nonneg _).trans (happrox 0)
  have hPoint (x : Cell) :
      ‖(axialSliceSymbol d hd j - compensatedSliceSymbol N M k S a j) x‖ ≤ ε := by
    have hs : compensatedSliceSymbol N M k S a j x =
        ∑ n ∈ S, if n (Sum.inr 0) = j then
          a n * fourier (compensatedCharacterIndex N M k n 1) (x 1) * fourier (compensatedCharacterIndex N M k n 2) (x 2) else 0 := by
      rw [compensatedSliceSymbol, ContinuousMap.sum_apply]
      exact Finset.sum_congr rfl fun n _ => by
        split_ifs <;> simp only [ContinuousMap.smul_apply, smul_eq_mul,
          mFourier_compensatedTransverseIndex, ← mul_assoc, ContinuousMap.zero_apply]
    rw [ContinuousMap.sub_apply, hs]
    exact axialSliceFourierCoeff_approx_of_compensatedWinding d hd N M k S a happrox j (transversePoint x)
  let f := axialSliceSymbol d hd j - compensatedSliceSymbol N M k S a j
  rw [← continuousScalarL2Mul_compensatedSliceSymbol, ← map_sub]
  exact (continuousScalarL2Mul.le_opNorm f).trans
    (by simpa only [one_mul] using (mul_le_mul continuousScalarL2Mul_opNorm_le_one
      ((ContinuousMap.norm_le _ he).mpr hPoint) (norm_nonneg f) zero_le_one))

/-- The two truncated coefficients in a single omitted entry. -/
def layeredCompensatedEntryMultiplier (cut N M : ℕ) (k : ℤ) (s : ℂ)
    (S T : Finset (TransverseFastIndex)) (a c : (TransverseFastIndex) → ℂ) (r m : ℤ) :
    CellL2 →L[ℂ] CellL2 :=
  if IsOmittedAxialPair cut r m then
    (class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) •
      compensatedSliceMultiplier N M k S a (r-m) + compensatedSliceMultiplier N M k T c (r-m)
  else 0

/-- For a fixed pair of axial labels the operator error is bounded by the
two coefficient approximation errors, with the exact momentum weights. -/
theorem layeredOmittedEntryMultiplier_approx_of_compensatedWinding (cut N M : ℕ) (k : ℤ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (S T : Finset (TransverseFastIndex)) (a c : (TransverseFastIndex) → ℂ) {εd εU : ℝ}
    (hapD : ∀ x : Cell,
      ‖(d x : ℂ) - ∑ n ∈ S, a n * mFourier (compensatedCharacterIndex N M k n) x‖ ≤ εd)
    (hapU : ∀ x : Cell,
      ‖(U x : ℂ) - ∑ n ∈ T, c n * mFourier (compensatedCharacterIndex N M k n) x‖ ≤ εU)
    (r m : ℤ) :
    ‖layeredOmittedEntryMultiplier cut s d U hd hU r m -
        layeredCompensatedEntryMultiplier cut N M k s S T a c r m‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU := by
  let p := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
  by_cases ho : IsOmittedAxialPair cut r m
  · have hr :
        layeredOmittedEntryMultiplier cut s d U hd hU r m =
          p • continuousScalarL2Mul (axialSliceSymbol d hd (r-m)) +
            continuousScalarL2Mul (axialSliceSymbol U hU (r-m)) := by
      rw [layeredOmittedEntryMultiplier, omittedShellMatrixEnvelope, ite_eq_left ho]
      change continuousScalarL2Mul
        (p • axialSliceSymbol d hd (r-m) + axialSliceSymbol U hU (r-m)) = _
      rw [map_add, map_smul]
    rw [hr, layeredCompensatedEntryMultiplier, ite_eq_left ho, add_sub_add_comm, ← smul_sub]
    exact (norm_add_le _ _).trans (add_le_add
      (by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          (axialSliceMultiplier_approx_of_compensatedWinding d hd N M k S a hapD (r-m)) (norm_nonneg p))
      (axialSliceMultiplier_approx_of_compensatedWinding U hU N M k T c hapU (r-m)))
  · rw [layeredCompensatedEntryMultiplier, ite_eq_right ho, layeredOmittedEntryMultiplier,
      omittedShellMatrixEnvelope, ite_eq_right ho]
    change ‖continuousScalarL2Mul 0 - 0‖ ≤ _
    simp only [map_zero, sub_zero, norm_zero]
    exact add_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hapD 0)))
      ((norm_nonneg _).trans (hapU 0))

private theorem continuous_compensatedFastPoint (N M : ℕ) (k : ℤ) :
    Continuous (compensatedFastPoint N M k) := by
  apply continuous_pi
  intro i
  cases i with
  | inl j =>
    fin_cases j
    · exact ((continuous_nsmul N).comp (continuous_apply 1)).add
        ((continuous_zsmul k).comp (continuous_apply 2))
    · exact (continuous_nsmul M).comp (continuous_apply 2)
  | inr j => exact continuous_apply j

/-- The exact normalized optical correction in any physical omitted
axial row is uniformly approximated by finite compensated hops with
nonzero first fast label. The row momenta are the only error weights. -/
theorem exists_fixedAxialOptical_compensatedEntry_approximation
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    {εd εU : ℝ} (hεd : 0 < εd) (hεU : 0 < εU) :
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity Ch.ψ J
    ∃ (S T : Finset TransverseFastIndex) (a c : TransverseFastIndex → ℂ),
      (∀ n ∈ S, n (Sum.inl 0) ≠ 0) ∧ (∀ n ∈ T, n (Sum.inl 0) ≠ 0) ∧
      ∀ (N M : ℕ) (k : ℤ),
        let d := axialOpticalTransportedProfile Ch.ψ J (fun x => β (compensatedFastPoint N M k x))
        let U := axialDensityCorrection d f
        ∃ (hd : Continuous d) (hU : Continuous U), ∀ (cut : ℕ) (s : ℂ) (r m : ℤ),
          ‖layeredOmittedEntryMultiplier cut s d U hd hU r m -
            layeredCompensatedEntryMultiplier cut N M k s S T a c r m‖ ≤
              ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖ * εd + εU := by
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let f := axialOpticalHalfDensity Ch.ψ J
  let d := opticalCompensatedFastProfile Ch.ψ J β
  let U := compensatedFastDensityCorrection d f
  obtain ⟨hds,hUs,hdMean,hUMean,hExact⟩ :=
    fixedAxialOptical_normalized_compensatedFastProfiles a₀ ha₀ hper hpos β hβ hMean
  have hd := transverseFastProjection_quotient.continuous_iff.mpr hds.continuous
  have hU := transverseFastProjection_quotient.continuous_iff.mpr hUs.continuous
  obtain ⟨S,a,hS,hDA⟩ := exists_uniform_compensatedWinding_character_approximation d hd hdMean hεd
  obtain ⟨T,c,hT,hUA⟩ := exists_uniform_compensatedWinding_character_approximation U hU hUMean hεU
  refine ⟨S,T,a,c,hS,hT,?_⟩
  intro N M k
  dsimp only
  obtain ⟨hdEq,hUEq⟩ := hExact N M k
  rw [← hUEq,← hdEq]
  have hNM := continuous_compensatedFastPoint N M k
  refine ⟨hd.comp hNM,hU.comp hNM,?_⟩
  intro cut s r m
  exact layeredOmittedEntryMultiplier_approx_of_compensatedWinding cut N M k s _ _
    (hd.comp hNM) (hU.comp hNM) S T a c (fun x => (hDA N M k x).le) (fun x => (hUA N M k x).le) r m

end PeriodicAcoustic.Class45
