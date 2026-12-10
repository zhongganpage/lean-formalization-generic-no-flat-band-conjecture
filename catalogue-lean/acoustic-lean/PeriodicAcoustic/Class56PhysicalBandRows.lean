import PeriodicAcoustic.Class56TraceInverseBounds
import PeriodicAcoustic.Class56LiteralHarmonics
import PeriodicAcoustic.Class38AxialRowForcing
import PeriodicAcoustic.Class39OpticalFamilyCriterion

/-! The normalized bounded axial forcing on the six-row output uses
exactly the ten source input rows, for either complex axial height. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class39 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem axialProjection_value_adjoint (r : ℤ) :
    (axialL2Projection r).adjoint = axialL2Projection r := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (axialL2Projection_inner r)

theorem bandAxialMomentum_conj_adjoint (N : ℕ) (s : ℂ) :
    (bandAxialMomentum N (conj s)).adjoint = bandAxialMomentum N s := by
  simp only [bandAxialMomentum,map_sum,map_smulₛₗ,axialProjection_value_adjoint,map_add,
    Complex.conj_ofReal,Complex.conj_conj]

theorem finiteDegreeAxialRowCoupling_eq_sum_hops (N M : ℕ) (s : ℂ)
    (α : Cell → ℝ) (hα : Continuous α) :
    finiteDegreeAxialRowCoupling N M s α hα =
      ∑ r ∈ Finset.Icc (-(N:ℤ)) N, ∑ m ∈ Finset.Icc (-(N+M:ℤ)) (N+M:ℤ),
        finiteAxialHop α hα s r m := by
  have hA : (axialProfileMultiplier α hα).adjoint = axialProfileMultiplier α hα :=
    axialProfileMultiplier_isSelfAdjoint α hα
  unfold finiteDegreeAxialRowCoupling axialBandCoupling
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,Complex.conj_conj,
    bandAxialMomentum_conj_adjoint,hA]
  ext f : 1
  simp only [bandAxialMomentum,finiteAxialHop,axialHopMomentum,ContinuousLinearMap.comp_apply,
    sum_apply,map_sum,smul_apply,map_smul,Finset.smul_sum,smul_smul,Nat.cast_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]

theorem axialProjection_comp_finiteAxialHop (r a b : ℤ) (s : ℂ)
    (α : Cell → ℝ) (hα : Continuous α) :
    (axialL2Projection r).comp (finiteAxialHop α hα s a b) =
      if r = a then finiteAxialHop α hα s a b else 0 := by
  ext f : 1
  by_cases h : r = a
  · subst a
    simp [finiteAxialHop,axialL2Projection_idempotent]
  · simp [finiteAxialHop,h,axialL2Projection_orthogonal]

private theorem finiteAxialHop_eq_zero_of_slice (r m : ℤ) (s : ℂ)
    (α : Cell → ℝ) (hα : Continuous α)
    (h : ∀ y, axialSliceFourierCoeff α y (r-m) = 0) :
    finiteAxialHop α hα s r m = 0 := by
  ext f : 1
  apply ext_inner_left ℂ
  intro g
  rw [finiteAxialHop_pair_eq_slice]
  simp [h]

theorem finiteAxialHop_alpha_zero_largeLag (r m : ℤ) (s : ℂ) (hLag : 2 < |r-m|) :
    finiteAxialHop alpha rawSign_alpha_continuous s r m = 0 := by
  apply finiteAxialHop_eq_zero_of_slice
  have h0 : r-m ≠ 0 := by intro h; simp [h] at hLag
  have h1 : r-m ≠ 1 := by intro h; norm_num [h] at hLag
  have h2 : r-m ≠ 2 := by intro h; norm_num [h] at hLag
  have hm1 : r-m ≠ -1 := by intro h; norm_num [h] at hLag
  have hm2 : r-m ≠ -2 := by intro h; norm_num [h] at hLag
  intro y
  simp [axialSliceFourierCoeff_alpha_explicit,h0,h1,h2,hm1,hm2]

/-- In the literal boundary rows the band formula includes the same
ten axial input labels at both conjugate phases. -/
theorem normalizedLiteralBandRow_eq_sum (s : ℂ) (r : ℤ)
    (hr : r ∈ crossingReferenceRows) :
    (axialL2Projection r).comp
        (((physicalScale:ℂ)⁻¹) • finiteDegreeAxialRowCoupling 3 2 s alpha rawSign_alpha_continuous) =
      ∑ m ∈ tenReferenceRows, ((physicalScale:ℂ)⁻¹) •
        finiteAxialHop alpha rawSign_alpha_continuous s r m := by
  have hR := Finset.mem_Icc.mp hr
  have hr' : r ∈ Finset.Icc (-3:ℤ) 3 := Finset.mem_Icc.mpr ⟨hR.1,hR.2.trans (by decide)⟩
  have hm : Finset.Icc (-5:ℤ) 5 = insert 5 tenReferenceRows := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert,tenReferenceRows]
    omega
  rw [finiteDegreeAxialRowCoupling_eq_sum_hops,ContinuousLinearMap.comp_smul]
  change ((physicalScale:ℂ)⁻¹) •
    ((axialL2Projection r).comp
      (∑ a ∈ Finset.Icc (-3:ℤ) 3, ∑ m ∈ Finset.Icc (-5:ℤ) 5,
        finiteAxialHop alpha rawSign_alpha_continuous s a m)) = _
  rw [hm]
  have hnot : (5:ℤ) ∉ tenReferenceRows := by simp [tenReferenceRows]
  have hzero : finiteAxialHop alpha rawSign_alpha_continuous s r 5 = 0 :=
    finiteAxialHop_alpha_zero_largeLag r 5 s (by
      rw [abs_of_nonpos (by omega)]
      omega)
  ext f : 1
  simp only [smul_apply,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
  have hTerm (a m : ℤ) :
      axialL2Projection r (finiteAxialHop alpha rawSign_alpha_continuous s a m f) =
        if r = a then finiteAxialHop alpha rawSign_alpha_continuous s a m f else 0 := by
    have h := congrArg (fun L : CellL2 →L[ℂ] CellL2 => L f)
      (axialProjection_comp_finiteAxialHop r a m s alpha rawSign_alpha_continuous)
    by_cases h' : r = a <;> simpa only [h',ite_true,ite_false,ContinuousLinearMap.comp_apply,zero_apply] using h
  simp_rw [hTerm]
  rw [Finset.sum_eq_single_of_mem r hr']
  · simp only [ite_true,Finset.sum_insert hnot,hzero,zero_apply,zero_add,Finset.smul_sum]
  · intro a _ ha
    simp [ha.symm]

end PeriodicAcoustic.Class56
