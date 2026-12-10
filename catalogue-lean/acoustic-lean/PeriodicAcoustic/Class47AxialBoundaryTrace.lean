import PeriodicAcoustic.Class38FiniteHopOperator
import PeriodicAcoustic.Class38BridgeSliceEntries
import PeriodicAcoustic.Class38ConstantRowShellTail
import PeriodicAcoustic.ComplexFourierRows

/-! Injectivity of the finite axial boundary trace in the mean-zero
kernel of the genuine stationary weak pencil. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem rowSupport (r : ℤ) (v : formGraph 0) :
    AxialL2SupportedOn {r} (formGraphValue 0 (axialProjection r v)) := by
  intro n hn
  rw [axialProjection_value_coeff, ite_eq_right (show n 0 ≠ r from hn)]

private theorem projectedRow_eq_zero_coeff {n : Index} {u : formGraph 0}
    (h : axialL2Projection (n 0) (formGraphValue 0 u) = 0) :
    mFourierCoeff (formGraphValue 0 u) n = 0 := by
  have he := axialL2Projection_coeff (n 0) (formGraphValue 0 u) n
  rw [h, ite_eq_left (rfl : n 0 = n 0), ← coefficientCLM_apply n (0 : CellL2), map_zero] at he
  exact he.symm

private theorem axialProjection_fourierGraphMode {n : Index} {r : ℤ} (hr : n 0 = r) :
    axialProjection r (fourierGraphMode n) = fourierGraphMode n := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub, axialProjection_value, fourierGraphMode_value, sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext m
  simp only [mFourierBasis_repr, axialL2Projection_coeff]
  by_cases hm : m 0 = r
  · simp only [hm, ite_true]
  · have hmn : m ≠ n := fun h => hm ((congrArg (fun a : Index => a 0) h).trans hr)
    rw [ite_eq_right hm, ← mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply,
      Pi.single_eq_of_ne hmn]

private theorem finiteAxialHop_eq_zero_of_only_row
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {M : ℕ} (hdegree : AxialProfileDegree M α)
    {r m : ℤ} (hrm : r ≠ m) (u : formGraph 0)
    (hker : formPencil (stationaryField α G c) hA E (linkedPhase b c 0) u = 0)
    (hrows : ∀ j : ℤ, |r-j| ≤ (M : ℤ) → j ≠ m →
      axialL2Projection j (formGraphValue 0 u) = 0) :
    finiteAxialHop α hα 0 r m (formGraphValue 0 u) = 0 := by
  let T := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) 0)
  have hzero : T u = 0 := by
    unfold T
    have he : alignedShift (linkedPhase b c 0) (linkedDirection c) 0 =
        fun j => (linkedPhase b c 0 j : ℂ) := by
      funext j
      simp only [alignedShift, zero_mul, add_zero]
    rw [he, ← formPencil_eq_complexFormPencil]
    exact hker
  have htail : AxialL2SupportedOn {j : ℤ | (M : ℤ) < |r-j|}
      (formGraphValue 0 (u - axialProjection m u)) := by
    intro n hn
    rw [map_sub, ← coefficientCLM_apply n, map_sub, coefficientCLM_apply,
      coefficientCLM_apply, axialProjection_value_coeff]
    by_cases hm : n 0 = m
    · rw [ite_eq_left hm, sub_self]
    · rw [ite_eq_right hm, sub_zero]
      exact projectedRow_eq_zero_coeff (hrows (n 0) (le_of_not_gt hn) hm)
  have hsep (i : ℤ) (hi : i ∈ ({r} : Set ℤ)) (j : ℤ)
      (hj : j ∈ {j : ℤ | (M : ℤ) < |r-j|}) : (M : ℤ) < |i-j| := by
    rw [Set.mem_singleton_iff.mp hi]
    exact hj
  have hpair (v : formGraph 0) :
      inner ℂ (formGraphValue 0 v) (finiteAxialHop α hα 0 r m (formGraphValue 0 u)) = 0 := by
    have ht := stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c
      hA hB E 0 hdegree (rowSupport r v) htail hsep
    change inner ℂ (axialProjection r v) (T (u - axialProjection m u)) = 0 at ht
    rw [map_sub, hzero, zero_sub, inner_neg_right, neg_eq_zero] at ht
    rw [← stationaryField_linkedPencil_pair_eq_finiteAxialHop α hα G hG b c hA hB E 0 hrm]
    exact ht
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  rw [← fourierGraphMode_value n]
  exact hpair (fourierGraphMode n)

private theorem transverseSectorForcing_full (r : ℤ) (f : TransverseL2) :
    transverseSectorForcing r (charMul (axialSectorCharacter r) (transverseL2Lift f)) = f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr]
  have he := transverseSectorForcing_coeff r (charMul (axialSectorCharacter r) (transverseL2Lift f))
    (Fin.cases r n) rfl
  change mFourierCoeff (transverseSectorForcing r
    (charMul (axialSectorCharacter r) (transverseL2Lift f))) n = _ at he
  rw [he, charMul_coeff, show Fin.cases r n - axialSectorCharacter r = padTransverseFrequency n by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [padTransverseFrequency, axialSectorCharacter]
    · simp [padTransverseFrequency, axialSectorCharacter], transverseL2Lift_coeff_padding]

private theorem projection_eq_zero_of_hop
    (α : Cell → ℝ) (hα : Continuous α) {r m : ℤ} (hr : r ≠ 0) (hm : m ≠ 0)
    (hnz : ∀ᵐ y : TransverseCell ∂volume, axialSliceFourierCoeff α y (r-m) ≠ 0)
    (u : CellL2) (h : finiteAxialHop α hα 0 r m u = 0) :
    axialL2Projection m u = 0 := by
  let a (y : TransverseCell) := axialSliceFourierCoeff α y (r-m)
  let w := transverseSectorForcing m u
  have ha : Continuous a := axialSliceFourierCoeff_continuous α hα _
  let A : C(TransverseCell, ℂ) := ⟨a, ha⟩
  have htop : MemLp a ⊤ (volume : Measure TransverseCell) := by
    apply memLp_top_of_bound ha.aestronglyMeasurable ‖A‖
    exact Eventually.of_forall fun x => A.norm_coe_le_norm x
  have hwMem : MemLp (fun y => a y * w y) 2 (volume : Measure TransverseCell) :=
    (Lp.memLp w).mul' (p := ⊤) htop
  let z : TransverseL2 := hwMem.toLp _
  let v := charMul (axialSectorCharacter r) (transverseL2Lift z)
  have hv := finiteAxialHop_pair_eq_slice α hα 0 r m v u
  rw [h, inner_zero_right, transverseSectorForcing_full] at hv
  have hmomentum : axialHopMomentum 0 r m ≠ 0 := by
    simp [axialHopMomentum, hr, hm, Real.pi_ne_zero]
  have hzero := (mul_eq_zero.mp hv.symm).resolve_left hmomentum
  have hzz : inner ℂ z z = 0 := by
    rw [L2.inner_def, ← hzero]
    apply integral_congr_ae
    filter_upwards [hwMem.coeFn_toLp] with y hy
    have hzy : z y = a y * w y := hy
    rw [RCLike.inner_apply]
    change z y * conj (z y) = a y * (conj (z y) * w y)
    nth_rw 1 [hzy]
    ring
  have hz : z = 0 := inner_self_eq_zero.mp hzz
  have hw : w = 0 := by
    apply Lp.ext
    filter_upwards [hwMem.coeFn_toLp, hnz, Lp.coeFn_zero (μ := (volume : Measure TransverseCell))
      (E := ℂ) (p := 2)] with y hy hn hy0
    change z y = a y * w y at hy
    have hh : a y * w y = 0 := by
      rw [← hy]
      simp only [hz,hy0,Pi.zero_apply]
    exact ((mul_eq_zero.mp hh).resolve_left hn).trans hy0.symm
  apply norm_eq_zero.mp
  rw [← norm_transverseSectorForcing]
  change ‖w‖ = 0
  rw [hw,norm_zero]

/-- For positive finite axial degree `M`, the rows `1 ≤ |n| ≤ M` determine
a vector in the mean-zero kernel of the real linked fibre. -/
theorem axialBoundaryTrace_eq_zero_of_kernel
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {M : ℕ} (hM : 0 < M) (hdegree : AxialProfileDegree M α)
    (hnz : ∀ᵐ y : TransverseCell ∂volume, axialSliceFourierCoeff α y (M : ℤ) ≠ 0)
    (u : formGraph 0)
    (hker : formPencil (stationaryField α G c) hA E (linkedPhase b c 0) u = 0)
    (hmean : axialL2Projection 0 (formGraphValue 0 u) = 0)
    (htrace : ∀ j : ℤ, j ≠ 0 → |j| ≤ (M : ℤ) →
      axialL2Projection j (formGraphValue 0 u) = 0) :
    u = 0 := by
  let v := formGraphValue 0 u
  have hone (r m : ℤ) (hrm : r ≠ m) (hr : r ≠ 0) (hm : m ≠ 0)
      (hcoef : ∀ᵐ y : TransverseCell ∂volume, axialSliceFourierCoeff α y (r-m) ≠ 0)
      (hrows : ∀ j : ℤ, |r-j| ≤ (M : ℤ) → j ≠ m → axialL2Projection j v = 0) :
      axialL2Projection m v = 0 :=
    projection_eq_zero_of_hop α hα hr hm hcoef v
      (finiteAxialHop_eq_zero_of_only_row α hα G hG b c hA hB E hdegree hrm u hker hrows)
  have hneg : ∀ᵐ y : TransverseCell ∂volume, axialSliceFourierCoeff α y (-(M : ℤ)) ≠ 0 := by
    filter_upwards [hnz] with y hy
    rw [axialSliceFourierCoeff_neg]
    intro hz
    apply hy
    simpa only [Complex.conj_conj, map_zero] using congrArg (starRingEnd ℂ) hz
  have hcast : 0 < (M : ℤ) := by exact_mod_cast hM
  have hall (N : ℕ) : ∀ j : ℤ, |j| ≤ (M : ℤ) + (N : ℤ) → axialL2Projection j v = 0 := by
    induction N with
    | zero =>
      intro j hj
      by_cases hz : j = 0
      · simpa only [hz] using hmean
      · exact htrace j hz (by simpa only [Nat.cast_zero, add_zero] using hj)
    | succ N ih =>
      intro j hj
      by_cases hj' : |j| ≤ (M : ℤ) + (N : ℤ)
      · exact ih j hj'
      rw [abs_le] at hj
      simp only [Nat.cast_succ] at hj
      have hej : j = (M : ℤ)+(N : ℤ)+1 ∨ j = -((M : ℤ)+(N : ℤ)+1) := by
        by_contra! h
        apply hj'
        rw [abs_le]
        omega
      rcases hej with rfl | rfl
      · refine hone ((N : ℤ)+1) _ (by omega) (by omega) (by omega) ?_ ?_
        · rw [show (N : ℤ)+1-((M : ℤ)+(N : ℤ)+1) = -(M : ℤ) by omega]
          exact hneg
        · intro l hl hlne
          apply ih l
          rw [abs_le] at hl ⊢
          omega
      · refine hone (-((N : ℤ)+1)) _ (by omega) (by omega) (by omega) ?_ ?_
        · rw [show -((N : ℤ)+1)-(-((M : ℤ)+(N : ℤ)+1)) = (M : ℤ) by omega]
          exact hnz
        · intro l hl hlne
          apply ih l
          rw [abs_le] at hl ⊢
          omega
  by_contra hu
  obtain ⟨j,hj⟩ := exists_axialProjection_value_ne_zero 0 u hu
  exact hj (hall j.natAbs j (by rw [Int.natCast_natAbs]; omega))

/-- The axial boundary trace records the first `M` nonzero labels on
each side in physical `L²`. -/
def axialBoundaryTrace (M : ℕ) (u : formGraph 0)
    (j : {j : ℤ // j ≠ 0 ∧ |j| ≤ (M : ℤ)}) : CellL2 :=
  axialL2Projection j.val (formGraphValue 0 u)

/-- The finite axial boundary trace is injective on the mean-zero kernel
at every real linked phase with zero axial momentum parameter. -/
theorem injOn_axialBoundaryTrace_stationaryKernel
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {M : ℕ} (hM : 0 < M) (hdegree : AxialProfileDegree M α)
    (hnz : ∀ᵐ y : TransverseCell ∂volume, axialSliceFourierCoeff α y (M : ℤ) ≠ 0) :
    InjOn (axialBoundaryTrace M)
      {u : formGraph 0 | formPencil (stationaryField α G c) hA E (linkedPhase b c 0) u = 0 ∧
        axialL2Projection 0 (formGraphValue 0 u) = 0} := by
  intro u hu v hv htrace
  apply sub_eq_zero.mp
  apply axialBoundaryTrace_eq_zero_of_kernel α hα G hG b c hA hB E hM hdegree hnz (u - v)
  · rw [map_sub, hu.1, hv.1, sub_self]
  · rw [map_sub, map_sub, hu.2, hv.2, sub_self]
  · intro j hj hjM
    rw [map_sub, map_sub, sub_eq_zero]
    exact congrFun htrace ⟨j, hj, hjM⟩

end PeriodicAcoustic.Class47
