import PeriodicAcoustic.ResidualFibreMultiplicity

/-! A low-mode residual at a trial energy bounds the distance to any
nearby fibre eigenvalue below the chosen cap. The operator norm includes
all outgoing Fourier rows. -/

noncomputable section

open MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem fourierObservationInclusion_entrywise (S : Finset Index) (x : EuclideanSpace ℂ S) (m : Index) :
    fourierObservationInclusion S x m = ∑ j : S, (if m = j.1 then (1 : ℂ) else 0) * x j := by
  classical
  have hsum : (∑ j : S, x j • EuclideanSpace.single j (1 : ℂ)) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun S ℂ).sum_repr x
  conv_lhs => rw [← hsum]
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  congr 1
  ext j
  rw [map_smul, fourierObservationInclusion_single]
  by_cases h : m = j.1 <;> simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, h]

theorem fourierObservationInclusion_apply (S : Finset Index) (x : EuclideanSpace ℂ S) (m : Index) :
    fourierObservationInclusion S x m = if hm : m ∈ S then x ⟨m,hm⟩ else 0 := by
  classical
  rw [fourierObservationInclusion_entrywise]
  by_cases h : m ∈ S
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨m,h⟩ : S)]
    · simp
    · intro j _ hj
      have hn : m ≠ j.1 := fun hj' => hj (Subtype.ext hj'.symm)
      simp [hn]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    have hn : m ≠ j.1 := fun hj => h (hj.symm ▸ j.2)
    simp [hn]

theorem fourierObservationInclusion_norm (S : Finset Index) (x : EuclideanSpace ℂ S) :
    ‖fourierObservationInclusion S x‖ = ‖x‖ := by
  let I := fourierObservationInclusion S
  have h : I.adjoint (I x) = x := by
    ext j
    rw [fourierObservationInclusion_adjoint_apply, fourierObservationInclusion_apply, dite_eq_left j.2]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hh : inner ℂ (I x) (I x) = inner ℂ x x := by
    rw [← adjoint_inner_right I, h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh
  exact_mod_cast hh

theorem fourierObservationInclusion_opNorm_le_one (S : Finset Index) : ‖fourierObservationInclusion S‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [fourierObservationInclusion_norm, one_mul]

theorem fourierObservationInclusion_adjoint_opNorm_le_one (S : Finset Index) :
    ‖(fourierObservationInclusion S).adjoint‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact fourierObservationInclusion_opNorm_le_one S

theorem fourierObservationInclusion_adjoint_reconstruct (S : Finset Index) (c : FourierL2)
    (hc : ∀ n ∉ S, c n = 0) : fourierObservationInclusion S ((fourierObservationInclusion S).adjoint c) = c := by
  ext n
  rw [fourierObservationInclusion_apply]
  by_cases hn : n ∈ S
  · rw [dite_eq_left hn, fourierObservationInclusion_adjoint_apply]
  · rw [dite_eq_right hn, hc n hn]

/-- The finite residual as a matrix operator, taking all rows reached by
the trial columns and all observation rows. -/
def TrigTensor.finiteSectionResidual (A : TrigTensor) (q : Phase) (s : ℝ) (F Y : Finset Index)
    (U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F) : EuclideanSpace ℂ Y →L[ℂ]
      EuclideanSpace ℂ (A.residualRows Y F) :=
  (fourierObservationInclusion (A.residualRows Y F)).adjoint.comp
    ((A.finiteShiftedTrial q s F).comp U - fourierObservationInclusion Y)

theorem TrigTensor.finiteSectionResidual_entrywise (A : TrigTensor) (q : Phase) (s : ℝ) (F Y : Finset Index)
    (U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F) (x : EuclideanSpace ℂ Y) (m : A.residualRows Y F) :
    A.finiteSectionResidual q s F Y U x m =
      (∑ j : F, (A.normalizedEntry q m.1 j.1 - (if m.1 = j.1 then (s : ℂ) else 0)) * U x j) -
        (if hm : m.1 ∈ Y then x ⟨m.1,hm⟩ else 0) := by
  rw [finiteSectionResidual, comp_apply, fourierObservationInclusion_adjoint_apply, sub_apply, lp.coeFn_sub,
    Pi.sub_apply, comp_apply, A.finiteShiftedTrial_entrywise, fourierObservationInclusion_apply]

theorem TrigTensor.finiteSectionResidual_reconstruct (A : TrigTensor) (q : Phase) (s : ℝ) (F Y : Finset Index)
    (U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F) :
    (fourierObservationInclusion (A.residualRows Y F)).comp (A.finiteSectionResidual q s F Y U) =
      (A.finiteShiftedTrial q s F).comp U - fourierObservationInclusion Y := by
  ext x : 1
  rw [comp_apply, finiteSectionResidual, comp_apply, fourierObservationInclusion_adjoint_reconstruct]
  intro m hm
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, comp_apply, A.finiteShiftedTrial_zero_outside q s F Y (U x) hm,
    fourierObservationInclusion_apply, dite_eq_right (fun h => hm (Finset.mem_union_left _ h)), sub_zero]

/-- Restricting to the full outgoing row set preserves the exact operator
norm. No Frobenius relaxation is required. -/
theorem TrigTensor.finiteSectionResidual_opNorm_eq (A : TrigTensor) (q : Phase) (s : ℝ) (F Y : Finset Index)
    (U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F) :
    ‖A.finiteSectionResidual q s F Y U‖ = ‖(A.finiteShiftedTrial q s F).comp U - fourierObservationInclusion Y‖ := by
  apply le_antisymm
  · rw [finiteSectionResidual]
    exact (opNorm_comp_le _ _).trans <| mul_le_of_le_one_left (norm_nonneg _)
      (fourierObservationInclusion_adjoint_opNorm_le_one _)
  · rw [← A.finiteSectionResidual_reconstruct q s F Y U]
    exact (opNorm_comp_le _ _).trans <| mul_le_of_le_one_left (norm_nonneg _)
      (fourierObservationInclusion_opNorm_le_one _)

/-- Normalized energy dependence is exactly the finite zero-padded identity. -/
theorem TrigTensor.finiteShiftedTrial_sub (A : TrigTensor) (q : Phase) (lam s : ℝ) (F : Finset Index) :
    A.finiteShiftedTrial q s F - A.finiteShiftedTrial q lam F =
      ((lam : ℂ)-(s : ℂ)) • fourierObservationInclusion F := by
  classical
  ext x : 1
  ext m
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    A.finiteShiftedTrial_entrywise, A.finiteShiftedTrial_entrywise, fourierObservationInclusion_entrywise,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all
  ring

private theorem TrigTensor.finiteShiftedTrial_adjoint_zero_of_kernel (A : TrigTensor) (q : Phase)
    (lam : ℝ) (F : Finset Index) (c : A.fourierFibreKernel q lam) : (A.finiteShiftedTrial q lam F).adjoint c.1 = 0 := by
  have hc := A.fourierFibreKernel_le_finiteTrial_orthogonal q lam F c.2
  rw [Submodule.mem_orthogonal] at hc
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right, inner_zero_right]
  exact hc _ ⟨x,rfl⟩

theorem TrigTensor.finiteSectionResidual_energy_difference_opNorm_le (A : TrigTensor) (q : Phase) (lam s : ℝ)
    (F Y : Finset Index) (U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F) :
    ‖A.finiteSectionResidual q lam F Y U‖ ≤ |lam-s| * ‖U‖ + ‖A.finiteSectionResidual q s F Y U‖ := by
  let R (t : ℝ) := (A.finiteShiftedTrial q t F).comp U - fourierObservationInclusion Y
  rw [A.finiteSectionResidual_opNorm_eq, A.finiteSectionResidual_opNorm_eq]
  change ‖R lam‖ ≤ _ + ‖R s‖
  have hsub : R s - R lam = ((lam : ℂ)-(s : ℂ)) • ((fourierObservationInclusion F).comp U) := by
    dsimp only [R]
    rw [sub_sub_sub_cancel_right, ← sub_comp, A.finiteShiftedTrial_sub, smul_comp]
  have hcomp : ‖(fourierObservationInclusion F).comp U‖ ≤ ‖U‖ :=
    (opNorm_comp_le _ _).trans <| mul_le_of_le_one_left (norm_nonneg _)
      (fourierObservationInclusion_opNorm_le_one F)
  calc
    ‖R lam‖ = ‖R s - (R s - R lam)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖R s‖ + ‖R s - R lam‖ := norm_sub_le _ _
    _ = |lam-s| * ‖(fourierObservationInclusion F).comp U‖ + ‖R s‖ := by
      rw [hsub, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, add_comm]
    _ ≤ |lam-s| * ‖U‖ + ‖R s‖ := add_le_add (mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)) le_rfl

theorem TrigTensor.sqrt_massFloor_le_nearby_residual_of_fourierFibreKernel (A : TrigTensor) (q : Phase)
    (lam s a B : ℝ) (K : ℕ) (F : Finset Index) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hq : ∀ i, |q i| ≤ 1/2) (hlam : lam ≤ B) (c : A.fourierFibreKernel q lam) (hc : c.1 ≠ 0)
    (U : EuclideanSpace ℂ (modeCube K) →L[ℂ] EuclideanSpace ℂ F) :
    Real.sqrt (1-B/(a*((K : ℝ)+1/2)^2)) ≤
      |lam-s| * ‖U‖ + ‖A.finiteSectionResidual q s F (modeCube K) U‖ := by
  let Y := modeCube K
  let D := A.finiteShiftedTrial q lam F
  let I := fourierObservationInclusion Y
  let R := D.comp U - I
  let η := 1-B/(a*((K : ℝ)+1/2)^2)
  have hcpos : 0 < ‖c.1‖ := norm_pos_iff.mpr hc
  have hmass : η * ‖c.1‖^2 ≤ ‖I.adjoint c.1‖^2 := A.fourierFibreKernel_low_mode_mass q lam a B K ha hell hq hlam c
  have hsq : Real.sqrt η * ‖c.1‖ ≤ ‖I.adjoint c.1‖ := by
    calc
      Real.sqrt η * ‖c.1‖ = Real.sqrt (η * ‖c.1‖^2) := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt (‖I.adjoint c.1‖^2) := Real.sqrt_le_sqrt hmass
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  have hR : R.adjoint c.1 = -(I.adjoint c.1) := by
    simp [R, map_sub, adjoint_comp, D, A.finiteShiftedTrial_adjoint_zero_of_kernel q lam F c]
  have hobs : ‖I.adjoint c.1‖ ≤ ‖R‖ * ‖c.1‖ := by
    have h := R.adjoint.le_opNorm c.1
    rwa [hR, norm_neg, LinearIsometryEquiv.norm_map] at h
  have hlamres : Real.sqrt η ≤ ‖A.finiteSectionResidual q lam F Y U‖ := by
    rw [A.finiteSectionResidual_opNorm_eq]
    exact le_of_mul_le_mul_right (hsq.trans hobs) hcpos
  exact hlamres.trans (A.finiteSectionResidual_energy_difference_opNorm_le q lam s F Y U)

/-- The same estimate holds for every nonzero eigenvector of the actual
self-adjoint real fibre, with `lam` in normalized energy units. -/
theorem TrigTensor.sqrt_massFloor_le_nearby_residual_of_operator_eigenvector (A : TrigTensor) (q : Phase)
    (lam s a B : ℝ) (K : ℕ) (F : Finset Index) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hq : ∀ i, |q i| ≤ 1/2) (hlam : lam ≤ B) (u : CellL2) (hu : u ≠ 0)
    (hEig : (u, (↑(4*Real.pi^2*lam : ℝ) : ℂ) • u) ∈
      (realFibreOperator A.field A.boundedField a ha hell (physicalPhase q)).graph)
    (U : EuclideanSpace ℂ (modeCube K) →L[ℂ] EuclideanSpace ℂ F) :
    Real.sqrt (1-B/(a*((K : ℝ)+1/2)^2)) ≤
      |lam-s| * ‖U‖ + ‖A.finiteSectionResidual q s F (modeCube K) U‖ := by
  let c : FourierL2 := mFourierBasis.repr u
  have hker : c ∈ A.fourierFibreKernel q lam := by
    apply (A.mem_fourierFibreKernel_iff_operator_eigenvector q lam a ha hell hq c).mpr
    simpa only [c, LinearIsometryEquiv.symm_apply_apply] using hEig
  have hc : c ≠ 0 := fun h => hu (mFourierBasis.repr.injective (h.trans (mFourierBasis.repr.map_zero).symm))
  exact A.sqrt_massFloor_le_nearby_residual_of_fourierFibreKernel q lam s a B K F ha hell hq hlam ⟨c,hker⟩ hc U

/-- The strict operator-norm test on all outgoing rows omits the energy. -/
theorem TrigTensor.omitted_of_finiteSectionResidual_opNorm_lt (A : TrigTensor) (q : Phase)
    (s a B : ℝ) (K : ℕ) (F : Finset Index) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hq : ∀ i, |q i| ≤ 1/2) (hs : s ≤ B)
    (U : EuclideanSpace ℂ (modeCube K) →L[ℂ] EuclideanSpace ℂ F)
    (hU : ‖A.finiteSectionResidual q s F (modeCube K) U‖ <
      Real.sqrt (1-B/(a*((K : ℝ)+1/2)^2))) :
    ¬ Present A.field (physicalPhase q) (4*Real.pi^2*s) := by
  intro h
  obtain ⟨u, hu, hEig⟩ := (realFibreOperator_present_iff A.field A.boundedField
    a ha hell (physicalPhase q) (4*Real.pi^2*s)).mp h
  have hle := A.sqrt_massFloor_le_nearby_residual_of_operator_eigenvector
    q s s a B K F ha hell hq hs u hu hEig U
  simp only [sub_self, abs_zero, zero_mul, zero_add] at hle
  exact (not_lt_of_ge hle) hU

/-- At fixed phase and trial the full operator-norm test at both endpoints
passes throughout the panel, for any common strict threshold. -/
theorem TrigTensor.finiteSectionResidual_opNorm_lt_on_segment (A : TrigTensor) (q : Phase)
    (F Y : Finset Index) (U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F)
    {l r ρ t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hl : ‖A.finiteSectionResidual q l F Y U‖ < ρ)
    (hr : ‖A.finiteSectionResidual q r F Y U‖ < ρ) :
    ‖A.finiteSectionResidual q ((1-t)*l+t*r) F Y U‖ < ρ := by
  let R (s : ℝ) := (A.finiteShiftedTrial q s F).comp U - fourierObservationInclusion Y
  simp only [A.finiteSectionResidual_opNorm_eq] at hl hr ⊢
  change ‖R l‖ < ρ at hl
  change ‖R r‖ < ρ at hr
  change ‖R ((1-t)*l+t*r)‖ < ρ
  have hdiff (x y : ℝ) : R x - R y =
      ((y : ℂ)-(x : ℂ)) • ((fourierObservationInclusion F).comp U) := by
    dsimp only [R]
    rw [sub_sub_sub_cancel_right, ← sub_comp, A.finiteShiftedTrial_sub, smul_comp]
  have hconv : R ((1-t)*l+t*r) = ((1-t : ℝ) : ℂ) • R l + (t : ℂ) • R r := by
    have hrel : R ((1-t)*l+t*r) - R l = (t : ℂ) • (R r - R l) := by
      rw [hdiff, hdiff, smul_smul]
      congr 1
      push_cast
      ring
    calc
      R ((1-t)*l+t*r) = (t : ℂ) • (R r - R l) + R l := sub_eq_iff_eq_add.mp hrel
      _ = ((1-t : ℝ) : ℂ) • R l + (t : ℂ) • R r := by
        rw [smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
  let M := max ‖R l‖ ‖R r‖
  have hM : M < ρ := max_lt hl hr
  have ht : 0 ≤ 1-t := sub_nonneg.mpr ht₁
  calc
    _ ≤ (1-t)*‖R l‖ + t*‖R r‖ := by
      rw [hconv]
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
        abs_of_nonneg ht₀] using norm_add_le (((1-t : ℝ) : ℂ) • R l) ((t : ℂ) • R r)
    _ ≤ (1-t)*M+t*M :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₀)
    _ = M := by ring
    _ < ρ := hM

end PeriodicAcoustic
