import PeriodicAcoustic.Class37AxialOffBlock

/-! Opposite signs on the outer axial labels decouple exactly for a
finite-degree axial profile. The statements use the actual weak pencil. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Fourier support defined only in terms of the axial label; transverse
Fourier support may be infinite. -/
def AxialL2SupportedOn (S : Set ℤ) (f : CellL2) : Prop :=
  ∀ n, n 0 ∉ S → mFourierCoeff f n = 0

private theorem l2_ext_of_coeff {f g : CellL2} (heq : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using heq n

private theorem axialProjection_eq_zero_of_off_support {S : Set ℤ} {f : CellL2}
    (hf : AxialL2SupportedOn S f) {r : ℤ} (hr : r ∉ S) : axialL2Projection r f = 0 := by
  apply l2_ext_of_coeff
  intro n
  rw [axialL2Projection_coeff,← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn,hf n (hn.symm ▸ hr)]
  · rw [ite_eq_right hn]

theorem inner_eq_zero_of_disjoint_axialSupport {S T : Set ℤ} {f g : CellL2}
    (hST : Disjoint S T) (hf : AxialL2SupportedOn S f) (hg : AxialL2SupportedOn T g) :
    inner ℂ f g = 0 := by
  have hzero (r : ℤ) : inner ℂ (axialL2Projection r f) (axialL2Projection r g) = 0 := by
    by_cases hr : r ∈ S
    · have hT : r ∉ T := fun h => Set.disjoint_left.mp hST hr h
      rw [axialProjection_eq_zero_of_off_support hg hT,inner_zero_right]
    · rw [axialProjection_eq_zero_of_off_support hf hr,inner_zero_left]
  rw [← (axialL2Projection_inner_hasSum f g).tsum_eq]
  simp only [hzero,tsum_zero]

/-- Each Fourier row of the physical axial multiplier is the convergent
pairing of the original state coefficients with the multiplier coefficients. -/
theorem axialMultiplier_coeff_hasSum (α : Cell → ℝ) (hα : Continuous α)
    (f : CellL2) (m : Index) :
    HasSum (fun n : Index => mFourierCoeff f n * axialProfileCoeff α (m-n))
        (mFourierCoeff (axialProfileMultiplier α hα f) m) := by
  let L := (coefficientCLM m).comp (axialProfileMultiplier α hα)
  have h := L.hasSum ((mFourierBasis (d := Fin 3)).hasSum_repr f)
  rw [show L f = mFourierCoeff (axialProfileMultiplier α hα f) m from coefficientCLM_apply _ _] at h
  apply h.congr_fun
  intro n
  rw [map_smul,mFourierBasis_repr]
  simp only [L,ContinuousLinearMap.comp_apply,coefficientCLM_apply,smul_eq_mul]
  congr 1
  rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply,inner_axialProfileMultiplier_modes]

/-- Modes whose axial labels differ by more than the profile degree do
not couple, even for infinite collections of angular modes. -/
theorem axialProfileMultiplier_inner_eq_zero_of_separated_support
    {M : ℕ} {α : Cell → ℝ} (hα : Continuous α) (hdegree : AxialProfileDegree M α)
    {S T : Set ℤ} {f g : CellL2} (hf : AxialL2SupportedOn S f) (hg : AxialL2SupportedOn T g)
    (hsep : ∀ i ∈ S, ∀ j ∈ T, (M : ℤ) < |i-j|) :
    inner ℂ f (axialProfileMultiplier α hα g) = 0 := by
  have hm (m : Index) (hm : m 0 ∈ S) : mFourierCoeff (axialProfileMultiplier α hα g) m = 0 := by
    have hz (n : Index) : mFourierCoeff g n * axialProfileCoeff α (m-n) = 0 := by
      by_cases hn : n 0 ∈ T
      · have hhop : (M : ℤ) < |(m-n) 0| := by simpa only [Pi.sub_apply] using hsep (m 0) hm (n 0) hn
        rw [hdegree (m-n) hhop,mul_zero]
      · rw [hg n hn,zero_mul]
    have he := (axialMultiplier_coeff_hasSum α hα g m).tsum_eq
    simpa only [hz,tsum_zero] using he.symm
  have hParseval : inner ℂ f (axialProfileMultiplier α hα g) =
      ∑' n, conj (mFourierCoeff f n) * mFourierCoeff (axialProfileMultiplier α hα g) n := by
    let e := (mFourierBasis (d := Fin 3)).repr
    rw [← e.inner_map_map,lp.inner_eq_tsum]
    simp only [e,mFourierBasis_repr,RCLike.inner_apply,mul_comm]
  rw [hParseval]
  have hz (n : Index) : conj (mFourierCoeff f n) * mFourierCoeff (axialProfileMultiplier α hα g) n = 0 := by
    by_cases hn : n 0 ∈ S
    · rw [hm n hn,mul_zero]
    · rw [hf n hn,map_zero,zero_mul]
  simp only [hz,tsum_zero]

private theorem shiftedFormGrad_axialSupport {S : Set ℤ} {u : formGraph 0}
    (hu : AxialL2SupportedOn S (formGraphValue 0 u)) (k : Phase) (j : Fin 3) :
    AxialL2SupportedOn S (shiftedFormGrad k j u) := by
  intro n hn
  rw [← coefficientCLM_apply,shiftedFormGrad,add_apply,smul_apply,map_add,map_smul]
  simp only [coefficientCLM_apply,hu n hn,smul_zero,add_zero]
  have hg := (mem_formGraph 0 _).mp u.property j n
  change mFourierCoeff (formGraphGrad 0 j u) n = (momentum 0 n j : ℂ)*mFourierCoeff (formGraphValue 0 u) n at hg
  rw [hg,hu n hn,mul_zero]

private theorem axialShiftedMomentum_support {S : Set ℤ} {u : formGraph 0}
    (hu : AxialL2SupportedOn S (formGraphValue 0 u)) (s : ℂ) :
    AxialL2SupportedOn S (axialShiftedMomentum s u) := by
  intro n hn
  have hg := shiftedFormGrad_axialSupport hu 0 0 n hn
  have hzero : shiftedFormGrad 0 0 u = formGraphGrad 0 0 u := by simp [shiftedFormGrad]
  rw [hzero] at hg
  rw [← coefficientCLM_apply,axialShiftedMomentum,map_add,map_smul]
  simp only [coefficientCLM_apply,hu n hn,hg,smul_zero,add_zero]

private theorem axialProfileMultiplier_axiallyInvariant
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) : AxiallyInvariant (stationaryField 0 G c) := by
  intro t
  apply Filter.Eventually.of_forall
  intro x i j
  have ht : transversePoint (x+Pi.single 0 t) = transversePoint x := by
    funext l
    simp [transversePoint]
  simp only [stationaryField,ht,Pi.zero_apply]

theorem transverseReference_pairing_eq_zero_of_disjoint_axialSupport
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (k : Phase)
    {S T : Set ℤ} {v u : formGraph 0} (hST : Disjoint S T)
    (hv : AxialL2SupportedOn S (formGraphValue 0 v)) (hu : AxialL2SupportedOn T (formGraphValue 0 u)) :
    inner ℂ v (formPencil (stationaryField 0 G c) hB E k u) = 0 := by
  rw [inner_formPencil,inner_eq_zero_of_disjoint_axialSupport hST hv hu,mul_zero,sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  let M := fieldEntryCLM (stationaryField 0 G c) hB i j
  have hM := fieldEntryCLM_commutes_axial (stationaryField 0 G c) hB
    (axialProfileMultiplier_axiallyInvariant G c) i j
  have hsum := axialL2Projection_operator_inner_hasSum M hM (shiftedFormGrad k i v) (shiftedFormGrad k j u)
  have hzero (r : ℤ) : inner ℂ (axialL2Projection r (shiftedFormGrad k i v))
      (M (axialL2Projection r (shiftedFormGrad k j u))) = 0 := by
    by_cases hr : r ∈ S
    · have hT : r ∉ T := fun h => Set.disjoint_left.mp hST hr h
      rw [axialProjection_eq_zero_of_off_support (shiftedFormGrad_axialSupport hu k j) hT,map_zero,inner_zero_right]
    · rw [axialProjection_eq_zero_of_off_support (shiftedFormGrad_axialSupport hv k i) hr,inner_zero_left]
  rw [← hsum.tsum_eq]
  simp only [hzero,tsum_zero]

/-- If opposite outer signs are farther apart than the profile degree,
the complete linked complex weak pencil has no such matrix elements. -/
theorem stationaryField_linkedPencil_eq_zero_of_separated_axialSupport
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {M : ℕ} (hdegree : AxialProfileDegree M α)
    {S T : Set ℤ} {v u : formGraph 0}
    (hv : AxialL2SupportedOn S (formGraphValue 0 v)) (hu : AxialL2SupportedOn T (formGraphValue 0 u))
    (hsep : ∀ i ∈ S, ∀ j ∈ T, (M : ℤ) < |i-j|) :
    inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) = 0 := by
  have hST : Disjoint S T := Set.disjoint_left.mpr (fun i hi hj => by
    have h := hsep i hi i hj
    simp at h
    omega)
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u,
    transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c hB E (linkedPhase b c 0) hST hv hu,
    axialProfileMultiplier_inner_eq_zero_of_separated_support hα hdegree
      (axialShiftedMomentum_support hv (conj s)) (axialShiftedMomentum_support hu s) hsep,zero_add]

theorem negative_positive_outer_axial_separation (M N : ℕ) (hMN : M < 2*(N+1)) :
    ∀ i ∈ Iio (-(N : ℤ)), ∀ j ∈ Ioi (N : ℤ), (M : ℤ) < |i-j| := by
  intro i hi j hj
  have hi' : i < -(N : ℤ) := hi
  have hj' : (N : ℤ) < j := hj
  have hMN' : (M : ℤ) < 2*((N : ℤ)+1) := by exact_mod_cast hMN
  rw [abs_of_nonpos (by omega)]
  omega

theorem positive_negative_outer_axial_separation (M N : ℕ) (hMN : M < 2*(N+1)) :
    ∀ i ∈ Ioi (N : ℤ), ∀ j ∈ Iio (-(N : ℤ)), (M : ℤ) < |i-j| := by
  intro i hi j hj
  rw [abs_sub_comm]
  exact negative_positive_outer_axial_separation M N hMN j hj i hi

/-- Opposite outer signs decouple in the entire weak graph, in both
directions, at the exact degree-dependent central cutoff. -/
theorem stationaryField_linkedPencil_opposite_outer_zero
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    {v u : formGraph 0} (hv : AxialL2SupportedOn (Iio (-(N : ℤ))) (formGraphValue 0 v))
    (hu : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 u)) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    inner ℂ v (P u) = 0 ∧ inner ℂ u (P v) = 0 := by
  exact ⟨stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdegree
      hv hu (negative_positive_outer_axial_separation M N hMN),
    stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdegree
      hu hv (positive_negative_outer_axial_separation M N hMN)⟩

end PeriodicAcoustic.Class37
