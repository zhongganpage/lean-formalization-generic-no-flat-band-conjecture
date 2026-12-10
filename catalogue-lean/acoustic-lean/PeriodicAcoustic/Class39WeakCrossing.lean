import PeriodicAcoustic.Class39FiniteAxialTruncation
import PeriodicAcoustic.Class39ReferencePhysical

/-! Exact weak decomposition of the physical pencil into its block
reference and the two bounded omitted operators. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The discarded part of the axial reference potential contains the
central block and every crossing between the three axial regions. -/
def omittedReferencePotential (N : ℕ) (W₀ : CellL2 →L[ℂ] CellL2) : CellL2 →L[ℂ] CellL2 :=
  let P := finiteReferenceL2Projection N ((N:ℤ)+1)
  let Q := finiteReferenceL2Projection N (-(N:ℤ)-1)
  W₀ - P.comp (W₀.comp P) - Q.comp (W₀.comp Q)

set_option maxHeartbeats 1200000 in
theorem norm_omittedReferencePotential_le (N : ℕ) (W₀ : CellL2 →L[ℂ] CellL2) :
    ‖omittedReferencePotential N W₀‖ ≤ 3*‖W₀‖ := by
  let P (r : ℤ) := finiteReferenceL2Projection N r
  let B (r : ℤ) := (P r).comp (W₀.comp (P r))
  have hP (r : ℤ) (f : CellL2) : ‖P r f‖ ≤ ‖f‖ := by
    dsimp only [P,finiteReferenceL2Projection,labelL2Projection]
    exact Submodule.norm_starProjection_apply_le _ f
  have hproj (r : ℤ) :
      ‖B r‖ ≤ ‖W₀‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W₀)
    intro f
    change ‖P r (W₀ (P r f))‖ ≤ ‖W₀‖*‖f‖
    exact (hP r (W₀ (P r f))).trans ((W₀.le_opNorm (P r f)).trans
      (mul_le_mul_of_nonneg_left (hP r f) (norm_nonneg W₀)))
  let B₁ := B ((N:ℤ)+1)
  let B₂ := B (-(N:ℤ)-1)
  have h₁ : ‖W₀ - B₁‖ ≤ ‖W₀‖ + ‖B₁‖ := norm_sub_le W₀ B₁
  have h₂ : ‖W₀ - B₁ - B₂‖ ≤ ‖W₀ - B₁‖ + ‖B₂‖ := norm_sub_le (W₀-B₁) B₂
  have h₃ : ‖B₁‖ ≤ ‖W₀‖ := hproj ((N:ℤ)+1)
  have h₄ : ‖B₂‖ ≤ ‖W₀‖ := hproj (-(N:ℤ)-1)
  have hel : ∀ x : ℝ, (x+x)+x = 3*x := fun x => by ring
  change ‖W₀ - B₁ - B₂‖ ≤ 3*‖W₀‖
  rw [← hel]
  exact h₂.trans (add_le_add (h₁.trans (add_le_add le_rfl h₃)) h₄)

private theorem row_fixed {r : ℤ} {f : CellL2}
    (h : AxialL2SupportedOn ({r} : Set ℤ) f) : axialL2Projection r f = f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hnr : n 0 = r
  · exact ite_eq_left hnr
  · rw [ite_eq_right hnr,h n hnr]

private theorem finiteReferenceL2Projection_single_row (N : ℕ) (l : ℤ) {r : ℤ} {f : CellL2}
    (h : AxialL2SupportedOn ({r} : Set ℤ) f) :
    finiteReferenceL2Projection N l f = if finiteReferenceLabel N r = l then f else 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,finiteReferenceL2Projection_coeff]
  by_cases hr : n 0 = r
  · rw [hr]
    split_ifs
    · rfl
    · rw [← coefficientCLM_apply,map_zero]
  · rw [h n hr,ite_self]
    split_ifs
    · exact (h n hr).symm
    · rw [← coefficientCLM_apply,map_zero]

private theorem referenceProjection_inner (N : ℕ) (r : ℤ) (f g : CellL2) :
    inner ℂ (finiteReferenceL2Projection N r f) g =
      inner ℂ f (finiteReferenceL2Projection N r g) := by
  dsimp only [finiteReferenceL2Projection,labelL2Projection]
  exact Submodule.inner_starProjection_left_eq_right _ f g

theorem omittedReferencePotential_single_row_pairing
    (N : ℕ) (W₀ : CellL2 →L[ℂ] CellL2) {r m : ℤ} {v u : CellL2}
    (hv : AxialL2SupportedOn ({r} : Set ℤ) v) (hu : AxialL2SupportedOn ({m} : Set ℤ) u) :
    inner ℂ v (omittedReferencePotential N W₀ u) =
      if IsOmittedAxialPair N r m then inner ℂ v (W₀ u) else 0 := by
  simp only [omittedReferencePotential,sub_apply,ContinuousLinearMap.comp_apply,inner_sub_right,
    ← referenceProjection_inner,finiteReferenceL2Projection_single_row _ _ hv,
    finiteReferenceL2Projection_single_row _ _ hu,
    finiteReferenceLabel_eq_posTail_iff,finiteReferenceLabel_eq_negTail_iff,
    IsOmittedAxialPair]
  by_cases hrp : (N:ℤ) < r <;> by_cases hmp : (N:ℤ) < m <;>
    by_cases hrn : r < -(N:ℤ) <;> by_cases hmn : m < -(N:ℤ) <;>
    try (exfalso; omega)
  all_goals simp [hrp,hmp,hrn,hmn]

/-- The infinite omitted operator has exactly the finite `r,m` entry at
any pair of axial test rows. -/
theorem omittedAxialOperator_single_row_pairing
    (N : ℕ) (W : AxialBlockFamily) (hs : Summable (omittedAxialLag N W))
    {r m : ℤ} {v u : CellL2}
    (hv : AxialL2SupportedOn ({r} : Set ℤ) v) (hu : AxialL2SupportedOn ({m} : Set ℤ) u) :
    inner ℂ v (omittedAxialOperator N W u) =
      if IsOmittedAxialPair N r m then inner ℂ v (W r m u) else 0 := by
  let F := (innerSL ℂ v).comp
    (ContinuousLinearMap.apply ℂ CellL2 u : (CellL2 →L[ℂ] CellL2) →L[ℂ] CellL2)
  change F (∑' j, omittedAxialLag N W j) = _
  rw [F.map_tsum hs]
  have hproj (j : ℤ) (hj : r-j ≠ m) : axialL2Projection (r-j) u = 0 := by
    rw [← row_fixed hu,axialL2Projection_orthogonal hj]
  have hoff (j : ℤ) (hj : j ≠ r-m) : F (omittedAxialLag N W j) = 0 := by
    change inner ℂ v (omittedAxialLag N W j u) = 0
    rw [← row_fixed hv,axialL2Projection_inner,axialL2Projection_omittedAxialLag]
    by_cases ho : IsOmittedAxialPair N r (r-j)
    · rw [ite_eq_left ho]
      simp only [projectedAxialBlock,ContinuousLinearMap.comp_apply,hproj j (by omega),map_zero,inner_zero_right]
    · rw [ite_eq_right ho,inner_zero_right]
  rw [tsum_eq_single (r-m) hoff]
  change inner ℂ v (omittedAxialLag N W (r-m) u) = _
  conv_lhs => rw [← row_fixed hv,axialL2Projection_inner,axialL2Projection_omittedAxialLag]
  rw [show r-(r-m) = m by omega]
  split_ifs
  · rw [projectedAxialBlock,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      row_fixed hu,← axialL2Projection_inner,row_fixed hv]
  · rw [inner_zero_right]

private theorem finiteReferenceGraphProjection_on_axialProjection
    (N : ℕ) (l r : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N l (axialProjection r u) =
      if finiteReferenceLabel N r = l then axialProjection r u else 0 := by
  have hval := finiteReferenceL2Projection_single_row N l (axialProjection_supported r u)
  rw [← finiteReferenceGraphProjection_value] at hval
  split_ifs with h
  · rw [ite_eq_left h] at hval
    exact finiteReferenceGraph_eq_of_coeff fun n => congrArg (fun f : CellL2 => mFourierCoeff f n) hval
  · rw [ite_eq_right h] at hval
    exact formGraph_zero_of_value_zero 0 _ hval

private theorem halfShiftReferencePencil_inner_axialRows
    (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0) (r m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (halfShiftReferencePencil N Tout Tin (axialProjection m u)) =
      if finiteReferenceLabel N r = finiteReferenceLabel N m then
        inner ℂ (axialProjection r v)
          (halfShiftReferenceBlockPencil N Tout Tin (finiteReferenceLabel N r) (axialProjection m u))
      else 0 := by
  rw [halfShiftReferencePencil_inner]
  let l : HalfShiftReferenceBlock N :=
    ⟨finiteReferenceLabel N r,finiteReferenceLabel_mem_all N r⟩
  rw [Finset.sum_eq_single l]
  · simp only [finiteReferenceGraphProjection_on_axialProjection,l,ite_true]
    by_cases h : finiteReferenceLabel N r = finiteReferenceLabel N m
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero,inner_zero_right]
  · intro j _ hj
    rw [finiteReferenceGraphProjection_on_axialProjection,
      ite_eq_right (fun h => hj (Subtype.ext h.symm)),inner_zero_left]
  · simp

private theorem halfShiftPencil_inner_axialRows
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E τ : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (r m : ℤ) (v u : formGraph 0) :
    let z := (Real.pi : ℂ) + (τ : ℂ)*Complex.I
    let f := formGraphValue 0 (axialProjection r v)
    let g := formGraphValue 0 (axialProjection m u)
    inner ℂ (axialProjection r v)
      (complexPencilWithPotential (stationaryField α G 0) hA E W (halfShiftPhase b τ)
        (axialProjection m u)) =
      inner ℂ (axialProjection r v)
        (formPencil (stationaryField 0 G 0) hB E (linkedPhase b 0 0) (axialProjection m u)) +
      (class39ShiftedAxialMomentum z r * class39ShiftedAxialMomentum z m) *
        inner ℂ f (axialProfileMultiplier α hα g) + inner ℂ f (W g) := by
  dsimp only
  rw [inner_complexPencilWithPotential,halfShiftPhase,
    stationaryField_linkedPencil_axial_split α hα G hG b 0 hA hB E,
    axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
    map_smul,inner_smul_left,inner_smul_right]
  simp only [class39ShiftedAxialMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]
  ring

private theorem axialProfileMultiplier_const_apply (a₀ : ℝ) (f : CellL2) :
    axialProfileMultiplier (fun _ => a₀) continuous_const f = (a₀ : ℂ) • f := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun _ _ _ => a₀)
    (continuous_boundedField (fun _ _ => continuous_const)) 0 0 f,
    Lp.coeFn_smul (a₀ : ℂ) f] with x h hsmul
  change axialProfileMultiplier (fun _ => a₀) continuous_const f x = _ at h
  rw [h,hsmul,Pi.smul_apply,smul_eq_mul]

private theorem axialProfileMultiplier_const_add (α d : Cell → ℝ) (a₀ : ℝ)
    (hα : Continuous α) (hd : Continuous d) (hαd : ∀ x, α x = a₀+d x) (f : CellL2) :
    axialProfileMultiplier α hα f = (a₀ : ℂ) • f+axialProfileMultiplier d hd f := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => d x) (continuous_boundedField (fun _ _ => hd)) 0 0 f,
    Lp.coeFn_add ((a₀ : ℂ) • f) (axialProfileMultiplier d hd f),
    Lp.coeFn_smul (a₀ : ℂ) f] with x h₁ h₂ hadd hsmul
  change axialProfileMultiplier α hα f x = _ at h₁
  change axialProfileMultiplier d hd f x = _ at h₂
  rw [h₁,hadd,Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul,h₂,hαd,Complex.ofReal_add,add_mul]

private theorem valuePotential_off_row
    (V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ r f, axialL2Projection r (V f) = V (axialL2Projection r f))
    {r m : ℤ} (hrm : r ≠ m) {v u : CellL2}
    (hv : AxialL2SupportedOn ({r} : Set ℤ) v) (hu : AxialL2SupportedOn ({m} : Set ℤ) u) :
    inner ℂ v (V u) = 0 := by
  have hVu : AxialL2SupportedOn ({m} : Set ℤ) (V u) := by
    intro n hn
    have hh := axialL2Projection_coeff m (V u) n
    rw [hV,row_fixed hu,ite_eq_right (show n 0 ≠ m from hn)] at hh
    exact hh
  exact inner_eq_zero_of_disjoint_axialSupport (Set.disjoint_singleton.mpr hrm) hv hVu

set_option maxHeartbeats 1300000 in
/-- The actual and reference weak pencils differ on every pair of
physical axial rows by precisely the two bounded omitted multipliers. -/
theorem halfShiftPhysicalCrossing_axialRows
    (N : ℕ) (α d : Cell → ℝ) (a₀ : ℝ) (hα : Continuous α) (hd : Continuous d)
    (hαd : ∀ x, α x = a₀+d x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E τ : ℝ)
    (W₀ U V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f))
    (hSum : Summable (omittedAxialLag N (class39OmittedBlocks
      ((Real.pi : ℂ) + (τ : ℂ)*Complex.I) (axialProfileMultiplier d hd) U)))
    (r m : ℤ) (v u : formGraph 0) :
    let Tout := complexPencilWithPotential (stationaryField α G 0) hA E ((W₀+U)+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) G 0) hA₀ E V (halfShiftPhase b τ)
    let K := omittedAxialOperator N (class39OmittedBlocks
      ((Real.pi : ℂ) + (τ : ℂ)*Complex.I) (axialProfileMultiplier d hd) U)
    let Q₀ := omittedReferencePotential N W₀
    let f := formGraphValue 0 (axialProjection r v)
    let g := formGraphValue 0 (axialProjection m u)
    inner ℂ (axialProjection r v) (Tout (axialProjection m u)) =
      inner ℂ (axialProjection r v) (halfShiftReferencePencil N Tout Tin (axialProjection m u)) +
        inner ℂ f ((K+Q₀) g) := by
  dsimp only
  rw [add_apply,inner_add_right,omittedAxialOperator_single_row_pairing _ _ hSum
    (axialProjection_supported r v) (axialProjection_supported m u),
    omittedReferencePotential_single_row_pairing _ _
      (axialProjection_supported r v) (axialProjection_supported m u),
    halfShiftReferencePencil_inner_axialRows]
  have hlabel : finiteReferenceLabel N r = finiteReferenceLabel N m ↔
      r = m ∨ ((N:ℤ) < r ∧ (N:ℤ) < m) ∨ (r < -(N:ℤ) ∧ m < -(N:ℤ)) := by
    by_cases hp : (N:ℤ) < r
    · rw [(finiteReferenceLabel_eq_posTail_iff N r).mpr hp,eq_comm,
        finiteReferenceLabel_eq_posTail_iff]
      omega
    by_cases hn : r < -(N:ℤ)
    · rw [(finiteReferenceLabel_eq_negTail_iff N r).mpr hn,eq_comm,
        finiteReferenceLabel_eq_negTail_iff]
      omega
    have hc : -(N:ℤ) ≤ r ∧ r ≤ (N:ℤ) := by omega
    rw [(finiteReferenceLabel_eq_iff_of_central hc).mpr rfl,eq_comm,
      finiteReferenceLabel_eq_iff_of_central hc]
    omega
  by_cases hpos : (N:ℤ) < r ∧ (N:ℤ) < m
  · have hn : ¬ IsOmittedAxialPair N r m := fun h => h.1 hpos
    rw [ite_eq_right hn,ite_eq_right hn,ite_eq_left (hlabel.mpr (Or.inr (Or.inl hpos))),
      (finiteReferenceLabel_eq_posTail_iff N r).mpr hpos.1,halfShiftReferenceBlockPencil,
      ite_eq_right (by rw [abs_le]; omega),add_zero,add_zero]
  by_cases hneg : r < -(N:ℤ) ∧ m < -(N:ℤ)
  · have hn : ¬ IsOmittedAxialPair N r m := fun h => h.2 hneg
    rw [ite_eq_right hn,ite_eq_right hn,ite_eq_left (hlabel.mpr (Or.inr (Or.inr hneg))),
      (finiteReferenceLabel_eq_negTail_iff N r).mpr hneg.1,halfShiftReferenceBlockPencil,
      ite_eq_right (by rw [abs_le]; omega),add_zero,add_zero]
  have ho : IsOmittedAxialPair N r m := ⟨hpos,hneg⟩
  rw [ite_eq_left ho,ite_eq_left ho]
  let f := formGraphValue 0 (axialProjection r v)
  let g := formGraphValue 0 (axialProjection m u)
  have hαentry : inner ℂ f (axialProfileMultiplier α hα g) =
      (a₀ : ℂ)*inner ℂ f g + inner ℂ f (axialProfileMultiplier d hd g) := by
    rw [axialProfileMultiplier_const_add α d a₀ hα hd hαd,inner_add_right,inner_smul_right]
  dsimp only [f,g] at hαentry
  by_cases hrm : r = m
  · have hc : -(N:ℤ) ≤ r ∧ r ≤ (N:ℤ) := by omega
    have hlabelr := (finiteReferenceLabel_eq_iff_of_central hc).mpr rfl
    rw [ite_eq_left (hlabel.mpr (Or.inl hrm)),hlabelr,halfShiftReferenceBlockPencil,
      ite_eq_left (abs_le.mpr hc),
      halfShiftPencil_inner_axialRows α hα G hG b hA hB E τ ((W₀+U)+V),
      halfShiftPencil_inner_axialRows (fun _ => a₀) continuous_const G hG b hA₀ hB E τ V]
    rw [axialProfileMultiplier_const_apply]
    simp only [class39OmittedBlocks,add_apply,inner_add_right,smul_apply,inner_smul_right]
    rw [hαentry]
    ring
  · have hlabel' : finiteReferenceLabel N r ≠ finiteReferenceLabel N m :=
      fun h => (hlabel.mp h).elim hrm (fun h' => h'.elim hpos hneg)
    rw [ite_eq_right hlabel',
      halfShiftPencil_inner_axialRows α hα G hG b hA hB E τ ((W₀+U)+V)]
    have hfg : inner ℂ f g = 0 := inner_eq_zero_of_disjoint_axialSupport
      (Set.disjoint_singleton.mpr hrm) (axialProjection_supported r v) (axialProjection_supported m u)
    have hVfg : inner ℂ f (V g) = 0 := valuePotential_off_row V hV hrm
      (axialProjection_supported r v) (axialProjection_supported m u)
    rw [transverseReference_pairing_eq_zero_of_disjoint_axialSupport G 0 hB E (linkedPhase b 0 0)
      (Set.disjoint_singleton.mpr hrm) (axialProjection_supported r v) (axialProjection_supported m u)]
    dsimp only [f,g] at hfg hVfg
    simp only [class39OmittedBlocks,add_apply,inner_add_right,smul_apply,inner_smul_right]
    rw [hαentry,hfg,hVfg]
    ring

private theorem fourierGraphMode_axialProjection_fixed (n : Index) :
    axialProjection (n 0) (fourierGraphMode n) = fourierGraphMode n := by
  apply finiteReferenceGraph_eq_of_coeff
  intro m
  rw [axialProjection_value_coeff,fourierGraphMode_value]
  by_cases h : m 0 = n 0
  · rw [ite_eq_left h]
  · have hmn : m ≠ n := fun he => h (congrFun he 0)
    rw [ite_eq_right h,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply,
      ite_eq_right hmn]

private theorem graphOperator_eq_of_axialRows (T R : formGraph 0 →L[ℂ] formGraph 0)
    (h : ∀ r m (v u : formGraph 0), inner ℂ (axialProjection r v) (T (axialProjection m u)) =
      inner ℂ (axialProjection r v) (R (axialProjection m u))) : T = R := by
  let D := T-R
  have hd (n m : Index) : inner ℂ (fourierGraphMode n) (D (fourierGraphMode m)) = 0 := by
    have he := h (n 0) (m 0) (fourierGraphMode n) (fourierGraphMode m)
    rw [fourierGraphMode_axialProjection_fixed,fourierGraphMode_axialProjection_fixed] at he
    simp only [D,sub_apply,inner_sub_right,he,sub_self]
  have hAdj (n : Index) : D.adjoint (fourierGraphMode n) = 0 := by
    apply eq_zero_of_fourierGraphMode_tests
    intro m
    rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,hd n m,map_zero]
  ext1 u
  apply sub_eq_zero.mp
  change D u = 0
  apply eq_zero_of_fourierGraphMode_tests
  intro n
  rw [← ContinuousLinearMap.adjoint_inner_left,hAdj,inner_zero_left]

/-- On the full physical form graph, the restored pencil equals the
reference pencil plus the two omitted bounded operators on values. -/
theorem halfShiftPhysicalCrossing
    (N : ℕ) (α d : Cell → ℝ) (a₀ : ℝ) (hα : Continuous α) (hd : Continuous d)
    (hαd : ∀ x, α x = a₀+d x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E τ : ℝ)
    (W₀ U V : CellL2 →L[ℂ] CellL2)
    (hV : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f))
    (hSum : Summable (omittedAxialLag N (class39OmittedBlocks
      ((Real.pi : ℂ) + (τ : ℂ)*Complex.I) (axialProfileMultiplier d hd) U))) :
    let Tout := complexPencilWithPotential (stationaryField α G 0) hA E ((W₀+U)+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) G 0) hA₀ E V (halfShiftPhase b τ)
    let K := omittedAxialOperator N (class39OmittedBlocks
      ((Real.pi : ℂ) + (τ : ℂ)*Complex.I) (axialProfileMultiplier d hd) U)
    let Q₀ := omittedReferencePotential N W₀
    Tout = halfShiftReferencePencil N Tout Tin +
      (formGraphValue 0).adjoint.comp ((K+Q₀).comp (formGraphValue 0)) := by
  dsimp only
  apply graphOperator_eq_of_axialRows
  intro r m v u
  simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have h := halfShiftPhysicalCrossing_axialRows N α d a₀ hα hd hαd G hG b hA hA₀ hB E τ W₀ U V hV hSum r m v u
  simpa only [add_apply,inner_add_right] using h

end PeriodicAcoustic.Class39
