import PeriodicAcoustic.Class38AxialRowForcing

/-! The physical forcing at a retained axial row bounds the part of its
state in the complement of the real transverse spectral shell. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A transverse weak solution with physical forcing is also a weak solution
on the zero axial mode of the three-dimensional padded fibre. -/
theorem transverseWeakForm_lift_forced_equation
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (a E : ℝ) (u : TransverseFormVector b) (f : TransverseL2)
    (hweak : ∀ v : TransverseFormVector b,
      transverseWeakForm G v u = inner ℂ v.val (f+(E : ℂ) • u.val)) :
    ∀ v : FormVector (linkedPhase b 0 0),
      weakForm (stationaryField (fun _ => a) G 0) v (transverseFormLift b u) =
        inner ℂ v.val (transverseL2Lift f+(E : ℂ) • (transverseFormLift b u).val) := by
  let α : Cell → ℝ := fun _ => a
  let A := stationaryField α G 0
  let hA := continuous_boundedField (stationaryField_continuous α G 0 continuous_const hG)
  let k := linkedPhase b 0 0
  let P := passiveMeanGraph {0} 0
  let u₃ := transverseFormLift b u
  let f₃ := transverseL2Lift f
  let w := (fibreChart k).symm u₃
  have hw : fibreChart k w = u₃ := (fibreChart k).apply_symm_apply u₃
  have hwP : P w = w := (transverseFibreChart_range b w).mpr ⟨u,hw⟩
  have hf₃ : passiveMeanL2 {0} f₃ = f₃ :=
    (passiveMeanL2_eq_self_iff {0} f₃).mpr
      fun n hn => transverseL2Lift_coeff_off_axial_zero f (fun hn' => hn ((passiveMeanMode_axial_iff n).mpr hn'))
  intro v
  let z := (fibreChart k).symm v
  have hz : fibreChart k z = v := (fibreChart k).apply_symm_apply v
  have hzP : P (P z) = P z := passiveMeanGraph_idempotent {0} 0 z
  obtain ⟨v₂,hv₂⟩ := (transverseFibreChart_range b (P z)).mp hzP
  have hh : weakForm A (fibreChart k (P z)) (fibreChart k w) =
      inner ℂ (formGraphValue 0 (P z)) (f₃+(E : ℂ) • formGraphValue 0 w) := by
    rw [stationaryField_weakForm_axialZero_eq_transverse α G b 0 hzP hwP,hw,hv₂,transverseWeakForm_lift G hG]
    rw [← chart_value k (P z),hv₂,← chart_value k w,hw]
    change transverseWeakForm G v₂ u =
      inner ℂ (transverseL2Lift v₂.val) (transverseL2Lift f+(E : ℂ) • transverseL2Lift u.val)
    rw [← map_smul,← map_add,transverseL2Lift.inner_map_map]
    exact hweak v₂
  have hp : inner ℂ (P z) (formPencil A hA E k w) =
      inner ℂ (formGraphValue 0 (P z)) f₃ := by
    rw [inner_formPencil_physical]
    change weakForm A (fibreChart k (P z)) (fibreChart k w) -
      (E : ℂ)*inner ℂ (formGraphValue 0 (P z)) (formGraphValue 0 w) = _
    rw [hh,inner_add_right,inner_smul_right,add_sub_cancel_right]
  rw [passiveMeanGraph_inner,← stationaryField_formPencil_axialMean_reduce α G b 0 hGsym hA E w,hwP,
    passiveMeanGraph_value,passiveMeanL2_inner,hf₃,inner_formPencil_physical] at hp
  change weakForm A (fibreChart k z) (fibreChart k w) -
    (E : ℂ)*inner ℂ (formGraphValue 0 z) (formGraphValue 0 w) = _ at hp
  rw [← chart_value k z,← chart_value k w,hz,hw] at hp
  rw [inner_add_right,inner_smul_right]
  exact sub_eq_iff_eq_add.mp hp

/-- The orthogonal spectral tail of a transverse row, represented in physical
space by the zero-axial lift, is controlled by its bounded row forcing. -/
theorem finiteDegree_axialRow_lifted_spectralTail_le
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    {M N : ℕ} (hdeg : AxialProfileDegree M α) (r : ℤ) (hr : |r| ≤ (N : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexFormPencil (stationaryField α G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f)
    (a : ℝ) {a₀ L : ℝ} (ha₀ : 0 < a₀) (hL : 0 < L)
    (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀) :
    let A₀ := stationaryField (fun _ => a) G 0
    let hA₀ := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
    let k := linkedPhase (shiftedTransversePhase b c r) 0 0
    let W := realFibreSpectralShell A₀ hA₀ a₀ ha₀ hell
      (stationaryField_symmetric (fun _ => a) G 0 hGsym) k (E-L) (E+L)
    let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
    L * ‖(Wᗮ).starProjection (transverseL2Lift u₂.val)‖ ≤
      ‖f‖+(‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)*(2*Real.pi*(N+M)+‖s‖))*‖formGraphValue 0 u‖ := by
  dsimp only
  let A₀ := stationaryField (fun _ => a) G 0
  let hA₀ := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
  let hsym := stationaryField_symmetric (fun _ => a) G 0 hGsym
  let b₂ := shiftedTransversePhase b c r
  let k := linkedPhase b₂ 0 0
  let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
  let f₂ := transverseSectorForcing r (f-finiteDegreeAxialRowCoupling N M s α hα (formGraphValue 0 u))
  let u₃ := transverseFormLift b₂ u₂
  let f₃ := transverseL2Lift f₂
  have hrow := finiteDegree_axialRow_weak_equation α hα G hG hGsym b c hA hB E s hdeg r hr u f hweak
  have hrow₃ := transverseWeakForm_lift_forced_equation G hG hGsym b₂ a E u₂ f₂ hrow
  have hgraph : (u₃.val,f₃+(E : ℂ) • u₃.val) ∈ (realFibreOperator A₀ hA₀ a₀ ha₀ hell k).graph :=
    (realFibreOperator_mem_graph_iff_weak A₀ hA₀ a₀ ha₀ hell k _ _).mpr ⟨u₃,rfl,hrow₃⟩
  have htail := realFibreSpectralTail_projected_residual_lower A₀ hA₀ a₀ ha₀ hell hsym k E L hL hgraph
  rw [add_sub_cancel_right] at htail
  refine htail.trans ?_
  apply (Submodule.norm_starProjection_apply_le _ _).trans
  rw [transverseL2Lift.norm_map]
  exact finiteDegree_axialRow_forcing_norm_le N M s α hα r (formGraphValue 0 u) f

end PeriodicAcoustic.Class38
