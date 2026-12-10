import PeriodicAcoustic.Class39ReferenceRowTail

/-! Smooth physical axial rows have an energy-independent bound on their
forcing. The actual transverse spectral shell therefore controls the
complementary tail of the layered reference inverse. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The complementary spectral tail of a smooth row, in its physical
zero-axial representation, is bounded using only axial derivatives. -/
theorem smooth_axialRow_lifted_spectralTail_le
    (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    (V : CellL2 →L[ℂ] CellL2) {J : ℕ} (r : ℤ) (hr : |r| ≤ (J : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexPencilWithPotential (stationaryField α G c) hA E V
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f)
    (a : ℝ) {a₀ L : ℝ} (ha₀ : 0 < a₀) (hL : 0 < L)
    (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀) :
    let H := paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r
    let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
    L * ‖(Hᗮ).starProjection (transverseL2Lift u₂.val)‖ ≤
      ‖f‖+smoothAxialRowCap J s α hα hαs V*‖formGraphValue 0 u‖ := by
  dsimp only
  let A₀ := stationaryField (fun _ => a) G 0
  let hA₀ := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
  let hsym := stationaryField_symmetric (fun _ => a) G 0 hGsym
  let b₂ := shiftedTransversePhase b c r
  let k := linkedPhase b₂ 0 0
  let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
  let C := smoothAxialRowForcingTerm J s α hα hαs V
  let f₂ := transverseSectorForcing r (f-C (formGraphValue 0 u))
  let u₃ := transverseFormLift b₂ u₂
  let f₃ := transverseL2Lift f₂
  have hrow := smooth_axialRow_weak_equation_withPotential α hα hαs G hG hGsym b c hA hB E s
    V r hr u f hweak
  have hrow₃ := transverseWeakForm_lift_forced_equation G hG hGsym b₂ a E u₂ f₂ hrow
  have hgraph : (u₃.val,f₃+(E : ℂ) • u₃.val) ∈ (realFibreOperator A₀ hA₀ a₀ ha₀ hell k).graph :=
    (realFibreOperator_mem_graph_iff_weak A₀ hA₀ a₀ ha₀ hell k _ _).mpr ⟨u₃,rfl,hrow₃⟩
  have htail := realFibreSpectralTail_projected_residual_lower A₀ hA₀ a₀ ha₀ hell hsym k E L hL hgraph
  rw [add_sub_cancel_right] at htail
  refine htail.trans ((Submodule.norm_starProjection_apply_le _ _).trans ?_)
  rw [transverseL2Lift.norm_map]
  change ‖transverseSectorForcing r (f-C (formGraphValue 0 u))‖ ≤ _
  rw [norm_transverseSectorForcing]
  apply (axialL2Projection_norm_le _ _).trans
  apply (norm_sub_le _ _).trans
  apply add_le_add_right
  exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (smoothAxialRowForcingTerm_norm_le J s α hα hαs V) (norm_nonneg _))

/-- The finite trace at either conjugate height obeys a (1/L) bound
against the actual padded spectral shell of the transverse fibre. -/
theorem layeredHalfShiftReference_rightTail_opNorm_le
    (α αref : Cell → ℝ) (hα : Continuous α) (hαref : Continuous αref)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαrefs : SmoothPeriodicScalar (fun x => (αref x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hAref : BoundedField (stationaryField αref G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    (W V : CellL2 →L[ℂ] CellL2) (N : ℕ) {J : ℕ} (rows : Finset ℤ)
    (hRows : ∀ r ∈ rows, |r| ≤ (J : ℤ))
    (a : ℝ) {a₀ ρ L : ℝ} (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2) :
    let z := alignedShift (linkedPhase b c 0) (linkedDirection c) s
    let Tout := complexPencilWithPotential (stationaryField α G c) hA E (W+V) z
    let Tin := complexPencilWithPotential (stationaryField αref G c) hAref E V z
    HasHalfShiftReferenceRows N Tout Tin R ρ →
    let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
    let χ := finitePaddedShellProjection rows Q
    let D := max (smoothAxialRowCap J s α hα hαs (W+V))
      (smoothAxialRowCap J s αref hαref hαrefs V)
    ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤
      Real.sqrt (rows.card : ℝ)*(1+D*ρ)/L := by
  dsimp only
  intro hrows
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
  let χ := finitePaddedShellProjection rows Q
  let D := max (smoothAxialRowCap J s α hα hαs (W+V)) (smoothAxialRowCap J s αref hαref hαrefs V)
  have hD : 0 ≤ D := (smoothAxialRowCap_nonneg J s α hα hαs (W+V)).trans (le_max_left _ _)
  apply finiteAxialTrace_rightTail_of_row_bounds rows χ R hL (by positivity)
    (axialL2Projection_finitePaddedShellProjection_commute rows Q)
  intro f r hr
  obtain ⟨u,hu,hRu,hweak⟩ := hrows f r
  have ht : axialTraceToZero r (formGraphValue 0 u) = axialTraceToZero r (R f) := by
    have h := congrArg (axialTraceToZero r) hRu
    simpa only [axialTraceToZero_of_same_row] using h
  have hnorm : ‖(1-χ) (axialL2Projection r (R f))‖ ≤
      ‖(1-Q r) (axialTraceToZero r (formGraphValue 0 u))‖ := by
    rw [show χ = finitePaddedShellProjection rows Q from rfl,
      finitePaddedShellProjection_complement_row rows Q hr,← ht]
    exact axialTraceToZero_adjoint_norm_le _ _
  have hQ : (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r)ᗮ.starProjection =
      1-Q r := Submodule.starProjection_orthogonal _
  have hrow : L*‖(1-Q r) (axialTraceToZero r (formGraphValue 0 u))‖ ≤
      ‖f‖+D*‖formGraphValue 0 u‖ := by
    unfold halfShiftReferenceBlockPencil at hweak
    by_cases hc : |finiteReferenceLabel N r| ≤ (N : ℤ)
    · simp only [ite_eq_left hc] at hweak
      have htail := smooth_axialRow_lifted_spectralTail_le αref hαref hαrefs G hG hGsym b c hAref hB E s
        V r (hRows r hr) u f hweak a ha₀ hL hell
      dsimp only at htail
      rw [hQ,← axialTraceToZero_eq_transverseSectorRestriction,chart_value] at htail
      exact htail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    · simp only [ite_eq_right hc] at hweak
      have htail := smooth_axialRow_lifted_spectralTail_le α hα hαs G hG hGsym b c hA hB E s
        (W+V) r (hRows r hr) u f hweak a ha₀ hL hell
      dsimp only at htail
      rw [hQ,← axialTraceToZero_eq_transverseSectorRestriction,chart_value] at htail
      exact htail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hL.le
    _ ≤ _ := hrow
    _ ≤ ‖f‖+D*(ρ*‖f‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hD)
    _ = _ := by dsimp only [D]; ring

/-- Both complementary tails are bounded by the same physical row
estimate, applied at conjugate heights and transported by the adjoint. -/
theorem layeredHalfShiftReference_bothTails_opNorm_le
    (α αref : Cell → ℝ) (hα : Continuous α) (hαref : Continuous αref)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαrefs : SmoothPeriodicScalar (fun x => (αref x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hAref : BoundedField (stationaryField αref G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    (W V : CellL2 →L[ℂ] CellL2) (N : ℕ) {J : ℕ} (rows : Finset ℤ)
    (hRows : ∀ r ∈ rows, |r| ≤ (J : ℤ))
    (a : ℝ) {a₀ ρ L : ℝ} (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R R' : CellL2 →L[ℂ] CellL2) (hR : R.adjoint = R') :
    let Tout (σ : ℂ) := complexPencilWithPotential (stationaryField α G c) hA E (W+V)
      (alignedShift (linkedPhase b c 0) (linkedDirection c) σ)
    let Tin (σ : ℂ) := complexPencilWithPotential (stationaryField αref G c) hAref E V
      (alignedShift (linkedPhase b c 0) (linkedDirection c) σ)
    HasHalfShiftReferenceRows N (Tout s) (Tin s) R ρ →
    HasHalfShiftReferenceRows N (Tout (conj s)) (Tin (conj s)) R' ρ →
    let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
    let χ := finitePaddedShellProjection rows Q
    let D := max (smoothAxialRowCap J s α hα hαs (W+V))
      (smoothAxialRowCap J s αref hαref hαrefs V)
    let d := Real.sqrt (rows.card : ℝ)*(1+D*ρ)/L
    ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤ d ∧
    ‖(R.comp (finiteAxialTrace rows)).comp (1-χ)‖ ≤ d := by
  dsimp only
  intro hrow hrow'
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
  refine ⟨layeredHalfShiftReference_rightTail_opNorm_le α αref hα hαref hαs hαrefs G hG hGsym b c
    hA hAref hB E s W V N rows hRows a ha₀ hell hρ hL R hrow,?_⟩
  refine finiteAxialTrace_leftTail_of_adjoint rows (finitePaddedShellProjection rows Q) R R'
    (finitePaddedShellProjection_adjoint rows Q (fun r _ => isSelfAdjoint_starProjection _)) hR ?_
  have h := layeredHalfShiftReference_rightTail_opNorm_le α αref hα hαref hαs hαrefs G hG hGsym b c
    hA hAref hB E (conj s) W V N rows hRows a ha₀ hell hρ hL R' hrow'
  simpa only [smoothAxialRowCap,Complex.norm_conj] using h

end PeriodicAcoustic.Class41
