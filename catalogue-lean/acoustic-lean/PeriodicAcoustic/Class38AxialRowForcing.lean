import PeriodicAcoustic.Class37CentralReferenceGap

/-! Exact bounded forcing in a retained axial row, for any finite axial
degree. The unbounded transverse operator is left on the left hand side. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem chart_axialProjection (k : Phase) (r : ℤ) (u : formGraph 0) :
    fibreChart k (axialProjection r u) = axialFormProjection r (fibreChart k u) := by
  apply formVector_eq_of_val_eq
  rw [chart_value, axialFormProjection_value, chart_value, axialProjection_value]

/-- The bounded row perturbation from the axial part. While the full
operator is unbounded, this row only uses the fixed labels up to `N+M`. -/
def finiteDegreeAxialRowCoupling (N M : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α) :
    CellL2 →L[ℂ] CellL2 := (axialBandCoupling N (N+M) (conj s) α hα).adjoint

theorem finiteDegreeAxialRowCoupling_opNorm_le (N M : ℕ) (s : ℂ)
    (α : Cell → ℝ) (hα : Continuous α) :
    ‖finiteDegreeAxialRowCoupling N M s α hα‖ ≤
      ‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)*(2*Real.pi*(N+M)+‖s‖) := by
  unfold finiteDegreeAxialRowCoupling
  rw [ContinuousLinearMap.adjoint.norm_map]
  simpa only [Complex.norm_conj, Nat.cast_add] using axialBandCoupling_opNorm_le N (N+M) (conj s) α hα

/-- Solving the full linked equation against tests in just one axial row
gives the genuine transverse weak equation there. For `M=2`, `N=1`, the
bounded term uses no labels outside `[-3,3]`, independently of the energy. -/
theorem finiteDegree_axialRow_weak_equation
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    {M N : ℕ} (hdeg : AxialProfileDegree M α) (r : ℤ) (hr : |r| ≤ (N : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexFormPencil (stationaryField α G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f) :
    let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
    let f₂ := transverseSectorForcing r (f-finiteDegreeAxialRowCoupling N M s α hα (formGraphValue 0 u))
    ∀ v : TransverseFormVector (shiftedTransversePhase b c r),
      transverseWeakForm G v u₂ = inner ℂ v.val (f₂+(E : ℂ) • u₂.val) := by
  dsimp only
  intro v₂
  let k := linkedPhase b c 0
  let v := transverseSectorLift b c r v₂
  let p := (fibreChart k).symm v
  let C := finiteDegreeAxialRowCoupling N M s α hα
  have hpv : fibreChart k p = v := (fibreChart k).apply_symm_apply v
  have hpfix : axialProjection r p = p := by
    apply (fibreChart k).injective
    rw [chart_axialProjection, hpv, axialFormProjection_transverseSectorLift]
  have hpBand : AxialBandSupported N p := by
    intro n hn
    rw [← chart_value k p, hpv]
    apply transverseSectorLift_coeff_eq_zero b c r v₂ n
    intro he
    exact (not_le.mpr hn) (he.symm ▸ hr)
  have hpair := hweak p hpfix
  have hred := transverseReference_axialProjection_pairing G c k hB E r p u
  rw [hpfix] at hred
  rw [stationaryField_linkedPencil_axial_split α hα G hGsym b c hA hB E s p u,
    ← axialBandCoupling_to_center_pairing s hα hdeg hpBand u, hred, inner_formPencil_physical] at hpair
  change weakForm (stationaryField 0 G c) (fibreChart k p) (fibreChart k (axialProjection r u)) -
    (E : ℂ)*inner ℂ (formGraphValue 0 p) (formGraphValue 0 (axialProjection r u)) +
    inner ℂ (formGraphValue 0 p) (C (formGraphValue 0 u)) = inner ℂ (formGraphValue 0 p) f at hpair
  rw [← chart_value k p, ← chart_value k (axialProjection r u), hpv,
    chart_axialProjection k r u, transverseSectorLift_weakForm G hG, transverseSectorLift_inner_state] at hpair
  have hrew : inner ℂ v.val f - inner ℂ v.val (C (formGraphValue 0 u)) =
      inner ℂ v₂.val (transverseSectorForcing r (f-C (formGraphValue 0 u))) := by
    rw [← inner_sub_right, transverseSectorLift_inner_forcing b c r v₂]
  rw [inner_add_right, inner_smul_right, ← hrew]
  linear_combination hpair

/-- The row right hand side has an all-energy bound using only the
multiplier norm and the fixed axial degrees. -/
theorem finiteDegree_axialRow_forcing_norm_le (N M : ℕ) (s : ℂ)
    (α : Cell → ℝ) (hα : Continuous α) (r : ℤ) (u f : CellL2) :
    ‖transverseSectorForcing r (f-finiteDegreeAxialRowCoupling N M s α hα u)‖ ≤
      ‖f‖+(‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)*(2*Real.pi*(N+M)+‖s‖))*‖u‖ := by
  rw [norm_transverseSectorForcing]
  apply (axialL2Projection_norm_le _ _).trans
  apply (norm_sub_le _ _).trans
  apply add_le_add_right
  exact ((finiteDegreeAxialRowCoupling N M s α hα).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (finiteDegreeAxialRowCoupling_opNorm_le N M s α hα) (norm_nonneg _))

end PeriodicAcoustic.Class38
