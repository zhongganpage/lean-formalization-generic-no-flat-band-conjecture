import PeriodicAcoustic.Class39ReferencePhysical
import PeriodicAcoustic.Class38FiniteReferenceSigned

/-! Pure-imaginary linked phase at any fixed closed slope, with an exact
row diagonal and physical signed bounds away from the zero axial row. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class40

open Class31 Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

def imaginaryLinkedPhase (b c : TransversePhase) (τ : ℝ) : Fin 3 → ℂ :=
  alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)

theorem imaginaryLinkedPhase_conj (b c : TransversePhase) (τ : ℝ) :
    (fun i => conj (imaginaryLinkedPhase b c τ i)) = imaginaryLinkedPhase b c (-τ) := by
  funext i
  simp only [imaginaryLinkedPhase,alignedShift,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

def imaginaryLinkedPencil (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (V : CellL2 →L[ℂ] CellL2) (E τ : ℝ) : formGraph 0 →L[ℂ] formGraph 0 :=
  complexPencilWithPotential (stationaryField α G c) hA E V (imaginaryLinkedPhase b c τ)

theorem halfShiftReferenceBlockPencil_same (N : ℕ) (T : formGraph 0 →L[ℂ] formGraph 0) (r : ℤ) :
    halfShiftReferenceBlockPencil N T T r = T := by
  simp only [halfShiftReferenceBlockPencil,ite_self]

/-- The diagonal row at label `r` has exactly the square of the complex
axial momentum times the compressed axial coefficient. -/
theorem imaginaryLinkedPencil_axialRow_pairing (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (V : CellL2 →L[ℂ] CellL2) (E τ : ℝ)
    (r : ℤ) (v u : formGraph 0) (hv : axialProjection r v = v) (hu : axialProjection r u = u) :
    let T := imaginaryLinkedPencil α G b c hA V E τ
    let H := formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0)
    let z := (axialLabelMomentum r : ℂ) + (τ : ℂ)*Complex.I
    inner ℂ v (T u) = inner ℂ v (H u) +
      z^2 * inner ℂ (formGraphValue 0 v) (axialProfileMultiplier α hα (formGraphValue 0 u)) +
      inner ℂ (formGraphValue 0 v) (V (formGraphValue 0 u)) := by
  dsimp only [imaginaryLinkedPencil,imaginaryLinkedPhase]
  rw [inner_complexPencilWithPotential,stationaryField_linkedPencil_axial_split α hα G hG b c hA hB]
  have hgrad {w : formGraph 0} (hw : axialProjection r w = w) :
      formGraphGrad 0 0 w = (axialLabelMomentum r : ℂ) • formGraphValue 0 w := by
    have h := axialProjection_first_grad 0 r w
    rw [hw] at h
    simpa only [axialLabelMomentum,Pi.zero_apply,add_zero] using h
  simp only [axialShiftedMomentum,hgrad hv,hgrad hu,← add_smul,map_smul,inner_smul_left,inner_smul_right,
    map_add,Complex.conj_ofReal,Complex.conj_conj,pow_two]
  ring

theorem imaginaryLinkedPencil_im_diagonal (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (V : CellL2 →L[ℂ] CellL2) (hV : IsSelfAdjoint V)
    (E τ : ℝ) (u : formGraph 0) :
    (inner ℂ u (imaginaryLinkedPencil α G b c hA V E τ u)).im =
      τ * axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  have h := congrArg Complex.im ((inner_conj_symm (V (formGraphValue 0 u)) (formGraphValue 0 u)).trans
    (hV.isSymmetric (formGraphValue 0 u) (formGraphValue 0 u)))
  simp only [Complex.conj_im] at h
  change -(inner ℂ (formGraphValue 0 u) (V (formGraphValue 0 u))).im =
    (inner ℂ (formGraphValue 0 u) (V (formGraphValue 0 u))).im at h
  have hv : (inner ℂ (formGraphValue 0 u) (V (formGraphValue 0 u))).im = 0 := by linarith
  rw [imaginaryLinkedPencil,inner_complexPencilWithPotential,Complex.add_im,hv,add_zero,imaginaryLinkedPhase,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ u]
  rfl

/-- The reference has the same uniform ordinary-mass signed lower bound on
each exterior tail and on every nonzero central label. -/
theorem imaginaryLinkedPencil_block_signedGap
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j : ℝ)|^2*e j))
    (hLag : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (V : CellL2 →L[ℂ] CellL2) (hV : IsSelfAdjoint V)
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : axialSameSignError N e ≤ a)
    (r : HalfShiftReferenceBlock N) (hr₀ : (r : ℤ) ≠ 0) (u : finiteBlockGraph N r) :
    τ * (2*Real.pi*a) * ‖finiteBlockValue N r u‖^2 ≤
      finiteReferenceOrientation r * (inner ℂ u.1 (imaginaryLinkedPencil α G b c hA V E τ u.1)).im := by
  let f := formGraphValue 0 u.1
  let M := axialProfileMultiplier α hα
  let s := finiteReferenceOrientation r
  rw [imaginaryLinkedPencil_im_diagonal α hα G hG b c hA hB V hV,finiteBlockValue_apply]
  change τ*(2*Real.pi*a)*‖f‖^2 ≤ s*(τ*axialAnticommutatorValue M u.1)
  suffices h : (2*Real.pi*a)*‖f‖^2 ≤ s*axialAnticommutatorValue M u.1 by
    calc
      _ = τ*((2*Real.pi*a)*‖f‖^2) := by ring
      _ ≤ τ*(s*axialAnticommutatorValue M u.1) := mul_le_mul_of_nonneg_left h hτ
      _ = _ := by ring
  have hF := axialProfileMultiplier_floor_of_pointwise hα hfloor
  by_cases hr : |(r:ℤ)| ≤ (N:ℤ)
  · have hu : axialProjection (r:ℤ) u.1 = u.1 :=
      (finiteReferenceGraphProjection_central (abs_le.mp hr) u.1).symm.trans
        (finiteBlockGraph_projection_self N r u)
    have hsr : 1 ≤ s*((r : ℤ) : ℝ) := by
      by_cases hs : 0 < (r:ℤ)
      · rw [show s = 1 by simp [s,finiteReferenceOrientation,hs],one_mul]
        exact_mod_cast (show (1:ℤ) ≤ r by omega)
      · rw [show s = -1 by simp [s,finiteReferenceOrientation,hs],neg_one_mul]
        apply le_neg.mpr
        exact_mod_cast (show (r:ℤ) ≤ -1 by omega)
    have hMr : 0 ≤ (inner ℂ f (M f)).re := (mul_nonneg ha.le (sq_nonneg _)).trans (hF f)
    rw [show axialAnticommutatorValue M u.1 = (4*Real.pi*((r : ℤ) : ℝ))*(inner ℂ f (M f)).re from
      axialAnticommutatorValue_of_axialProjection_self α hα r u.1 hu]
    calc
      _ ≤ (2*Real.pi)*(inner ℂ f (M f)).re := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hF f) (show 0 ≤ 2*Real.pi by positivity)
      _ ≤ (4*Real.pi)*(inner ℂ f (M f)).re :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.pi_pos]) hMr
      _ ≤ (4*Real.pi*(s*((r:ℤ):ℝ)))*(inner ℂ f (M f)).re := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsr (show 0 ≤ 4*Real.pi by positivity)) hMr
      _ = _ := by ring
  have hSupport := finiteBlockValue_support N r u
  rw [finiteBlockValue_apply] at hSupport
  let U : Set ℤ := {n | finiteReferenceLabel N n = r}
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp r.property
  have hEnds : (r:ℤ) = -(N:ℤ)-1 ∨ (r:ℤ) = (N:ℤ)+1 := by
    by_contra! hboth
    exact hr (abs_le.mpr (by omega))
  have hout (m : ℤ) (hm : m ∈ U) : m < -(N:ℤ) ∨ (N:ℤ) < m := by
    change finiteReferenceLabel N m = (r:ℤ) at hm
    rcases hEnds with hn | hp
    · exact Or.inl ((finiteReferenceLabel_eq_negTail_iff N m).mp (hm.trans hn))
    · exact Or.inr ((finiteReferenceLabel_eq_posTail_iff N m).mp (hm.trans hp))
  have hNat (m : ℤ) (hm : m ∈ U) : N+1 ≤ m.natAbs := by
    rcases hout m hm with h | h <;> omega
  have hSign (m : ℤ) (hm : m ∈ U) : s * axialLabelMomentum m = |axialLabelMomentum m| := by
    change finiteReferenceLabel N m = (r:ℤ) at hm
    rcases hEnds with hneg | hpos
    · have hm₀ := (finiteReferenceLabel_eq_negTail_iff N m).mp (hm.trans hneg)
      have hmR : (m:ℝ) < 0 := by exact_mod_cast (show m < 0 by omega)
      have hs : s = -1 := by simp [s,finiteReferenceOrientation,show ¬0 < (r:ℤ) by omega]
      rw [hs,axialLabelMomentum,abs_of_neg (mul_neg_of_pos_of_neg (by positivity) hmR),neg_one_mul]
    · have hm₀ := (finiteReferenceLabel_eq_posTail_iff N m).mp (hm.trans hpos)
      have hmR : 0 ≤ (m:ℝ) := by exact_mod_cast (show 0 ≤ m by omega)
      have hs : s = 1 := by simp [s,finiteReferenceOrientation,show 0 < (r:ℤ) by omega]
      rw [hs,axialLabelMomentum,abs_of_nonneg (mul_nonneg (by positivity) hmR),one_mul]
  have hMass := outer_axialMomentumMass_lower (N := N) (u := u.1) (fun n hn =>
    hSupport n (fun hn' => by
      have h := hout (n 0) hn'
      simp only [mem_compl_iff,not_not,mem_Icc] at hn
      omega))
  have hMass₀ : (2*Real.pi)*‖f‖^2 ≤ axialMomentumMass u.1 := by
    apply le_trans _ hMass
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_mul_of_one_le_right (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hAx := axial_anticommutator_lower_of_lag_envelope M hF e he hMoment hLag s hNat hSign hSupport
  calc
    _ = a*((2*Real.pi)*‖f‖^2) := by ring
    _ ≤ a*axialMomentumMass u.1 := mul_le_mul_of_nonneg_left hMass₀ ha.le
    _ ≤ (2*a-axialSameSignError N e)*axialMomentumMass u.1 :=
      mul_le_mul_of_nonneg_right (by linarith only [hN])
        ((mul_nonneg (by positivity) (sq_nonneg _)).trans hMass₀)
    _ ≤ _ := hAx

end PeriodicAcoustic.Class40
