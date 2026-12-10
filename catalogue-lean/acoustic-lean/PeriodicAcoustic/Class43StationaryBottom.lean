import PeriodicAcoustic.Class43AxialSector

/-! The stationary axial comparison at zero axial phase. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The scalar axial coefficient padded by zero horizontal entries. -/
def axialSliceField (α : Cell → ℝ) : Field := fun x i j => if i = 0 ∧ j = 0 then α x else 0

private theorem axialSliceField_continuous {α : Cell → ℝ} (hα : Continuous α) (i j : Fin 3) :
    Continuous (fun x => axialSliceField α x i j) := by
  unfold axialSliceField
  split_ifs
  · exact hα
  · exact continuous_const

private theorem axialSliceField_symmetric (α : Cell → ℝ) (x : Cell) (i j : Fin 3) :
    axialSliceField α x i j = axialSliceField α x j i := by simp [axialSliceField,and_comm]

private theorem axialSliceField_zero (α : Cell → ℝ) (x : Cell) (i j : Fin 3)
    (h : i ∉ ({0} : Finset (Fin 3)) ∨ j ∉ ({0} : Finset (Fin 3))) : axialSliceField α x i j = 0 := by
  rcases h with hi | hj
  · simp [axialSliceField,show i ≠ 0 by simpa using hi]
  · simp [axialSliceField,show j ≠ 0 by simpa using hj]

private theorem axialSliceField_pairing (α : Cell → ℝ) (x : Cell) (v u : Fin 3 → ℂ) :
    pairing (axialSliceField α) x v u = (α x : ℂ)*inner ℂ (v 0) (u 0) := by
  simp [pairing,axialSliceField,Fin.sum_univ_three]

private theorem axialSliceField_pairing_re (α : Cell → ℝ) (x : Cell) (z : Fin 3 → ℂ) :
    (pairing (axialSliceField α) x z z).re = α x*‖z 0‖^2 := by
  rw [axialSliceField_pairing,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact congrArg (α x * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (z 0)).symm

private theorem axialSliceField_floor {α : Cell → ℝ} {a : ℝ} (ha : ∀ x, a ≤ α x)
    (x : Cell) (z : Fin 3 → ℂ) :
    a*∑ i : PassiveCoordinate ({0} : Finset (Fin 3)), ‖z i‖^2 ≤ (pairing (axialSliceField α) x z z).re := by
  let i₀ : PassiveCoordinate ({0} : Finset (Fin 3)) := ⟨0,by simp⟩
  have h : (Finset.univ : Finset (PassiveCoordinate ({0} : Finset (Fin 3)))) = {i₀} := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp i.property)
  rw [h,Finset.sum_singleton,axialSliceField_pairing_re]
  exact mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _)

private theorem axialSingleton_nonempty : ({0} : Finset (Fin 3)).Nonempty := by simp

/-- The axial spectral threshold on each fixed transverse slice. The
passive coordinate set is the singleton containing coordinate zero. -/
def axialSliceThreshold (α : Cell → ℝ) : ActiveCell ({0} : Finset (Fin 3)) → ℝ :=
  passiveRayleighFloor {0} (axialSliceField α)

/-- The slice weak form uses precisely the single axial derivative and
the original profile on that slice. -/
theorem axialSliceField_weakForm_eq (α : Cell → ℝ) (t : ActiveCell ({0} : Finset (Fin 3)))
    (v u : PassiveSobolevVector ({0} : Finset (Fin 3))) :
    passiveSobolevWeakForm (axialSliceField α) t v u = ∫ y : PassiveCell ({0} : Finset (Fin 3)),
      (α ((passiveSliceChart {0}).symm (y,t)) : ℂ) * inner ℂ (v.grad ⟨0,by simp⟩ y) (u.grad ⟨0,by simp⟩ y) := by
  unfold passiveSobolevWeakForm
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [axialSliceField_pairing]
    rfl

/-- The slice threshold is the first strictly positive weak eigenvalue
of the scalar axial coefficient with periodic boundary conditions. -/
theorem axialSliceThreshold_isLeast_positive_present {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : 0 < a) (hαa : ∀ x, a ≤ α x) (t : ActiveCell ({0} : Finset (Fin 3))) :
    IsLeast {E | 0 < E ∧ PassiveSobolevPresent (axialSliceField α) t E} (axialSliceThreshold α t) :=
  passiveRayleighFloor_isLeast_positive_present axialSingleton_nonempty (axialSliceField_continuous hα)
    (axialSliceField_symmetric α) (axialSliceField_zero α) ha (axialSliceField_floor hαa) t

/-- Every transverse slice has at least the constant-coefficient unit
circle gap from the common lower bound on the axial profile. -/
theorem axialSliceThreshold_ge {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (t : ActiveCell ({0} : Finset (Fin 3))) :
    a*(2*Real.pi)^2 ≤ axialSliceThreshold α t :=
  passiveRayleighFloor_ge_poincare axialSingleton_nonempty (axialSliceField_continuous hα) ha
    (axialSliceField_floor hαa) t

private theorem axialSliceField_pairing_nonneg {α : Cell → ℝ} (hα : ∀ x, 0 ≤ α x) (x : Cell) (z : Fin 3 → ℂ) :
    0 ≤ (pairing (axialSliceField α) x z z).re := by
  rw [axialSliceField_pairing_re]
  exact mul_nonneg (hα x) (sq_nonneg _)

/-- The threshold is the infimum of the full mean-zero axial Sobolev
Rayleigh quotients. -/
theorem axialSliceThreshold_variational {α : Cell → ℝ} (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (t : ActiveCell ({0} : Finset (Fin 3))) :
    axialSliceThreshold α t = sInf (passiveSobolevRayleighSet {0} (axialSliceField α) t) :=
  passiveRayleighFloor_eq_sInf_sobolev axialSingleton_nonempty (axialSliceField_continuous hα)
    (axialSliceField_pairing_nonneg hα₀) (axialSliceField_zero α) t

/-- The multiplication operator by the slice threshold after pulling it
back from the transverse torus. -/
def axialThresholdMultiplier {α : Cell → ℝ} (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) :
    CellL2 →L[ℂ] CellL2 :=
  potentialOperator (passiveSliceLift {0} (axialSliceThreshold α))
    (passiveRayleighFloor_boundedPotential axialSingleton_nonempty (axialSliceField_continuous hα)
      (axialSliceField_pairing_nonneg hα₀))

private theorem stationaryField_weakForm_axial_split (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j) {k : Phase} (u : FormVector k) :
    (weakForm (stationaryField α G c) u u).re =
      (weakForm (axialSliceField α) u u).re + (weakForm (stationaryField (fun _ => 0) G c) u u).re := by
  let A := stationaryField α G c
  let C := axialSliceField α
  let D := stationaryField (fun _ => 0) G c
  obtain ⟨_,hA⟩ := weakForm_re_eq_integral_pairing A
    (continuous_boundedField (stationaryField_continuous α G c hα hG)) u
  obtain ⟨hCi,hC⟩ := weakForm_re_eq_integral_pairing C (continuous_boundedField (axialSliceField_continuous hα)) u
  obtain ⟨hDi,hD⟩ := weakForm_re_eq_integral_pairing D
    (continuous_boundedField (stationaryField_continuous (fun _ => 0) G c continuous_const hG)) u
  change (weakForm A u u).re = (weakForm C u u).re+(weakForm D u u).re
  rw [hA,hC,hD,← integral_add hCi hDi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have he (i j : Fin 3) : A x i j = C x i j+D x i j := by simp [A,C,D,stationaryField,axialSliceField]
    simp only [pairing,he,Complex.ofReal_add,add_mul,Finset.sum_add_distrib,Complex.add_re]

private theorem linkedPhase_axial_zero (b c : Fin 2 → ℝ) :
    ∀ i ∈ ({0} : Finset (Fin 3)), linkedPhase b c 0 i = 0 := by
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  rfl

/-- On the axial-mean-zero complement, the two axial lower bounds may be
blended with any `δ` in `[0,1]`. The horizontal form is retained exactly. -/
theorem stationaryField_axialBlend_lower (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    {a δ : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (u : FormVector (linkedPhase b c 0)) (hu : passiveMeanL2 {0} u.val = 0) :
    (1-δ)*(inner ℂ u.val (axialThresholdMultiplier hα (fun x => ha.trans (hαa x)) u.val)).re +
      δ*(a*‖u.grad 0‖^2) + (weakForm (stationaryField (fun _ => 0) G c) u u).re ≤
      (weakForm (stationaryField α G c) u u).re := by
  let hC := continuous_boundedField (axialSliceField_continuous hα)
  let hν := passiveRayleighFloor_boundedPotential axialSingleton_nonempty (axialSliceField_continuous hα)
    (axialSliceField_pairing_nonneg (fun x => ha.trans (hαa x)))
  have hlocal := passiveSlicePoincare_passiveRayleighFloor (C := axialSliceField α)
    (axialSliceField_pairing_nonneg (fun x => ha.trans (hαa x))) (axialSliceField_zero α) (linkedPhase_axial_zero b c)
  have hslice := weakForm_lower_of_passiveSlicePoincare hC hν hlocal u hu
  have hfloor (x : Cell) (z : Fin 3 → ℂ) : a*∑ j ∈ ({0} : Finset (Fin 3)), ‖z j‖^2 ≤
      (pairing (axialSliceField α) x z z).re := by
    rw [Finset.sum_singleton,axialSliceField_pairing_re]
    exact mul_le_mul_of_nonneg_right (hαa x) (sq_nonneg _)
  have hrough : a*‖u.grad 0‖^2 ≤ (weakForm (axialSliceField α) u u).re := by
    simpa only [Finset.sum_singleton] using weakForm_passive_floor hC {0} hfloor u
  have hblend := add_le_add (mul_le_mul_of_nonneg_left hslice (sub_nonneg.mpr hδ₁))
    (mul_le_mul_of_nonneg_left hrough hδ)
  rw [← add_mul,sub_add_cancel,one_mul] at hblend
  rw [stationaryField_weakForm_axial_split α G c hα hG u]
  exact add_le_add hblend le_rfl

private theorem horizontalField_nonnegative (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hG : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j)) :
    RealElliptic (stationaryField (fun _ => 0) G c) 0 := by
  intro x v
  rw [zero_mul]
  let w (l : Fin 2) := v l.succ+c l*v 0
  have he : (∑ i, ∑ j, stationaryField (fun _ => 0) G c x i j*(v i*v j)) =
      ∑ l, ∑ q, G (transversePoint x) l q*(w l*w q) := by
    have h₁ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h₂ : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    simp only [stationaryField,horizontalLift,w,Fin.sum_univ_three,Fin.sum_univ_two,h₁,h₂,
      Fin.cases_zero,Fin.cases_succ,ite_true,ite_self,zero_add]
    norm_num
    ring
  rw [he]
  exact hG (transversePoint x) w

private theorem axialThresholdMultiplier_lower {α : Cell → ℝ} (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    {r : ℝ} (hr : ∀ t, r ≤ axialSliceThreshold α t) (f : CellL2) :
    r*‖f‖^2 ≤ (inner ℂ f (axialThresholdMultiplier hα hα₀ f)).re := by
  let q := passiveSliceLift {0} (axialSliceThreshold α)
  let hq := passiveRayleighFloor_boundedPotential axialSingleton_nonempty (axialSliceField_continuous hα)
    (axialSliceField_pairing_nonneg hα₀)
  obtain ⟨hqi,hqe⟩ := potentialOperator_re_eq_weighted_integral q hq f
  have hf : Integrable (fun x => ‖f x‖^2) := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hn : ∫ x, ‖f x‖^2 = ‖f‖^2 := (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  change _ ≤ (inner ℂ f (potentialOperator q hq f)).re
  rw [hqe,← hn,← integral_const_mul]
  exact integral_mono (hf.const_mul r) hqi fun x =>
    mul_le_mul_of_nonneg_right (hr (passiveSliceChart {0} x).2) (sq_nonneg _)

/-- Uniform lower bound on the axial-mean-zero complement, with the actual
first positive weak axial eigenvalue allowed as the slice floor. -/
theorem stationaryField_weakForm_axialMeanZero_floor (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (hG : ∀ i j, Continuous fun y => G y i j)
    (hG₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {r : ℝ} (hr : ∀ t, r ≤ axialSliceThreshold α t)
    (u : FormVector (linkedPhase b c 0)) (hu : passiveMeanL2 {0} u.val = 0) :
    r*‖u.val‖^2 ≤ (weakForm (stationaryField α G c) u u).re := by
  have hB := continuous_boundedField (stationaryField_continuous (fun _ => 0) G c continuous_const hG)
  have htrans : 0 ≤ (weakForm (stationaryField (fun _ => 0) G c) u u).re := by
    simpa only [zero_mul] using weakForm_floor hB (horizontalField_nonnegative G c hG₀) u
  have hblend := stationaryField_axialBlend_lower α G b c hα hG (a := 0) (δ := 0)
    le_rfl hα₀ le_rfl zero_le_one u hu
  simp only [sub_zero,one_mul,zero_mul,add_zero] at hblend
  exact (axialThresholdMultiplier_lower hα hα₀ hr u.val).trans ((le_add_of_nonneg_right htrans).trans hblend)

/-- The axially constant restriction of the stationary field, viewed as a
two-dimensional transverse weak pencil. -/
def TransversePresent (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (E : ℝ) : Prop :=
  PresentOnPassiveMean (stationaryField (fun _ => 0) G 0) 0 1 {0} (linkedPhase b 0 0) E

private theorem linkedPhase_zero_eq (b c : Fin 2 → ℝ) : linkedPhase b c 0 = linkedPhase b 0 0 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · simp [linkedPhase]

/-- The zero axial block agrees with the actual transverse weak pencil at
every energy, without a lower bound on the remaining sectors. -/
theorem stationary_axialMean_iff_transverse (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ) (E : ℝ) :
    PresentOnPassiveMean (stationaryField α G c) 0 1 {0} (linkedPhase b c 0) E ↔ TransversePresent G b E := by
  unfold TransversePresent
  constructor <;> rintro ⟨u,hu,hu₀,htest⟩ <;> refine ⟨u,hu,hu₀,fun v hv => ?_⟩
  · have h := htest v hv
    rw [stationaryField_weakForm_axialZero_eq_transverse α G b c hv hu₀,linkedPhase_zero_eq b c] at h
    exact h
  · rw [stationaryField_weakForm_axialZero_eq_transverse α G b c hv hu₀,linkedPhase_zero_eq b c]
    exact htest v hv

/-- Below the common axial slice floor, the full physical fibre at zero
axial phase has an eigenvalue exactly when its transverse restriction does. -/
theorem stationaryField_present_iff_transverse_below (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {r E : ℝ} (hr : ∀ t, r ≤ axialSliceThreshold α t) (hE : E < r) :
    Present (stationaryField α G c) (linkedPhase b c 0) E ↔ TransversePresent G b E := by
  let A := stationaryField α G c
  let k := linkedPhase b c 0
  have hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  have hz (u : formGraph 0) (hu : passiveMeanGraph {0} 0 u = 0) (hne : u ≠ 0) :
      0 < (weakForm A (fibreChart k u) (fibreChart k u) +
        inner ℂ (formGraphValue 0 u) ((0 : CellL2 →L[ℂ] CellL2) (formGraphValue 0 u)) -
        (E : ℂ)*inner ℂ (formGraphValue 0 u) ((1 : CellL2 →L[ℂ] CellL2) (formGraphValue 0 u))).re := by
    let w := fibreChart k u
    let f := formGraphValue 0 u
    have hf : f ≠ 0 := fun hf => hne (formGraph_zero_of_value_zero 0 u hf)
    have hmean : passiveMeanL2 {0} w.val = 0 := by
      rw [chart_value]
      exact (passiveMeanGraph_eq_zero_iff_value_eq_zero {0} 0 u).mp hu
    have h := stationaryField_weakForm_axialMeanZero_floor α G b c hα hα₀ hG hG₀ hr w hmean
    rw [chart_value] at h
    have hlt := (mul_lt_mul_of_pos_right hE (sq_pos_of_pos (norm_pos_iff.mpr hf))).trans_le h
    have he : (inner ℂ f f).re = ‖f‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    change 0 < (weakForm A w w + inner ℂ f ((0 : CellL2 →L[ℂ] CellL2) f) -
      (E : ℂ)*inner ℂ f ((1 : CellL2 →L[ℂ] CellL2) f)).re
    simpa only [zero_apply,inner_zero_right,add_zero,one_apply_eq_self,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he] using sub_pos.mpr hlt
  have hred := (stationaryField_passiveFourierSolenoidal α G c).presentWithPotentialAndMass_iff_passiveMean hA
    (stationaryField_symmetric α G c hGsym) (linkedPhase_axial_zero b c) 0 1 E (by simp) (by simp) hz
  have hord : Present A k E ↔ PresentWithPotentialAndMass A 0 1 k E := by
    simp [Present,PresentWithPotentialAndMass]
  exact hord.trans (hred.trans (stationary_axialMean_iff_transverse α G b c E))

/-- An omitted transverse phase excludes a flat energy below the axial
slice threshold. The transverse omission is supplied as a premise. -/
theorem stationaryField_noFlatOn_below_axialSlice (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {r : ℝ} (hr : ∀ t, r ≤ axialSliceThreshold α t)
    (htrans : ∀ E < r, ∃ b, ¬ TransversePresent G b E) :
    NoFlatOn (stationaryField α G c) (Iio r) := by
  intro E hE
  obtain ⟨b,hb⟩ := htrans E hE
  exact ⟨linkedPhase b c 0,fun h => hb ((stationaryField_present_iff_transverse_below α G b c hα hα₀
    hG hGsym hG₀ hr hE).mp h)⟩

/-- The common axial profile lower bound supplies the explicit bottom
window `E<4π²a`. -/
theorem stationaryField_noFlatOn_below_axialFloor (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hα : Continuous α) {a : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    (htrans : ∀ E < a*(2*Real.pi)^2, ∃ b, ¬ TransversePresent G b E) :
    NoFlatOn (stationaryField α G c) (Iio (a*(2*Real.pi)^2)) :=
  stationaryField_noFlatOn_below_axialSlice α G c hα (fun x => ha.trans (hαa x)) hG hGsym hG₀
    (axialSliceThreshold_ge hα ha hαa) htrans

private def transverseLine (t d : ℝ) : Fin 2 → ℝ := Fin.cases t (fun _ => d)

private def transverseReferenceMatrix (a : ℝ) (M : Fin 2 → Fin 2 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  stationaryField (fun _ => a) (fun _ => M) 0 (0 : Cell)

private theorem transverseReferenceMatrix_modeEnergy (a : ℝ) (M : Fin 2 → Fin 2 → ℝ)
    (t d : ℝ) (n : Index) :
    constantModeEnergy (transverseReferenceMatrix a M) (linkedPhase (transverseLine t d) 0 0) n =
      a*(2*Real.pi*(n 0 : ℝ))^2 + M 0 0*(2*Real.pi*(n 1 : ℝ)+t)^2 +
        (M 0 1+M 1 0)*(2*Real.pi*(n 1 : ℝ)+t)*(2*Real.pi*(n 2 : ℝ)+d) +
        M 1 1*(2*Real.pi*(n 2 : ℝ)+d)^2 := by
  have hx₀ (j : Fin 2) : horizontalLift (0 : Fin 2 → ℝ) j 0 = 0 := rfl
  have hx₁ (j : Fin 2) : horizontalLift (0 : Fin 2 → ℝ) j 1 = if (0 : Fin 2) = j then 1 else 0 := rfl
  have hx₂ (j : Fin 2) : horizontalLift (0 : Fin 2 → ℝ) j 2 = if (1 : Fin 2) = j then 1 else 0 := rfl
  have hk₀ : linkedPhase (transverseLine t d) 0 0 0 = 0 := rfl
  have hk₁ : linkedPhase (transverseLine t d) 0 0 1 = t := by
    change t - 0*0 = t
    ring
  have hk₂ : linkedPhase (transverseLine t d) 0 0 2 = d := by
    change d - 0*0 = d
    ring
  simp only [constantModeEnergy,transverseReferenceMatrix,stationaryField,Fin.sum_univ_three,Fin.sum_univ_two,
    hx₀,hx₁,hx₂,momentum,hk₀,hk₁,hk₂]
  norm_num [show (2 : Fin 3) ≠ 0 by decide]
  ring

private def transverseReferencePolynomial (a : ℝ) (M : Fin 2 → Fin 2 → ℝ) (E d : ℝ) (n : Index) :
    Polynomial ℝ :=
  let x := 2*Real.pi*(n 1 : ℝ)
  let y := 2*Real.pi*(n 2 : ℝ)+d
  Polynomial.C (M 0 0)*Polynomial.X^2 +
    Polynomial.C (2*M 0 0*x+(M 0 1+M 1 0)*y)*Polynomial.X +
    Polynomial.C (a*(2*Real.pi*(n 0 : ℝ))^2+M 0 0*x^2+(M 0 1+M 1 0)*x*y+M 1 1*y^2-E)

/-- A constant transverse matrix with a positive diagonal entry omits a
prescribed energy at some phase in every nonempty open phase set. -/
theorem constantTransverse_exists_omission_in_open (M : Fin 2 → Fin 2 → ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, M i j*(z i*z j)) (h00 : 0 < M 0 0) (E : ℝ)
    (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b ∈ U, ¬ TransversePresent (fun _ => M) b E := by
  obtain ⟨b, hb⟩ := hne
  let line (t : ℝ) := transverseLine t (b 1)
  have hline : Continuous line := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_id
    · exact continuous_const
  have hbaseline : line (b 0) = b := by
    funext j
    fin_cases j <;> rfl
  let a := (|E|+1)/(2*Real.pi)^2
  have ha : 0 < a := div_pos (by positivity) (by positivity)
  have hEa : E < a*(2*Real.pi)^2 := by
    have h : a*(2*Real.pi)^2 = |E|+1 := div_mul_cancel₀ _ (by positivity)
    rw [h]
    exact (le_abs_self E).trans_lt (lt_add_one _)
  let B := transverseReferenceMatrix a M
  have hB : ∀ i j, B i j = B j i :=
    stationaryField_symmetric (fun _ => a) (fun _ => M) 0 (fun _ => hMsym) 0
  let p := transverseReferencePolynomial a M E (b 1)
  have hp (n : Index) : p n ≠ 0 := by
    intro hn
    have hcoeff : (p n).coeff 2 = M 0 0 := by
      simp only [p,transverseReferencePolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X,Polynomial.coeff_C_succ,ite_true,show (2 : ℕ) ≠ 1 by decide,ite_false,add_zero]
    rw [hn,Polynomial.coeff_zero] at hcoeff
    exact h00.ne' hcoeff.symm
  have hcount : {t : ℝ | Present (constantTensor B hB).field (linkedPhase (line t) 0 0) E}.Countable := by
    apply (Set.countable_iUnion (fun n => (Polynomial.finite_setOfPred_isRoot (hp n)).countable)).mono
    intro t ht
    obtain ⟨n,hn⟩ := (constantTensor_present_iff B hB _ E).mp ht
    refine Set.mem_iUnion.mpr ⟨n,?_⟩
    change (p n).eval t = 0
    have he : (p n).eval t = constantModeEnergy B (linkedPhase (line t) 0 0) n-E := by
      rw [transverseReferenceMatrix_modeEnergy a M t (b 1) n]
      simp [p,transverseReferencePolynomial]
      ring
    rw [he,hn,sub_self]
  obtain ⟨t, htU, ht⟩ := dense_iff_inter_open.mp (hcount.dense_compl ℝ)
    (line ⁻¹' U) (hU.preimage hline) ⟨b 0, by rwa [mem_preimage, hbaseline]⟩
  have he : (constantTensor B hB).field = stationaryField (fun _ => a) (fun _ => M) 0 := by
    funext x i j
    simp [B,transverseReferenceMatrix,stationaryField]
  refine ⟨line t, htU, fun h => ht ?_⟩
  change Present (constantTensor B hB).field _ E
  rw [he]
  exact (stationaryField_present_iff_transverse_below (fun _ => a) (fun _ => M) (line t) 0
    continuous_const (fun _ => ha.le) (fun _ _ => continuous_const) (fun _ => hMsym) (fun _ => hM₀)
    (axialSliceThreshold_ge continuous_const ha.le (fun _ => le_rfl)) hEa).mpr h

/-- A constant positive transverse matrix omits every prescribed energy at
some transverse phase. -/
theorem constantTransverse_exists_omission (M : Fin 2 → Fin 2 → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, M i j*(z i*z j)) (h00 : 0 < M 0 0) (E : ℝ) :
    ∃ b, ¬ TransversePresent (fun _ => M) b E := by
  obtain ⟨b, _, hb⟩ := constantTransverse_exists_omission_in_open M hMsym hM₀ h00 E
    univ isOpen_univ univ_nonempty
  exact ⟨b, hb⟩

/-- The bottom window with a constant transverse block has no external
transverse omission premise. -/
theorem stationaryField_noFlatOn_constantTransverse_below_axialSlice (α : Cell → ℝ)
    (M : Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hMsym : ∀ i j, M i j = M j i) (hM₀ : ∀ (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, M i j*(z i*z j))
    (h00 : 0 < M 0 0) {r : ℝ} (hr : ∀ t, r ≤ axialSliceThreshold α t) :
    NoFlatOn (stationaryField α (fun _ => M) c) (Iio r) :=
  stationaryField_noFlatOn_below_axialSlice α (fun _ => M) c hα hα₀ (fun _ _ => continuous_const)
    (fun _ => hMsym) (fun _ => hM₀) hr (fun E _ => constantTransverse_exists_omission M hMsym hM₀ h00 E)

end PeriodicAcoustic.Class43
