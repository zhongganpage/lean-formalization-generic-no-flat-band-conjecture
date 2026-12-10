import PeriodicAcoustic.Class46ClosedHighEnergy

/-! Original-coordinate estimates for a fixed marked transverse metric
and closed mixed form with varying axial profiles. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class46

open Class35 Class37 Class39 Class40 Class42 Class43

attribute [local instance] circleHaarMeasureSpace

theorem closedSlopeField_continuous
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ∀ i j, Continuous (fun x => closedSlopeField α G c ψ x i j) := by
  let d (x : Cell) (j : Fin 2) := c j + realCoordinateDeriv j.succ ψ x
  have hψc : SmoothPeriodicScalar (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hD (j : Fin 2) : Continuous (fun x => d x j) := by
    have h := (hψc.coordinateDerivative j.succ).continuous
    rw [coordinateDeriv_ofReal ψ hψc] at h
    apply continuous_const.add
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp h
  have hLift (l : Fin 2) (i : Fin 3) : Continuous (fun x => horizontalLift (d x) l i) :=
    Fin.cases (hD l) (fun _ => continuous_const) i
  have hT : Continuous transversePoint := continuous_pi (fun j => continuous_apply j.succ)
  intro i j
  change Continuous (fun x => (if i=0 ∧ j=0 then α x else 0) +
    ∑ l, ∑ m, horizontalLift (d x) l i * G (transversePoint x) l m * horizontalLift (d x) m j)
  apply Continuous.add
  · split_ifs
    · exact hα
    · exact continuous_const
  · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
      ((hLift l i).mul ((hG l m).comp hT)).mul (hLift m j)

theorem closedSlopeField_axialReplacement
    (α α₀ : Cell → ℝ) (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ) (x : Cell) (i j : Fin 3) :
    closedSlopeField α G c ψ x i j =
      closedSlopeField α₀ G c ψ x i j + if i=0 ∧ j=0 then α x-α₀ x else 0 := by
  simp only [closedSlopeField,stationaryField]
  split_ifs <;> ring

private theorem closedSlopeField_quadratic_mono
    {α α₀ : Cell → ℝ} (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase)
    (ψ : Cell → ℝ) (h : ∀ x, α₀ x ≤ α x) {a : ℝ}
    (hell : RealElliptic (closedSlopeField α₀ G c ψ) a) :
    RealElliptic (closedSlopeField α G c ψ) a := by
  intro x v
  simp only [closedSlopeField_axialReplacement α α₀ G c ψ,add_mul,Finset.sum_add_distrib]
  apply (hell x v).trans (le_add_of_nonneg_right _)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hij
    rw [ite_eq_left ⟨rfl,rfl⟩,← pow_two]
    exact mul_nonneg (sub_nonneg.mpr (h x)) (sq_nonneg _)
  · rw [ite_eq_right hij,zero_mul]

/-- A common positive axial floor gives a common physical floor,
including the fixed closed mixed part. -/
theorem exists_closedSlopeField_commonEllipticity
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {a : ℝ} (ha : 0 < a) :
    ∃ b > 0, ∀ α : Cell → ℝ, (∀ x, a ≤ α x) → RealElliptic (closedSlopeField α G c ψ) b := by
  let Z := closedSlopeField (fun _ => a) G c ψ
  have hc : ∀ i j, Continuous (fun x => Z x i j) :=
    closedSlopeField_continuous _ continuous_const G hG c ψ hψ
  have hpos : positiveField Z := by
    intro x v hv
    exact stationaryField_positive (fun _ => a) G (fun j => c j + realCoordinateDeriv j.succ ψ x)
      (fun _ => ha) hGpos x v hv
  obtain ⟨b,hb,hell⟩ := (positiveField_iff_uniform hc).mp hpos
  exact ⟨b,hb,fun α h => closedSlopeField_quadratic_mono G c ψ h hell⟩

/-- For the difference-quotient estimate only the axial derivative of the
varying profile enters. The stationary horizontal part cancels. -/
theorem closedSlopeField_axialEntryLipschitz_of_budget
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    {L : ℝ} (hL : AxialDerivativesBounded 1 L α) :
    AxialEntryLipschitz (closedSlopeField α G c ψ) L := by
  intro t x
  have hShift (y : Cell) : ψ (y+coordinateShift 0 t) = ψ y := by
    apply hp
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  have hD (j : Fin 2) :
      realCoordinateDeriv j.succ ψ (x+coordinateShift 0 t) = realCoordinateDeriv j.succ ψ x := by
    unfold realCoordinateDeriv
    apply congrArg (fun f : ℝ → ℝ => deriv f 0)
    funext s
    rw [show x+coordinateShift 0 t+coordinateShift j.succ s =
      x+coordinateShift j.succ s+coordinateShift 0 t by abel,hShift]
  have hT : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext j
    simp [transversePoint,coordinateShift]
  refine ⟨?_,?_⟩
  · simp only [closedSlopeField,stationaryField,ite_true,and_self,hD,hT,add_sub_add_right_eq_sub]
    refine axialScalar_increment_le_of_deriv_le α L hα (fun y => ?_) t x
    rw [coordinateDeriv_ofReal α hα,Complex.norm_real]
    simpa only [Real.norm_eq_abs,Function.iterate_one] using hL 1 le_rfl y
  · intro i j hij
    simp only [closedSlopeField,stationaryField,ite_eq_right hij,hD,hT]

end PeriodicAcoustic.Class46
