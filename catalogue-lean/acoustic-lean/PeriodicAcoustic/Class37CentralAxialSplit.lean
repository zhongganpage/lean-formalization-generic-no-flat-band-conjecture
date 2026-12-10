import PeriodicAcoustic.Class31AlignedPencil
import PeriodicAcoustic.Class43AxialSector
import PeriodicAcoustic.ComplexExteriorBounds

/-! The linked complex phase changes only the axial term. Its central
compression is bounded in physical L², with no angular size restriction. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem horizontalLift_linkedDirection (c : Fin 2 → ℝ) (l : Fin 2) :
    ∑ j, linkedDirection c j * horizontalLift c l j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [linkedDirection,horizontalLift,mul_ite]

private theorem transverseReference_annihilates_linkedDirection
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (x : Cell) (i : Fin 3) :
    ∑ j, linkedDirection c j * stationaryField 0 G c x i j = 0 := by
  let F (l m : Fin 2) := horizontalLift c l i * G (transversePoint x) l m
  calc
    _ = ∑ j, ∑ l, ∑ m, F l m * (linkedDirection c j * horizontalLift c m j) := by
      simp only [stationaryField,Pi.zero_apply,ite_self,zero_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      dsimp [F]
      ring
    _ = ∑ l, ∑ m, F l m * ∑ j, linkedDirection c j * horizontalLift c m j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := by simp [horizontalLift_linkedDirection]

/-- With the linked phase, the transverse part is precisely its real
phase form, independently of the imaginary axial height. -/
theorem transverseReference_linkedPencil_pairing
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c b : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) (v u : formGraph 0) :
    inner ℂ v (complexFormPencil (stationaryField 0 G c) hB E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ v (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) u) := by
  rw [alignedShift_pencil_pairing (stationaryField 0 G c) hB (linkedDirection c) 0
    (linkedPhase b c 0) (stationaryField_symmetric 0 G c hG)
    (transverseReference_annihilates_linkedDirection G c) E s v u]
  simp [directedMomentum]

private theorem axialProfile_entry_split (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (i j : Fin 3) (f : CellL2) :
    fieldEntryCLM (stationaryField α G c) hA i j f =
      fieldEntryCLM (stationaryField 0 G c) hB i j f +
        if i = 0 ∧ j = 0 then axialProfileMultiplier α hα f else 0 := by
  by_cases hij : i = 0 ∧ j = 0
  · rw [ite_eq_left hij]
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae (stationaryField α G c) hA i j f,
      fieldEntryCLM_ae (stationaryField 0 G c) hB i j f,
      fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
      Lp.coeFn_add (fieldEntryCLM (stationaryField 0 G c) hB i j f) (axialProfileMultiplier α hα f)]
      with x h₁ h₂ hαx hadd
    rw [hadd]
    change fieldEntryCLM (stationaryField α G c) hA i j f x =
      fieldEntryCLM (stationaryField 0 G c) hB i j f x +
        fieldEntryCLM (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f x
    rw [h₁,h₂,hαx]
    simp only [stationaryField,ite_eq_left hij,Pi.zero_apply,zero_add,Complex.ofReal_add]
    ring
  · rw [ite_eq_right hij,add_zero]
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae (stationaryField α G c) hA i j f,
      fieldEntryCLM_ae (stationaryField 0 G c) hB i j f] with x h₁ h₂
    rw [h₁,h₂]
    simp [stationaryField,hij]

def axialShiftedMomentum (s : ℂ) (u : formGraph 0) : CellL2 :=
  formGraphGrad 0 0 u + s • formGraphValue 0 u

/-- Exact decomposition of the actual linked complex weak pencil. The
horizontal/energy part stays real and every complex correction is axial. -/
theorem stationaryField_linkedPencil_axial_split
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) (v u : formGraph 0) :
    inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
    inner ℂ v (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) u) +
      inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) := by
  rw [← transverseReference_linkedPencil_pairing G c b hG hB E s v u]
  let z := alignedShift (linkedPhase b c 0) (linkedDirection c) s
  have hz : z 0 = s := by simp [z,alignedShift,linkedDirection]
  change inner ℂ v (complexFormPencil (stationaryField α G c) hA E z u) =
    inner ℂ v (complexFormPencil (stationaryField 0 G c) hB E z u) + _
  rw [inner_complexFormPencil,inner_complexFormPencil]
  simp only [axialProfile_entry_split α hα G c hA hB,inner_add_right,Finset.sum_add_distrib]
  have hsum : (∑ i, ∑ j, inner ℂ (formGraphGrad 0 i v + conj (z i) • formGraphValue 0 v)
      (if i = 0 ∧ j = 0 then axialProfileMultiplier α hα
        (formGraphGrad 0 j u + z j • formGraphValue 0 u) else 0)) =
      inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) := by
    simp only [Fin.sum_univ_three]
    norm_num [axialShiftedMomentum,hz,show (2 : Fin 3) ≠ 0 by decide]
  rw [hsum]
  abel

/-- Bounded axial mode support; no restriction is imposed on either
transverse Fourier label. -/
def AxialBandSupported (N : ℕ) (u : formGraph 0) : Prop :=
  ∀ n, (N : ℤ) < |n 0| → mFourierCoeff (formGraphValue 0 u) n = 0

theorem norm_axialGrad_le_of_band {N : ℕ} {u : formGraph 0} (hu : AxialBandSupported N u) :
    ‖formGraphGrad 0 0 u‖ ≤ (2*Real.pi*N)*‖formGraphValue 0 u‖ := by
  let C : ℝ := 2*Real.pi*N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnorm : 0 ≤ C * ‖formGraphValue 0 u‖ := mul_nonneg hC (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hnorm).mp
  rw [mul_pow,← mass_eq_norm,← mass_eq_norm (formGraphValue 0 u),mass,mass,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hasSum_sq_mFourierCoeff _).summable
    ((hasSum_sq_mFourierCoeff _).summable.mul_left (C^2))
  intro n
  have hc := (mem_formGraph 0 _).mp u.property 0 n
  change mFourierCoeff (formGraphGrad 0 0 u) n =
    (momentum 0 n 0 : ℂ)*mFourierCoeff (formGraphValue 0 u) n at hc
  rw [hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  by_cases hn : (N : ℤ) < |n 0|
  · simp only [hu n hn,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,le_refl]
  · have hcast : |(n 0 : ℝ)| ≤ (N : ℝ) := by exact_mod_cast (le_of_not_gt hn)
    have hm : |momentum 0 n 0| ≤ C := by
      simpa only [momentum,Pi.zero_apply,add_zero,abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity),C]
        using mul_le_mul_of_nonneg_left hcast (show 0 ≤ 2*Real.pi by positivity)
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hC).mpr hm) (sq_nonneg _)

theorem norm_axialShiftedMomentum_le_of_band {N : ℕ} {u : formGraph 0}
    (hu : AxialBandSupported N u) (s : ℂ) :
    ‖axialShiftedMomentum s u‖ ≤ (2*Real.pi*N+‖s‖)*‖formGraphValue 0 u‖ := by
  rw [axialShiftedMomentum,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_axialGrad_le_of_band hu) (norm_smul _ _).le)

/-- The physical central axial compression has the uniform L² bound
used in the central Schur inverse. It is independent of E, b, c, and G. -/
theorem norm_linkedPencil_axial_central_le
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {N : ℕ} {v u : formGraph 0} (hv : AxialBandSupported N v) (hu : AxialBandSupported N u) :
    ‖inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) -
      inner ℂ v (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) u)‖ ≤
    ‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)^2 * ‖formGraphValue 0 v‖ * ‖formGraphValue 0 u‖ := by
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u,add_sub_cancel_left]
  let M := axialProfileMultiplier α hα
  let C : ℝ := 2*Real.pi*N+‖s‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv' : ‖axialShiftedMomentum (conj s) v‖ ≤ C*‖formGraphValue 0 v‖ := by
    simpa only [Complex.norm_conj,C] using norm_axialShiftedMomentum_le_of_band hv (conj s)
  have hu' := (M.le_opNorm (axialShiftedMomentum s u)).trans
    (mul_le_mul_of_nonneg_left (norm_axialShiftedMomentum_le_of_band hu s) (norm_nonneg M))
  calc
    _ ≤ (C*‖formGraphValue 0 v‖)*(‖M‖*(C*‖formGraphValue 0 u‖)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hv' hu' (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
    _ = _ := by dsimp [C,M]; ring

end PeriodicAcoustic.Class37
