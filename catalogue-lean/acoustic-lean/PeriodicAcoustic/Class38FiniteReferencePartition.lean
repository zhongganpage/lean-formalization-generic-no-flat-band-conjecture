import PeriodicAcoustic.Class37PhysicalOuterSign
import PeriodicAcoustic.DirectionProjection

/-! The axial partition with singleton central rows and its two infinite
tails, acting directly on the fixed form graph and physical values. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Clip the axial Fourier label at the first label of each tail. -/
def finiteReferenceLabel (N : ℕ) (n : ℤ) : ℤ :=
  max (-(N:ℤ)-1) (min ((N:ℤ)+1) n)

/-- The nonzero central rows and the two endpoints indexing the tails. -/
abbrev FiniteReferenceBlock (N : ℕ) :=
  ↥((Finset.Icc (-(N:ℤ)-1) ((N:ℤ)+1)).erase 0)

@[simp] theorem finiteReferenceLabel_eq_posTail_iff (N : ℕ) (n : ℤ) :
    finiteReferenceLabel N n = (N:ℤ)+1 ↔ (N:ℤ) < n := by
  unfold finiteReferenceLabel
  simp only [min_def,max_def]
  split <;> split <;> omega

@[simp] theorem finiteReferenceLabel_eq_negTail_iff (N : ℕ) (n : ℤ) :
    finiteReferenceLabel N n = -(N:ℤ)-1 ↔ n < -(N:ℤ) := by
  unfold finiteReferenceLabel
  simp only [min_def,max_def]
  split <;> split <;> omega

theorem finiteReferenceLabel_eq_iff_of_central {N : ℕ} {n r : ℤ}
    (hr : -(N:ℤ) ≤ r ∧ r ≤ (N:ℤ)) :
    finiteReferenceLabel N n = r ↔ n = r := by
  unfold finiteReferenceLabel
  simp only [min_def,max_def]
  split <;> split <;> omega

@[simp] theorem finiteReferenceLabel_eq_zero_iff (N : ℕ) (n : ℤ) :
    finiteReferenceLabel N n = 0 ↔ n = 0 :=
  finiteReferenceLabel_eq_iff_of_central (by omega)

theorem finiteReferenceLabel_mem {N : ℕ} {n : ℤ} (hn : n ≠ 0) :
    finiteReferenceLabel N n ∈ (Finset.Icc (-(N:ℤ)-1) ((N:ℤ)+1)).erase 0 := by
  apply Finset.mem_erase.mpr
  constructor
  · exact fun h => hn ((finiteReferenceLabel_eq_zero_iff N n).mp h)
  · apply Finset.mem_Icc.mpr
    unfold finiteReferenceLabel
    exact ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩

theorem finiteReferenceBlock_ne_zero {N : ℕ} (r : FiniteReferenceBlock N) : (r:ℤ) ≠ 0 :=
  (Finset.mem_erase.mp r.property).1

theorem finiteReferenceBlock_cases {N : ℕ} (r : FiniteReferenceBlock N) :
    (r:ℤ) = -(N:ℤ)-1 ∨ (r:ℤ) = (N:ℤ)+1 ∨ -(N:ℤ) ≤ (r:ℤ) ∧ (r:ℤ) ≤ (N:ℤ) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp r.property).2
  omega

abbrev finiteReferenceL2Projection (N : ℕ) (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => finiteReferenceLabel N (n 0)) r

theorem finiteReferenceL2Projection_coeff (N : ℕ) (r : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (finiteReferenceL2Projection N r f) n =
      if finiteReferenceLabel N (n 0) = r then mFourierCoeff f n else 0 :=
  labelL2Projection_coeff _ _ _ _

private theorem l2_eq_of_coeff {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g :=
  mFourierBasis.repr.injective (lp.ext (funext fun n => by simpa only [mFourierBasis_repr] using h n))

private theorem fourierCoeff_zero (n : Index) : mFourierCoeff (0 : CellL2) n = 0 :=
  (coefficientCLM_apply n (0 : CellL2)).symm.trans ((coefficientCLM n).map_zero)

private def finiteReferenceAmbient (N : ℕ) (r : ℤ) : formGraph 0 →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (finiteReferenceL2Projection N r).comp ((PiLp.proj 2 _ t).comp (formGraph 0).subtypeL)))

private theorem finiteReferenceAmbient_apply (N : ℕ) (r : ℤ) (u : formGraph 0) (t : Option (Fin 3)) :
    finiteReferenceAmbient N r u t = finiteReferenceL2Projection N r (u.1 t) := rfl

/-- Mask the corresponding Fourier coefficients of all graph components. -/
def finiteReferenceGraphProjection (N : ℕ) (r : ℤ) : formGraph 0 →L[ℂ] formGraph 0 :=
  (finiteReferenceAmbient N r).codRestrict (formGraph 0) fun u => (mem_formGraph 0 _).mpr (by
    intro j n
    simp only [finiteReferenceAmbient_apply,finiteReferenceL2Projection_coeff]
    by_cases h : finiteReferenceLabel N (n 0) = r <;>
      simp [h,(mem_formGraph 0 _).mp u.property j n])

theorem finiteReferenceGraphProjection_value (N : ℕ) (r : ℤ) (u : formGraph 0) :
    formGraphValue 0 (finiteReferenceGraphProjection N r u) =
      finiteReferenceL2Projection N r (formGraphValue 0 u) := finiteReferenceAmbient_apply N r u none

theorem finiteReferenceGraphProjection_coeff (N : ℕ) (r : ℤ) (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (finiteReferenceGraphProjection N r u)) n =
      if finiteReferenceLabel N (n 0) = r then mFourierCoeff (formGraphValue 0 u) n else 0 := by
  rw [finiteReferenceGraphProjection_value,finiteReferenceL2Projection_coeff]

theorem finiteReferenceGraph_eq_of_coeff {u v : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n = mFourierCoeff (formGraphValue 0 v) n) :
    u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,l2_eq_of_coeff h,sub_self]

theorem finiteReferenceGraphProjection_idempotent (N : ℕ) (r : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N r (finiteReferenceGraphProjection N r u) =
      finiteReferenceGraphProjection N r u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [finiteReferenceGraphProjection_coeff]
  split <;> rfl

theorem finiteReferenceGraphProjection_orthogonal (N : ℕ) {r m : ℤ} (hrm : r ≠ m) (u : formGraph 0) :
    finiteReferenceGraphProjection N r (finiteReferenceGraphProjection N m u) = 0 := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [finiteReferenceGraphProjection_coeff,finiteReferenceGraphProjection_coeff,map_zero,
    fourierCoeff_zero]
  by_cases h : finiteReferenceLabel N (n 0) = r
  · rw [ite_eq_left h,ite_eq_right (h ▸ hrm)]
  · rw [ite_eq_right h]

theorem finiteReferenceGraphProjection_central {N : ℕ} {r : ℤ}
    (hr : -(N:ℤ) ≤ r ∧ r ≤ (N:ℤ)) (u : formGraph 0) :
    finiteReferenceGraphProjection N r u = axialProjection r u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [finiteReferenceGraphProjection_coeff,axialProjection_value_coeff,
    finiteReferenceLabel_eq_iff_of_central hr]

theorem finiteReferenceGraphProjection_axialProjection_commute (N : ℕ) (r m : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N r (axialProjection m u) =
      axialProjection m (finiteReferenceGraphProjection N r u) := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [finiteReferenceGraphProjection_coeff,axialProjection_value_coeff]
  split <;> split <;> simp_all

theorem finiteReferenceGraphProjection_axialBand_commute (N J : ℕ) (r : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N r (axialBandGraphProjection J u) =
      axialBandGraphProjection J (finiteReferenceGraphProjection N r u) := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [finiteReferenceGraphProjection_coeff,axialBandGraphProjection_value_coeff]
  split <;> split <;> simp_all

theorem finiteReferenceGraphProjection_axialProjection_same (N : ℕ) (m : ℤ) (u : formGraph 0) :
    finiteReferenceGraphProjection N (finiteReferenceLabel N m) (axialProjection m u) =
      axialProjection m u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [finiteReferenceGraphProjection_coeff,axialProjection_value_coeff]
  by_cases h : n 0 = m <;> simp [h]

theorem finiteReferenceGraphProjection_axialProjection_other (N : ℕ) {r m : ℤ}
    (h : finiteReferenceLabel N m ≠ r) (u : formGraph 0) :
    axialProjection m (finiteReferenceGraphProjection N r u) = 0 := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [axialProjection_value_coeff,finiteReferenceGraphProjection_coeff,map_zero,fourierCoeff_zero]
  by_cases hn : n 0 = m <;> simp [hn,h]

theorem sum_finiteReferenceGraphProjection (N : ℕ) (u : formGraph 0) :
    (∑ r : FiniteReferenceBlock N, finiteReferenceGraphProjection N r u) = u-axialProjection 0 u := by
  classical
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp_rw [← coefficientCLM_apply n]
  simp only [map_sum,map_sub,coefficientCLM_apply,finiteReferenceGraphProjection_coeff,axialProjection_value_coeff]
  by_cases hn : n 0 = 0
  · rw [ite_eq_left hn,sub_self]
    apply Finset.sum_eq_zero
    intro r _
    apply ite_eq_right
    rw [hn,(finiteReferenceLabel_eq_zero_iff N 0).mpr rfl]
    exact Ne.symm (finiteReferenceBlock_ne_zero r)
  · rw [ite_eq_right hn,sub_zero]
    let r : FiniteReferenceBlock N := ⟨finiteReferenceLabel N (n 0),finiteReferenceLabel_mem hn⟩
    rw [Finset.sum_eq_single r]
    · exact ite_eq_left rfl
    · intro m _ hm
      apply ite_eq_right
      intro he
      exact hm (Subtype.ext he.symm)
    · simp

/-- Diagonal reference weak pairing on the nonzero axial graph. -/
def finiteReferenceDiagonalPairing (N : ℕ) (T : formGraph 0 →L[ℂ] formGraph 0) (v u : formGraph 0) : ℂ :=
  ∑ r : FiniteReferenceBlock N,
    inner ℂ (finiteReferenceGraphProjection N r v) (T (finiteReferenceGraphProjection N r u))

end PeriodicAcoustic.Class38
