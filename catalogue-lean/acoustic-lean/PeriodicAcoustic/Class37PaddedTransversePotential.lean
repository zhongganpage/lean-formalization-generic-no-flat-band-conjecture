import PeriodicAcoustic.Class37TransversePotential
import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.PotentialFibre

/-! Embed a transverse Schrödinger fibre into the physical three-dimensional
constant principal pencil, padding its potential on the zero axial mode only. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The constant three-dimensional block with axial stiffness `a` and
transverse quadratic matrix `M`. -/
def paddedTransverseMatrix (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → Fin 3 → ℝ :=
  stationaryField (fun _ => a) (fun _ => M) 0 0

theorem paddedTransverseMatrix_symm (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) : ∀ i j, paddedTransverseMatrix a M i j = paddedTransverseMatrix a M j i :=
  stationaryField_symmetric (fun _ => a) (fun _ => M) 0 (fun _ => hMsym) 0

@[simp] theorem paddedTransverseMatrix_zero_zero (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    paddedTransverseMatrix a M 0 0 = a := by
  simp [paddedTransverseMatrix, stationaryField, horizontalLift]

@[simp] theorem paddedTransverseMatrix_zero_succ (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    paddedTransverseMatrix a M 0 j.succ = 0 := by
  simp [paddedTransverseMatrix, stationaryField, horizontalLift, Fin.succ_ne_zero]

@[simp] theorem paddedTransverseMatrix_succ_zero (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    paddedTransverseMatrix a M i.succ 0 = 0 := by
  simp [paddedTransverseMatrix, stationaryField, horizontalLift, Fin.succ_ne_zero]

@[simp] theorem paddedTransverseMatrix_succ_succ (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    paddedTransverseMatrix a M i.succ j.succ = M i j := by
  simp [paddedTransverseMatrix, stationaryField, horizontalLift, Fin.succ_ne_zero, ite_mul, mul_ite]

theorem paddedTransverseMatrix_field (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) :
    (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field =
      stationaryField (fun _ => a) (fun _ => M) 0 := by
  funext x i j
  rw [constantTensor_field]
  rfl

theorem exists_paddedTransverseMatrix_elliptic (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 < a) (hMsym : ∀ i j, M i j = M j i)
    (hMpos : ∀ z : TransversePhase, z ≠ 0 → 0 < transverseQuadratic M z) :
    ∃ γ > 0, RealElliptic
      (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field γ := by
  rw [paddedTransverseMatrix_field a M hMsym]
  have hc := stationaryField_continuous (fun _ => a) (fun _ i j => M i j) 0
    continuous_const (fun _ _ => continuous_const)
  have hp := stationaryField_positive (fun _ => a) (fun _ i j => M i j) 0
    (fun _ => ha) (fun _ => hMpos)
  exact (positiveField_iff_uniform hc).mp hp

/-- The transverse potential transported onto the closed subspace of axial
frequency zero, and extended by zero on its orthogonal complement. -/
def paddedTransversePotential (V : TransverseCell → ℝ) (hV : Continuous V) : CellL2 →L[ℂ] CellL2 :=
  let J := transverseL2Lift.toContinuousLinearMap
  J.comp ((transversePotential V hV).comp J.adjoint)

theorem paddedTransversePotential_coeff_off_axial_zero (V : TransverseCell → ℝ) (hV : Continuous V)
    (u : CellL2) {n : Index} (hn : n 0 ≠ 0) :
    mFourierCoeff (paddedTransversePotential V hV u) n = 0 :=
  transverseL2Lift_coeff_off_axial_zero _ hn

private theorem adjoint_transverseLift_apply_lift (u : TransverseL2) :
    transverseL2Lift.toContinuousLinearMap.adjoint (transverseL2Lift u) = u := by
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact transverseL2Lift.inner_map_map u v

theorem paddedTransversePotential_apply_lift (V : TransverseCell → ℝ) (hV : Continuous V) (u : TransverseL2) :
    paddedTransversePotential V hV (transverseL2Lift u) = transverseL2Lift (transversePotential V hV u) := by
  simp only [paddedTransversePotential, ContinuousLinearMap.comp_apply, adjoint_transverseLift_apply_lift,
    LinearIsometry.coe_toContinuousLinearMap]

private theorem weakForm_paddedTransverse_lift (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) {b : TransversePhase} (v u : TransverseFormVector b) :
    weakForm (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field
      (transverseFormLift b v) (transverseFormLift b u) = transverseWeakForm (fun _ => M) v u := by
  rw [paddedTransverseMatrix_field a M hMsym, ← transverseWeakForm_lift (fun _ i j => M i j)
    (fun _ _ => continuous_const) v u]
  apply integral_congr_ae
  have h0 : ∀ᵐ x : Cell ∂volume, (transverseFormLift b u).grad 0 x = 0 := Lp.coeFn_zero ℂ 2 volume
  filter_upwards [h0] with x hx
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = 0 ∧ j = 0
  · simp [h.2,hx]
  · simp [stationaryField,h]

private theorem weak_equation_withPotential_of_mode_tests {A : Field} (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) {k : Phase} (E : ℝ) (u : FormVector k)
    (hm : ∀ n, weakForm A (modeVector k n) u + inner ℂ (modeVector k n).val (W u.val) =
      (E : ℂ) * inner ℂ (modeVector k n).val u.val) (v : FormVector k) :
    weakForm A v u + inner ℂ v.val (W u.val) = (E : ℂ) * inner ℂ v.val u.val := by
  have hinner (z : CellL2) : HasSum (fun n => conj (mFourierCoeff v.val n) *
      inner ℂ (modeVector k n).val z) (inner ℂ v.val z) := by
    have ht := (tendsto_truncate_val k v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := z))
    change Tendsto (fun S : Finset Index => ∑ n ∈ S, _) atTop (𝓝 _)
    simpa only [truncateFormVector, fourierPolynomial, sum_inner, inner_smul_left, modeVector] using ht
  have hsum := (weakForm_mode_hasSum hA v u).add (hinner (W u.val))
  have hterm (n : Index) : conj (mFourierCoeff v.val n) * weakForm A (modeVector k n) u +
      conj (mFourierCoeff v.val n) * inner ℂ (modeVector k n).val (W u.val) =
      (E : ℂ) * (conj (mFourierCoeff v.val n) * inner ℂ (modeVector k n).val u.val) := by
    rw [← mul_add, hm n]
    ring
  simp_rw [hterm] at hsum
  exact hsum.unique ((hinner u.val).mul_left (E : ℂ))

private theorem padTransverseFrequency_eq_of_zero {n : Index} (hn : n 0 = 0) :
    padTransverseFrequency (fun i => n i.succ) = n := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact hn.symm

private theorem transversePlaneWave_padded (b : TransversePhase) (m : TransverseIndex) :
    transverseFormLift b (transversePlaneWave b m) = modeVector (linkedPhase b 0 0) (padTransverseFrequency m) := by
  apply formVector_eq_of_val_eq
  exact transverseL2Lift_basis m

/-- Every actual transverse eigenfunction gives a padded three-dimensional
weak eigenfunction. This direction needs no upper bound on the energy. -/
theorem paddedTransversePotential_present_of_transverse (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (V : TransverseCell → ℝ) (hV : Continuous V)
    (b : TransversePhase) (E : ℝ) (hp : TransverseSchrodingerPresent M V hV b E) :
    PresentWithPotential (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field
      (paddedTransversePotential V hV) (linkedPhase b 0 0) E := by
  obtain ⟨u,hu,heq⟩ := hp
  let T := constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)
  let v := transverseFormLift b u
  have hv : v.val ≠ 0 := by
    change transverseL2Lift u.val ≠ 0
    simpa only [← transverseL2Lift.map_zero, ne_eq, transverseL2Lift.injective.eq_iff] using hu
  refine ⟨v,hv,weak_equation_withPotential_of_mode_tests T.boundedField _ E v (fun n => ?_)⟩
  by_cases hn : n 0 = 0
  · let m : TransverseIndex := fun i => n i.succ
    rw [← padTransverseFrequency_eq_of_zero hn, ← transversePlaneWave_padded]
    rw [weakForm_paddedTransverse_lift a M hMsym]
    change _ + inner ℂ (transverseL2Lift (transversePlaneWave b m).val)
        (paddedTransversePotential V hV (transverseL2Lift u.val)) =
      (E : ℂ)*inner ℂ (transverseL2Lift (transversePlaneWave b m).val) (transverseL2Lift u.val)
    simpa only [paddedTransversePotential_apply_lift,transverseL2Lift.inner_map_map] using heq (transversePlaneWave b m)
  · rw [constantTensor_mode_test]
    change _ * inner ℂ (mFourierBasis n) v.val + inner ℂ (mFourierBasis n)
      (paddedTransversePotential V hV v.val) = (E : ℂ) * inner ℂ (mFourierBasis n) v.val
    rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr, mFourierBasis_repr]
    have hz : mFourierCoeff v.val n = 0 := transverseL2Lift_coeff_off_axial_zero u.val hn
    simp only [hz, paddedTransversePotential_coeff_off_axial_zero V hV v.val hn, mul_zero, add_zero]

theorem paddedTransverseMatrix_modeEnergy (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (b : TransversePhase) (n : Index) :
    constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n =
      a*(2*Real.pi*(n 0 : ℝ))^2 + freeTransverseEnergy M (2*Real.pi) b (fun i => n i.succ) := by
  have h₁ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h₂ : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  simp only [constantModeEnergy, freeTransverseEnergy, transverseQuadratic, transverseLatticeShift,
    Fin.sum_univ_three, Fin.sum_univ_two, h₁,h₂, paddedTransverseMatrix_zero_zero,
    paddedTransverseMatrix_zero_succ, paddedTransverseMatrix_succ_zero, paddedTransverseMatrix_succ_succ,
    linkedPhase, momentum, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, Pi.zero_apply,
    zero_mul, mul_zero, add_zero, sub_zero, zero_add]
  ring

/-- Below the first nonzero axial threshold, the physical padded fibre is
present exactly when the genuine two-dimensional Schrödinger fibre is. -/
theorem paddedTransversePotential_present_iff_below (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 < a) (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ z : TransversePhase, 0 ≤ transverseQuadratic M z)
    (V : TransverseCell → ℝ) (hV : Continuous V) (b : TransversePhase) {E : ℝ}
    (hE : E < a*(2*Real.pi)^2) :
    PresentWithPotential (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field
      (paddedTransversePotential V hV) (linkedPhase b 0 0) E ↔ TransverseSchrodingerPresent M V hV b E := by
  refine ⟨?_, paddedTransversePotential_present_of_transverse a M hMsym V hV b E⟩
  rintro ⟨u,hu,heq⟩
  have hOff (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff u.val n = 0 := by
    let k := linkedPhase b 0 0
    let F := constantModeEnergy (paddedTransverseMatrix a M) k n
    have hZ : 1 ≤ |n 0| := Int.one_le_abs hn
    have hr : (1 : ℝ) ≤ |(n 0 : ℝ)| := by exact_mod_cast hZ
    have hs : (1 : ℝ) ≤ (n 0 : ℝ)^2 := by
      simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hr 2
    have hlow := mul_le_mul_of_nonneg_left hs (show 0 ≤ a*(2*Real.pi)^2 by positivity)
    have hrest := hM₀ (b + transverseLatticeShift (2*Real.pi) (fun j => n j.succ))
    have hEF : E < F := by
      change E < constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n
      rw [paddedTransverseMatrix_modeEnergy, freeTransverseEnergy, mul_pow, ← mul_assoc]
      linarith only [hE, hlow, hrest]
    have he := heq (modeVector k n)
    rw [constantTensor_mode_test] at he
    change (F : ℂ)*inner ℂ (mFourierBasis n) u.val +
        inner ℂ (mFourierBasis n) (paddedTransversePotential V hV u.val) =
      (E : ℂ)*inner ℂ (mFourierBasis n) u.val at he
    rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr, mFourierBasis_repr,
      paddedTransversePotential_coeff_off_axial_zero V hV u.val hn, add_zero] at he
    by_contra hne
    exact (ne_of_gt hEF) (Complex.ofReal_injective (mul_right_cancel₀ hne he))
  let v := transverseFormRestriction b u
  have hlift : transverseFormLift b v = u := transverseFormLift_restriction b u hOff
  refine ⟨v,?_,fun w => ?_⟩
  · intro hzero
    apply hu
    rw [← hlift]
    change transverseL2Lift v.val = 0
    rw [hzero,map_zero]
  · have he := heq (transverseFormLift b w)
    rw [← hlift,weakForm_paddedTransverse_lift a M hMsym] at he
    change _ + inner ℂ (transverseL2Lift w.val) (paddedTransversePotential V hV (transverseL2Lift v.val)) =
      (E : ℂ)*inner ℂ (transverseL2Lift w.val) (transverseL2Lift v.val) at he
    simpa only [paddedTransversePotential_apply_lift,transverseL2Lift.inner_map_map] using he

end PeriodicAcoustic.Class37
