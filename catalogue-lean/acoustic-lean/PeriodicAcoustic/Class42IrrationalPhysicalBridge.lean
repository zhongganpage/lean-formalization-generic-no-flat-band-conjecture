import PeriodicAcoustic.Class42IrrationalShellCompression
import PeriodicAcoustic.Class38FiniteHopOperator

/-! The shifted shell bound applies to the actual finite axial bridge,
with a common squared-mass bound supplied by the physical profile cap. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance irrationalBridgeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem axialProjection_shiftedMode (r m : ℤ) (t : TransverseIndex) :
    axialL2Projection r (mFourierBasis (shellMatrixMode m t)) =
      if r = m then mFourierBasis (shellMatrixMode m t) else 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hn : n = shellMatrixMode m t
  · subst n
    change (if m = r then _ else _) = _
    by_cases hr : r = m
    · subst r
      simp only [ite_true]
    · rw [ite_eq_right (Ne.symm hr),ite_eq_right hr,← coefficientCLM_apply,map_zero]
  · have hc : mFourierCoeff (mFourierBasis (shellMatrixMode m t)) n = 0 := by
      rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply,
        ite_eq_right hn]
    rw [hc,ite_self]
    split_ifs
    · exact hc.symm
    · rw [← coefficientCLM_apply,map_zero]

/-- The convolution coefficient of the axial bridge on one ordered row pair. -/
def finiteAxialBridgeShellCoeff (α : Cell → ℝ) (z : ℂ)
    (e : ℤ × ℤ) (q : TransverseIndex) : ℂ :=
  axialHopMomentum z e.2 e.1 * axialProfileCoeff α (shellMatrixMode (e.2-e.1) q)

private theorem finiteAxialHop_shellCoeff (α : Cell → ℝ) (hα : Continuous α) (z : ℂ)
    (r s : ℤ) (n m : TransverseIndex) (e : ℤ × ℤ) :
    mFourierCoeff ((finiteAxialHop α hα z e.2 e.1) (mFourierBasis (shellMatrixMode s m)))
      (shellMatrixMode r n) =
        if e = (s,r) then finiteAxialBridgeShellCoeff α z (s,r) (n-m) else 0 := by
  obtain ⟨k,h⟩ := e
  rw [finiteAxialHop,smul_apply,← coefficientCLM_apply,map_smul,coefficientCLM_apply,smul_eq_mul]
  simp only [ContinuousLinearMap.comp_apply,axialL2Projection_coeff,axialProjection_shiftedMode]
  change _ * (if r = h then _ else _) = _
  by_cases hh : h = r
  · subst h
    by_cases hk : k = s
    · subst k
      simp only [ite_true]
      rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply,inner_axialProfileMultiplier_modes]
      have heq : shellMatrixMode r n - shellMatrixMode s m = shellMatrixMode (r-s) (n-m) := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      rw [heq]
      rfl
    · simp only [ite_true, hk,ite_false,map_zero,Prod.mk.injEq,false_and]
      rw [← coefficientCLM_apply,map_zero,mul_zero]
  · simp only [Ne.symm hh,hh,and_false,ite_false,mul_zero,Prod.mk.injEq]

/-- Each matrix element of the actual axial bridge picks out its ordered
axial edge, with transverse frequency equal to the frequency difference. -/
theorem finiteAxialBridge_shellCoeff (α : Cell → ℝ) (hα : Continuous α) (z : ℂ)
    (D : Finset (ℤ × ℤ)) (r s : ℤ) (n m : TransverseIndex) :
    mFourierCoeff ((finiteAxialBridge α hα z D) (mFourierBasis (shellMatrixMode s m)))
      (shellMatrixMode r n) =
        if (s,r) ∈ D then finiteAxialBridgeShellCoeff α z (s,r) (n-m) else 0 := by
  rw [← coefficientCLM_apply]
  simp only [finiteAxialBridge,sum_apply,map_sum,coefficientCLM_apply,finiteAxialHop_shellCoeff]
  by_cases h : (s,r) ∈ D
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem (s,r) h]
    · rw [ite_eq_left rfl]
    · intro e _ he
      rw [ite_eq_right he]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro e he
    rw [ite_eq_right (show e ≠ (s,r) from fun heq => h (heq ▸ he))]

private theorem physicalProfile_mass_le_sum
    (α : Cell → ℝ) (hα : Continuous α) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ x, |α x| ≤ B) (j : ℤ) :
    Summable (fun q : TransverseIndex => ‖axialProfileCoeff α (shellMatrixMode j q)‖^2) ∧
      (∑' q : TransverseIndex, ‖axialProfileCoeff α (shellMatrixMode j q)‖^2) ≤ B^2 := by
  let f : C(Cell,ℂ) := ⟨fun x => (α x : ℂ),Complex.continuous_ofReal.comp hα⟩
  let v : CellL2 := f.toLp 2 volume ℂ
  have hCoeff (n : Index) : mFourierCoeff v n = axialProfileCoeff α n := by
    rw [show v = f.toLp 2 volume ℂ from rfl,mFourierCoeff_toLp]
    rfl
  have hsum' : HasSum (fun n : Index => ‖axialProfileCoeff α n‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,mFourierBasis_repr,hCoeff,
      LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (mFourierBasis.repr v)
  have hinj : Function.Injective (shellMatrixMode j) := by
    intro m n h
    exact funext fun k => congrFun h k.succ
  have hRestricted := hsum'.summable.comp_injective hinj
  refine ⟨hRestricted,?_⟩
  calc
    _ ≤ ∑' n : Index, ‖axialProfileCoeff α n‖^2 :=
      tsum_comp_le_tsum_of_inj hsum'.summable (fun _ => sq_nonneg _) hinj
    _ = ‖v‖^2 := hsum'.tsum_eq
    _ ≤ B^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      let T := ContinuousMap.toLp 2 (volume : Measure Cell) ℂ (α := Cell) (E := ℂ)
      have hT : ‖T‖ ≤ 1 := by
        simpa only [T,measureUnivNNReal,measure_univ,ENNReal.toNNReal_one,NNReal.coe_one,Real.one_rpow]
          using (ContinuousMap.toLp_norm_le (𝕜 := ℂ) (E := ℂ) (p := 2) (volume : Measure Cell))
      have hf : ‖f‖ ≤ B := (ContinuousMap.norm_le _ hB).mpr (fun x => by
        simpa only [f,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs] using hcap x)
      exact (T.le_opNorm f).trans
        (by simpa only [one_mul] using (mul_le_mul hT hf (norm_nonneg _) zero_le_one))

/-- Common squared transverse Fourier mass for a family of profiles
whose pointwise sup norm and retained axial rows have common bounds. -/
theorem finiteAxialBridgeShellCoeff_mass_bound
    (α : Cell → ℝ) (hα : Continuous α) (z : ℂ) (e : ℤ × ℤ)
    {B : ℝ} (hB : 0 ≤ B) (hcap : ∀ x, |α x| ≤ B)
    {J : ℕ} (h1 : |e.1| ≤ (J : ℤ)) (h2 : |e.2| ≤ (J : ℤ)) :
    Summable (fun q => ‖finiteAxialBridgeShellCoeff α z e q‖^2) ∧
      (∑' q, ‖finiteAxialBridgeShellCoeff α z e q‖^2) ≤
        (((2*Real.pi*J+‖z‖)^2)*B)^2 := by
  obtain ⟨hs,hMass⟩ := physicalProfile_mass_le_sum α hα hB hcap (e.2-e.1)
  have heq (q : TransverseIndex) : ‖finiteAxialBridgeShellCoeff α z e q‖^2 =
      ‖axialHopMomentum z e.2 e.1‖^2 * ‖axialProfileCoeff α (shellMatrixMode (e.2-e.1) q)‖^2 := by
    rw [finiteAxialBridgeShellCoeff,norm_mul,mul_pow]
  simp only [heq]
  refine ⟨hs.mul_left _,?_⟩
  rw [tsum_mul_left,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (axialHopMomentum_norm_le z e.2 e.1 h2 h1) 2)
    hMass (tsum_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

/-- A single high-energy cutoff for the actual finite axial bridges of
all profiles with a common cap, at any fixed irrational slope. -/
theorem eventually_uniform_irrational_finiteAxialBridge_lt_outside
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L ε : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hε : 0 < ε)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i)) (z : ℂ)
    (rows : Finset ℤ) (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) (hRows : D ⊆ rows ×ˢ rows)
    {J : ℕ} (hJ : ∀ r ∈ rows, |r| ≤ (J : ℤ)) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ E : ℝ in atTop, ∀ (α : Cell → ℝ) (hα : Continuous α), (∀ x, |α x| ≤ B) →
      ∀ A : Set TransversePhase, volume A ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
        ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ A ∧
          let χ := constantFiniteHopShellProjection C E L b c rows
          ‖χ.comp ((finiteAxialBridge α hα z D).comp χ)‖ < ε := by
  let P := {α : Cell → ℝ // Continuous α ∧ ∀ x, |α x| ≤ B}
  have hMass (α : P) (e : ℤ × ℤ) (he : e ∈ D) :=
    finiteAxialBridgeShellCoeff_mass_bound α.1 α.2.1 z e hB α.2.2
      (hJ e.1 (Finset.mem_product.mp (hRows he)).1) (hJ e.2 (Finset.mem_product.mp (hRows he)).2)
  have h := eventually_uniform_shiftedShellCompression_lt_outside C hCsym ha hL hε hell c hc rows
    D hD hRows (fun α : P => finiteAxialBridge α.1 α.2.1 z D)
    (fun α : P => finiteAxialBridgeShellCoeff α.1 z)
    (fun α r _ s _ n m => finiteAxialBridge_shellCoeff α.1 α.2.1 z D r s n m)
    (fun α e he => (hMass α e he).2) (fun α e he => (hMass α e he).1)
  filter_upwards [h] with E hE
  intro α hα hcap
  exact hE ⟨α,hα,hcap⟩

end PeriodicAcoustic.Class42
