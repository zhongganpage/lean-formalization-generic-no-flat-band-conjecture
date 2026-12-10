import PeriodicAcoustic.PassiveSliceEnergy
import PeriodicAcoustic.PassiveSliceSobolevDensity

/-! The canonical polynomial Rayleigh floor is the exact unrestricted
mean-zero passive Sobolev variational threshold. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem passiveMultiplierBound {P : Finset (Fin 3)} {a : PassiveCell P → ℂ}
    (ha : Continuous a) : ∃ b : ℝ, ∀ y, ‖a y‖ ≤ b := by
  obtain ⟨b,hb⟩ := (isCompact_range ha.norm).bddAbove
  exact ⟨b,fun y => hb (mem_range_self y)⟩

private theorem passiveProduct_memLp {P : Finset (Fin 3)} (a : PassiveCell P → ℂ)
    (ha : Continuous a) (f : PassiveL2 P) : MemLp (fun y => a y*f y) 2 volume :=
  (Lp.memLp f).mul' (memLp_top_of_bound ha.aestronglyMeasurable (passiveMultiplierBound ha).choose
    (Eventually.of_forall (passiveMultiplierBound ha).choose_spec))

private def passiveProduct {P : Finset (Fin 3)} (a : PassiveCell P → ℂ) (ha : Continuous a)
    (f : PassiveL2 P) : PassiveL2 P := (passiveProduct_memLp a ha f).toLp _

private theorem passiveProduct_ae {P : Finset (Fin 3)} (a : PassiveCell P → ℂ) (ha : Continuous a)
    (f : PassiveL2 P) : ∀ᵐ y ∂(volume : Measure (PassiveCell P)), passiveProduct a ha f y = a y*f y :=
  (passiveProduct_memLp a ha f).coeFn_toLp

private def passiveProductLinear {P : Finset (Fin 3)} (a : PassiveCell P → ℂ) (ha : Continuous a) :
    PassiveL2 P →ₗ[ℂ] PassiveL2 P where
  toFun := passiveProduct a ha
  map_add' f g := by
    apply Lp.ext
    filter_upwards [passiveProduct_ae a ha (f+g),passiveProduct_ae a ha f,passiveProduct_ae a ha g,
      Lp.coeFn_add f g,Lp.coeFn_add (passiveProduct a ha f) (passiveProduct a ha g)] with y hy hf hg hi ho
    simpa only [Pi.add_apply,hy,hf,hg,hi,mul_add] using ho.symm
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [passiveProduct_ae a ha (z • f),passiveProduct_ae a ha f,Lp.coeFn_smul z f,
      Lp.coeFn_smul z (passiveProduct a ha f)] with y hy hf hi ho
    change passiveProduct a ha (z • f) y = (z • passiveProduct a ha f : PassiveL2 P) y
    rw [hy,ho,hi,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul]
    ring

private def passiveProductCLM {P : Finset (Fin 3)} (a : PassiveCell P → ℂ) (ha : Continuous a) :
    PassiveL2 P →L[ℂ] PassiveL2 P :=
  (passiveProductLinear a ha).mkContinuous (passiveMultiplierBound ha).choose fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [passiveProduct_ae a ha f] with y hy
    change ‖passiveProduct a ha f y‖ ≤ _
    rw [hy,norm_mul]
    exact mul_le_mul_of_nonneg_right ((passiveMultiplierBound ha).choose_spec y) (norm_nonneg _)

private def passiveGradientExtend {P : Finset (Fin 3)} (u : PassiveSobolevVector P) (i : Fin 3) : PassiveL2 P :=
  if h : i ∈ P then u.grad ⟨i,h⟩ else 0

private theorem passiveSlice_entry_cont {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (i j : Fin 3) :
    Continuous (fun y : PassiveCell P => (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)) :=
  Complex.continuous_ofReal.comp ((hC i j).comp
    ((Homeomorph.piEquivPiSubtypeProd (· ∈ P) (fun _ : Fin 3 => UnitAddCircle)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)))

/-- Physical weak form on a passive slice, with the passive gradient
extended by zero in the active coordinates. -/
def passiveSobolevWeakForm {P : Finset (Fin 3)} (C : Field) (t : ActiveCell P)
    (v u : PassiveSobolevVector P) : ℂ :=
  ∫ y, pairing C ((passiveSliceChart P).symm (y,t))
    (fun i => passiveGradientExtend v i y) (fun i => passiveGradientExtend u i y)

private theorem passiveSobolevWeakForm_eq_inner_sum {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (v u : PassiveSobolevVector P) :
    passiveSobolevWeakForm C t v u = ∑ i, ∑ j, inner ℂ (passiveGradientExtend v i)
      (passiveProductCLM (fun y => (C ((passiveSliceChart P).symm (y,t)) i j : ℂ))
        (passiveSlice_entry_cont hC t i j) (passiveGradientExtend u j)) := by
  let a (i j : Fin 3) (y : PassiveCell P) := (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)
  let G i j := passiveProductCLM (a i j) (passiveSlice_entry_cont hC t i j) (passiveGradientExtend u j)
  have hG : ∀ᵐ y ∂(volume : Measure (PassiveCell P)), ∀ i j, G i j y = a i j y*passiveGradientExtend u j y :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      passiveProduct_ae (a i j) (passiveSlice_entry_cont hC t i j) (passiveGradientExtend u j)
  have hI (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (passiveGradientExtend v i) (G i j)
  calc
    _ = ∫ y, ∑ i, ∑ j, inner ℂ (passiveGradientExtend v i y) (G i j y) := by
      apply integral_congr_ae
      filter_upwards [hG] with y hy
      simp only [pairing,hy,a,RCLike.inner_apply,mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hI i j)]
      simp only [L2.inner_def,G,a]

private theorem passiveSobolev_pairing_integrable {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (v u : PassiveSobolevVector P) :
    Integrable (fun y => pairing C ((passiveSliceChart P).symm (y,t))
      (fun i => passiveGradientExtend v i y) (fun i => passiveGradientExtend u i y)) := by
  let a (i j : Fin 3) (y : PassiveCell P) := (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)
  let G i j := passiveProductCLM (a i j) (passiveSlice_entry_cont hC t i j) (passiveGradientExtend u j)
  have hG : ∀ᵐ y ∂(volume : Measure (PassiveCell P)), ∀ i j, G i j y = a i j y*passiveGradientExtend u j y :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      passiveProduct_ae (a i j) (passiveSlice_entry_cont hC t i j) (passiveGradientExtend u j)
  apply (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    L2.integrable_inner (𝕜 := ℂ) (passiveGradientExtend v i) (G i j)).congr
  filter_upwards [hG] with y hy
  simp only [pairing,hy,a,RCLike.inner_apply,mul_assoc]

theorem tendsto_passiveSobolevWeakForm_truncation {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (u : PassiveSobolevVector P) :
    Tendsto (fun S => passiveSobolevWeakForm C t (passiveSobolevTruncation u S) (passiveSobolevTruncation u S))
      atTop (𝓝 (passiveSobolevWeakForm C t u u)) := by
  have hg (i : Fin 3) : Tendsto (fun S => passiveGradientExtend (passiveSobolevTruncation u S) i) atTop
      (𝓝 (passiveGradientExtend u i)) := by
    by_cases hi : i ∈ P
    · simpa only [passiveGradientExtend,dite_eq_left hi] using tendsto_passiveSobolevTruncation_grad u ⟨i,hi⟩
    · simp only [passiveGradientExtend,dite_eq_right hi]
      exact tendsto_const_nhds
  simp_rw [passiveSobolevWeakForm_eq_inner_sum hC]
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  exact (hg i).inner (𝕜 := ℂ) ((passiveProductCLM _ (passiveSlice_entry_cont hC t i j)).continuous.tendsto _ |>.comp (hg j))

private theorem passiveTrialSobolev_energy {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (hzero : ∀ x i j, i ∉ P ∨ j ∉ P → C x i j = 0)
    (t : ActiveCell P) (s : PassiveSliceTrialData) :
    (passiveSobolevWeakForm C t (passiveTrialSobolev P s) (passiveTrialSobolev P s)).re =
      ∫ y, (pairing C ((passiveSliceChart P).symm (y,t)) (passiveTrialGradient P s y) (passiveTrialGradient P s y)).re := by
  unfold passiveSobolevWeakForm
  change RCLike.re (∫ y, pairing C ((passiveSliceChart P).symm (y,t))
    (fun i => passiveGradientExtend (passiveTrialSobolev P s) i y)
    (fun i => passiveGradientExtend (passiveTrialSobolev P s) i y)) = _
  rw [← integral_re (passiveSobolev_pairing_integrable hC t (passiveTrialSobolev P s) (passiveTrialSobolev P s))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (passiveTrialSobolev_ae_grad P s)] with y hy
  apply congrArg Complex.re
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ P
  · by_cases hj : j ∈ P
    · simp only [passiveGradientExtend,dite_eq_left hi,dite_eq_left hj,hy]
    · rw [hzero _ _ _ (Or.inr hj),Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [hzero _ _ _ (Or.inl hi),Complex.ofReal_zero,zero_mul,zero_mul]

/-- The set of all mean-zero passive Sobolev Rayleigh quotients. -/
def passiveSobolevRayleighSet (P : Finset (Fin 3)) (C : Field) (t : ActiveCell P) : Set ℝ :=
  {q | ∃ u : PassiveSobolevVector P, u.val ≠ 0 ∧ mFourierCoeff u.val 0 = 0 ∧
    (passiveSobolevWeakForm C t u u).re / ‖u.val‖^2 = q}

private theorem passiveRayleighQuotient_mem_sobolev {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (hzero : ∀ x i j, i ∉ P ∨ j ∉ P → C x i j = 0)
    (t : ActiveCell P) (s : PassiveRayleighTrial P) :
    passiveRayleighQuotient P C s t ∈ passiveSobolevRayleighSet P C t := by
  let u := passiveTrialSobolev P s.1
  have hmass : ‖u.val‖^2 = passiveTrialMass P s.1 := passiveTrialSobolev_mass P s.1
  have hv : u.val ≠ 0 := by
    intro h
    simpa only [h,norm_zero,zero_pow two_ne_zero,lt_irrefl,← hmass] using s.2.2
  refine ⟨u,hv,passiveTrialSobolev_zero_mean P s,?_⟩
  rw [hmass,passiveTrialSobolev_energy hC hzero t]
  rfl

private theorem passiveSobolev_variational_lower {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (hpos : ∀ x z, 0 ≤ (pairing C x z z).re)
    (hzero : ∀ x i j, i ∉ P ∨ j ∉ P → C x i j = 0) (t : ActiveCell P)
    (u : PassiveSobolevVector P) (hu : u.val ≠ 0) (hm : mFourierCoeff u.val 0 = 0) :
    passiveRayleighFloor P C t ≤ (passiveSobolevWeakForm C t u u).re / ‖u.val‖^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mpr
  have hl := ((tendsto_passiveSobolevTruncation_val u).norm.pow 2).const_mul (passiveRayleighFloor P C t)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_passiveSobolevWeakForm_truncation hC t u)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [passiveTruncationTrialData_eventually_pos_mass u hu] with S hS
  let s : PassiveRayleighTrial P := ⟨passiveTruncationTrialData u S,passiveTruncationTrialData_zero_mean u hm S,hS⟩
  have hB : BddBelow (range fun s : PassiveRayleighTrial P => passiveRayleighQuotient P C s t) := by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨v,hv⟩ := hx
    rw [← hv]
    exact div_nonneg (integral_nonneg fun _ => hpos _ _) v.2.2.le
  have hQ : passiveRayleighFloor P C t ≤ passiveRayleighQuotient P C s t := csInf_le hB (mem_range_self s)
  have hQ' := (le_div_iff₀ s.2.2).mp hQ
  change passiveRayleighFloor P C t * ‖(passiveSobolevTruncation u S).val‖^2 ≤
    (passiveSobolevWeakForm C t (passiveSobolevTruncation u S) (passiveSobolevTruncation u S)).re
  rw [passiveSobolevTruncation,passiveTrialSobolev_mass,passiveTrialSobolev_energy hC hzero t]
  exact hQ'

/-- The canonical finite-polynomial infimum is exactly the variational
threshold over all mean-zero passive Sobolev vectors. -/
theorem passiveRayleighFloor_eq_sInf_sobolev {P : Finset (Fin 3)} {C : Field}
    (hP : P.Nonempty) (hC : ∀ i j, Continuous fun x => C x i j)
    (hpos : ∀ x z, 0 ≤ (pairing C x z z).re)
    (hzero : ∀ x i j, i ∉ P ∨ j ∉ P → C x i j = 0) (t : ActiveCell P) :
    passiveRayleighFloor P C t = sInf (passiveSobolevRayleighSet P C t) := by
  have := passiveRayleighTrial_nonempty hP
  let v : PassiveRayleighTrial P := Classical.choice inferInstance
  have hm (s : PassiveRayleighTrial P) := passiveRayleighQuotient_mem_sobolev hC hzero t s
  have hbound : passiveRayleighFloor P C t ∈ lowerBounds (passiveSobolevRayleighSet P C t) := by
    rintro _ ⟨u,hu,hmu,rfl⟩
    exact passiveSobolev_variational_lower hC hpos hzero t u hu hmu
  apply le_antisymm
  · exact le_csInf ⟨_,hm v⟩ hbound
  · apply le_csInf (range_nonempty _)
    intro x hx
    obtain ⟨s,hs⟩ := hx
    rw [← hs]
    exact csInf_le ⟨_,hbound⟩ (hm s)

end PeriodicAcoustic
