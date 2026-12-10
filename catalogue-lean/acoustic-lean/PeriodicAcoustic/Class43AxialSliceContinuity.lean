import PeriodicAcoustic.Class43StationaryBottom
import Mathlib.Topology.ContinuousMap.Compact

/-! The stationary axial slice threshold is continuous in the transverse point. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local notation "P" => ({0} : Finset (Fin 3))

private theorem continuous_joinedSlice : Continuous ((passiveSliceChart P).symm :
    PassiveCell P × ActiveCell P → Cell) := by
  apply continuous_pi
  intro i
  change Continuous (fun z => (Equiv.piEquivPiSubtypeProd (· ∈ P)
    (fun _ : Fin 3 => UnitAddCircle)).symm z i)
  simp_rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with hi
  · exact (continuous_apply (⟨i, hi⟩ : {i : Fin 3 // i ∈ P})).comp continuous_fst
  · exact (continuous_apply (⟨i, hi⟩ : {i : Fin 3 // i ∉ P})).comp continuous_snd

private theorem axialTrialQuotient_eq (α : Cell → ℝ) (s : PassiveRayleighTrial P)
    (t : ActiveCell P) :
    passiveRayleighQuotient P (axialSliceField α) s t =
      (∫ y : PassiveCell P, α ((passiveSliceChart P).symm (y, t)) *
        ‖passiveTrialGradient P s.1 y 0‖^2) / passiveTrialMass P s.1 := by
  unfold passiveRayleighQuotient
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [pairing, axialSliceField, Fin.sum_univ_three]
  simp [inner_self_eq_norm_sq_to_K, Complex.mul_re, ← Complex.ofReal_pow]

private theorem axialTrialQuotients_bddBelow {α : Cell → ℝ} (hα₀ : ∀ x, 0 ≤ α x)
    (t : ActiveCell P) :
    BddBelow (range fun s : PassiveRayleighTrial P => passiveRayleighQuotient P (axialSliceField α) s t) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, rfl⟩
  change 0 ≤ passiveRayleighQuotient P (axialSliceField α) s t
  rw [axialTrialQuotient_eq]
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg (hα₀ _) (sq_nonneg _)) s.2.2.le

private theorem axialTrialIntegrand_continuous {α : Cell → ℝ} (hα : Continuous α)
    (s : PassiveRayleighTrial P) (t : ActiveCell P) :
    Continuous (fun y : PassiveCell P => α ((passiveSliceChart P).symm (y, t)) *
      ‖passiveTrialGradient P s.1 y 0‖^2) := by
  apply (hα.comp (continuous_joinedSlice.comp (continuous_id.prodMk continuous_const))).mul
  apply Continuous.pow _ 2
  apply Continuous.norm
  unfold passiveTrialGradient classicalFourierGradient classicalFourierPolynomial
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul ((map_continuous (mFourier n)).comp
    (continuous_joinedSlice.comp (continuous_id.prodMk continuous_const)))

/-- A pointwise relative comparison of the profiles transfers to the
lowest axial slice thresholds. -/
theorem axialSliceThreshold_le_mul_of_pointwise {α : Cell → ℝ} (hα : Continuous α)
    (hα₀ : ∀ x, 0 ≤ α x) {r : ℝ} (hr : 0 < r) (u v : ActiveCell P)
    (hrel : ∀ y, α ((passiveSliceChart P).symm (y, u)) ≤ r * α ((passiveSliceChart P).symm (y, v))) :
    axialSliceThreshold α u ≤ r * axialSliceThreshold α v := by
  have htrial (s : PassiveRayleighTrial P) : passiveRayleighQuotient P (axialSliceField α) s u ≤
      r * passiveRayleighQuotient P (axialSliceField α) s v := by
    rw [axialTrialQuotient_eq, axialTrialQuotient_eq, ← mul_div_assoc, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ s.2.2.le
    apply integral_mono
    · exact (axialTrialIntegrand_continuous hα s u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have h := ((axialTrialIntegrand_continuous hα s v).const_mul r).integrable_of_hasCompactSupport
        (μ := (volume : Measure (PassiveCell P)))
        (HasCompactSupport.of_compactSpace _)
      simpa only [mul_assoc] using h
    · intro y
      dsimp only
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrel y) (sq_nonneg _)
  by_contra! h
  have hv : axialSliceThreshold α v < axialSliceThreshold α u / r := (lt_div_iff₀ hr).mpr (by linarith only [h])
  have := passiveRayleighTrial_nonempty (show (P).Nonempty by simp)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (csInf_lt_iff (axialTrialQuotients_bddBelow hα₀ v)
    (range_nonempty _)).mp hv
  have hbound : axialSliceThreshold α u ≤ r * passiveRayleighQuotient P (axialSliceField α) s v :=
    (csInf_le (axialTrialQuotients_bddBelow hα₀ u) (mem_range_self s)).trans (htrial s)
  change passiveRayleighQuotient P (axialSliceField α) s v < axialSliceThreshold α u / r at hs
  exact not_lt_of_ge hbound (by simpa only [mul_comm] using (lt_div_iff₀ hr).mp hs)

/-- Uniform continuity of the axial profile on the compact cell controls
the variational thresholds uniformly, through relative form comparison. -/
theorem axialSliceThreshold_continuous {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x) : Continuous (axialSliceThreshold α) := by
  let F := ContinuousMap.curry (⟨fun z : ActiveCell P × PassiveCell P =>
    α ((passiveSliceChart P).symm (z.2, z.1)),
    hα.comp (continuous_joinedSlice.comp continuous_swap)⟩ : C(ActiveCell P × PassiveCell P, ℝ))
  have hα₀ x := ha.le.trans (hfloor x)
  have hrel (u v : ActiveCell P) :
      axialSliceThreshold α u ≤ (1 + dist (F u) (F v) / a) * axialSliceThreshold α v := by
    have hd : 0 ≤ dist (F u) (F v) / a := div_nonneg dist_nonneg ha.le
    apply axialSliceThreshold_le_mul_of_pointwise hα hα₀ (by positivity)
    intro y
    have hdist := ContinuousMap.dist_apply_le_dist (f := F u) (g := F v) y
    change dist (α ((passiveSliceChart P).symm (y, u))) (α ((passiveSliceChart P).symm (y, v))) ≤ _ at hdist
    rw [Real.dist_eq] at hdist
    have hh := (le_abs_self _).trans hdist
    have hb := mul_le_mul_of_nonneg_left (hfloor ((passiveSliceChart P).symm (y, v))) hd
    rw [div_mul_cancel₀ _ ha.ne'] at hb
    linarith only [hh, hb]
  have htrials := passiveRayleighTrial_nonempty (show (P).Nonempty by simp)
  let s : PassiveRayleighTrial P := Classical.choice htrials
  have hentry (i j : Fin 3) : Continuous fun x => axialSliceField α x i j := by
    unfold axialSliceField
    split_ifs
    · exact hα
    · exact continuous_const
  obtain ⟨B, hB⟩ := (isCompact_range (passiveRayleighQuotient_continuous P _ hentry s)).bddAbove
  have hbound (t : ActiveCell P) : axialSliceThreshold α t ≤ max B 0 :=
    (csInf_le (axialTrialQuotients_bddBelow hα₀ t) (mem_range_self s)).trans
      ((hB (mem_range_self t)).trans (le_max_left _ _))
  have hdist (u v : ActiveCell P) : dist (axialSliceThreshold α u) (axialSliceThreshold α v) ≤
      max B 0 / a * dist (F u) (F v) := by
    rw [Real.dist_eq, abs_le]
    have h₁ := hrel u v
    have h₂ := hrel v u
    rw [dist_comm (F v) (F u)] at h₂
    have hd : 0 ≤ dist (F u) (F v) / a := div_nonneg dist_nonneg ha.le
    have hm₁ := mul_le_mul_of_nonneg_left (hbound u) hd
    have hm₂ := mul_le_mul_of_nonneg_left (hbound v) hd
    have hs : (dist (F u) (F v) / a) * max B 0 = (max B 0 / a) * dist (F u) (F v) := by ring
    rw [hs] at hm₁ hm₂
    constructor <;> linarith only [h₁, h₂, hm₁, hm₂]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let M := max B 0 / a + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp F.continuous.continuousAt (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun u hu => (hdist u t).trans_lt ?_⟩
  calc
    _ ≤ M * dist (F u) (F t) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hM).mp (hnear hu)

end PeriodicAcoustic.Class43
