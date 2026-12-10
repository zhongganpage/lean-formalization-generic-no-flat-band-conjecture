import PeriodicAcoustic.RationalSchurPoint
import PeriodicAcoustic.GaussianGramCompleteness

/-! Turning physical Schur bounds for Gaussian-rational trials into exact
rational Gram witnesses. -/

noncomputable section

open Matrix UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

private theorem apply_bound_of_opNorm_le {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : U →L[ℂ] V) {c : ℝ} (h : ‖L‖ ≤ c) (v : U) : ‖L v‖ ≤ c * ‖v‖ :=
  (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))

private theorem opNorm_nonnegative {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : U →L[ℂ] V) : 0 ≤ ‖L‖ := L.opNorm_nonneg

private theorem exists_rat_increase_mul_lt {x y M : ℝ} (hy : 0 ≤ y) (h : x * y < M) :
    ∃ u : ℚ, x < (u : ℝ) ∧ (u : ℝ) * y < M := by
  have hy₁ : 0 < y + 1 := by linarith
  let d := (M - x*y) / (y + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr h) hy₁
  obtain ⟨u, hxu, hud⟩ := exists_rat_btwn (show x < x + d from lt_add_of_pos_right x hd)
  have hu : (u : ℝ) - x < (M - x*y) / (y+1) := by linarith only [hud]
  have hh := (lt_div_iff₀ hy₁).mp hu
  have hg : ((u : ℝ)-x)*y ≤ ((u : ℝ)-x)*(y+1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr hxu.le)
  refine ⟨u,hxu,?_⟩
  calc
    _ = x*y + ((u : ℝ)-x)*y := by ring
    _ ≤ x*y + ((u : ℝ)-x)*(y+1) := add_le_add le_rfl hg
    _ < _ := by linarith only [hh]

/-- Round both nonnegative residual bounds upwards and the effective
bound downwards, keeping a strict rational margin. -/
theorem exists_rational_product_margin {l r m : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hm : l*r < m) :
    ∃ L R G : ℚ, l < (L : ℝ) ∧ r < (R : ℝ) ∧ (G : ℝ) < m ∧ L*R < G := by
  obtain ⟨L, hlL, hLm⟩ := exists_rat_increase_mul_lt hr hm
  obtain ⟨R, hrR, hRm⟩ := exists_rat_increase_mul_lt (hl.trans hlL.le) (by rwa [mul_comm])
  obtain ⟨G, hRG, hGm⟩ := exists_rat_btwn hRm
  exact ⟨L, R, G, hlL, hrR, hGm, by exact_mod_cast (show (L : ℝ) * (R : ℝ) < (G : ℝ) by rwa [mul_comm])⟩

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)

set_option maxHeartbeats 1900000 in
/-- An operator bound for the physical right residual yields an exact upper
Gram witness for the reciprocal-weighted rational matrix. -/
theorem exists_rightResidualGram_of_opNorm_le
    (w : A.schurExteriorRows S F → ℚ) (hw : ∀ n, 0 < w n)
    (hW : ∀ n, W.weight n.1 = fourierEnergyUnit * (w n : ℝ)) (r : ℚ) (hr : 0 ≤ r)
    (hbound : ‖A.physicalRightResidual q e X hFS W‖ ≤ Real.sqrt fourierEnergyUnit * (r : ℝ)) :
    ∃ c : GaussianGramWitness S, c.bound = r ∧
      c.passesUpper (A.rightSchurResidual q e X (A.schurExteriorRows S F)) (fun _ => 1) (fun n => (w n)⁻¹) = true := by
  apply GaussianGramWitness.exists_passesUpper _ _ _ r hr (fun _ => zero_le_one)
    (fun n => (inv_pos.mpr (hw n)).le)
  intro x
  let v : EuclideanSpace ℂ S := WithLp.toLp 2 x
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have h := @apply_bound_of_opNorm_le (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne
    (A.physicalRightResidual q e X hFS W) _ hbound v
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr fourierEnergyUnit_pos)).mp
  calc
    _ = ‖A.physicalRightResidual q e X hFS W v‖ :=
      (A.physicalRightResidual_norm q e X hFS W w hw hW v).symm
    _ ≤ (Real.sqrt fourierEnergyUnit * (r : ℝ)) * ‖v‖ := h
    _ = _ := by rw [norm_euclidean_eq_complexWeightedNorm_one, mul_assoc]

set_option maxHeartbeats 1900000 in
/-- The same extraction for the left residual uses its Hilbert adjoint. -/
theorem exists_leftResidualGram_of_opNorm_le
    (w : A.schurExteriorRows S F → ℚ) (hw : ∀ n, 0 < w n)
    (hW : ∀ n, W.weight n.1 = fourierEnergyUnit * (w n : ℝ)) (r : ℚ) (hr : 0 ≤ r)
    (hbound : ‖A.physicalLeftResidual q e X hFS W‖ ≤ Real.sqrt fourierEnergyUnit * (r : ℝ)) :
    ∃ c : GaussianGramWitness S, c.bound = r ∧
      c.passesUpper (A.leftSchurResidual q e X (A.schurExteriorRows S F))ᴴ
        (fun _ => 1) (fun n => (w n)⁻¹) = true := by
  apply GaussianGramWitness.exists_passesUpper _ _ _ r hr (fun _ => zero_le_one)
    (fun n => (inv_pos.mpr (hw n)).le)
  intro x
  let v : EuclideanSpace ℂ S := WithLp.toLp 2 x
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have he : ‖A.physicalLeftAdjointResidual q e X hFS W‖ = ‖A.physicalLeftResidual q e X hFS W‖ :=
    LinearIsometryEquiv.norm_map _ _
  have h := @apply_bound_of_opNorm_le (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne
    (A.physicalLeftAdjointResidual q e X hFS W) _ (he.le.trans hbound) v
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr fourierEnergyUnit_pos)).mp
  calc
    _ = ‖A.physicalLeftAdjointResidual q e X hFS W v‖ :=
      (A.physicalLeftAdjointResidual_norm q e X hFS W w hw hW v).symm
    _ ≤ (Real.sqrt fourierEnergyUnit * (r : ℝ)) * ‖v‖ := h
    _ = _ := by rw [norm_euclidean_eq_complexWeightedNorm_one, mul_assoc]

/-- A physical lower bound on the trial Schur operator yields an exact
lower Gram witness in the low-mass coordinates. -/
theorem exists_effectiveGram_of_lower_bound (r : ℚ) (hr : 0 ≤ r)
    (hbound : ∀ v, (fourierEnergyUnit * (r : ℝ)) * ‖v‖ ≤ ‖A.physicalTrialEffective q e X hFS W v‖) :
    ∃ c : GaussianGramWitness S, c.bound = r ∧
      c.passesLower (A.trialSchurMatrix q e X) (fun _ => 1) (fun _ => 1) = true := by
  apply GaussianGramWitness.exists_passesLower _ _ _ r hr (fun _ => zero_le_one) (fun _ => zero_le_one)
  intro x
  let v : EuclideanSpace ℂ S := WithLp.toLp 2 x
  have h := hbound v
  change (fourierEnergyUnit * (r : ℝ)) * ‖v‖ ≤ ‖massWeightedTrialEffectiveOfRaw _ _ _ _ S W
    (X.rawRight hFS) (X.rawLeftAdjoint hFS) v‖ at h
  rw [A.physicalTrialSchur_norm q e X hFS W, norm_euclidean_eq_complexWeightedNorm_one, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ fourierEnergyUnit_pos).mp h

set_option maxHeartbeats 2300000 in
/-- A strictly passing Gaussian-rational trial for the sharp physical
chart produces the three exact Gram witnesses and the finite floor test. -/
theorem exists_schurPointWitness_of_massWeightedPasses (a upper h : ℚ) (ha : 0 < a) (he : e ≤ h)
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit *
      (rationalSharpExteriorWeight a upper h (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    (m : ℝ) (hpass : MassWeightedPasses A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
      (rationalPhysicalComplexPhase q) S W (weightedRightTrialOfRaw W S (X.rawRight hFS))
      (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m) :
    ∃ c : SchurPointWitness S, A.schurPointPasses q a upper h e X c = true := by
  let C := fourierEnergyUnit
  let s := Real.sqrt C
  have hs : 0 < s := Real.sqrt_pos.mpr fourierEnergyUnit_pos
  have hs₂ : s*s = C := by rw [← pow_two]; exact Real.sq_sqrt fourierEnergyUnit_pos.le
  let l := ‖A.physicalLeftResidual q e X hFS W‖
  let r := ‖A.physicalRightResidual q e X hFS W‖
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hl : 0 ≤ l := @opNorm_nonnegative (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _
    (A.physicalLeftResidual q e X hFS W)
  have hr : 0 ≤ r := @opNorm_nonnegative (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne
    (A.physicalRightResidual q e X hFS W)
  have hm : l*r < m := hpass.2
  have hstr : (l/s)*(r/s) < m/C := by
    rw [div_mul_div_comm, hs₂]
    exact div_lt_div_of_pos_right hm fourierEnergyUnit_pos
  obtain ⟨L, R, G, hL, hR, hG, hMargin⟩ :=
    exists_rational_product_margin (div_nonneg hl hs.le) (div_nonneg hr hs.le) hstr
  have hLp : 0 < (L : ℝ) := (div_nonneg hl hs.le).trans_lt hL
  have hRp : 0 < (R : ℝ) := (div_nonneg hr hs.le).trans_lt hR
  have hGp : (0 : ℚ) < G := (mul_pos (by exact_mod_cast hLp) (by exact_mod_cast hRp)).trans hMargin
  have hbL : l ≤ s*(L : ℝ) := by simpa [mul_comm s] using ((div_lt_iff₀ hs).mp hL).le
  have hbR : r ≤ s*(R : ℝ) := by simpa [mul_comm s] using ((div_lt_iff₀ hs).mp hR).le
  have hbG : C*(G : ℝ) ≤ m := by
    simpa [mul_comm C] using ((lt_div_iff₀ fourierEnergyUnit_pos).mp hG).le
  let w (n : Index) := rationalSharpExteriorWeight a upper h (fun j => (q j).re) (fun j => (q j).im) n
  have hw (n : Index) (hn : n ∉ S) : 0 < w n := by
    have hp := W.weight_pos n
    rw [hW n hn] at hp
    exact_mod_cast (pos_of_mul_pos_right hp fourierEnergyUnit_pos.le)
  obtain ⟨N, K, hfloor⟩ := exists_rationalExteriorFloorPasses a upper h _ _ S ha hw
  let w' (n : A.schurExteriorRows S F) := w n.1
  have hw' (n : A.schurExteriorRows S F) : 0 < w' n := hw n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : A.schurExteriorRows S F) : W.weight n.1 = fourierEnergyUnit * (w' n : ℝ) :=
    hW n.1 (Finset.mem_sdiff.mp n.2).2
  obtain ⟨cR, hcR, hcheckR⟩ := A.exists_rightResidualGram_of_opNorm_le q e X hFS W w' hw' hW'
    R (by exact_mod_cast hRp.le) hbR
  obtain ⟨cL, hcL, hcheckL⟩ := A.exists_leftResidualGram_of_opNorm_le q e X hFS W w' hw' hW'
    L (by exact_mod_cast hLp.le) hbL
  obtain ⟨cG, hcG, hcheckG⟩ := A.exists_effectiveGram_of_lower_bound q e X hFS W G hGp.le (fun v =>
    (mul_le_mul_of_nonneg_right hbG (norm_nonneg v)).trans (hpass.1 v))
  refine ⟨⟨N,K,cR,cL,cG⟩, ?_⟩
  simp only [schurPointPasses, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hfloor, ⟨he, by simpa only [hcL,hcR,hcG] using hMargin⟩, hcheckR, hcheckL, hcheckG⟩

end PeriodicAcoustic.RationalTrigTensor
