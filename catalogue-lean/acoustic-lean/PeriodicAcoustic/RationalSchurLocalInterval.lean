import PeriodicAcoustic.RationalSchurInterval
import PeriodicAcoustic.RationalSchurGramExtraction

/-! A strict rational point certificate extends to a closed interval with
positive rational half-width and exact rational Gram checks. -/

noncomputable section

open Set Filter Matrix UnitAddTorus ContinuousLinearMap
open scoped Matrix BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

attribute [local instance] circleHaarMeasureSpace

/-- The exact floor, endpoint and slope checks for a closed rational interval. -/
def SchurIntervalPasses (A : RationalTrigTensor) (q : Fin 3 → GaussianRat)
    (a upper lo hi : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S) : Prop :=
  let W (n : A.schurExteriorRows S F) :=
    (rationalSharpExteriorWeight a upper hi (fun j => (q j).re) (fun j => (q j).im) n.1)⁻¹
  lo ≤ hi ∧ rationalExteriorFloorPasses a upper hi (fun j => (q j).re) (fun j => (q j).im)
    S c.cubeRadius c.phaseBound = true ∧
  (c.leftLo.passesUpper (A.leftSchurResidual q lo X (A.schurExteriorRows S F))ᴴ (fun _ => 1) W = true ∧
   c.leftHi.passesUpper (A.leftSchurResidual q hi X (A.schurExteriorRows S F))ᴴ (fun _ => 1) W = true ∧
   c.rightLo.passesUpper (A.rightSchurResidual q lo X (A.schurExteriorRows S F)) (fun _ => 1) W = true ∧
   c.rightHi.passesUpper (A.rightSchurResidual q hi X (A.schurExteriorRows S F)) (fun _ => 1) W = true) ∧
  c.midpoint.passesLower (A.trialSchurMatrix q ((lo + hi) / 2) X) (fun _ => 1) (fun _ => 1) = true ∧
  c.slope.passesUpper (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1) = true ∧
  max c.leftLo.bound c.leftHi.bound * max c.rightLo.bound c.rightHi.bound <
    c.midpoint.bound - ((hi - lo) / 2) * c.slope.bound

theorem noFlatOn_of_schurIntervalPasses (A : RationalTrigTensor) (q : Fin 3 → GaussianRat)
    (a upper lo hi : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S)
    (hFS : Disjoint F S) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i ^ 2))
    (h : A.SchurIntervalPasses q a upper lo hi X c) :
    NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit * (lo : ℝ)) (fourierEnergyUnit * (hi : ℝ))) := by
  obtain ⟨horder, hfloor, hend, hmid, hslope, hmargin⟩ := h
  exact A.noFlatOn_of_schurIntervalWitness q a upper lo hi X c hFS horder hell hupper hfloor
    hend hmid hslope hmargin

private theorem exists_widened_margin (l r m : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hm : l * r < m) :
    ∃ ε : ℚ, 0 < ε ∧ (l + ε) * (r + ε) < m := by
  let d := l + r + 1
  have hd : 0 < d := by dsimp [d]; linarith
  let ε := min 1 ((m - l * r) / (2 * d))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hm) (mul_pos (by norm_num) hd))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hs : ε * d ≤ (m - l * r) / 2 := by
    calc
      _ ≤ ((m - l * r) / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
      _ = _ := by field_simp [hd.ne']
  have hsq := mul_le_mul_of_nonneg_left hε₁ hε.le
  refine ⟨ε, hε, ?_⟩
  dsimp [d] at hs
  nlinarith only [hs, hsq, hm]

private theorem continuous_affine_opNorm {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : ℝ → U →L[ℂ] V) (u : ℝ) (hf : ∀ e, f e = f 0 + (e : ℂ) • (f 1 - f 0)) :
    Continuous (fun t : ℝ => ‖f (u * t)‖) := by
  simp only [affine_energy_scale f hf u]
  exact (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).norm

private theorem exists_unit_upper_gram {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J GaussianRat) :
    ∃ c : GaussianGramWitness J, 0 ≤ c.bound ∧ c.passesUpper M (fun _ => 1) (fun _ => 1) = true := by
  let T := (Matrix.toEuclideanLin (GaussianRat.complexMatrix M)).toContinuousLinearMap
  obtain ⟨r, hr⟩ := exists_rat_gt ‖T‖
  have hr₀ : 0 ≤ r := by exact_mod_cast (norm_nonneg T).trans hr.le
  obtain ⟨c, hc, hp⟩ := GaussianGramWitness.exists_passesUpper M (fun _ => 1) (fun _ => 1) r hr₀
    (fun _ => zero_le_one) (fun _ => zero_le_one) (by
      intro x
      let v : EuclideanSpace ℂ J := WithLp.toLp 2 x
      have hv : v.ofLp = x := rfl
      have hTv : (T v).ofLp = GaussianRat.complexMatrix M *ᵥ x := rfl
      rw [← hv, ← hTv, ← norm_euclidean_eq_complexWeightedNorm_one, ← norm_euclidean_eq_complexWeightedNorm_one]
      exact (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hr.le (norm_nonneg v)))
  exact ⟨c, hc ▸ hr₀, hp⟩

private theorem exists_upper_gram_of_smaller_weights {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J GaussianRat) (v₀ v₁ : I → ℚ) (h₀ : ∀ i, 0 ≤ v₀ i)
    (h₁ : ∀ i, 0 ≤ v₁ i) (hle : ∀ i, v₁ i ≤ v₀ i) (c : GaussianGramWitness J)
    (h : c.passesUpper M (fun _ => 1) v₀ = true) :
    ∃ c' : GaussianGramWitness J, c'.bound = c.bound ∧ c'.passesUpper M (fun _ => 1) v₁ = true := by
  apply GaussianGramWitness.exists_passesUpper M _ _ c.bound (c.bound_nonneg_of_passesUpper _ _ _ h)
    (fun _ => zero_le_one) h₁
  intro x
  apply le_trans _ (c.upper_sound _ _ _ (fun _ => zero_le_one) h₀ h x)
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hle i) (sq_nonneg _)

set_option maxHeartbeats 2000000 in
private theorem exists_schurIntervalPasses_of_fixed_cap_bounds
    (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper h lo hi : ℚ) {S F : Finset Index}
    (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight) (ha : 0 < a)
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit *
      (rationalSharpExteriorWeight a upper h (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    (horder : lo ≤ hi) (hhi : hi ≤ h) (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hEnd : ∀ t : ℚ, (t = lo ∨ t = hi) →
      ‖A.physicalLeftResidual q t X hFS W‖ ≤ Real.sqrt fourierEnergyUnit * (l : ℝ) ∧
      ‖A.physicalRightResidual q t X hFS W‖ ≤ Real.sqrt fourierEnergyUnit * (r : ℝ))
    (cG cS : GaussianGramWitness S)
    (hG : cG.passesLower (A.trialSchurMatrix q ((lo + hi) / 2) X) (fun _ => 1) (fun _ => 1) = true)
    (hS : cS.passesUpper (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1) = true)
    (hm : l * r < cG.bound - ((hi - lo) / 2) * cS.bound) :
    ∃ c : SchurIntervalWitness S, A.SchurIntervalPasses q a upper lo hi X c := by
  let k j := (q j).re
  let b j := (q j).im
  let w (u : ℚ) (n : A.schurExteriorRows S F) := rationalSharpExteriorWeight a upper u k b n.1
  have hw (n : Index) (hn : n ∉ S) : 0 < rationalSharpExteriorWeight a upper h k b n := by
    have hp := W.weight_pos n
    rw [hW n hn] at hp
    exact_mod_cast (pos_of_mul_pos_right hp fourierEnergyUnit_pos.le)
  have hwle (n : Index) : rationalSharpExteriorWeight a upper h k b n ≤
      rationalSharpExteriorWeight a upper hi k b n := by unfold rationalSharpExteriorWeight; linarith only [hhi]
  have hw' (n : A.schurExteriorRows S F) : 0 < w h n := hw n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : A.schurExteriorRows S F) : W.weight n.1 = fourierEnergyUnit * (w h n : ℝ) :=
    hW n.1 (Finset.mem_sdiff.mp n.2).2
  have hwNew (n : A.schurExteriorRows S F) : 0 < w hi n := (hw' n).trans_le (hwle n.1)
  have hinv (n : A.schurExteriorRows S F) : (w hi n)⁻¹ ≤ (w h n)⁻¹ := inv_anti₀ (hw' n) (hwle n.1)
  obtain ⟨N, K, hfloor⟩ := exists_rationalExteriorFloorPasses a upper hi k b S ha
    (fun n hn => (hw n hn).trans_le (hwle n))
  have hEnd' (t : ℚ) (ht : t = lo ∨ t = hi) :
      (∃ cL : GaussianGramWitness S, cL.bound = l ∧
        cL.passesUpper (A.leftSchurResidual q t X (A.schurExteriorRows S F))ᴴ (fun _ => 1) (fun n => (w hi n)⁻¹) = true) ∧
      (∃ cR : GaussianGramWitness S, cR.bound = r ∧
        cR.passesUpper (A.rightSchurResidual q t X (A.schurExteriorRows S F)) (fun _ => 1) (fun n => (w hi n)⁻¹) = true) := by
    obtain ⟨hLn, hRn⟩ := hEnd t ht
    obtain ⟨cL, hcL, hL⟩ := A.exists_leftResidualGram_of_opNorm_le q t X hFS W (w h) hw' hW' l hl hLn
    obtain ⟨cR, hcR, hR⟩ := A.exists_rightResidualGram_of_opNorm_le q t X hFS W (w h) hw' hW' r hr hRn
    have hna n := inv_nonneg.mpr (hw' n).le
    have hnb n := inv_nonneg.mpr (hwNew n).le
    obtain ⟨cL', hcL', hL'⟩ := exists_upper_gram_of_smaller_weights _ _ _ hna hnb hinv cL hL
    obtain ⟨cR', hcR', hR'⟩ := exists_upper_gram_of_smaller_weights _ _ _ hna hnb hinv cR hR
    exact ⟨⟨cL', hcL'.trans hcL, hL'⟩, ⟨cR', hcR'.trans hcR, hR'⟩⟩
  obtain ⟨⟨cL₀, hL₀b, hL₀p⟩, ⟨cR₀, hR₀b, hR₀p⟩⟩ := hEnd' lo (Or.inl rfl)
  obtain ⟨⟨cL₁, hL₁b, hL₁p⟩, ⟨cR₁, hR₁b, hR₁p⟩⟩ := hEnd' hi (Or.inr rfl)
  refine ⟨⟨N, K, cL₀, cL₁, cR₀, cR₁, cG, cS⟩,
    horder, hfloor, ⟨hL₀p, hL₁p, hR₀p, hR₁p⟩, hG, hS, ?_⟩
  simpa only [hL₀b, hL₁b, hR₀b, hR₁b, max_self] using hm

set_option maxHeartbeats 4200000 in
/-- A passing point below its exterior cap extends to an exact certificate
on a nondegenerate interval centered at the point with unchanged trials and phase. -/
theorem exists_centered_schurIntervalPasses_of_schurPointPasses
    (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper h e : ℚ) {S F : Finset Index}
    (X : SchurTrial S F) (p : SchurPointWitness S) (hFS : Disjoint F S) (heh : e < h)
    (hpass : A.schurPointPasses q a upper h e X p = true) :
    ∃ ρ : ℚ, 0 < ρ ∧ e + ρ < h ∧ ∃ c : SchurIntervalWitness S,
      A.SchurIntervalPasses q a upper (e - ρ) (e + ρ) X c := by
  let k j := (q j).re
  let b j := (q j).im
  let w (u : ℚ) (n : A.schurExteriorRows S F) := rationalSharpExteriorWeight a upper u k b n.1
  let kr := physicalPhase (fun j => (k j : ℝ))
  let bi := physicalPhase (fun j => (b j : ℝ))
  let B := (upper : ℝ) * ∑ j, (bi j) ^ 2
  let C := fourierEnergyUnit
  have hC : 0 < C := fourierEnergyUnit_pos
  have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  simp only [schurPointPasses, Bool.and_eq_true, decide_eq_true_eq] at hpass
  obtain ⟨hfloor, ⟨_, hm⟩, hR₀, hL₀, hmid⟩ := hpass
  obtain ⟨ha, hw⟩ := rationalExteriorFloorPasses_sound a upper h k b S p.cubeRadius p.phaseBound hfloor
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hscale (n : Index) := rationalSharpExteriorWeight_eq_physical a upper h k b n
  obtain ⟨W, hW⟩ := exists_comparable_sharpExteriorWeight ha' kr B (C * (h : ℝ)) S (by
    intro n hn
    rw [hscale]
    exact mul_pos hC (by exact_mod_cast hw n hn))
  have hw' (n : A.schurExteriorRows S F) : 0 < w h n := hw n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : A.schurExteriorRows S F) : W.weight n.1 = C * (w h n : ℝ) :=
    (hW n.1 (Finset.mem_sdiff.mp n.2).2).trans (hscale _)
  have hnL := p.left.bound_nonneg_of_passesUpper _ _ _ hL₀
  have hnR := p.right.bound_nonneg_of_passesUpper _ _ _ hR₀
  obtain ⟨ε, hε, hm'⟩ := exists_widened_margin p.left.bound p.right.bound p.effective.bound hnL hnR hm
  let l := p.left.bound + ε
  let r := p.right.bound + ε
  have hl : 0 ≤ l := add_nonneg hnL hε.le
  have hr : 0 ≤ r := add_nonneg hnR hε.le
  let z := rationalPhysicalComplexPhase q
  let pR E := massWeightedRightResidualOfRaw A.toTrig.field A.toTrig.boundedField E z S W (X.rawRight hFS)
  let pL E := massWeightedLeftResidualOfRaw A.toTrig.field A.toTrig.boundedField E z S W (X.rawLeftAdjoint hFS)
  let pLa E := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (pL E)
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hLc := @continuous_affine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pLa C
    (massWeightedLeftResidualOfRaw_adjoint_affine A.toTrig.field A.toTrig.boundedField z S W (X.rawLeftAdjoint hFS))
  have hRc := @continuous_affine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pR C
    (massWeightedRightResidualOfRaw_affine A.toTrig.field A.toTrig.boundedField z S W (X.rawRight hFS))
  have hLa E : ‖pLa E‖ = ‖pL E‖ := LinearIsometryEquiv.norm_map _ _
  have hlCenter : ‖pLa (C * (e : ℝ))‖ < Real.sqrt C * (l : ℝ) := calc
    _ = ‖pL (C * (e : ℝ))‖ := hLa _
    _ ≤ Real.sqrt C * (p.left.bound : ℝ) := A.physicalLeftResidual_opNorm_le q e X hFS W (w h) hw' hW' p.left hL₀
    _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast lt_add_of_pos_right p.left.bound hε) hsqrt
  have hrCenter : ‖pR (C * (e : ℝ))‖ < Real.sqrt C * (r : ℝ) := calc
    _ ≤ Real.sqrt C * (p.right.bound : ℝ) := A.physicalRightResidual_opNorm_le q e X hFS W (w h) hw' hW' p.right hR₀
    _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast lt_add_of_pos_right p.right.bound hε) hsqrt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ((isOpen_lt hLc continuous_const).mem_nhds hlCenter)
    ((isOpen_lt hRc continuous_const).mem_nhds hrCenter))
  obtain ⟨cS, hcS, hS⟩ := exists_unit_upper_gram (A.trialSchurSlope q X)
  let limit : ℝ := min δ (min ((h : ℝ) - (e : ℝ))
    (((p.effective.bound : ℝ) - (l : ℝ) * (r : ℝ)) / ((cS.bound : ℝ) + 1)))
  have hgap : (l : ℝ) * (r : ℝ) < (p.effective.bound : ℝ) := by exact_mod_cast hm'
  have hden : (0 : ℝ) < (cS.bound : ℝ) + 1 := by
    have hh : (0 : ℝ) ≤ cS.bound := by exact_mod_cast hcS
    linarith
  have hlimit : 0 < limit := lt_min hδ (lt_min (sub_pos.mpr (by exact_mod_cast heh)) (div_pos (sub_pos.mpr hgap) hden))
  obtain ⟨ρ, hρ₀, hρlim⟩ := exists_rat_btwn hlimit
  have hρ : 0 < ρ := by exact_mod_cast hρ₀
  have hhi : e + ρ < h := by
    have hh := hρlim.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    change (ρ : ℝ) < (h : ℝ) - (e : ℝ) at hh
    exact_mod_cast (show (e : ℝ) + (ρ : ℝ) < h by linarith only [hh])
  have hρδ := hρlim.trans_le (min_le_left _ _)
  have hρmargin : l * r < p.effective.bound - ρ * cS.bound := by
    have hh := hρlim.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    change (ρ : ℝ) < ((p.effective.bound : ℝ) - (l : ℝ) * (r : ℝ)) / ((cS.bound : ℝ) + 1) at hh
    have hmul := (lt_div_iff₀ hden).mp hh
    exact_mod_cast (show (l : ℝ) * (r : ℝ) < (p.effective.bound : ℝ) - (ρ : ℝ) * (cS.bound : ℝ) by
      linarith only [mul_add (ρ : ℝ) (cS.bound : ℝ) 1, hmul, hρ₀])
  have hloBall : ((e - ρ : ℚ) : ℝ) ∈ Metric.ball (e : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, Rat.cast_sub, show (e : ℝ) - (ρ : ℝ) - (e : ℝ) = -(ρ : ℝ) by ring,
      abs_neg, abs_of_pos hρ₀]
    exact hρδ
  have hhiBall : ((e + ρ : ℚ) : ℝ) ∈ Metric.ball (e : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, Rat.cast_add, add_sub_cancel_left, abs_of_pos hρ₀]
    exact hρδ
  refine ⟨ρ, hρ, hhi, exists_schurIntervalPasses_of_fixed_cap_bounds A q a upper h (e - ρ) (e + ρ)
    X hFS W ha (fun n hn => (hW n hn).trans (hscale n)) (by linarith only [hρ]) hhi.le
    l r hl hr ?_ p.effective cS ?_ hS ?_⟩
  · intro t ht
    have hball' : (t : ℝ) ∈ Metric.ball (e : ℝ) δ := by rcases ht with rfl | rfl; exacts [hloBall, hhiBall]
    obtain ⟨hLn, hRn⟩ := hball hball'
    exact ⟨(hLa (C * (t : ℝ))).symm.le.trans hLn.le, hRn.le⟩
  · rw [show (e - ρ + (e + ρ)) / 2 = e by ring]
    exact hmid
  · rw [show ((e + ρ) - (e - ρ)) / 2 = ρ by ring]
    exact hρmargin

private theorem affine_residual_nonneg {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : U →L[ℂ] V) : 0 ≤ ‖f‖ := f.opNorm_nonneg

set_option maxHeartbeats 4200000 in
/-- Strict mass-weighted passage at a real normalized energy gives exact
rational endpoints bracketing that energy, with the same rational phase and trials. -/
theorem exists_bracketed_schurIntervalPasses_of_massWeightedPasses
    (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper h : ℚ) (e₀ : ℝ)
    {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (ha : 0 < a) (heh : e₀ < (h : ℝ))
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit *
      (rationalSharpExteriorWeight a upper h (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    (m : ℝ) (hpass : MassWeightedPasses A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * e₀)
      (rationalPhysicalComplexPhase q) S W (weightedRightTrialOfRaw W S (X.rawRight hFS))
      (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m) :
    ∃ lo hi : ℚ, (lo : ℝ) < e₀ ∧ e₀ < (hi : ℝ) ∧ hi < h ∧ ∃ c : SchurIntervalWitness S,
      A.SchurIntervalPasses q a upper lo hi X c := by
  let C := fourierEnergyUnit
  let s := Real.sqrt C
  have hC : 0 < C := fourierEnergyUnit_pos
  have hs : 0 < s := Real.sqrt_pos.mpr hC
  have hs₂ : s * s = C := by rw [← pow_two]; exact Real.sq_sqrt hC.le
  let z := rationalPhysicalComplexPhase q
  let pR E := massWeightedRightResidualOfRaw A.toTrig.field A.toTrig.boundedField E z S W (X.rawRight hFS)
  let pL E := massWeightedLeftResidualOfRaw A.toTrig.field A.toTrig.boundedField E z S W (X.rawLeftAdjoint hFS)
  let pLa E := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (pL E)
  let pG E := massWeightedTrialEffectiveOfRaw A.toTrig.field A.toTrig.boundedField E z S W
    (X.rawRight hFS) (X.rawLeftAdjoint hFS)
  let Γ (t : ℝ) := pG (C * t)
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hLa E : ‖pLa E‖ = ‖pL E‖ := LinearIsometryEquiv.norm_map _ _
  have hLn := @affine_residual_nonneg (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _ (pL (C * e₀))
  have hRn := @affine_residual_nonneg (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne (pR (C * e₀))
  have hstr : (‖pL (C * e₀)‖ / s) * (‖pR (C * e₀)‖ / s) < m / C := by
    rw [div_mul_div_comm, hs₂]
    exact div_lt_div_of_pos_right hpass.2 hC
  obtain ⟨L, R, G, hL, hR, hG, hmargin⟩ := exists_rational_product_margin
    (div_nonneg hLn hs.le) (div_nonneg hRn hs.le) hstr
  have hLp : (0 : ℝ) < L := (div_nonneg hLn hs.le).trans_lt hL
  have hRp : (0 : ℝ) < R := (div_nonneg hRn hs.le).trans_lt hR
  have hGp : 0 < G := (mul_pos (by exact_mod_cast hLp) (by exact_mod_cast hRp)).trans hmargin
  have hlCenter : ‖pLa (C * e₀)‖ < s * (L : ℝ) := by
    rw [hLa, mul_comm s]
    exact (div_lt_iff₀ hs).mp hL
  have hrCenter : ‖pR (C * e₀)‖ < s * (R : ℝ) := by
    rw [mul_comm s]
    exact (div_lt_iff₀ hs).mp hR
  have hΓGap : 0 < m - C * (G : ℝ) := by
    rw [sub_pos, mul_comm C]
    exact (lt_div_iff₀ hC).mp hG
  have hLc := @continuous_affine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pLa C
    (massWeightedLeftResidualOfRaw_adjoint_affine A.toTrig.field A.toTrig.boundedField z S W (X.rawLeftAdjoint hFS))
  have hRc := @continuous_affine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pR C
    (massWeightedRightResidualOfRaw_affine A.toTrig.field A.toTrig.boundedField z S W (X.rawRight hFS))
  have hΓc : Continuous Γ := by
    have hf := affine_energy_scale pG (massWeightedTrialEffectiveOfRaw_affine A.toTrig.field A.toTrig.boundedField z S W
      (X.rawRight hFS) (X.rawLeftAdjoint hFS)) C
    unfold Γ
    simp only [hf]
    exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hΓc' : Continuous (fun t => ‖Γ t - Γ e₀‖) := (hΓc.sub continuous_const).norm
  have hΓCenter : ‖Γ e₀ - Γ e₀‖ < m - C * (G : ℝ) := by simpa using hΓGap
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem
    ((isOpen_lt hLc continuous_const).mem_nhds hlCenter) (inter_mem
      ((isOpen_lt hRc continuous_const).mem_nhds hrCenter) ((isOpen_lt hΓc' continuous_const).mem_nhds hΓCenter)))
  obtain ⟨cS, hcS, hS⟩ := exists_unit_upper_gram (A.trialSchurSlope q X)
  have hgap : (L : ℝ) * (R : ℝ) < (G : ℝ) := by exact_mod_cast hmargin
  have hS₀ : (0 : ℝ) ≤ cS.bound := by exact_mod_cast hcS
  have hden : 0 < (cS.bound : ℝ) + 1 := by linarith
  let marginRadius := ((G : ℝ) - (L : ℝ) * (R : ℝ)) / ((cS.bound : ℝ) + 1)
  let d := min δ (min ((h : ℝ) - e₀) marginRadius)
  have hd : 0 < d := lt_min hδ (lt_min (sub_pos.mpr heh) (div_pos (sub_pos.mpr hgap) hden))
  obtain ⟨lo, hlo, hlo₀⟩ := exists_rat_btwn (sub_lt_self e₀ hd)
  obtain ⟨hi, hhi₀, hhi⟩ := exists_rat_btwn (lt_add_of_pos_right e₀ hd)
  have hhiCap : hi < h := by
    have hh : d ≤ (h : ℝ) - e₀ := (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast (show (hi : ℝ) < (h : ℝ) by linarith only [hh, hhi])
  have horder : lo ≤ hi := by exact_mod_cast (hlo₀.trans hhi₀).le
  have hwidth : ((hi : ℝ) - (lo : ℝ)) / 2 < d := by linarith only [hlo, hhi]
  have hreserve : (L : ℝ) * (R : ℝ) < (G : ℝ) - (((hi : ℝ) - (lo : ℝ)) / 2) * (cS.bound : ℝ) := by
    have hdMargin : d ≤ marginRadius := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (lt_div_iff₀ hden).mp (hwidth.trans_le hdMargin)
    have hp : 0 ≤ ((hi : ℝ) - (lo : ℝ)) / 2 := by linarith only [hlo₀, hhi₀]
    linarith only [hh, hp, mul_add (((hi : ℝ) - (lo : ℝ)) / 2) (cS.bound : ℝ) 1]
  have hinBall (t : ℝ) (ht₁ : e₀ - d < t) (ht₂ : t < e₀ + d) : t ∈ Metric.ball e₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_lt.mpr ⟨by linarith only [ht₁], by linarith only [ht₂]⟩).trans_le (min_le_left _ _)
  have hEnd (t : ℚ) (ht : t = lo ∨ t = hi) :
      ‖A.physicalLeftResidual q t X hFS W‖ ≤ s * (L : ℝ) ∧
      ‖A.physicalRightResidual q t X hFS W‖ ≤ s * (R : ℝ) := by
    have htB : (t : ℝ) ∈ Metric.ball e₀ δ := by
      rcases ht with rfl | rfl
      · exact hinBall _ hlo (hlo₀.trans (lt_add_of_pos_right e₀ hd))
      · exact hinBall _ ((sub_lt_self e₀ hd).trans hhi₀) hhi
    obtain ⟨hLt, hRt, _⟩ := hball htB
    exact ⟨(hLa (C * (t : ℝ))).symm.le.trans hLt.le, hRt.le⟩
  let mid : ℚ := (lo + hi) / 2
  have hmidB : (mid : ℝ) ∈ Metric.ball e₀ δ := by
    apply hinBall <;> push_cast [mid] <;> linarith only [hlo, hlo₀, hhi₀, hhi]
  obtain ⟨_, _, hΓmid⟩ := hball hmidB
  have hLow v : (C * (G : ℝ)) * ‖v‖ ≤ ‖A.physicalTrialEffective q mid X hFS W v‖ := by
    have hh := lower_bound_of_operator_error (Γ e₀) (Γ (mid : ℝ)) hpass.1 hΓmid.le v
    simpa only [sub_sub_cancel] using hh
  obtain ⟨cG, hcG, hcheckG⟩ := A.exists_effectiveGram_of_lower_bound q mid X hFS W G hGp.le hLow
  refine ⟨lo, hi, hlo₀, hhi₀, hhiCap, exists_schurIntervalPasses_of_fixed_cap_bounds A q a upper h lo hi
    X hFS W ha hW horder hhiCap.le L R (by exact_mod_cast hLp.le) (by exact_mod_cast hRp.le)
    hEnd cG cS hcheckG hS ?_⟩
  rw [hcG]
  exact_mod_cast hreserve

end PeriodicAcoustic.RationalTrigTensor
