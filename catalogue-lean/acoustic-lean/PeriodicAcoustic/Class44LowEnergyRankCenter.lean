import PeriodicAcoustic.Class41ShiftedCircleSemiclassical
import PeriodicAcoustic.Class41MeshExtrema
import PeriodicAcoustic.Class41TrialCountBracketing
import PeriodicAcoustic.Class41PhysicalCutCircleUpper
import PeriodicAcoustic.Class41PhysicalCutCircleLower

/-! A low-energy window in Class 44 can be as wide as `N^(4/3)`
at fixed center momentum. The same cut mesh still gives an `N^(2/3)`
rank bound for the window. -/

noncomputable section

open Set Module UnitAddTorus Function
open scoped ContDiff NNReal BigOperators

namespace PeriodicAcoustic.Class44

open Class41

private theorem one_le_third_rpow {N : ℝ} (hN : 1 ≤ N) : 1 ≤ N ^ (1/3 : ℝ) :=
  Real.one_le_rpow hN (by norm_num)

/-- After cutting into (J = \lceil N^{2/3}\rceil) equal pieces, the
comparison count difference and the two nodal dimension defects are
bounded by an explicit multiple of (N^{2/3}). The period is one,
the scale constant includes the fixed kinetic prefactor, and the
potential extrema are allowed to depend on all other parameters. -/
private theorem cutCircleModes_wide_mesh_count_le {N k W B lo hi : ℝ}
    (hN : 1 ≤ N) (hk : 0 ≤ k) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hE : lo ≤ hi) (hWidth : hi-lo ≤ W/N ^ (2/3 : ℝ))
    (vmin vmax : Fin (layeredCutCellCount N) → ℝ)
    (hOrder : ∀ i, vmin i ≤ vmax i)
    (hOsc : ∀ i, vmax i-vmin i ≤ B/(layeredCutCellCount N : ℝ)) :
    let J := layeredCutCellCount N
    let scale := k*N/(J:ℝ)
    (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
      (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ))+
        (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) := by
  dsimp only
  let J := layeredCutCellCount N
  let s := k*N/(J:ℝ)
  let q := N ^ (1/3 : ℝ)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hJpos : 0 < (J:ℝ) := by exact_mod_cast layeredCutCellCount_pos hN
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hk hNpos.le) hJpos.le
  have hq : 1 ≤ q := one_le_third_rpow hN
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hq₂ : q^2 = N ^ (2/3 : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  have hq₃ : q^3 = N := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hNpos.le,
      show (1/3 : ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]
  have hq₂one : 1 ≤ q^2 := by nlinarith only [mul_le_mul hq hq zero_le_one hqpos.le]
  have hJ₁ : q^2 ≤ (J:ℝ) := by
    rw [hq₂]
    exact Nat.le_ceil _
  have hJ₂ : (J:ℝ) ≤ 2*q^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N ^ (2/3 : ℝ) by positivity)
    change (J:ℝ) < N ^ (2/3 : ℝ)+1 at h
    rw [← hq₂] at h
    linarith only [h,hq₂one]
  have hD : hi-lo+B/(J:ℝ) ≤ (W+B)/q^2 := by
    rw [add_div]
    exact add_le_add (by simpa only [hq₂] using hWidth)
      (div_le_div_of_nonneg_left hB (sq_pos_of_pos hqpos) hJ₁)
  have hrad : Real.sqrt (hi-lo+B/(J:ℝ)) ≤ Real.sqrt (W+B)/q := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (add_nonneg (sub_nonneg.mpr hE) (div_nonneg hB hJpos.le)),
      div_pow,Real.sq_sqrt (add_nonneg hW hB)]
    exact hD
  have hsTotal : (∑ _i : Fin J, s) = k*N := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [s]
    field_simp [hJpos.ne']
  have hcount := cutCircleModes_sum_window_card_le (fun _ : Fin J => s) vmin vmax (fun _ => hs)
    hE hOrder hOsc
  rw [hsTotal,Fintype.card_fin] at hcount
  have hcost : 2*(k*N)*Real.sqrt (hi-lo+B/(J:ℝ)) ≤ 2*k*Real.sqrt (W+B)*q^2 := by
    calc
      _ ≤ 2*(k*N)*(Real.sqrt (W+B)/q) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = _ := by rw [← hq₃]; field_simp [hqpos.ne']
  rw [← hq₂]
  change (∑ i : Fin J, ((cutCircleModes s (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
    (∑ i : Fin J, ((cutCircleModes s (lo-vmax i)).card : ℝ))+
      (2*k*Real.sqrt (W+B)+8)*q^2
  linarith only [hcount,hcost,hJ₂]


private theorem trialCount_sub_le_of_wide_cutCircle_bracketing
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (lower upper : X → Prop) (hLowerBound : BddAbove (trialDimensions lower))
    {N k W B lo hi : ℝ}
    (hN : 1 ≤ N) (hk : 0 ≤ k) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hE : lo ≤ hi) (hWidth : hi-lo ≤ W/N ^ (2/3 : ℝ))
    (vmin vmax : Fin (layeredCutCellCount N) → ℝ)
    (hOrder : ∀ i, vmin i ≤ vmax i)
    (hOsc : ∀ i, vmax i-vmin i ≤ B/(layeredCutCellCount N : ℝ)) :
    let J := layeredCutCellCount N
    let scale := k*N/(J:ℝ)
    let A := CutCircleCoefficientSpace scale (fun i => lo-vmax i)
    let Z := CutCircleCoefficientSpace scale (fun i => hi-vmin i)
    (∀ T : Submodule ℂ X, FiniteDimensional ℂ T → (∀ x ∈ T, x ≠ 0 → upper x) →
      ∃ cut : Submodule ℂ T, finrank ℂ T ≤ finrank ℂ cut+J ∧
        ∃ observe : cut →ₗ[ℂ] Z, Function.Injective observe) →
    (∃ cut : Submodule ℂ A, finrank ℂ A ≤ finrank ℂ cut+J ∧
      ∃ observe : cut →ₗ[ℂ] X, Function.Injective observe ∧
        ∀ x, x ≠ 0 → lower (observe x)) →
    ((trialCount upper-trialCount lower : ℕ):ℝ) ≤ (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) := by
  dsimp only
  intro hObserveUpper hObserveLower
  let J := layeredCutCellCount N
  let scale := k*N/(J:ℝ)
  let A := CutCircleCoefficientSpace scale (fun i => lo-vmax i)
  let Z := CutCircleCoefficientSpace scale (fun i => hi-vmin i)
  have hUpper : trialCount upper ≤ finrank ℂ Z+J := by
    apply trialCount_le_of_forall_finrank_le
    intro T hT hTrial
    have : FiniteDimensional ℂ T := hT
    obtain ⟨cut,hCut,observe,hObserve⟩ := hObserveUpper T hT hTrial
    exact hCut.trans (Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective hObserve) J)
  have hLower : finrank ℂ A ≤ trialCount lower+J := by
    obtain ⟨cut,hCut,observe,hObserve,hTrial⟩ := hObserveLower
    have hRange : ∀ x ∈ observe.range, x ≠ 0 → lower x := by
      rintro x ⟨y,rfl⟩ hx
      exact hTrial y (fun hy => hx (by rw [hy,map_zero]))
    have hCount := finrank_le_trialCount lower hLowerBound observe.range hRange
    rw [← (LinearEquiv.ofInjective observe hObserve).finrank_eq] at hCount
    exact hCut.trans (Nat.add_le_add_right hCount J)
  have hA : finrank ℂ A = ∑ i, (cutCircleModes scale (lo-vmax i)).card :=
    cutCircleCoefficientSpace_finrank _ _
  have hZ : finrank ℂ Z = ∑ i, (cutCircleModes scale (hi-vmin i)).card :=
    cutCircleCoefficientSpace_finrank _ _
  have hupperR : (trialCount upper : ℝ) ≤
      (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+(J:ℝ) := by
    rw [hZ] at hUpper
    exact_mod_cast hUpper
  have hlowerR : (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ)) ≤
      (trialCount lower : ℝ)+(J:ℝ) := by
    rw [hA] at hLower
    exact_mod_cast hLower
  have hModeCount := cutCircleModes_wide_mesh_count_le hN hk hW hB hE hWidth vmin vmax hOrder hOsc
  dsimp only at hModeCount
  change (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
    (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ))+
      (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) at hModeCount
  by_cases hOrderCounts : trialCount lower ≤ trialCount upper
  · rw [Nat.cast_sub hOrderCounts]
    linarith only [hupperR,hlowerR,hModeCount]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hOrderCounts),Nat.cast_zero]
    positivity


private theorem scaledCircle_count_spacing {N κ : ℝ} (hN : 0 < N) (hκ : 0 < κ)
    {J : ℕ} (hJ : 0 < J) :
    (1/(J : ℝ))/(2*Real.pi*Real.sqrt (κ/N^2)) =
      (2*Real.pi*Real.sqrt κ)⁻¹ * N/(J : ℝ) := by
  rw [Real.sqrt_div hκ.le, Real.sqrt_sq hN.le]
  have hJr : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp [hJr, hN.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hκ).ne']

private theorem scaledCircle_bracketing_cutoffs_wide {N E L C : ℝ} (hN : 1 ≤ N)
    (hL : 0 ≤ L) (hC : 0 ≤ C) :
    let s := N ^ (2/3 : ℝ)
    let lo := (E-L-C*s^2-1)/N^2
    let bot := (E-L-C*s^2)/N^2
    let hi := (E+L+C*s^2)/N^2
    lo < bot ∧ bot ≤ hi ∧ hi-lo ≤ (2*L+2*C+1)/s := by
  let s := N ^ (2/3 : ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow hN (by norm_num)
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hs3 : s^3 = N^2 := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast _ 2]
    congr 1
    norm_num
  have hN2 := sq_pos_of_pos hN0
  refine ⟨(div_lt_div_iff_of_pos_right hN2).mpr (by linarith),
    (div_le_div_iff_of_pos_right hN2).mpr (by linarith only [hL, mul_nonneg hC (sq_nonneg s)]), ?_⟩
  change (E+L+C*s^2)/N^2-(E-L-C*s^2-1)/N^2 ≤ (2*L+2*C+1)/s
  rw [← sub_div, show E+L+C*s^2-(E-L-C*s^2-1) = (2*L+1)+2*C*s^2 by ring, ← hs3]
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hs1
  calc
    _ ≤ ((2*L+2*C+1)*s^2)/s^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 2*L+1 by positivity)]
    _ = _ := by field_simp [hs0.ne']

/-- A fixed semiclassical mesh gives a uniform window count for every
center momentum of size at most a fixed multiple of N. -/
theorem exists_uniform_shiftedCircle_wide_center_count
    (κ : ℝ) (hκ : 0 < κ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hVs : ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {L C W : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ K ≥ (0 : ℝ), ∀ (N E q β : ℝ), 1 ≤ N → |q| ≤ W*N →
      let Q := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
      let lo := strictTrialCount Q shiftedCircleMass (E-L-C*(N ^ (2/3 : ℝ))^2)
      let hi := closedTrialCount Q shiftedCircleMass (E+L+C*(N ^ (2/3 : ℝ))^2)
      ((hi-lo : ℕ) : ℝ) ≤ K*N^(2/3 : ℝ) := by
  have hVp : Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hBp : Periodic (fun z : ℝ => B (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  obtain ⟨M,hM⟩ := exists_uniform_lipschitz_scaledCirclePotential hVs hBs hVp hBp hW
  let k := (2*Real.pi*Real.sqrt κ)⁻¹
  let W' := 2*L+2*C+1
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hW' : 0 ≤ W' := by dsimp only [W']; positivity
  refine ⟨2*k*Real.sqrt (W'+M)+8, by positivity, ?_⟩
  intro N E q β hN hq
  let J := layeredCutCellCount N
  let P (z : UnitAddCircle) := (V z+q^2*B z)/N^2
  let hP : Continuous P := (hV.add (continuous_const.mul hB)).div_const _
  let σ := κ/N^2
  let elo := (E-L-C*(N ^ (2/3 : ℝ))^2-1)/N^2
  let ebot := (E-L-C*(N ^ (2/3 : ℝ))^2)/N^2
  let ehi := (E+L+C*(N ^ (2/3 : ℝ))^2)/N^2
  let Q := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  let Qs := shiftedCircleQuadratic (β := β) σ 0 P 0 hP continuous_const
  let lower (u : ShiftedCircleGraph β) := Qs u < ebot*shiftedCircleMass u
  let upper (u : ShiftedCircleGraph β) := Qs u ≤ ehi*shiftedCircleMass u
  have hNpos := zero_lt_one.trans_le hN
  have hN2 := sq_pos_of_pos hNpos
  have hσ : 0 < σ := div_pos hκ hN2
  have hJ : 0 < J := layeredCutCellCount_pos hN
  have hscale : (1/(J : ℝ))/(2*Real.pi*Real.sqrt σ) = k*N/(J:ℝ) :=
    scaledCircle_count_spacing hNpos hκ hJ
  obtain ⟨hMargin,hCut,hWidth⟩ := scaledCircle_bracketing_cutoffs_wide (E := E) hN hL hC
  obtain ⟨vmin,vmax,hOrder,hOsc,hBounds⟩ :=
    exists_mesh_extrema_of_lipschitz (fun z : ℝ => P (z : UnitAddCircle)) (hM N q hN hq) hJ
  have hBound : BddAbove (trialDimensions lower) :=
    bddAbove_shiftedCircle_strictTrialDimensions hσ 0 ebot P 0 hP continuous_const
  have hCount := trialCount_sub_le_of_wide_cutCircle_bracketing lower upper hBound
    (k := k) (lo := elo) (hi := ehi) hN hk hW' M.coe_nonneg (hMargin.le.trans hCut) hWidth
    vmin vmax hOrder hOsc
  have hStrict : strictTrialCount Q shiftedCircleMass (E-L-C*(N ^ (2/3 : ℝ))^2) = trialCount lower :=
    (shiftedCircleTrialCount_div_scale (β := β) κ (q^2) (E-L-C*(N ^ (2/3 : ℝ))^2) hN2 V B hV hB).1
  have hClosed : closedTrialCount Q shiftedCircleMass (E+L+C*(N ^ (2/3 : ℝ))^2) = trialCount upper :=
    (shiftedCircleTrialCount_div_scale (β := β) κ (q^2) (E+L+C*(N ^ (2/3 : ℝ))^2) hN2 V B hV hB).2
  change ((closedTrialCount Q shiftedCircleMass (E+L+C*(N ^ (2/3 : ℝ))^2) -
    strictTrialCount Q shiftedCircleMass (E-L-C*(N ^ (2/3 : ℝ))^2) : ℕ) : ℝ) ≤ _
  rw [hClosed,hStrict]
  refine hCount ?_ ?_
  · intro U hU hTrial
    let _ : FiniteDimensional ℂ U := hU
    have h := shiftedCircle_exists_upper_cut_observe (E := ehi) hσ P hP hJ vmin
      (fun i z hz => (hBounds i z hz).1) U hTrial
    rwa [hscale] at h
  · have h := shiftedCircle_exists_lower_cut_observe (β := β) (comparison := elo) (lo := ebot)
      hσ hMargin P hP hJ vmax (fun i z hz => (hBounds i z hz).2)
    dsimp only at h
    rwa [hscale] at h


end PeriodicAcoustic.Class44
