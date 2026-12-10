import PeriodicAcoustic.Class41ShiftedCircleSemiclassical
import PeriodicAcoustic.Class41MeshExtrema
import PeriodicAcoustic.Class41TrialCountBracketing
import PeriodicAcoustic.Class41PhysicalCutCircleUpper
import PeriodicAcoustic.Class41PhysicalCutCircleLower

/-! The low-energy center count on the actual shifted circle graph. -/

noncomputable section

open Set Module UnitAddTorus Function
open scoped ContDiff NNReal

namespace PeriodicAcoustic.Class41

private theorem scaledCircle_count_spacing {N κ : ℝ} (hN : 0 < N) (hκ : 0 < κ)
    {J : ℕ} (hJ : 0 < J) :
    (1/(J : ℝ))/(2*Real.pi*Real.sqrt (κ/N^2)) =
      (2*Real.pi*Real.sqrt κ)⁻¹ * N/(J : ℝ) := by
  rw [Real.sqrt_div hκ.le, Real.sqrt_sq hN.le]
  have hJr : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp [hJr, hN.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hκ).ne']

private theorem scaledCircle_bracketing_cutoffs {N E L C : ℝ} (hN : 1 ≤ N)
    (hL : 0 ≤ L) (hC : 0 ≤ C) :
    let lo := (E-L-C*N-1)/N^2
    let bot := (E-L-C*N)/N^2
    let hi := (E+L+C*N)/N^2
    lo < bot ∧ bot ≤ hi ∧ hi-lo ≤ (2*L+2*C+1)/N := by
  dsimp only
  have hp : 0 < N := zero_lt_one.trans_le hN
  have hp2 : 0 < N^2 := sq_pos_of_pos hp
  refine ⟨(div_lt_div_iff_of_pos_right hp2).mpr (by linarith),
    (div_le_div_iff_of_pos_right hp2).mpr (by linarith only [hL, mul_nonneg hC hp.le]), ?_⟩
  rw [← sub_div, show E+L+C*N-(E-L-C*N-1) = (2*L+1)+2*C*N by ring]
  apply (le_div_iff₀ hp).mpr
  calc
    _ = ((2*L+1)+2*C*N)/N := by field_simp
    _ ≤ 2*L+2*C+1 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ 2*L+1 by positivity)]

/-- A fixed semiclassical mesh gives a uniform window count for every
center momentum of size at most a fixed multiple of N. -/
theorem exists_uniform_shiftedCircle_center_count
    (κ : ℝ) (hκ : 0 < κ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hVs : ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {L C W : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ K ≥ (0 : ℝ), ∀ (N E q β : ℝ), 1 ≤ N → |q| ≤ W*N →
      let Q := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
      let lo := strictTrialCount Q shiftedCircleMass (E-L-C*N)
      let hi := closedTrialCount Q shiftedCircleMass (E+L+C*N)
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
  let elo := (E-L-C*N-1)/N^2
  let ebot := (E-L-C*N)/N^2
  let ehi := (E+L+C*N)/N^2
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
  obtain ⟨hMargin,hCut,hWidth⟩ := scaledCircle_bracketing_cutoffs (E := E) hN hL hC
  obtain ⟨vmin,vmax,hOrder,hOsc,hBounds⟩ :=
    exists_mesh_extrema_of_lipschitz (fun z : ℝ => P (z : UnitAddCircle)) (hM N q hN hq) hJ
  have hBound : BddAbove (trialDimensions lower) :=
    bddAbove_shiftedCircle_strictTrialDimensions hσ 0 ebot P 0 hP continuous_const
  have hCount := trialCount_sub_le_of_uniform_cutCircle_bracketing lower upper hBound
    (k := k) (lo := elo) (hi := ehi) hN hk hW' M.coe_nonneg (hMargin.le.trans hCut) hWidth
    vmin vmax hOrder hOsc
  have hStrict : strictTrialCount Q shiftedCircleMass (E-L-C*N) = trialCount lower :=
    (shiftedCircleTrialCount_div_scale (β := β) κ (q^2) (E-L-C*N) hN2 V B hV hB).1
  have hClosed : closedTrialCount Q shiftedCircleMass (E+L+C*N) = trialCount upper :=
    (shiftedCircleTrialCount_div_scale (β := β) κ (q^2) (E+L+C*N) hN2 V B hV hB).2
  change ((closedTrialCount Q shiftedCircleMass (E+L+C*N) -
    strictTrialCount Q shiftedCircleMass (E-L-C*N) : ℕ) : ℝ) ≤ _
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

end PeriodicAcoustic.Class41