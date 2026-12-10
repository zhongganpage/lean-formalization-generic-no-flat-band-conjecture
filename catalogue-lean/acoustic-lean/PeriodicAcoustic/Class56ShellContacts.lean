import PeriodicAcoustic.Class56CutoffArithmetic
import PeriodicAcoustic.Class40HighEnergyShellAverage

/-! The five literal shifts have an avoiding normalized transverse
phase at every energy above the exact Class 56 cutoff. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class56

open Class37 Class39 Class40 Class43

/-- The five possible transverse displacements, up to reversal. -/
def contactShift (j : Fin 5) : TransverseIndex :=
  ![![1,0],![2,0],![1,1],![2,1],![0,1]] j

def contactShifts : Finset TransverseIndex := Finset.univ.image contactShift

private def identityTransverse : Matrix (Fin 2) (Fin 2) ℝ := 1

private theorem contactShifts_card_le : contactShifts.card ≤ 5 := by
  unfold contactShifts
  exact Finset.card_image_le.trans_eq (by simp)

private theorem contactShift_quadratic_bounds (q : TransverseIndex) (hq : q ∈ contactShifts) :
    1 ≤ transverseQuadratic identityTransverse (transverseLatticeShift 1 q) ∧
      transverseQuadratic identityTransverse (transverseLatticeShift 1 q) ≤ 16 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  fin_cases j <;> norm_num [identityTransverse,contactShift,transverseQuadratic,
    transverseLatticeShift,Fin.sum_univ_two,Matrix.one_apply]

private def onePairAreaBound (e : ℝ) : ℝ :=
  4*Real.sqrt 2*shellHalfWidth^2/Real.sqrt e

private theorem volume_contactPair_le {e : ℝ} (he : normalizedCutoff ≤ e)
    (q : TransverseIndex) (hq : q ∈ contactShifts) :
    volume (transverseShellPair identityTransverse e shellHalfWidth (transverseLatticeShift 1 q)) ≤
      ENNReal.ofReal (onePairAreaBound e) := by
  have he0 : 0 < e := (by norm_num [normalizedCutoff,shellHalfWidth] : 0 < normalizedCutoff).trans_le he
  have hL0 : 0 ≤ shellHalfWidth := by norm_num [shellHalfWidth]
  let Q := transverseQuadratic identityTransverse (transverseLatticeShift 1 q)
  let r := Real.sqrt Q
  have hQ := contactShift_quadratic_bounds q hq
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ.1
  have hr0 : 0 < r := Real.sqrt_pos.2 hQ0
  have hr1 : 1 ≤ r := by simpa only [r,Real.sqrt_one] using Real.sqrt_le_sqrt hQ.1
  have hr4 : r ≤ 4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg Q) (by norm_num : (0:ℝ) ≤ 4)).mp
    rw [show r^2 = Q from Real.sq_sqrt hQ0.le]
    norm_num
    exact hQ.2
  have hStrip : r/2+shellHalfWidth/r ≤ shellHalfWidth+2 := by
    have h₁ : r/2 ≤ 2 := by linarith only [hr4]
    have h₂ : shellHalfWidth/r ≤ shellHalfWidth := div_le_self hL0 hr1
    linarith only [h₁,h₂]
  have hSq := pow_le_pow_left₀ (show 0 ≤ r/2+shellHalfWidth/r by positivity) hStrip 2
  have hCut : 2*(shellHalfWidth+(r/2+shellHalfWidth/r)^2) ≤ e := by
    linarith only [hSq,contactGeometry_threshold he]
  have hSym : ∀ i j, identityTransverse i j = identityTransverse j i := by
    intro i j
    simp only [identityTransverse,Matrix.one_apply,eq_comm (a := i) (b := j)]
  have hM0 : 0 < identityTransverse 0 0 := by norm_num [identityTransverse]
  have hDet : identityTransverse.det = 1 := Matrix.det_one
  have hv := volume_transverseShellPair_le_high identityTransverse hSym hM0
    (by rw [hDet]; exact zero_lt_one) he0 hL0 (transverseLatticeShift 1 q) hQ0 hCut
  refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hDet,Real.sqrt_one,one_mul]
  change 4*shellHalfWidth^2/(r*Real.sqrt (e/2)) ≤ onePairAreaBound e
  calc
    _ ≤ 4*shellHalfWidth^2/Real.sqrt (e/2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg (e/2))
    _ = _ := by
      rw [onePairAreaBound,Real.sqrt_div he0.le,div_div_eq_mul_div]
      ring

private def contactWeight (q : TransverseIndex) : ℝ := if q ∈ contactShifts then 1 else 0

private theorem contactPairWeights_lintegral_lt_one {e : ℝ} (he : normalizedCutoff ≤ e) :
    (∫⁻ b in transversePhaseBox 1,
      shellCoefficientMass identityTransverse 1 e shellHalfWidth contactWeight b) < 1 := by
  classical
  let a := onePairAreaBound e
  let f (q : TransverseIndex) := ENNReal.ofReal (contactWeight q) *
    volume (transverseShellPair identityTransverse e shellHalfWidth (transverseLatticeShift 1 q))
  have hf : (∑' q, f q) = ∑ q ∈ contactShifts, f q := by
    apply tsum_eq_sum
    intro q hq
    simp [f,contactWeight,hq]
  have ha : (∑ q ∈ contactShifts, f q) ≤ 5*ENNReal.ofReal a := by
    calc
      _ ≤ ∑ _q ∈ contactShifts, ENNReal.ofReal a := by
        apply Finset.sum_le_sum
        intro q hq
        simpa only [f,contactWeight,hq,ite_true,ENNReal.ofReal_one,one_mul,a] using
          volume_contactPair_le he q hq
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast contactShifts_card_le) (by positivity)
  have hB : 5*ENNReal.ofReal a < 1 := by
    rw [show (5:ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    have h : 5*a = 20*Real.sqrt 2*shellHalfWidth^2/Real.sqrt e := by
      dsimp [a,onePairAreaBound]
      ring
    rw [h]
    exact fiveContactArea_bound_lt_one he
  have hi := lintegral_shellCoefficientMass_le_pairVolumes identityTransverse
    (by norm_num : (0:ℝ)<1) e shellHalfWidth contactWeight
  change _ ≤ ∑' q, f q at hi
  rw [hf] at hi
  exact (hi.trans ha).trans_lt hB

/-- At each stated normalized energy there is a phase with no shell
contact at any of the five displacements. -/
theorem exists_transversePhase_without_contacts {e : ℝ} (he : normalizedCutoff ≤ e) :
    ∃ β ∈ transversePhaseBox 1, ∀ q ∈ contactShifts, ∀ m : TransverseIndex,
      m ∈ freeTransverseShell identityTransverse 1 e shellHalfWidth β →
        m+q ∉ freeTransverseShell identityTransverse 1 e shellHalfWidth β := by
  classical
  have h := contactPairWeights_lintegral_lt_one he
  have hv : volume (transversePhaseBox (1:ℝ)) = 1 := by
    rw [transversePhaseBox_volume (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  have hi : (∫⁻ b in transversePhaseBox 1,
      shellCoefficientMass identityTransverse 1 e shellHalfWidth contactWeight b) <
        1*volume (transversePhaseBox 1) := by simpa only [hv,mul_one] using h
  obtain ⟨β,hβ,hmass⟩ := exists_phase_of_shellCoefficientMass_average_lt
    identityTransverse 1 e shellHalfWidth contactWeight 1 hi
  refine ⟨β,hβ,fun q hq m hm hm' => ?_⟩
  apply (not_le_of_gt hmass)
  have hb : β ∈ freeShellPairPhases identityTransverse 1 e shellHalfWidth q m := ⟨hm,hm'⟩
  change (1:ℝ≥0∞) ≤ ∑' q' : TransverseIndex, ∑' m' : TransverseIndex,
    (freeShellPairPhases identityTransverse 1 e shellHalfWidth q' m').indicator
      (fun _ => ENNReal.ofReal (contactWeight q')) β
  calc
    _ = (freeShellPairPhases identityTransverse 1 e shellHalfWidth q m).indicator
      (fun _ => ENNReal.ofReal (contactWeight q)) β := by
        simp [contactWeight,hq,Set.indicator_of_mem hb]
    _ ≤ ∑' m' : TransverseIndex,
        (freeShellPairPhases identityTransverse 1 e shellHalfWidth q m').indicator
          (fun _ => ENNReal.ofReal (contactWeight q)) β := ENNReal.le_tsum m
    _ ≤ _ := ENNReal.le_tsum q

end PeriodicAcoustic.Class56
