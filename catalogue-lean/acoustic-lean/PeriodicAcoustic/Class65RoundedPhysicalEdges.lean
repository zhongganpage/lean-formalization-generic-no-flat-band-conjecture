import PeriodicAcoustic.Class62RoundedPhysicalEdges
import PeriodicAcoustic.Class65PhysicalLaurent
import PeriodicAcoustic.Class65LowCrossingBound

/-! Rounded physical placements for both regimes. The low products use
the exact force bound on each endpoint. Outside the strip the individual
force terms give the cancellation-free comparison. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62 Class49.AnalyticStrip

def forceInputGrid (p : DetuningRegime) (i : DetuningRow) (k : ForceOffset) : ℕ :=
  p.forceMillion i.1 (forceInput i k).1 ((k.2.val : ℤ)-1)

theorem horizontalForceGridBound_eq_forceInput_sum (p : DetuningRegime) (f : CellL2) (i : DetuningRow) :
    p.horizontalForceGridBound f i.1 i.2 =
      ∑ k : ForceOffset, (p.forceInputGrid i k : ℝ)/1000000*horizontalRowNorm f (forceInput i k) := by
  rw [Fintype.sum_prod_type]
  rfl

theorem abs_horizontalOpposite_le_lowRounded (p : DetuningRegime) {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : n = 0 ∨ n = 1) (hr : r.natAbs ≤ p.strip) (hj : (r-1).natAbs ≤ p.strip) :
    let f := formGraphValue 0 u
    let i := (n,r)
    let j := (n-2,r-1)
    |(p.horizontalOppositePairing f n r).re| ≤
      ∑ a : ForceOffset, ∑ b : ForceOffset,
        ((p.lowPlacement r (p.forceInputGrid j b) (p.forceInputGrid i a) : ℝ)/100000000)*
          horizontalRowNorm f (forceInput j b)*horizontalRowNorm f (forceInput i a) := by
  dsimp only
  let f := formGraphValue 0 u
  let i := (n,r)
  let j := (n-2,r-1)
  let X (b : ForceOffset) := (p.forceInputGrid j b : ℝ)/1000000*horizontalRowNorm f (forceInput j b)
  let Y (a : ForceOffset) := (p.forceInputGrid i a : ℝ)/1000000*horizontalRowNorm f (forceInput i a)
  have he := p.abs_lowCrossing_pairing_le hβ u hu n r hr hj
  dsimp only at he
  rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re] at he
  have heOpp : |(p.horizontalOppositePairing f n r).re| ≤ (p.removedCrossing : ℝ)*
    (p.horizontalForceGridBound f j.1 j.2/(p.verticalGap (r-1) : ℝ))*
    (p.horizontalForceGridBound f i.1 i.2/(p.verticalGap r : ℝ)) := by
    unfold horizontalOppositePairing
    rw [oppositeShiftCoefficient, ite_eq_left hn]
    exact he
  rw [p.horizontalForceGridBound_eq_forceInput_sum f j, p.horizontalForceGridBound_eq_forceInput_sum f i] at heOpp
  apply heOpp.trans
  change (p.removedCrossing : ℝ)*((∑ b, X b)/(p.verticalGap (r-1) : ℝ))*
    ((∑ a, Y a)/(p.verticalGap r : ℝ)) ≤ _
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  calc
    _ = ((p.removedCrossing : ℝ)*((p.forceInputGrid j b : ℝ)/1000000)*
        ((p.forceInputGrid i a : ℝ)/1000000)/
        ((p.verticalGap r : ℝ)*(p.verticalGap (r-1) : ℝ)))*
        horizontalRowNorm f (forceInput j b)*horizontalRowNorm f (forceInput i a) := by
      dsimp only [X,Y]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (p.lowPlacement_dominates r (p.forceInputGrid j b) (p.forceInputGrid i a) hr hj)
      (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _)

theorem outsidePlacement_dominates (p : DetuningRegime) (r : ℤ) (b : ℕ) :
    (p.removedCrossing : ℝ)*((b : ℝ)/1000000)/|2*(r : ℝ)-1| ≤
      (p.outsidePlacement r b : ℝ)/100000000 := by
  have hd : 0 < (2*r-1).natAbs := Int.natAbs_pos.mpr (by omega)
  have hdR : 0 < ((2*r-1).natAbs : ℝ) := by exact_mod_cast hd
  have he : |2*(r : ℝ)-1| = ((2*r-1).natAbs : ℝ) := by
    simp
  rw [he]
  have hc : (p.removedCrossing : ℝ) = (p.removedCrossingTenThousand : ℝ)/10000 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) p.removedCrossing_exact
  rw [hc]
  have h := le_mul_roundUpQuotient (p.removedCrossingTenThousand*b)
    (100*(2*r-1).natAbs) (by positivity)
  have hR : (p.removedCrossingTenThousand : ℝ)*b ≤
      (100*((2*r-1).natAbs : ℝ))*(p.outsidePlacement r b : ℝ) := by exact_mod_cast h
  have hb : (p.removedCrossingTenThousand : ℝ)*b/(100*((2*r-1).natAbs : ℝ)) ≤ p.outsidePlacement r b :=
    (div_le_iff₀ (by positivity)).mpr (hR.trans_eq (mul_comm _ _))
  calc
    _ = ((p.removedCrossingTenThousand : ℝ)*b/(100*((2*r-1).natAbs : ℝ)))/100000000 := by
      field_simp [hdR.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hb (by norm_num)

theorem norm_crossingEntry (p : DetuningRegime) (r : ℤ) :
    ‖GaussianRat.toComplex (p.crossingEntry r)‖ =
      (p.removedCrossing : ℝ)/|2*(r : ℝ)-1| := by
  rw [p.crossingEntry_toComplex, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat,
    Rat.cast_one, abs_div, abs_of_nonneg p.removedCrossing_pos.le]

theorem abs_horizontalOpposite_le_outsideRounded (p : DetuningRegime) (e β : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : n = 0 ∨ n = 1) :
    let f := formGraphValue 0 u
    let i := (n,r)
    let j := (n-2,r-1)
    |(p.horizontalOppositePairing f n r).re| ≤
      (∑ b : ForceOffset, ((p.outsidePlacement r (p.forceInputGrid j b) : ℝ)/100000000)*
        horizontalRowNorm f (forceInput j b)*horizontalRowNorm f i)+
      (∑ a : ForceOffset, ((p.outsidePlacement r (p.forceInputGrid i a) : ℝ)/100000000)*
        horizontalRowNorm f j*horizontalRowNorm f (forceInput i a)) := by
  dsimp only
  let f := formGraphValue 0 u
  let i := (n,r)
  let j := (n-2,r-1)
  let V := horizontalFourierRow f n r
  let U := horizontalFourierRow f (n-2) (r-1)
  let F := p.horizontalForce f (n-2) (r-1)
  let G := p.horizontalForce f n r
  let x := GaussianRat.toComplex (p.crossingEntry r)
  have hPair := p.highCrossing_pairing_eq_kernelForce β e u hu n r
  dsimp only at hPair
  have hSym : (p.horizontalOppositePairing f n r).re =
      (inner ℂ ((Complex.I*((p.removedCrossing : ℝ) : ℂ)) • U) V).re := by
    unfold horizontalOppositePairing
    rw [oppositeShiftCoefficient, ite_eq_left hn, ← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]
  rw [hSym, hPair]
  have hAbs : |(inner ℂ (x • F) V-inner ℂ (x • U) G).re| ≤
      ‖x‖*(‖F‖*‖V‖+‖U‖*‖G‖) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (x • F) V
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (x • U) G
    rw [norm_smul] at h1 h2
    linarith only [h1,h2]
  apply hAbs.trans
  have hF := p.horizontalForce_norm_le_gridBound f j.1 j.2
  have hG := p.horizontalForce_norm_le_gridBound f i.1 i.2
  calc
    ‖x‖*(‖F‖*‖V‖+‖U‖*‖G‖) ≤
        ‖x‖*(p.horizontalForceGridBound f j.1 j.2*‖V‖+‖U‖*p.horizontalForceGridBound f i.1 i.2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hG (norm_nonneg _))) (norm_nonneg _)
    _ ≤ _ := by
      rw [p.horizontalForceGridBound_eq_forceInput_sum, p.horizontalForceGridBound_eq_forceInput_sum]
      simp only [x, norm_crossingEntry, mul_add, Finset.mul_sum, Finset.sum_mul]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro b _
        calc
          _ = ((p.removedCrossing : ℝ)*((p.forceInputGrid j b : ℝ)/1000000)/|2*(r : ℝ)-1|)*
              horizontalRowNorm f (forceInput j b)*horizontalRowNorm f i := by
            unfold horizontalRowNorm V
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.outsidePlacement_dominates r _)
            (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _)
      · apply Finset.sum_le_sum
        intro a _
        calc
          _ = ((p.removedCrossing : ℝ)*((p.forceInputGrid i a : ℝ)/1000000)/|2*(r : ℝ)-1|)*
              horizontalRowNorm f j*horizontalRowNorm f (forceInput i a) := by
            unfold horizontalRowNorm U
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.outsidePlacement_dominates r _)
            (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _)

end PeriodicAcoustic.Class65.DetuningRegime
