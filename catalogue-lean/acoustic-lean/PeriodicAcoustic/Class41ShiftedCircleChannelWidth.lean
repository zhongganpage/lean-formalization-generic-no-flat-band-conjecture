import PeriodicAcoustic.Class41ShiftedCircleTrialCount
import PeriodicAcoustic.Class41VariationalChannelWidth

/-! Combining the Fourier-graph trial counts with the rank-index width
estimate for an actual affine circle pencil. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class41

/-- Channel momenta supporting a weak circle state somewhere in the
closed spectral window. -/
def shiftedCircleWindowSet (β κ E L : ℝ) (J : Set ℝ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) : Set ℝ :=
  {q ∈ J | ∃ e ∈ Icc (E-L) (E+L), ShiftedCirclePresent β κ (q^2) V B hV hB e}

/-- A count in one wider window at the center controls the widths over
the entire dangerous interval. -/
theorem volume_shiftedCircleTrialGapSet_le {β κ E L d q₀ R bmin bmax : ℝ}
    (J : Set ℝ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hd : 0 < d) (hbmin : 0 < bmin)
    (hNumMin : ∀ z, bmin ≤ B z) (hNumMax : ∀ z, B z ≤ bmax)
    (hSameSign : ∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) (hAway : ∀ q ∈ J, d ≤ |q|)
    (hDrift : ∀ q ∈ J, |q^2-q₀^2| * bmax ≤ R) :
    let Q₀ := shiftedCircleQuadratic (β := β) κ (q₀^2) V B hV hB
    let lo := strictTrialCount Q₀ shiftedCircleMass (E-L-R)
    let hi := closedTrialCount Q₀ shiftedCircleMass (E+L+R)
    let Q (q : ℝ) := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
    volume {q ∈ J | strictTrialCount (Q q) shiftedCircleMass (E-L) <
      closedTrialCount (Q q) shiftedCircleMass (E+L)} ≤
      ENNReal.ofReal (((hi-lo : ℕ) : ℝ) * (L/(bmin*d))) := by
  let Q (q : ℝ) := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  let lower (q : ℝ) := strictTrialCount (Q q) shiftedCircleMass (E-L)
  let upper (q : ℝ) := closedTrialCount (Q q) shiftedCircleMass (E+L)
  let lo := strictTrialCount (Q q₀) shiftedCircleMass (E-L-R)
  let hi := closedTrialCount (Q q₀) shiftedCircleMass (E+L+R)
  have hOrdered {s t : ℝ} (hst : s^2 ≤ t^2) (hΔ : (t^2-s^2)*bmax ≤ R)
      (u : ShiftedCircleGraph β) :
      Q s u ≤ Q t u ∧ Q t u ≤ Q s u + R*shiftedCircleMass u := by
    obtain ⟨hlo, hhi⟩ := shiftedCircleQuadratic_affine_bounds κ V B hV hB hNumMin hNumMax hst u
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) hbmin.le)
      (shiftedCircleMass_nonneg u))).trans hlo,
      hhi.trans (add_le_add_right (mul_le_mul_of_nonneg_right hΔ (shiftedCircleMass_nonneg u)) _)⟩
  have hCenter (q : ℝ) (hq : q ∈ J) : lo ≤ lower q ∧ upper q ≤ hi := by
    have h₁ := hDrift q hq
    have h₂ (u : ShiftedCircleGraph β) :
        Q q₀ u ≤ Q q u + R*shiftedCircleMass u ∧ Q q u ≤ Q q₀ u + R*shiftedCircleMass u := by
      have hR : 0 ≤ R := (mul_nonneg (abs_nonneg _) ((hbmin.le.trans (hNumMin 0)).trans (hNumMax 0))).trans h₁
      have hRmass : 0 ≤ R*shiftedCircleMass u := mul_nonneg hR (shiftedCircleMass_nonneg u)
      rcases le_total (q₀^2) (q^2) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁
        exact ⟨(hOrdered h h₁ u).1.trans (le_add_of_nonneg_right hRmass), (hOrdered h h₁ u).2⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at h₁
        exact ⟨(hOrdered h h₁ u).2, (hOrdered h h₁ u).1.trans (le_add_of_nonneg_right hRmass)⟩
    have hlow := strictTrialCount_le_of_shift (Q q₀) (Q q) shiftedCircleMass (E-L-R) R
      (fun u => (h₂ u).2)
    rw [sub_add_cancel] at hlow
    exact ⟨hlow (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) (E-L) V B hV hB),
      closedTrialCount_le_of_shift (Q q) (Q q₀) shiftedCircleMass (E+L) R (fun u => (h₂ u).1)
        (bddAbove_shiftedCircle_closedTrialDimensions hκ (q₀^2) (E+L+R) V B hV hB)⟩
  have hRise (q : ℝ) (_hq : q ∈ J) (r : ℝ) (_hr : r ∈ J)
      (hGap : 2*L < bmin*(r^2-q^2)) : upper r ≤ lower q := by
    have hq' : q^2 ≤ r^2 := by
      by_contra! hh
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hbmin.le (sub_nonpos.mpr hh.le)
      linarith only [hGap, hL, hnonpos]
    exact closedTrialCount_le_strictTrialCount_of_rise (Q q) (Q r) shiftedCircleMass (rise := bmin*(r^2-q^2))
      (fun u hu => shiftedCircleMass_pos (u := u) hu) (by linarith only [hGap])
      (fun u => by
        rw [mul_comm bmin (r^2-q^2)]
        exact (shiftedCircleQuadratic_affine_bounds κ V B hV hB hNumMin hNumMax hq' u).1)
      (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) (E-L) V B hV hB)
  exact volume_variationalChannelWindow_le J lower upper lo hi hbmin hd hSameSign hAway hCenter hRise

/-- The actual weak channel states are contained in the trial rank-gap
set, including a weak eigenvalue at either endpoint. -/
theorem volume_shiftedCircleWindowSet_le {β κ E L d q₀ R bmin bmax : ℝ}
    (J : Set ℝ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hd : 0 < d) (hbmin : 0 < bmin)
    (hNumMin : ∀ z, bmin ≤ B z) (hNumMax : ∀ z, B z ≤ bmax)
    (hSameSign : ∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) (hAway : ∀ q ∈ J, d ≤ |q|)
    (hDrift : ∀ q ∈ J, |q^2-q₀^2| * bmax ≤ R) :
    let Q₀ := shiftedCircleQuadratic (β := β) κ (q₀^2) V B hV hB
    let lo := strictTrialCount Q₀ shiftedCircleMass (E-L-R)
    let hi := closedTrialCount Q₀ shiftedCircleMass (E+L+R)
    volume (shiftedCircleWindowSet β κ E L J V B hV hB) ≤
      ENNReal.ofReal (((hi-lo : ℕ) : ℝ) * (L/(bmin*d))) := by
  refine (measure_mono ?_).trans (volume_shiftedCircleTrialGapSet_le (β := β) J
    V B hV hB hκ hL hd hbmin hNumMin hNumMax hSameSign hAway hDrift)
  rintro q ⟨hq, e, he, hp⟩
  exact ⟨hq, shiftedCircle_strictTrialCount_lt_closedTrialCount_of_present hκ he.1 he.2 hp⟩

end PeriodicAcoustic.Class41