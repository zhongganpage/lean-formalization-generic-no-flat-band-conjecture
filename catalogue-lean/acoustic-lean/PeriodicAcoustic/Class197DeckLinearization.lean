import PeriodicAcoustic.Class197FlowModes

/-! Averaging the physical lifted flow gives a gauge with scalar Bloch drift. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class197

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def correctedTrajectory (Φ : ℝ → E → E) (T : ℝ) (m x : E) (a : ℝ) : E :=
  Φ a x-(a/T) • m

def averagedDeckChart (Φ : ℝ → E → E) (T : ℝ) (m x : E) : E :=
  T⁻¹ • ∫ a in (0:ℝ)..T, correctedTrajectory Φ T m x a

omit [CompleteSpace E] in
theorem correctedTrajectory_periodic (Φ : ℝ → E → E) {T : ℝ} (hT : T ≠ 0) (m x : E)
    (hAdd : ∀ a b y, Φ (a+b) y = Φ a (Φ b y)) (hReturn : ∀ y, Φ T y = y+m) :
    Function.Periodic (correctedTrajectory Φ T m x) T := by
  intro a
  unfold correctedTrajectory
  rw [show Φ (a+T) x = Φ a x+m by rw [add_comm a T,hAdd,hReturn],
    add_div,div_self hT,add_smul,one_smul]
  abel

omit [CompleteSpace E] in
private theorem averaged_continuous (Φ : ℝ → E → E) (T : ℝ) (m x : E)
    (hCont : Continuous (fun a => Φ a x)) : Continuous (correctedTrajectory Φ T m x) := by
  unfold correctedTrajectory
  exact hCont.sub ((continuous_id.div_const T).smul continuous_const)

/-- Averaging over one return interval conjugates the spatial Bloch phase
to drift along the deck vector. This identity does not require the averaged
map to be invertible. -/
theorem averagedDeckChart_flow (Φ : ℝ → E → E) {T : ℝ} (hT : T ≠ 0) (m x : E) (a : ℝ)
    (hAdd : ∀ t s y, Φ (t+s) y = Φ t (Φ s y)) (hReturn : ∀ y, Φ T y = y+m)
    (hCont : Continuous (fun s => Φ s x)) :
    averagedDeckChart Φ T m (Φ a x) = averagedDeckChart Φ T m x+(a/T) • m := by
  have hShift (s : ℝ) : correctedTrajectory Φ T m (Φ a x) s =
      correctedTrajectory Φ T m x (s+a)+(a/T) • m := by
    unfold correctedTrajectory
    rw [← hAdd,add_div,add_smul]
    abel
  have hI : (∫ s in (0:ℝ)..T, correctedTrajectory Φ T m x (s+a)) =
      ∫ s in (0:ℝ)..T, correctedTrajectory Φ T m x s := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm T a]
    simpa only [zero_add] using (correctedTrajectory_periodic Φ hT m x hAdd hReturn).intervalIntegral_add_eq a 0
  have hTime : Continuous (fun s : ℝ => s+a) := continuous_id.add continuous_const
  have hc : Continuous (fun s => correctedTrajectory Φ T m x (s+a)) :=
    (averaged_continuous Φ T m x hCont).comp hTime
  unfold averagedDeckChart
  simp_rw [hShift]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (intervalIntegrable_const),
    hI,intervalIntegral.integral_const,sub_zero,smul_add,smul_smul,inv_mul_cancel₀ hT,one_smul]

theorem averagedDeckChart_deck (Φ : ℝ → E → E) {T : ℝ} (hT : T ≠ 0) (m x n : E)
    (hDeck : ∀ s, Φ s (x+n) = Φ s x+n) (hCont : Continuous (fun s => Φ s x)) :
    averagedDeckChart Φ T m (x+n) = averagedDeckChart Φ T m x+n := by
  have hEq (s : ℝ) : correctedTrajectory Φ T m (x+n) s = correctedTrajectory Φ T m x s+n := by
    unfold correctedTrajectory
    rw [hDeck]
    abel
  unfold averagedDeckChart
  simp_rw [hEq]
  rw [intervalIntegral.integral_add ((averaged_continuous Φ T m x hCont).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_add,smul_smul,
    inv_mul_cancel₀ hT,one_smul]

theorem averagedDeckChart_phase_flow (Φ : ℝ → E → E) {T : ℝ} (hT : T ≠ 0) (m x : E) (a : ℝ)
    (hAdd : ∀ t s y, Φ (t+s) y = Φ t (Φ s y)) (hReturn : ∀ y, Φ T y = y+m)
    (hCont : Continuous (fun s => Φ s x)) (k : E →L[ℝ] ℝ) :
    flowPhase (k (averagedDeckChart Φ T m (Φ a x))) =
      flowPhase ((a/T)*k m)*flowPhase (k (averagedDeckChart Φ T m x)) := by
  rw [averagedDeckChart_flow Φ hT m x a hAdd hReturn hCont,map_add,map_smul,
    smul_eq_mul,flowPhase_add,mul_comm]

end PeriodicAcoustic.Class197
