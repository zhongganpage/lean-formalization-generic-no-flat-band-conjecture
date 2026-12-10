import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Horizontal phase selection in the analytic branch of Class 65.
The required square-free interval lies strictly between two consecutive
radii of one parity. The same phase works over an entire certified panel. -/

namespace PeriodicAcoustic.Class49.AnalyticStrip

/-- This normalized horizontal phase is always 0 or 1/2. -/
noncomputable def phase (N : ℤ) : ℝ := (((N+1)%2 : ℤ):ℝ)/2

theorem phase_zero_or_half (N : ℤ) : phase N = 0 ∨ phase N = 1/2 := by
  rcases (show (N+1)%2 = 0 ∨ (N+1)%2 = 1 by omega) with h|h <;> simp [phase,h]

/-- Squared endpoints suffice to keep all infinitely many shifted
integer momenta out of the closed interval [a,b]. -/
theorem avoid_squares (N : ℤ) (hN : 1 ≤ N) (a b : ℝ)
    (ha : ((N:ℝ)-1)^2 < 4*a) (hb : 4*b < ((N:ℝ)+1)^2) (m : ℤ) :
    ((m:ℝ)+phase N)^2 < a ∨ b < ((m:ℝ)+phase N)^2 := by
  let z := 2*m+(N+1)%2
  have hpar : |z| ≠ N := by
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h]; dsimp [z]; omega
    · rw [abs_of_neg (lt_of_not_ge h)]; dsimp [z]; omega
  have hz : (z:ℝ)^2 = 4*((m:ℝ)+phase N)^2 := by
    unfold z phase
    push_cast
    ring
  rcases (show |z| ≤ N-1 ∨ N+1 ≤ |z| by omega) with h|h
  · have hs : z^2 ≤ (N-1)^2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) h 2
    have hr : (z:ℝ)^2 ≤ ((N:ℝ)-1)^2 := by exact_mod_cast hs
    left; linarith
  · have hs : (N+1)^2 ≤ z^2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (by omega : 0 ≤ N+1) h 2
    have hr : ((N:ℝ)+1)^2 ≤ (z:ℝ)^2 := by exact_mod_cast hs
    right; linarith

/-- The explicit detuning bound used by the signed vertical-strip comparison.
All energies, phases and radii here are normalized by the reciprocal period. -/
def Detuned (β e K Dplus Dminus : ℝ) : Prop := ∀ m r : ℤ, |(r:ℝ)| ≤ K →
  0 < min (Dplus+(r:ℝ)^2) (K^2+Dminus-(r:ℝ)^2) ∧
  min (Dplus+(r:ℝ)^2) (K^2+Dminus-(r:ℝ)^2) < |((m:ℝ)+β)^2+(r:ℝ)^2-e|

theorem detuned_of_squares (e K Dplus Dminus β : ℝ) (hp : 0 < Dplus) (hm : 0 < Dminus)
    (h : ∀ m : ℤ, ((m:ℝ)+β)^2 < e-K^2-Dminus ∨ e+Dplus < ((m:ℝ)+β)^2) :
    Detuned β e K Dplus Dminus := by
  intro m r hr
  have hs : (r:ℝ)^2 ≤ K^2 := by rw [← sq_abs (r:ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  refine ⟨lt_min (by linarith [sq_nonneg (r:ℝ)]) (by linarith),?_⟩
  rcases h m with hl|hu
  · exact (min_le_right _ _).trans_lt ((show K^2+Dminus-(r:ℝ)^2 < -(((m:ℝ)+β)^2+(r:ℝ)^2-e)
      by linarith).trans_le (neg_le_abs _))
  · exact (min_le_left _ _).trans_lt ((show Dplus+(r:ℝ)^2 < ((m:ℝ)+β)^2+(r:ℝ)^2-e
      by linarith).trans_le (le_abs_self _))

/-- A single explicit parity phase separates the strip at high energy. -/
theorem exists_high_phase (e K Dplus Dminus : ℝ) (hp : 0 < Dplus) (hm : 0 < Dminus)
    (hw : 1 ≤ K^2+Dminus+Dplus)
    (he : (K^2+Dminus+Dplus+1/4)^2 < e+Dplus) :
    ∃ β : ℝ, (β=0 ∨ β=1/2) ∧ Detuned β e K Dplus Dminus := by
  let w := K^2+Dminus+Dplus
  let x := Real.sqrt (e+Dplus)
  let N := ⌊2*x⌋
  have hxx : x^2 = e+Dplus := Real.sq_sqrt ((sq_nonneg _).trans he.le)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hw0 : 1 ≤ w := hw
  have h1 : w+1/4 < x := by
    have h : (w+1/4)^2 < x^2 := by rw [hxx]; exact he
    exact lt_of_not_ge fun hn => (not_le_of_gt h) (pow_le_pow_left₀ hx0 hn 2)
  have hN0 : (N:ℝ) ≤ 2*x := Int.floor_le _
  have hNu : 2*x < (N:ℝ)+1 := Int.lt_floor_add_one _
  have hNr : (1:ℝ) ≤ N := by linarith
  have hN : 1 ≤ N := by exact_mod_cast hNr
  have hls : ((N:ℝ)-1)^2 ≤ (2*x-1)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hus : (2*x)^2 < ((N:ℝ)+1)^2 :=
    pow_lt_pow_left₀ hNu (by linarith) (by decide)
  refine ⟨phase N,phase_zero_or_half N,detuned_of_squares _ _ _ _ _ hp hm
    (avoid_squares N hN _ _ ?_ ?_)⟩
  · dsimp [w] at h1
    nlinarith only [hls,hxx,h1]
  · nlinarith only [hus,hxx]

/-- The 3/5-height regime of the actual verifier uses K=10, D+=8,
D−=4. Its high-energy threshold is e=12593. -/
theorem high_12593 (e : ℝ) (he : 12593 ≤ e) :
    ∃ β : ℝ, (β=0 ∨ β=1/2) ∧ Detuned β e 10 8 4 :=
  exists_high_phase _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by linarith)

structure Panel where
  lower : ℤ
  upper : ℤ
  label : ℤ
  deriving DecidableEq, Repr

/-- Integer endpoints are in hundredths of e. No rounding or square roots
enter this alternative validation of the archived analytic rows. -/
def Panel.check (p : Panel) : Bool := decide
  (p.lower ≤ p.upper ∧ 1 ≤ p.label ∧ 25*(p.label-1)^2 + 13300 < p.lower ∧
    p.upper+1500 < 25*(p.label+1)^2)

theorem Panel.detuned (p : Panel) (hc : p.check = true) (e : ℝ)
    (hl : (p.lower:ℝ)/100 ≤ e) (hu : e ≤ (p.upper:ℝ)/100) :
    Detuned (phase p.label) e 11 15 12 := by
  obtain ⟨_,hN,ha,hb⟩ := of_decide_eq_true hc
  have hr : 25*((p.label:ℝ)-1)^2 + 13300 < p.lower := by exact_mod_cast ha
  have hs : (p.upper:ℝ)+1500 < 25*((p.label:ℝ)+1)^2 := by exact_mod_cast hb
  apply detuned_of_squares _ _ _ _ _ (by norm_num) (by norm_num)
  apply avoid_squares p.label hN
  · linarith
  · linarith

/-- For every N≥149 the .7-height detuning phase actually serves this
whole open interval, including energies beyond the stored panels. -/
theorem detuned_interval (N : ℤ) (hN : 149 ≤ N) (e : ℝ)
    (hl : ((N:ℝ)-1)^2/4+133 < e) (hu : e < ((N:ℝ)+1)^2/4-15) :
    Detuned (phase N) e 11 15 12 := by
  apply detuned_of_squares _ _ _ _ _ (by norm_num) (by norm_num)
  exact avoid_squares N (by omega) _ _ (by linarith) (by linarith)

end PeriodicAcoustic.Class49.AnalyticStrip
