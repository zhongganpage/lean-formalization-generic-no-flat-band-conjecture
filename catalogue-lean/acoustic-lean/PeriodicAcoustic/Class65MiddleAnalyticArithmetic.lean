import PeriodicAcoustic.Class65MiddleWindowSchema
import PeriodicAcoustic.Class65HorizontalPhase
import Mathlib.Data.Nat.Sqrt

/-! Soundness of the archived integer arc test on the whole selected
middle-window interval. -/

namespace PeriodicAcoustic.Class65

open Class62 Set

def analyticRadiusLower (lo : ℕ) : ℕ :=
  Nat.sqrt ((lo-13300)*10^10) + Nat.sqrt ((lo+1500)*10^10)

def analyticRadiusUpper (hi : ℕ) : ℕ :=
  Nat.sqrt ((hi-13300)*10^10) + Nat.sqrt ((hi+1500)*10^10) + 2

def analyticNearestInteger (lo : ℕ) : ℕ := (analyticRadiusLower lo+500000)/1000000

def middleAnalyticCheck (lo hi : ℕ) : Bool :=
  if 2196400 ≤ lo then true else if lo < 550000 then false else
    let a : ℤ := analyticRadiusLower lo
    let b : ℤ := analyticRadiusUpper hi
    let m : ℤ := (analyticNearestInteger lo : ℤ)*1000000
    decide (m-500000 ≤ a ∧ b ≤ m+500000 ∧
      148*1000000^2 < a*(1000000-max (m-a) (b-m)))

private theorem scaledSqrtFloor_bounds (n : ℕ) :
    (Nat.sqrt (n*10^10) : ℝ)/1000000 ≤ Real.sqrt ((n : ℝ)/100) ∧
      Real.sqrt ((n : ℝ)/100) ≤ ((Nat.sqrt (n*10^10) : ℝ)+1)/1000000 := by
  have hLo : (Nat.sqrt (n*10^10) : ℝ)^2 ≤ (n : ℝ)*10^10 := by
    exact_mod_cast Nat.sqrt_le' (n*10^10)
  have hHi : (n : ℝ)*10^10 < ((Nat.sqrt (n*10^10) : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (n*10^10)
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),div_pow]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000^2)]
    calc
      _ ≤ (n : ℝ)*10^10 := hLo
      _ = _ := by ring
  · apply le_of_lt
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000^2)]
    calc
      _ = (n : ℝ)*10^10 := by ring
      _ < _ := hHi

private theorem analyticRadius_bounds {lo hi : ℕ} {e : ℝ}
    (hLo : 13300 ≤ lo) (hHi : 13300 ≤ hi)
    (heLo : (lo : ℝ)/100 ≤ e) (heHi : e ≤ (hi : ℝ)/100) :
    (analyticRadiusLower lo : ℝ)/1000000 ≤ squareBandRadiusSum 133 15 e ∧
      squareBandRadiusSum 133 15 e ≤ (analyticRadiusUpper hi : ℝ)/1000000 := by
  have hLm : ((lo-13300 : ℕ) : ℝ)/100 ≤ e-133 := by
    rw [Nat.cast_sub hLo]
    linarith only [heLo]
  have hLp : ((lo+1500 : ℕ) : ℝ)/100 ≤ e+15 := by
    push_cast
    linarith only [heLo]
  have hUm : e-133 ≤ ((hi-13300 : ℕ) : ℝ)/100 := by
    rw [Nat.cast_sub hHi]
    linarith only [heHi]
  have hUp : e+15 ≤ ((hi+1500 : ℕ) : ℝ)/100 := by
    push_cast
    linarith only [heHi]
  constructor
  · unfold analyticRadiusLower squareBandRadiusSum
    rw [Nat.cast_add,add_div]
    exact add_le_add ((scaledSqrtFloor_bounds _).1.trans (Real.sqrt_le_sqrt hLm))
      ((scaledSqrtFloor_bounds _).1.trans (Real.sqrt_le_sqrt hLp))
  · unfold analyticRadiusUpper squareBandRadiusSum
    have h₁ := (Real.sqrt_le_sqrt hUm).trans (scaledSqrtFloor_bounds (hi-13300)).2
    have h₂ := (Real.sqrt_le_sqrt hUp).trans (scaledSqrtFloor_bounds (hi+1500)).2
    push_cast
    linarith only [h₁,h₂]

private theorem phaseIntegerDistance_le_center (s : ℝ) (k : ℕ) :
    phaseIntegerDistance s ≤ |s-(k : ℝ)| := by
  have hk : (k : ℝ) ∈ Set.range (fun m : ℤ => (m : ℝ)) := ⟨(k : ℤ),by exact_mod_cast rfl⟩
  exact (Metric.infDist_le_dist_of_mem (x := s) hk).trans_eq (Real.dist_eq _ _)

private theorem arcGap_of_scaledCell (s : ℝ) (hs : 0 < s) (a b k : ℕ)
    (ha : (a : ℝ)/1000000 ≤ s) (hb : s ≤ (b : ℝ)/1000000)
    (hA : (k : ℤ)*1000000-500000 ≤ a) (hB : (b : ℤ) ≤ (k : ℤ)*1000000+500000)
    (hProduct : (148 : ℤ)*1000000^2 <
      (a : ℤ)*(1000000-max ((k : ℤ)*1000000-(a : ℤ)) ((b : ℤ)-(k : ℤ)*1000000))) :
    148/s < 1-phaseIntegerDistance s := by
  let G := max ((k : ℤ)*1000000-(a : ℤ)) ((b : ℤ)-(k : ℤ)*1000000)
  have hG : G ≤ 500000 := max_le (by omega) (by omega)
  have hG' : (G : ℝ) ≤ 500000 := by exact_mod_cast hG
  have hLeft : (k : ℝ)*1000000-(a : ℝ) ≤ (G : ℝ) := by
    have h : (k : ℤ)*1000000-(a : ℤ) ≤ G :=
      le_max_left ((k : ℤ)*1000000-(a : ℤ)) ((b : ℤ)-(k : ℤ)*1000000)
    have hCast := Int.cast_le (R := ℝ).2 h
    push_cast at hCast
    exact hCast
  have hRight : (b : ℝ)-(k : ℝ)*1000000 ≤ (G : ℝ) := by
    have h : (b : ℤ)-(k : ℤ)*1000000 ≤ G :=
      le_max_right ((k : ℤ)*1000000-(a : ℤ)) ((b : ℤ)-(k : ℤ)*1000000)
    have hCast := Int.cast_le (R := ℝ).2 h
    push_cast at hCast
    exact hCast
  have hDist : phaseIntegerDistance s ≤ (G : ℝ)/1000000 := by
    refine (phaseIntegerDistance_le_center s k).trans (abs_le.mpr ⟨?_,?_⟩)
    · linarith only [ha,hLeft]
    · linarith only [hb,hRight]
  have hP : (148 : ℝ)*1000000^2 < (a : ℝ)*(1000000-(G : ℝ)) := by
    change (148 : ℤ)*1000000^2 < (a : ℤ)*(1000000-G) at hProduct
    have hCast := Int.cast_lt (R := ℝ).2 hProduct
    push_cast at hCast
    norm_num at hCast ⊢
    exact hCast
  have hP' : 148 < ((a : ℝ)/1000000)*(1-(G : ℝ)/1000000) := by nlinarith only [hP]
  have hW : 0 ≤ 1-(G : ℝ)/1000000 := by linarith only [hG']
  have hM := mul_le_mul_of_nonneg_right ha hW
  have hN := mul_le_mul_of_nonneg_left (show 1-(G : ℝ)/1000000 ≤ 1-phaseIntegerDistance s by linarith only [hDist]) hs.le
  exact (div_lt_iff₀ hs).mpr (by simpa only [mul_comm] using hP'.trans_le (hM.trans hN))

/-- The archived arithmetic test gives an allowed height-seven
horizontal phase for every point of the closed interval. -/
theorem exists_middleAnalyticPhase_of_check (r : MiddleWindowRow) {e : ℝ}
    (he : e ∈ r.energies) (hCheck : middleAnalyticCheck r.lowerHundredths r.upperHundredths = true) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e 133 15 β := by
  have heLo : (r.lowerHundredths : ℝ)/100 ≤ e := he.1
  have heHi : e ≤ (r.upperHundredths : ℝ)/100 := he.2
  by_cases hLarge : 2196400 ≤ r.lowerHundredths
  · have hL : (2196400 : ℝ) ≤ r.lowerHundredths := by exact_mod_cast hLarge
    have hE : (DetuningRegime.pointSeven.uniformCutoff : ℝ) ≤ e := by
      change 21964 ≤ e
      linarith only [hL,heLo]
    exact DetuningRegime.pointSeven.exists_horizontalPhase hE
  · by_cases hSmall : r.lowerHundredths < 550000
    · simp [middleAnalyticCheck,hLarge,hSmall] at hCheck
    · have hL : (550000 : ℝ) ≤ r.lowerHundredths := by exact_mod_cast le_of_not_gt hSmall
      have hE : 133 < e := by linarith only [hL,heLo]
      have hU : (13300 : ℝ) ≤ r.upperHundredths := by linarith only [hE,heHi]
      obtain ⟨hLower,hUpper⟩ := analyticRadius_bounds (by omega) (by exact_mod_cast hU) heLo heHi
      have hS : 0 < squareBandRadiusSum 133 15 e := by
        unfold squareBandRadiusSum
        exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (sub_pos.2 hE)) (Real.sqrt_nonneg _)
      simp only [middleAnalyticCheck,ite_eq_right hLarge,ite_eq_right hSmall,decide_eq_true_eq] at hCheck
      apply exists_phase_avoids_horizontalSquares_of_arcGap 133 15 e hE (by norm_num)
      norm_num only [show (133 : ℝ)+15 = 148 by norm_num]
      exact arcGap_of_scaledCell _ hS _ _ _ hLower hUpper hCheck.1 hCheck.2.1 hCheck.2.2

end PeriodicAcoustic.Class65
