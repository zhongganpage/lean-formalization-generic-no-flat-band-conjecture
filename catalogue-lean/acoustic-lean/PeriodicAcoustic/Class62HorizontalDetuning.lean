import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Class 62 horizontal phase selection, independent of the error
matrices in the signed form estimates. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Class62

/-- The distance to the integer lattice, measured with period one. -/
def phaseIntegerDistance (s : ℝ) : ℝ :=
  Metric.infDist s (Set.range (fun n : ℤ => (n : ℝ)))

theorem phaseIntegerDistance_eq_round (s : ℝ) :
    phaseIntegerDistance s = |s-(round s : ℝ)| := by
  unfold phaseIntegerDistance
  have hNonempty : (Set.range (fun n : ℤ => (n : ℝ))).Nonempty := ⟨0, ⟨0, by simp⟩⟩
  have hRound : (round s : ℝ) ∈ Set.range (fun n : ℤ => (n : ℝ)) := ⟨round s, rfl⟩
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem (x := s) hRound).trans_eq (Real.dist_eq _ _)
  · apply (Metric.le_infDist hNonempty).mpr
    rintro _ ⟨n, rfl⟩
    rw [Real.dist_eq]
    exact round_le s n

theorem phaseIntegerDistance_le_half (s : ℝ) :
    phaseIntegerDistance s ≤ 1/2 := by
  rw [phaseIntegerDistance_eq_round]
  exact abs_sub_round s

private theorem half_le_abs_int_add_half (m : ℤ) : (1/2 : ℝ) ≤ |(m : ℝ)+1/2| := by
  rcases le_or_gt 0 m with hm | hm
  · have h : 0 ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith only [h])]
    linarith only [h]
  · have hm' : m ≤ -1 := by omega
    have h : (m : ℝ) ≤ -1 := by exact_mod_cast hm'
    rw [abs_of_nonpos (by linarith only [h])]
    linarith only [h]

/-- The midpoint of the longer gap between the reflected forbidden arcs
avoids the entire closed interval of radii. -/
theorem exists_phase_avoids_reflected_radii_of_arcGap (a b : ℝ)
    (hGap : b-a < 1-phaseIntegerDistance (a+b)) :
    ∃ β ∈ Ioc (0 : ℝ) 1, ∀ m : ℤ, |(m : ℝ)+β| ∉ Icc a b := by
  let s := a+b
  let k := round s
  let q := s-(k : ℝ)
  let β₀ := ((k : ℝ)+1)/2
  have hWidth : b-a < 1-|q| := by
    change b-a < 1-phaseIntegerDistance s at hGap
    rw [phaseIntegerDistance_eq_round] at hGap
    exact hGap
  have hPosCenter (m : ℤ) : (1-|q|)/2 ≤ |(m : ℝ)+β₀-s/2| := by
    have hEq : ((m : ℝ)+β₀-s/2)+q/2 = (m : ℝ)+1/2 := by
      dsimp [β₀, q]
      ring
    have hTri := abs_add_le ((m : ℝ)+β₀-s/2) (q/2)
    rw [hEq, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hTri
    linarith only [half_le_abs_int_add_half m, hTri]
  have hNegCenter (m : ℤ) : (1-|q|)/2 ≤ |(m : ℝ)+β₀+s/2| := by
    have hEq : ((m : ℝ)+β₀+s/2)+ -(q/2) = ((m+k : ℤ) : ℝ)+1/2 := by
      push_cast
      dsimp [β₀, q]
      ring
    have hTri := abs_add_le ((m : ℝ)+β₀+s/2) (-(q/2))
    rw [hEq, abs_neg, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hTri
    linarith only [half_le_abs_int_add_half (m+k), hTri]
  have hAvoid₀ (m : ℤ) : |(m : ℝ)+β₀| ∉ Icc a b := by
    intro hm
    rcases le_or_gt 0 ((m : ℝ)+β₀) with hsign | hsign
    · rw [abs_of_nonneg hsign] at hm
      have hNear : |(m : ℝ)+β₀-s/2| ≤ (b-a)/2 := by
        apply abs_le.mpr
        dsimp only [s]
        exact ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
      linarith only [hNear, hPosCenter m, hWidth]
    · rw [abs_of_neg hsign] at hm
      have hNear : |(m : ℝ)+β₀+s/2| ≤ (b-a)/2 := by
        apply abs_le.mpr
        dsimp only [s]
        exact ⟨by linarith only [hm.2], by linarith only [hm.1]⟩
      linarith only [hNear, hNegCenter m, hWidth]
  let β := β₀-(⌈β₀⌉ : ℝ)+1
  refine ⟨β, ⟨?_, ?_⟩, ?_⟩
  · dsimp [β]
    linarith only [Int.ceil_lt_add_one β₀]
  · dsimp [β]
    linarith only [Int.le_ceil β₀]
  · intro m
    let n : ℤ := m-⌈β₀⌉+1
    have hEq : (m : ℝ)+β = (n : ℝ)+β₀ := by
      dsimp [n, β]
      push_cast
      ring
    rw [hEq]
    exact hAvoid₀ n

/-- The sum of endpoint radii of the horizontal forbidden square interval. -/
def squareBandRadiusSum (A B e : ℝ) : ℝ :=
  Real.sqrt (e-A)+Real.sqrt (e+B)

/-- At the chosen horizontal phase no square lies in the closed forbidden
interval. -/
def HorizontalSquaresAvoid (e A B β : ℝ) : Prop :=
  ∀ m : ℤ, ((m : ℝ)+β)^2 ∉ Icc (e-A) (e+B)

theorem exists_phase_avoids_horizontalSquares_of_arcGap (A B e : ℝ)
    (hEnergy : A < e) (hWidth : 0 ≤ A+B)
    (hGap : (A+B)/squareBandRadiusSum A B e <
      1-phaseIntegerDistance (squareBandRadiusSum A B e)) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e A B β := by
  let a := Real.sqrt (e-A)
  let b := Real.sqrt (e+B)
  have hA : 0 < e-A := sub_pos.mpr hEnergy
  have hB : 0 ≤ e+B := by linarith only [hA, hWidth]
  have ha : a^2 = e-A := Real.sq_sqrt hA.le
  have hb : b^2 = e+B := Real.sq_sqrt hB
  have hs : 0 < a+b := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hA) (Real.sqrt_nonneg _)
  have hDiff : b-a = (A+B)/(a+b) := (eq_div_iff hs.ne').mpr (by nlinarith only [ha, hb])
  have hArc : b-a < 1-phaseIntegerDistance (a+b) := by
    rw [hDiff]
    exact hGap
  obtain ⟨β, hβ, hAvoid⟩ := exists_phase_avoids_reflected_radii_of_arcGap a b hArc
  refine ⟨β, hβ, fun m hm => hAvoid m ⟨?_, ?_⟩⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp
    rw [ha, sq_abs]
    exact hm.1
  · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hb]
    exact hm.2

/-- The disjoint-length estimate gives a uniform phase once the
forbidden square interval has radius width less than one half. -/
theorem exists_phase_avoids_horizontalSquares_of_cutoff (A B e : ℝ)
    (hWidth : 1/4 < A+B) (he : (A+B+1/4)^2-B < e) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e A B β := by
  have hA : (A+B-1/4)^2 < e-A := by nlinarith only [he]
  have hB : (A+B+1/4)^2 < e+B := by linarith only [he]
  have hEnergy : A < e := by linarith only [hA, sq_nonneg (A+B-1/4)]
  have ha := (Real.lt_sqrt (show 0 ≤ A+B-1/4 by linarith only [hWidth])).mpr hA
  have hb := (Real.lt_sqrt (show 0 ≤ A+B+1/4 by linarith only [hWidth])).mpr hB
  have hSum : 2*(A+B) < squareBandRadiusSum A B e := by
    unfold squareBandRadiusSum
    linarith only [ha, hb]
  have hs : 0 < squareBandRadiusSum A B e := by linarith only [hSum, hWidth]
  have hHalf : (A+B)/squareBandRadiusSum A B e < 1/2 :=
    (div_lt_iff₀ hs).mpr (by linarith only [hSum])
  exact exists_phase_avoids_horizontalSquares_of_arcGap A B e hEnergy (by linarith only [hWidth])
    (hHalf.trans_le (by linarith only [phaseIntegerDistance_le_half (squareBandRadiusSum A B e)]))

/-- Step 4 of Class 62: the preliminary cutoff at the exact integer energy. -/
theorem exists_preliminary_horizontalPhase {e : ℝ} (he : 144579 ≤ e) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e 368 12 β :=
  exists_phase_avoids_horizontalSquares_of_cutoff 368 12 e (by norm_num)
    ((by norm_num : (368+12+1/4 : ℝ)^2-12 < 144579).trans_le he)

/-- Step 5 of Class 62: the sharpened cutoff at the exact integer energy. -/
theorem exists_sharpened_horizontalPhase {e : ℝ} (he : 93166 ≤ e) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e 293 12 β :=
  exists_phase_avoids_horizontalSquares_of_cutoff 293 12 e (by norm_num)
    ((by norm_num : (293+12+1/4 : ℝ)^2-12 < 93166).trans_le he)

/-- The precise disconnected phase condition for the preliminary strip. -/
theorem exists_preliminary_horizontalPhase_of_arcGap {e : ℝ} (he : 368 < e)
    (hGap : let s := squareBandRadiusSum 368 12 e; 380/s < 1-phaseIntegerDistance s) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e 368 12 β := by
  apply exists_phase_avoids_horizontalSquares_of_arcGap 368 12 e he (by norm_num)
  simpa only [show (368+12 : ℝ) = 380 by norm_num] using hGap

/-- The precise disconnected phase condition for the sharpened strip. -/
theorem exists_sharpened_horizontalPhase_of_arcGap {e : ℝ} (he : 293 < e)
    (hGap : let s := squareBandRadiusSum 293 12 e; 305/s < 1-phaseIntegerDistance s) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e 293 12 β := by
  apply exists_phase_avoids_horizontalSquares_of_arcGap 293 12 e he (by norm_num)
  simpa only [show (293+12 : ℝ) = 305 by norm_num] using hGap

/-- The same horizontal phase detunes each free vertical row by the
minimum of the lower and upper margins of its forbidden interval. -/
theorem free_verticalRow_gap_of_horizontalSquaresAvoid {e A B β : ℝ}
    (hβ : HorizontalSquaresAvoid e A B β) (m r : ℤ) :
    min (B+(r : ℝ)^2) (A-(r : ℝ)^2) ≤ |((m : ℝ)+β)^2+(r : ℝ)^2-e| := by
  by_cases hLow : ((m : ℝ)+β)^2 < e-A
  · apply (min_le_right _ _).trans
    have hm := neg_le_abs (((m : ℝ)+β)^2+(r : ℝ)^2-e)
    linarith only [hLow, hm]
  · have hHigh : e+B < ((m : ℝ)+β)^2 :=
      lt_of_not_ge fun h => hβ m ⟨le_of_not_gt hLow, h⟩
    apply (min_le_left _ _).trans
    have hm := le_abs_self (((m : ℝ)+β)^2+(r : ℝ)^2-e)
    linarith only [hHigh, hm]

/-- The preliminary vertical-row margin is positive on the entire
\(|r|\le19\) strip. -/
theorem preliminary_verticalRow_margin_pos (r : ℤ) (hr : |r| ≤ 19) :
    0 < min (12+(r : ℝ)^2) (368-(r : ℝ)^2) := by
  have hr' : |(r : ℝ)| ≤ 19 := by exact_mod_cast hr
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  rw [sq_abs] at hSq
  exact lt_min (by positivity) (by linarith only [hSq])

/-- The sharpened vertical-row margin is positive on the entire
\(|r|\le17\) strip. -/
theorem sharpened_verticalRow_margin_pos (r : ℤ) (hr : |r| ≤ 17) :
    0 < min (12+(r : ℝ)^2) (293-(r : ℝ)^2) := by
  have hr' : |(r : ℝ)| ≤ 17 := by exact_mod_cast hr
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  rw [sq_abs] at hSq
  exact lt_min (by positivity) (by linarith only [hSq])


/-- For nonnegative radii the longer-gap criterion is also necessary:
if the two closed reflected arcs cover the longer gap, they cover the
whole phase circle. -/
theorem exists_phase_avoids_reflected_radii_iff (a b : ℝ) (ha : 0 ≤ a) :
    (∃ β ∈ Ioc (0 : ℝ) 1, ∀ m : ℤ, |(m : ℝ)+β| ∉ Icc a b) ↔
      b-a < 1-phaseIntegerDistance (a+b) := by
  refine ⟨?_, exists_phase_avoids_reflected_radii_of_arcGap a b⟩
  rintro ⟨β, _, hAvoid⟩
  by_contra! hClose
  let s := a+b
  let k := round s
  let q := s-(k : ℝ)
  let c := (k : ℝ)/2
  let n := -round (β-c)
  let t := (n : ℝ)+β-c
  have hWidth : 1-|q| ≤ b-a := by
    rw [phaseIntegerDistance_eq_round] at hClose
    exact hClose
  have hq : |q| ≤ 1/2 := abs_sub_round s
  have ht : |t| ≤ 1/2 := by
    have hEq : t = (β-c)-(round (β-c) : ℝ) := by
      dsimp [t, n]
      push_cast
      ring
    rw [hEq]
    exact abs_sub_round _
  have hNearAbs : abs (|t|-|q|/2) ≤ (b-a)/2 :=
    abs_le.mpr ⟨by linarith only [hWidth, hq, abs_nonneg t], by linarith only [hWidth, ht]⟩
  have hNear : |t-q/2| ≤ (b-a)/2 ∨ |t+q/2| ≤ (b-a)/2 := by
    by_cases ht' : 0 ≤ t <;> by_cases hq' : 0 ≤ q
    · left
      simpa only [abs_of_nonneg ht', abs_of_nonneg hq'] using hNearAbs
    · right
      have hEq : |t|-|q|/2 = t+q/2 := by rw [abs_of_nonneg ht', abs_of_neg (lt_of_not_ge hq')]; ring
      rw [hEq] at hNearAbs
      exact hNearAbs
    · right
      have hEq : |t|-|q|/2 = -(t+q/2) := by rw [abs_of_neg (lt_of_not_ge ht'), abs_of_nonneg hq']; ring
      rw [hEq, abs_neg] at hNearAbs
      exact hNearAbs
    · left
      have hEq : |t|-|q|/2 = -(t-q/2) := by
        rw [abs_of_neg (lt_of_not_ge ht'), abs_of_neg (lt_of_not_ge hq')]
        ring
      rw [hEq, abs_neg] at hNearAbs
      exact hNearAbs
  rcases hNear with hNear | hNear
  · have hEq : t-q/2 = (n : ℝ)+β-s/2 := by dsimp [t, q, c]; ring
    rw [hEq] at hNear
    have hBounds := abs_le.mp hNear
    have hIn : (n : ℝ)+β ∈ Icc a b := by
      dsimp only [s] at hBounds
      exact ⟨by linarith only [hBounds.1], by linarith only [hBounds.2]⟩
    exact hAvoid n (by rwa [abs_of_nonneg (ha.trans hIn.1)])
  · have hEq : t+q/2 = ((n-k : ℤ) : ℝ)+β+s/2 := by
      push_cast
      dsimp [t, q, c]
      ring
    rw [hEq] at hNear
    have hBounds := abs_le.mp hNear
    have hIn : -(((n-k : ℤ) : ℝ)+β) ∈ Icc a b := by
      dsimp only [s] at hBounds
      exact ⟨by linarith only [hBounds.2], by linarith only [hBounds.1]⟩
    have hnonpos : ((n-k : ℤ) : ℝ)+β ≤ 0 := by linarith only [ha, hIn.1]
    exact hAvoid (n-k) (by rwa [abs_of_nonpos hnonpos])

/-- The arc inequality gives the exact existence test for the horizontal
phase once the forbidden square interval has positive lower endpoint. -/
theorem exists_phase_avoids_horizontalSquares_iff_arcGap (A B e : ℝ)
    (hEnergy : A < e) (hWidth : 0 ≤ A+B) :
    (∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e A B β) ↔
      (A+B)/squareBandRadiusSum A B e < 1-phaseIntegerDistance (squareBandRadiusSum A B e) := by
  refine ⟨?_, exists_phase_avoids_horizontalSquares_of_arcGap A B e hEnergy hWidth⟩
  rintro ⟨β, hβ, hAvoid⟩
  let a := Real.sqrt (e-A)
  let b := Real.sqrt (e+B)
  have hA : 0 < e-A := sub_pos.mpr hEnergy
  have hB : 0 ≤ e+B := by linarith only [hA, hWidth]
  have ha : a^2 = e-A := Real.sq_sqrt hA.le
  have hb : b^2 = e+B := Real.sq_sqrt hB
  have hs : 0 < a+b := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hA) (Real.sqrt_nonneg _)
  have hDiff : b-a = (A+B)/(a+b) := (eq_div_iff hs.ne').mpr (by nlinarith only [ha, hb])
  have hRadius (m : ℤ) : |(m : ℝ)+β| ∉ Icc a b := by
    intro hm
    apply hAvoid m
    constructor
    · rw [← ha, ← sq_abs ((m : ℝ)+β)]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr hm.1
    · rw [← hb, ← sq_abs ((m : ℝ)+β)]
      exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hm.2
  have hArc := (exists_phase_avoids_reflected_radii_iff a b (Real.sqrt_nonneg _)).mp
    ⟨β, hβ, hRadius⟩
  rw [hDiff] at hArc
  exact hArc

/-- Energies certified by the precise horizontal arc test. -/
def horizontalArcWindow (A B : ℝ) : Set ℝ :=
  {e | A < e ∧ (A+B)/squareBandRadiusSum A B e <
    1-phaseIntegerDistance (squareBandRadiusSum A B e)}

/-- Strict arc clearance persists throughout an open energy window. -/
theorem isOpen_horizontalArcWindow (A B : ℝ) : IsOpen (horizontalArcWindow A B) := by
  rw [isOpen_iff_mem_nhds]
  intro e he
  have hPos : 0 < squareBandRadiusSum A B e :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (sub_pos.mpr he.1)) (Real.sqrt_nonneg _)
  have hs : Continuous (squareBandRadiusSum A B) := by
    unfold squareBandRadiusSum
    fun_prop
  have hD : Continuous (fun e => phaseIntegerDistance (squareBandRadiusSum A B e)) :=
    (Metric.continuous_infDist_pt _).comp hs
  have hL : ContinuousAt (fun e => (A+B)/squareBandRadiusSum A B e) e :=
    continuousAt_const.div hs.continuousAt hPos.ne'
  have hR : ContinuousAt (fun e => 1-phaseIntegerDistance (squareBandRadiusSum A B e)) e :=
    (continuous_const.sub hD).continuousAt
  filter_upwards [lt_mem_nhds he.1, hL.eventually_lt hR he.2] with x hx hArc
  exact ⟨hx, hArc⟩

/-- The energy whose positive endpoint radii have prescribed sum. -/
def energyAtRadiusSum (A B s : ℝ) : ℝ := ((s+(A+B)/s)/2)^2-B

theorem squareBandRadiusSum_energyAtRadiusSum (A B s : ℝ) (hs : 0 < s)
    (hWidth : 0 ≤ A+B) (hS : A+B ≤ s^2) :
    squareBandRadiusSum A B (energyAtRadiusSum A B s) = s := by
  have hDiv : (A+B)/s ≤ s := (div_le_iff₀ hs).mpr (by simpa only [pow_two] using hS)
  have ha : 0 ≤ (s-(A+B)/s)/2 := by linarith only [hDiv]
  have hb : 0 ≤ (s+(A+B)/s)/2 := by positivity
  have hA : energyAtRadiusSum A B s-A = ((s-(A+B)/s)/2)^2 := by
    unfold energyAtRadiusSum
    field_simp
    ring
  have hB : energyAtRadiusSum A B s+B = ((s+(A+B)/s)/2)^2 := by
    unfold energyAtRadiusSum
    ring
  rw [squareBandRadiusSum, hA, hB, Real.sqrt_sq ha, Real.sqrt_sq hb]
  ring

/-- The radius sum 381 gives an open preliminary detuning window below
the uniform cutoff. -/
theorem preliminary_horizontalArcWindow_example :
    let e := energyAtRadiusSum 368 12 381
    e < 144579 ∧ e ∈ horizontalArcWindow 368 12 := by
  refine ⟨by norm_num [energyAtRadiusSum], ?_⟩
  change 368 < energyAtRadiusSum 368 12 381 ∧ _
  refine ⟨by norm_num [energyAtRadiusSum], ?_⟩
  rw [squareBandRadiusSum_energyAtRadiusSum 368 12 381 (by norm_num) (by norm_num) (by norm_num),
    phaseIntegerDistance_eq_round]
  norm_num

/-- The radius sum 306 gives an open sharpened detuning window below
the uniform cutoff. -/
theorem sharpened_horizontalArcWindow_example :
    let e := energyAtRadiusSum 293 12 306
    e < 93166 ∧ e ∈ horizontalArcWindow 293 12 := by
  refine ⟨by norm_num [energyAtRadiusSum], ?_⟩
  change 293 < energyAtRadiusSum 293 12 306 ∧ _
  refine ⟨by norm_num [energyAtRadiusSum], ?_⟩
  rw [squareBandRadiusSum_energyAtRadiusSum 293 12 306 (by norm_num) (by norm_num) (by norm_num),
    phaseIntegerDistance_eq_round]
  norm_num

end PeriodicAcoustic.Class62

