import PeriodicAcoustic.Class52PositiveSquares

/-! The literal interval-certificate input for the Class 52 catalogue row.
Integers record the exact rational endpoints and the stated pivot bounds. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class52

open Class49

/-- One published interval row. The endpoints use hundredths, the normalized
phases use halves, and the reported absolute pivot bounds use thousandths. -/
structure WindowRow where
  lowerCent : ℕ
  upperCent : ℕ
  gamma1Twice : ℕ
  gamma2Twice : ℕ
  padding : ℕ
  matrixSize : ℕ
  negativeCount : ℕ
  upperPivotMilli : ℕ
  lowerPivotMilli : ℕ
deriving DecidableEq, Repr

/-- The fourteen source rows in the listed order. -/
def windowRow : Fin 14 → WindowRow :=
  ![⟨388, 432, 2, 2, 2, 580, 0, 1738, 159⟩,
    ⟨432, 466, 0, 2, 2, 576, 1, 242, 877⟩,
    ⟨466, 530, 2, 2, 1, 258, 1, 307, 8⟩,
    ⟨530, 584, 0, 0, 1, 298, 2, 1395, 3011⟩,
    ⟨584, 640, 2, 2, 1, 298, 3, 87, 94⟩,
    ⟨640, 700, 0, 0, 1, 376, 2, 2801, 1656⟩,
    ⟨700, 768, 2, 2, 1, 338, 4, 36, 88⟩,
    ⟨768, 832, 2, 0, 1, 412, 4, 1391, 1157⟩,
    ⟨832, 848, 1, 2, 1, 387, 5, 78, 50⟩,
    ⟨848, 960, 2, 2, 1, 378, 7, 60, 825⟩,
    ⟨960, 1030, 2, 2, 1, 464, 7, 1257, 435⟩,
    ⟨1030, 1270, 0, 0, 1, 640, 10, 391, 580⟩,
    ⟨1270, 1370, 1, 1, 1, 683, 12, 909, 107⟩,
    ⟨1370, 1490, 1, 0, 2, 1634, 14, 1444, 492⟩]

/-- The source interval calculation multiplies its normalized matrices
by 50 before outward rounding. -/
def ldltMatrixScale : ℚ := 50

/-- The source uses a fixed-point interval grid of width 2⁻⁷². -/
def ldltRoundingBits : ℕ := 72

def ldltGridUnit : ℚ := 1/(2^ldltRoundingBits)

theorem ldltGridUnit_pos : 0 < ldltGridUnit := by norm_num [ldltGridUnit, ldltRoundingBits]

namespace WindowRow

def lower (r : WindowRow) : ℚ := r.lowerCent/100
def upper (r : WindowRow) : ℚ := r.upperCent/100
def gamma1 (r : WindowRow) : ℚ := r.gamma1Twice/2
def gamma2 (r : WindowRow) : ℚ := r.gamma2Twice/2
def upperPivotBound (r : WindowRow) : ℚ := r.upperPivotMilli/1000
def lowerPivotBound (r : WindowRow) : ℚ := r.lowerPivotMilli/1000

def scaledUpperPivotBound (r : WindowRow) : ℚ := ldltMatrixScale*r.upperPivotBound
def scaledLowerPivotBound (r : WindowRow) : ℚ := ldltMatrixScale*r.lowerPivotBound

/-- All table phases have vanishing axial component. -/
def phase (r : WindowRow) : Phase := ![0, Real.pi*r.gamma1, Real.pi*r.gamma2]

theorem phase_axial (r : WindowRow) : r.phase 0 = 0 := rfl
theorem phase_first (r : WindowRow) : r.phase 1 = Real.pi*r.gamma1 := rfl
theorem phase_second (r : WindowRow) : r.phase 2 = Real.pi*r.gamma2 := rfl

/-- A zero negative count allows the positive lower comparison to start
at energy zero. The listed lower endpoint is still used for matrix assembly. -/
def certifiedLower (r : WindowRow) : ℚ := if r.negativeCount = 0 then 0 else r.lower

def certifiedInterval (r : WindowRow) : Set ℝ := Icc (r.certifiedLower : ℝ) (r.upper : ℝ)

theorem certifiedLower_nonneg (r : WindowRow) : 0 ≤ r.certifiedLower := by
  unfold certifiedLower lower
  split <;> positivity

end WindowRow

private theorem windowRow_data_bounds_all : ∀ i : Fin 14,
    (windowRow i).lowerCent < (windowRow i).upperCent ∧ (windowRow i).upperCent ≤ 1490 ∧
      (windowRow i).gamma1Twice ≤ 2 ∧ (windowRow i).gamma2Twice ≤ 2 ∧
      (1 ≤ (windowRow i).padding ∧ (windowRow i).padding ≤ 2) ∧
      (windowRow i).negativeCount < (windowRow i).matrixSize ∧
      0 < (windowRow i).upperPivotMilli ∧ 0 < (windowRow i).lowerPivotMilli := by
  decide +kernel

theorem windowRow_data_bounds (i : Fin 14) :
    (windowRow i).lowerCent < (windowRow i).upperCent ∧ (windowRow i).upperCent ≤ 1490 ∧
      (windowRow i).gamma1Twice ≤ 2 ∧ (windowRow i).gamma2Twice ≤ 2 ∧
      (1 ≤ (windowRow i).padding ∧ (windowRow i).padding ≤ 2) ∧
      (windowRow i).negativeCount < (windowRow i).matrixSize ∧
      0 < (windowRow i).upperPivotMilli ∧ 0 < (windowRow i).lowerPivotMilli :=
  windowRow_data_bounds_all i

theorem windowRow_negativeCount_zero_iff (i : Fin 14) :
    (windowRow i).negativeCount = 0 ↔ i = 0 := by
  have h : ∀ j : Fin 14, (windowRow j).negativeCount = 0 ↔ j = 0 := by decide +kernel
  exact h i

theorem windowRow_lower_lt_upper (i : Fin 14) : (windowRow i).lower < (windowRow i).upper := by
  change ((windowRow i).lowerCent : ℚ)/100 < ((windowRow i).upperCent : ℚ)/100
  exact div_lt_div_of_pos_right (by exact_mod_cast (windowRow_data_bounds i).1) (by norm_num)

theorem windowRow_gamma1_range (i : Fin 14) : 0 ≤ (windowRow i).gamma1 ∧ (windowRow i).gamma1 ≤ 1 := by
  have h : ((windowRow i).gamma1Twice : ℚ) ≤ 2 := by exact_mod_cast (windowRow_data_bounds i).2.2.1
  unfold WindowRow.gamma1
  exact ⟨by positivity, by linarith only [h]⟩

theorem windowRow_gamma2_range (i : Fin 14) : 0 ≤ (windowRow i).gamma2 ∧ (windowRow i).gamma2 ≤ 1 := by
  have h : ((windowRow i).gamma2Twice : ℚ) ≤ 2 := by exact_mod_cast (windowRow_data_bounds i).2.2.2.1
  unfold WindowRow.gamma2
  exact ⟨by positivity, by linarith only [h]⟩

theorem windowRow_upper_le (i : Fin 14) : (windowRow i).upper ≤ 149/10 := by
  have h : ((windowRow i).upperCent : ℚ) ≤ 1490 := by exact_mod_cast (windowRow_data_bounds i).2.1
  unfold WindowRow.upper
  linarith only [h]

theorem windowRow_pivot_bounds_pos (i : Fin 14) :
    0 < (windowRow i).upperPivotBound ∧ 0 < (windowRow i).lowerPivotBound := by
  have h := (windowRow_data_bounds i).2.2.2.2.2.2
  exact ⟨div_pos (by exact_mod_cast h.1) (by norm_num),
    div_pos (by exact_mod_cast h.2) (by norm_num)⟩

theorem windowRow_adjacent (i : Fin 13) :
    (windowRow i.succ).lower = (windowRow i.castSucc).upper := by
  have h : ∀ j : Fin 13, (windowRow j.succ).lowerCent = (windowRow j.castSucc).upperCent := by
    decide +kernel
  unfold WindowRow.lower WindowRow.upper
  rw [h i]

theorem windowRow_certifiedLower_first : (windowRow 0).certifiedLower = 0 := by decide +kernel

theorem windowRow_certifiedLower_succ (i : Fin 13) :
    (windowRow i.succ).certifiedLower = (windowRow i.castSucc).upper := by
  unfold WindowRow.certifiedLower
  rw [ite_eq_right (fun h => Fin.succ_ne_zero i ((windowRow_negativeCount_zero_iff _).mp h))]
  exact windowRow_adjacent i

theorem windowRow_last_upper : (windowRow (Fin.last 13)).upper = 149/10 := by decide +kernel

/-- Every normalized energy in the closed Class 52 window lies in one
of the fourteen certified intervals, including their common endpoints. -/
theorem windowTable_mem_iff (e : ℝ) :
    (∃ i : Fin 14, e ∈ (windowRow i).certifiedInterval) ↔ e ∈ Icc (0 : ℝ) (149/10) := by
  constructor
  · rintro ⟨i, hi⟩
    have hu : ((windowRow i).upper : ℝ) ≤ ((149/10 : ℚ) : ℝ) := by
      exact_mod_cast windowRow_upper_le i
    norm_num at hu
    exact ⟨(by exact_mod_cast (windowRow i).certifiedLower_nonneg : (0 : ℝ) ≤ _).trans hi.1,
      hi.2.trans hu⟩
  · intro he
    by_contra hn
    have hAbove (i : Fin 14) : ((windowRow i).upper : ℝ) < e := by
      induction i using Fin.induction with
      | zero =>
        apply lt_of_not_ge
        intro h
        apply hn
        refine ⟨0, ?_⟩
        rw [WindowRow.certifiedInterval, windowRow_certifiedLower_first, Rat.cast_zero]
        exact ⟨he.1, h⟩
      | succ i ih =>
        apply lt_of_not_ge
        intro h
        apply hn
        refine ⟨i.succ, ?_⟩
        rw [WindowRow.certifiedInterval, windowRow_certifiedLower_succ]
        exact ⟨ih.le, h⟩
    have h := hAbove (Fin.last 13)
    rw [windowRow_last_upper] at h
    norm_num at h
    exact (not_lt_of_ge he.2) h

/-- Rowwise physical omissions cover the desired single connected energy
window after converting the exact normalized endpoints to physical energy. -/
theorem noFlatOn_Class52_of_windowRows
    (hRows : ∀ i : Fin 14, ∀ e ∈ (windowRow i).certifiedInterval,
      ∃ k, ¬ Present tensor.field k (Real.pi^2*e)) :
    NoFlatOn tensor.field (Icc 0 ((149/10 : ℝ)*Real.pi^2)) := by
  intro E hE
  have hp : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  let e := E/Real.pi^2
  have he : e ∈ Icc (0 : ℝ) (149/10) :=
    ⟨div_nonneg hE.1 hp.le, (div_le_iff₀ hp).mpr hE.2⟩
  obtain ⟨i, hi⟩ := (windowTable_mem_iff e).mpr he
  have hScale : Real.pi^2*e = E := by dsimp [e]; field_simp
  simpa only [hScale] using hRows i e hi

end PeriodicAcoustic.Class52
