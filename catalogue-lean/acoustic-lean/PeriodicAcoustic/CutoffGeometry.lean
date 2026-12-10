import PeriodicAcoustic.CoupledResidual
import Mathlib.Algebra.Order.Group.MinMax

/-! Estimates for cutoffs applied to finite-range Fourier matrices. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

/-- The lattice ℓ¹ radius, in units of the mode index. -/
def modeRadius (n : Index) : ℝ := ∑ j, |(n j : ℝ)|

theorem modeRadius_nonneg (n : Index) : 0 ≤ modeRadius n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coord_abs_le_modeRadius (n : Index) (j : Fin 3) :
    |(n j : ℝ)| ≤ modeRadius n :=
  Finset.single_le_sum (fun i _ => abs_nonneg (n i : ℝ)) (Finset.mem_univ j)

theorem modeRadius_sub_bound (m n : Index) :
    |modeRadius m - modeRadius n| ≤ modeRadius (m - n) := by
  unfold modeRadius
  rw [← Finset.sum_sub_distrib]
  refine Finset.abs_sum_le_sum_abs .. |>.trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [Pi.sub_apply, Int.cast_sub]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- Taper linearly from one at radius R to zero at radius 2R. -/
def modeCutoff (R : ℕ) (n : Index) : ℝ := min 1 (max 0 (2 - modeRadius n / R))

theorem modeCutoff_nonneg (R : ℕ) (n : Index) : 0 ≤ modeCutoff R n :=
  le_min zero_le_one (le_max_left _ _)

theorem modeCutoff_le_one (R : ℕ) (n : Index) : modeCutoff R n ≤ 1 :=
  min_le_left _ _

theorem modeCutoff_eq_one {R : ℕ} (hR : 0 < R) {n : Index}
    (hn : modeRadius n ≤ R) : modeCutoff R n = 1 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hh : modeRadius n / R ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hn)
  exact min_eq_left ((by linarith : (1 : ℝ) ≤ 2 - modeRadius n / R).trans (le_max_right _ _))

theorem modeCutoff_eq_zero {R : ℕ} (hR : 0 < R) {n : Index}
    (hn : 2 * (R : ℝ) ≤ modeRadius n) : modeCutoff R n = 0 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hh : 2 ≤ modeRadius n / R := (le_div_iff₀ hr).mpr hn
  unfold modeCutoff
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem modeCutoff_zero_outside {R : ℕ} (hR : 0 < R) {n : Index}
    (hn : n ∉ modeCube (2 * R)) : modeCutoff R n = 0 := by
  refine modeCutoff_eq_zero hR ?_
  obtain ⟨j, hj⟩ : ∃ j, n j ∉ Finset.Icc (-(↑(2 * R) : ℤ)) ↑(2 * R) := by
    simpa only [modeCube, Fintype.mem_piFinset, not_forall] using hn
  have hj' : (↑(2 * R) : ℤ) ≤ |n j| := by
    have hn' : ¬|n j| ≤ (↑(2 * R) : ℤ) := by
      simpa only [Finset.mem_Icc, abs_le] using hj
    exact le_of_lt (lt_of_not_ge hn')
  have hj'' : 2 * (R : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast hj'
  exact hj''.trans (coord_abs_le_modeRadius n j)

theorem modeCutoff_lipschitz {R : ℕ} (hR : 0 < R) (m n : Index) :
    |modeCutoff R m - modeCutoff R n| ≤ modeRadius (m - n) / R := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  let xm : ℝ := 2 - modeRadius m / R
  let xn : ℝ := 2 - modeRadius n / R
  change |min 1 (max 0 xm) - min 1 (max 0 xn)| ≤ _
  rw [min_comm 1, min_comm 1, max_comm 0, max_comm 0]
  have hmin := abs_min_sub_min_le_max (max xm 0) 1 (max xn 0) 1
  simp only [sub_self, abs_zero] at hmin
  rw [max_eq_left (abs_nonneg (max xm 0 - max xn 0))] at hmin
  refine hmin.trans ((abs_max_sub_max_le_abs xm xn 0).trans ?_)
  have he : xm - xn = (modeRadius n - modeRadius m) / R := by
    dsimp [xm, xn]
    rw [sub_div]
    ring
  rw [he, abs_div, abs_of_pos hr, abs_sub_comm (modeRadius n)]
  exact div_le_div_of_nonneg_right (modeRadius_sub_bound m n) hr.le

/-- Even if the entries of a matrix grow quadratically in the radius, the
squared difference of cutoff values produces uniformly bounded entries. -/
theorem norm_mul_cutoff_sub_sq_le (H : Index → Index → ℂ) {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hgrowth : ∀ m n, ‖H m n‖ ≤ B * (1 + modeRadius m) * (1 + modeRadius n))
    (hjump : ∀ m n, H m n ≠ 0 → modeRadius (m - n) ≤ D)
    {R : ℕ} (hR : 0 < R) (m n : Index) :
    ‖H m n‖ * (modeCutoff R m - modeCutoff R n)^2 ≤ B * (3 + D)^2 * D^2 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  by_cases hz : H m n = 0
  · rw [hz, norm_zero, zero_mul]
    positivity
  by_cases hsame : modeCutoff R m = modeCutoff R n
  · rw [hsame, sub_self]
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (show 0 ≤ B * (3 + D)^2 * D^2 by positivity)
  have hd := hjump _ _ hz
  have hdif := (modeRadius_sub_bound m n).trans hd
  have hsmall : modeRadius m ≤ 2 * R ∨ modeRadius n ≤ 2 * R := by
    by_contra! h
    exact hsame ((modeCutoff_eq_zero hR h.1.le).trans (modeCutoff_eq_zero hR h.2.le).symm)
  have hrad : modeRadius m ≤ 2 * R + D ∧ modeRadius n ≤ 2 * R + D := by
    have hh := abs_le.mp hdif
    rcases hsmall with hm | hn <;> constructor <;> linarith
  have hscale : 1 + 2 * (R : ℝ) + D ≤ (3 + D) * R := by
    nlinarith only [hr', mul_nonneg hD (sub_nonneg.mpr hr')]
  have hgm : 1 + modeRadius m ≤ (3 + D) * R :=
    (show 1 + modeRadius m ≤ 1 + 2 * (R : ℝ) + D by linarith [hrad.1]).trans hscale
  have hgn : 1 + modeRadius n ≤ (3 + D) * R :=
    (show 1 + modeRadius n ≤ 1 + 2 * (R : ℝ) + D by linarith [hrad.2]).trans hscale
  have hnrm : ‖H m n‖ ≤ B * ((3 + D) * R)^2 := by
    calc
      _ ≤ B * (1 + modeRadius m) * (1 + modeRadius n) := hgrowth _ _
      _ ≤ B * ((3 + D) * R) * ((3 + D) * R) := by
        have hnn : 0 ≤ 1 + modeRadius n := by linarith [modeRadius_nonneg n]
        gcongr
      _ = _ := by ring
  have hcut := (modeCutoff_lipschitz hR m n).trans (div_le_div_of_nonneg_right hd hr.le)
  have hsq : (modeCutoff R m - modeCutoff R n)^2 ≤ (D / R)^2 := by
    rw [← sq_abs (modeCutoff R m - modeCutoff R n)]
    exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hD hr.le)).mpr hcut
  calc
    _ ≤ (B * ((3 + D) * R)^2) * (D / R)^2 :=
      mul_le_mul hnrm hsq (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- Finite row degree turns the entry bounds into uniform row sums, including
sums restricted to arbitrary auxiliary finite sets. -/
theorem finite_range_cutoff_sum (H : Index → Index → ℂ) (S : Index → Finset Index)
    (N : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hgrowth : ∀ m n, ‖H m n‖ ≤ B * (1 + modeRadius m) * (1 + modeRadius n))
    (hjump : ∀ m n, H m n ≠ 0 → modeRadius (m - n) ≤ D)
    (hS : ∀ m n, H m n ≠ 0 → m ∈ S n) (hN : ∀ n, (S n).card ≤ N)
    {R : ℕ} (hR : 0 < R) (n : Index) (T : Finset Index) :
    ∑ m ∈ T, ‖H m n‖ * (modeCutoff R m - modeCutoff R n)^2 ≤
      N * (B * (3 + D)^2 * D^2) := by
  let f : Index → ℝ := fun m => ‖H m n‖ * (modeCutoff R m - modeCutoff R n)^2
  have hsum : ∑ m ∈ T ∩ S n, f m = ∑ m ∈ T, f m := by
    refine Finset.sum_subset (Finset.inter_subset_left) ?_
    intro m hm hms
    have hz : H m n = 0 := by
      by_contra! hnz
      exact hms (Finset.mem_inter.mpr ⟨hm, hS m n hnz⟩)
    simp [f, hz]
  change ∑ m ∈ T, f m ≤ _
  rw [← hsum]
  calc
    _ ≤ ∑ _m ∈ T ∩ S n, B * (3 + D)^2 * D^2 :=
      Finset.sum_le_sum fun m _ => norm_mul_cutoff_sub_sq_le H hB hD hgrowth hjump hR m n
    _ = ((T ∩ S n).card : ℝ) * (B * (3 + D)^2 * D^2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (hN n))
      (by positivity)

theorem mem_outgoing_iff_sub (A : TrigTensor) (m n : Index) :
    m ∈ A.outgoing n ↔ m - n ∈ A.outgoing 0 := by
  simp only [TrigTensor.outgoing, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    add_zero, sub_eq_zero, eq_sub_iff_add_eq]

private theorem coefficient_zero_outside (A : TrigTensor) (h : Index)
    (hh : h ∉ A.outgoing 0) (i j : Fin 3) : A.coefficient h i j = 0 := by
  refine A.coefficient_eq_zero_of_outside h i j ?_ ?_ ?_
  · rintro rfl
    exact hh (Finset.mem_insert_self _ _)
  · intro hp
    exact hh (by
      simp only [TrigTensor.outgoing, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        add_zero]
      exact Or.inr (Or.inl ⟨_, hp, rfl⟩))
  · intro hn
    exact hh (by
      simp only [TrigTensor.outgoing, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        add_zero]
      exact Or.inr (Or.inr ⟨_, hn, neg_neg _⟩))

/-- The shifted dimensionless matrix, including its energy diagonal. -/
def TrigTensor.shiftedEntry (A : TrigTensor) (q : Phase) (s : ℝ) (m n : Index) : ℂ :=
  A.normalizedEntry q m n - (if m = n then (s : ℂ) else 0)

theorem TrigTensor.shiftedEntry_zero_outside (A : TrigTensor) (q : Phase) (s : ℝ)
    {m n : Index} (hm : m ∉ A.outgoing n) : A.shiftedEntry q s m n = 0 := by
  have hs : m - n ∉ A.outgoing 0 := fun h => hm ((mem_outgoing_iff_sub _ _ _).mpr h)
  have hmn : m ≠ n := by rintro rfl; exact hm (Finset.mem_insert_self _ _)
  simp [TrigTensor.shiftedEntry, TrigTensor.normalizedEntry, hmn, coefficient_zero_outside _ _ hs]

private theorem outgoing_card_le (A : TrigTensor) (n : Index) :
    (A.outgoing n).card ≤ 1 + 2 * A.frequencies.card := by
  unfold TrigTensor.outgoing
  have h := (Finset.card_insert_le n _).trans
    (Nat.add_le_add_right ((Finset.card_union_le
      (A.frequencies.image (fun g => g + n)) (A.frequencies.image (fun g => -g + n))).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) 1)
  omega

private def coefficientEnvelope (A : TrigTensor) : ℝ :=
  ∑ h ∈ A.outgoing 0, ∑ i, ∑ j, ‖A.coefficient h i j‖

private theorem coefficientEnvelope_nonneg (A : TrigTensor) : 0 ≤ coefficientEnvelope A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem norm_coefficient_le_envelope (A : TrigTensor) (h : Index) (i j : Fin 3) :
    ‖A.coefficient h i j‖ ≤ coefficientEnvelope A := by
  by_cases hh : h ∈ A.outgoing 0
  · have h₁ : ‖A.coefficient h i j‖ ≤ ∑ t, ‖A.coefficient h i t‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h₂ : (∑ t, ‖A.coefficient h i t‖) ≤ ∑ r, ∑ t, ‖A.coefficient h r t‖ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact h₁.trans (h₂.trans (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hh))
  · simpa [coefficient_zero_outside _ _ hh] using coefficientEnvelope_nonneg A

private theorem norm_normalizedMomentum (q : Phase) (hq : ∀ j, |q j| ≤ 1/2)
    (m : Index) (i : Fin 3) : ‖(normalizedMomentum q m i : ℂ)‖ ≤ 1 + modeRadius m := by
  rw [Complex.norm_real, Real.norm_eq_abs, normalizedMomentum]
  exact (abs_add_le _ _).trans (by linarith [coord_abs_le_modeRadius m i, hq i])

private theorem shiftedEntry_norm_le (A : TrigTensor) (q : Phase) (s : ℝ)
    (hq : ∀ j, |q j| ≤ 1/2) (m n : Index) :
    ‖A.shiftedEntry q s m n‖ ≤
      (9 * coefficientEnvelope A + |s|) * (1 + modeRadius m) * (1 + modeRadius n) := by
  let rm := 1 + modeRadius m
  let rn := 1 + modeRadius n
  let b := coefficientEnvelope A
  have hrm : 1 ≤ rm := by dsimp [rm]; linarith [modeRadius_nonneg m]
  have hrn : 1 ≤ rn := by dsimp [rn]; linarith [modeRadius_nonneg n]
  have hb : 0 ≤ b := coefficientEnvelope_nonneg A
  have he : ‖A.normalizedEntry q m n‖ ≤ 9 * b * rm * rn := by
    unfold TrigTensor.normalizedEntry
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin 3, ∑ _j : Fin 3, rm * b * rn := by
        apply Finset.sum_le_sum
        intro i _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        simp only [norm_mul]
        gcongr
        · exact norm_normalizedMomentum q hq m i
        · exact norm_coefficient_le_envelope A _ _ _
        · exact norm_normalizedMomentum q hq n j
      _ = _ := by simp; ring
  have hδ : ‖(if m = n then (s : ℂ) else 0 : ℂ)‖ ≤ |s| := by
    split <;> simp [Complex.norm_real]
  have hrs : 1 ≤ rm * rn := one_le_mul_of_one_le_of_one_le hrm hrn
  have hs : |s| ≤ |s| * (rm * rn) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrs (abs_nonneg s)
  exact (norm_sub_le _ _).trans <| calc
    _ ≤ 9 * b * rm * rn + |s| := add_le_add he hδ
    _ ≤ 9 * b * rm * rn + |s| * (rm * rn) := add_le_add_right hs _
    _ = _ := by dsimp [rm, rn, b]; ring

/-- The coupled Fourier matrix has a cutoff row-sum bound independent of the
support size. This holds for the energy-shifted matrix as well. -/
theorem TrigTensor.uniform_cutoff_sum (A : TrigTensor) (q : Phase) (s : ℝ)
    (hq : ∀ j, |q j| ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ), 0 < R → ∀ n (T : Finset Index),
      ∑ m ∈ T, ‖A.shiftedEntry q s m n‖ * (modeCutoff R m - modeCutoff R n)^2 ≤ C := by
  let B := 9 * coefficientEnvelope A + |s|
  let D := ∑ h ∈ A.outgoing 0, modeRadius h
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) (coefficientEnvelope_nonneg A)) (abs_nonneg _)
  have hD : 0 ≤ D := Finset.sum_nonneg fun h _ => modeRadius_nonneg h
  let N := 1 + 2 * A.frequencies.card
  refine ⟨N * (B * (3+D)^2 * D^2), by positivity, ?_⟩
  intro R hR n T
  refine finite_range_cutoff_sum _ A.outgoing N hB hD (shiftedEntry_norm_le A q s hq) ?_ ?_
    (outgoing_card_le A) hR n T
  · intro i j hh
    have hm : i ∈ A.outgoing j := by
      by_contra hn
      exact hh (A.shiftedEntry_zero_outside q s hn)
    exact Finset.single_le_sum (fun h _ => modeRadius_nonneg h)
      ((mem_outgoing_iff_sub A i j).mp hm)
  · intro i j hh
    by_contra hn
    exact hh (A.shiftedEntry_zero_outside q s hn)

end PeriodicAcoustic
