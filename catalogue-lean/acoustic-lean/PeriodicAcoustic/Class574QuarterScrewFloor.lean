import PeriodicAcoustic.ConstantTensor
import PeriodicAcoustic.FreeShellComparison
import Mathlib.Analysis.Real.Cardinality

/-! The sharp free comparison for the quarter-screw threshold in Class 574.
Phases are divided by π and energies by π². -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class574

attribute [local instance] circleHaarMeasureSpace

/-- An energy present in at least one sector at each phase is present in
all sectors if each exceptional set is countable or persistent and phase
translation cycles transitively through the sectors. -/
theorem allSectors_present_of_cyclic_cover {ι : Type*} [Fintype ι] (σ : ι → ι)
    (htransitive : ∀ i j, ∃ n : ℕ, (σ^[n]) i = j) (T : ℝ) (present : ι → Set ℝ)
    (hdiscrete : ∀ i, (present i).Countable ∨ ∀ t : ℝ, t ∈ present i)
    (hcover : ∀ t : ℝ, ∃ i, t ∈ present i)
    (hcycle : ∀ i t, t ∈ present i ↔ t+T ∈ present (σ i)) : ∀ i t, t ∈ present i := by
  have hpersist : ∃ i : ι, ∀ t : ℝ, t ∈ present i := by
    by_contra h
    have hcount (i : ι) : (present i).Countable := (hdiscrete i).resolve_right fun hi => h ⟨i,hi⟩
    have hAll : (Set.univ : Set ℝ).Countable := (Set.countable_iUnion hcount).mono fun t _ =>
      Set.mem_iUnion.mpr (hcover t)
    exact Set.not_countable_univ hAll
  obtain ⟨i,hi⟩ := hpersist
  have hstep {j : ι} (h : ∀ t : ℝ, t ∈ present j) (t : ℝ) : t ∈ present (σ j) := by
    simpa only [sub_add_cancel] using (hcycle j (t-T)).mp (h (t-T))
  have hIter (n : ℕ) : ∀ t : ℝ, t ∈ present ((σ^[n]) i) := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [Function.iterate_succ',Function.comp_apply]
      exact hstep ih
  intro j t
  obtain ⟨n,rfl⟩ := htransitive i j
  exact hIter n t

/-- The axial labels of a pure angular constant are in congruence class 2.
Every nonconstant angular orbit supplies this character. -/
def allowedSectorTwoMode (n : Index) : Prop :=
  n 1 = 0 → n 2 = 0 → n 0 % 4 = 2

def axialAngularEnergy (a c x : ℝ) (n : Index) : ℝ :=
  a * (2 * (n 0 : ℝ) + x)^2 + 4*c*((n 1 : ℝ)^2 + (n 2 : ℝ)^2)

def sectorTwoFloor (a c x : ℝ) : ℝ := min (a*(4-x)^2) (a*x^2+4*c)

private theorem sq_shift_ge_sq {n : ℤ} {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x^2 ≤ (2*(n : ℝ)+x)^2 := by
  by_cases hn : 0 ≤ n
  · have hnc : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : x ≤ 2*(n : ℝ)+x := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ x + (2*(n : ℝ)+x) by linarith)]
  · have hn' : n ≤ -1 := by omega
    have hnc : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    have hle : x ≤ -(2*(n : ℝ)+x) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ x - (2*(n : ℝ)+x) by linarith)]

private theorem sq_shift_mod_four {n : ℤ} (hn : n % 4 = 2) {x : ℝ} (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) : (4-x)^2 ≤ (2*(n : ℝ)+x)^2 := by
  have hsplit : n ≤ -2 ∨ 2 ≤ n := by omega
  rcases hsplit with hm | hm
  · have hmc : (n : ℝ) ≤ -2 := by exact_mod_cast hm
    have hle : 4-x ≤ -(2*(n : ℝ)+x) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (4-x) - (2*(n : ℝ)+x) by linarith)]
  · have hmc : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hle : 4-x ≤ 2*(n : ℝ)+x := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (4-x) + (2*(n : ℝ)+x) by linarith)]

private theorem integer_sq_ge_one {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ)^2 := by
  have hsplit : n ≤ -1 ∨ 1 ≤ n := by omega
  rcases hsplit with hn' | hn'
  · have hc : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    nlinarith [mul_nonneg (show 0 ≤ -(n : ℝ)-1 by linarith) (show 0 ≤ -(n : ℝ)+1 by linarith)]
  · have hc : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith) (show 0 ≤ (n : ℝ)+1 by linarith)]

theorem sectorTwoFloor_le_energy {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {n : Index} (hn : allowedSectorTwoMode n) :
    sectorTwoFloor a c x ≤ axialAngularEnergy a c x n := by
  by_cases h₁ : n 1 = 0
  · by_cases h₂ : n 2 = 0
    · refine (min_le_left _ _).trans ?_
      simpa only [axialAngularEnergy,h₁,h₂,Int.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
        add_zero,mul_zero] using mul_le_mul_of_nonneg_left (sq_shift_mod_four (hn h₁ h₂) hx₀ hx₁) ha
    · apply (min_le_right _ _).trans
      have hAngular : (1 : ℝ) ≤ (n 1 : ℝ)^2 + (n 2 : ℝ)^2 :=
        (integer_sq_ge_one h₂).trans (le_add_of_nonneg_left (sq_nonneg (n 1 : ℝ)))
      have hc' : 0 ≤ 4*c := by positivity
      have hAngular' := mul_le_mul_of_nonneg_left hAngular hc'
      rw [mul_one] at hAngular'
      exact add_le_add (mul_le_mul_of_nonneg_left (sq_shift_ge_sq (n := n 0) hx₀ hx₁) ha) hAngular'
  · apply (min_le_right _ _).trans
    have hAngular : (1 : ℝ) ≤ (n 1 : ℝ)^2 + (n 2 : ℝ)^2 :=
      (integer_sq_ge_one h₁).trans (le_add_of_nonneg_right (sq_nonneg (n 2 : ℝ)))
    have hc' : 0 ≤ 4*c := by positivity
    have hAngular' := mul_le_mul_of_nonneg_left hAngular hc'
    rw [mul_one] at hAngular'
    exact add_le_add (mul_le_mul_of_nonneg_left (sq_shift_ge_sq (n := n 0) hx₀ hx₁) ha) hAngular'

/-- A pure axial mode and one shortest angular orbit give the two exact
candidate energies. This is an exact calculation on the allowed labels. -/
theorem exists_sectorTwoMode_at_floor (a c x : ℝ) :
    ∃ n : Index, allowedSectorTwoMode n ∧ axialAngularEnergy a c x n = sectorTwoFloor a c x := by
  by_cases h : a*(4-x)^2 ≤ a*x^2 + 4*c
  · refine ⟨![-2,0,0],by unfold allowedSectorTwoMode; decide,?_⟩
    rw [sectorTwoFloor,min_eq_left h]
    change a * (2 * ((-2 : ℤ) : ℝ) + x)^2 + 4*c*(((0 : ℤ) : ℝ)^2 + ((0 : ℤ) : ℝ)^2) = _
    push_cast
    ring
  · refine ⟨![0,1,0],by unfold allowedSectorTwoMode; decide,?_⟩
    rw [sectorTwoFloor,min_eq_right (le_of_not_ge h)]
    change a * (2 * ((0 : ℤ) : ℝ) + x)^2 + 4*c*(((1 : ℤ) : ℝ)^2 + ((0 : ℤ) : ℝ)^2) = _
    norm_num

def optimalSectorTwoPhase (a c : ℝ) : ℝ :=
  if c ≤ 2*a then 1 else if c ≤ 4*a then 2-c/(2*a) else 0

def optimalSectorTwoFloor (a c : ℝ) : ℝ :=
  if c ≤ 2*a then a + 4*c else if c ≤ 4*a then a*(2+c/(2*a))^2 else 16*a

private theorem square_decreases {x y : ℝ} (h₀ : x ≤ y) (h₁ : y ≤ 1) : (4-y)^2 ≤ (4-x)^2 := by
  have hp : 0 ≤ 4-y := by linarith
  have hle : 4-y ≤ 4-x := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (4-x)+(4-y) by linarith)]

private theorem square_increases {x y : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ y) : x^2 ≤ y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ x+y by linarith)]

/-- The quarter-screw sector comparison is optimized over the entire
axial-phase interval. The two thresholds occur exactly at 2a and 4a. -/
theorem optimalSectorTwoFloor_spec {a c : ℝ} (ha : 0 < a) :
    optimalSectorTwoPhase a c ∈ Set.Icc (0 : ℝ) 1 ∧
    sectorTwoFloor a c (optimalSectorTwoPhase a c) = optimalSectorTwoFloor a c ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, sectorTwoFloor a c x ≤ optimalSectorTwoFloor a c := by
  unfold optimalSectorTwoPhase optimalSectorTwoFloor
  split_ifs with hc hc'
  · have hone : a*(1 : ℝ)^2+4*c ≤ a*(4-1)^2 := by nlinarith
    refine ⟨⟨zero_le_one,le_rfl⟩,?_,fun x hx => ?_⟩
    · rw [sectorTwoFloor,min_eq_right hone]; ring
    · calc
        sectorTwoFloor a c x ≤ a*x^2+4*c := min_le_right _ _
        _ ≤ a+4*c := by
          simpa only [one_pow,mul_one] using add_le_add_left
            (mul_le_mul_of_nonneg_left (square_increases hx.1 hx.2) ha.le) (4*c)
  · let s : ℝ := 2-c/(2*a)
    have hdiv₁ : 1 ≤ c/(2*a) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hdiv₂ : c/(2*a) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
    have hsEq : a*(4-s)^2 = a*s^2+4*c := by
      dsimp only [s]
      field_simp
      ring
    have htarget : a*(4-s)^2 = a*(2+c/(2*a))^2 := by
      congr 2
      dsimp [s]
      ring
    refine ⟨hs,?_,fun x hx => ?_⟩
    · change sectorTwoFloor a c s = _
      rw [sectorTwoFloor,hsEq,min_self,← hsEq,htarget]
    · rw [← htarget]
      by_cases hxs : x ≤ s
      · calc
          sectorTwoFloor a c x ≤ a*x^2+4*c := min_le_right _ _
          _ ≤ a*s^2+4*c := add_le_add_left
            (mul_le_mul_of_nonneg_left (square_increases hx.1 hxs) ha.le) _
          _ = a*(4-s)^2 := hsEq.symm
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          (square_decreases (le_of_not_ge hxs) hx.2) ha.le)
  · have hzero : a*(4-0)^2 ≤ a*(0 : ℝ)^2+4*c := by nlinarith
    refine ⟨⟨le_rfl,zero_le_one⟩,?_,fun x hx => ?_⟩
    · rw [sectorTwoFloor,min_eq_left hzero]; ring
    · exact (min_le_left _ _).trans (by
        simpa only [sub_zero] using (mul_le_mul_of_nonneg_left (square_decreases hx.1 hx.2) ha.le).trans_eq (by ring))

theorem optimalSectorTwoFloor_unit : optimalSectorTwoFloor 1 1 = 5 := by
  norm_num [optimalSectorTwoFloor]

def axialHalfPhase : Phase := ![Real.pi,0,0]

theorem axialHalf_modeWeight (n : Index) :
    modeWeight axialHalfPhase n = Real.pi^2 * axialAngularEnergy 1 1 1 n := by
  simp only [modeWeight,momentum,Fin.sum_univ_three,axialAngularEnergy,axialHalfPhase]
  change (2*Real.pi*(n 0 : ℝ)+Real.pi)^2 +
      (2*Real.pi*(n 1 : ℝ)+0)^2 + (2*Real.pi*(n 2 : ℝ)+0)^2 = _
  ring

/-- At half phase, the physical fibre energy of any nonzero weak state
having sector-two support is at least (5\pi^2) under (A\ge I). -/
theorem energy_ge_five_pi_sq_of_sectorTwo_support {A : Field} (hA : BoundedField A)
    (hell : RealElliptic A 1) {E : ℝ} (u : FormVector axialHalfPhase) (hu : u.val ≠ 0)
    (hsector : ∀ n, ¬ allowedSectorTwoMode n → mFourierCoeff u.val n = 0)
    (hweak : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) : 5*Real.pi^2 ≤ E := by
  have hbase (n : Index) (hn : allowedSectorTwoMode n) : 5*Real.pi^2 ≤ modeWeight axialHalfPhase n := by
    rw [axialHalf_modeWeight,mul_comm (5 : ℝ)]
    have he := sectorTwoFloor_le_energy (a := 1) (c := 1) (x := 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl hn
    have hf : sectorTwoFloor 1 1 1 = 5 := by norm_num [sectorTwoFloor]
    rw [hf] at he
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hkin : (5*Real.pi^2) * mass (mFourierCoeff u.val) ≤ kinetic axialHalfPhase (mFourierCoeff u.val) := by
    rw [kinetic,mass,← tsum_mul_left]
    apply Summable.tsum_le_tsum _ ((hasSum_sq_mFourierCoeff u.val).summable.mul_left _)
      (gradient_parseval axialHalfPhase u.val u.grad u.grad_coeff).summable
    intro n
    by_cases hn : allowedSectorTwoMode n
    · exact mul_le_mul_of_nonneg_right (hbase n hn) (sq_nonneg _)
    · simp only [hsector n hn,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,le_refl]
  have hE := weak_solution_energy_bound hA hell u hweak
  rw [one_mul] at hE
  have hm : 0 < mass (mFourierCoeff u.val) := by
    rw [mass_eq_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact le_of_mul_le_mul_right (hkin.trans hE) hm

end PeriodicAcoustic.Class574
