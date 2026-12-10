import PeriodicAcoustic.Example
import PeriodicAcoustic.CoupledResidual
import PeriodicAcoustic.RationalResidual

/-! An exact 27-column residual for a nonconstant tensor at the physical
energy 12π². The cosine perturbation acts only in the first direction. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.RisingExample

abbrev e := Example.axialFrequency

/-- Its first diagonal entry is 2+(1/10)cos(2πx₁); the other two equal 2. -/
def data : RationalTensor where
  frequencies := {e}
  background i j := if i = j then 2 else 0
  amplitude _ i j := if i = 0 ∧ j = 0 then 1/20 else 0
  background_symm i j := by simp [eq_comm]
  amplitude_symm _ _ i j := by simp [and_comm]

abbrev tensor := data.toTrig

theorem tensor_floor : RealElliptic tensor.field (19/10) := by
  intro x v
  have hc : -1 ≤ (mFourier e x).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans
      ((mFourier e).norm_coe_le_norm x |>.trans_eq mFourier_norm))).1
  simp [tensor, RationalTensor.toTrig, data, TrigTensor.field, Fin.sum_univ_three, Complex.mul_re]
  nlinarith only [mul_nonneg (show 0 ≤ 1 + (mFourier e x).re by linarith)
    (sq_nonneg (v 0)), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The signed rectangular box containing all rows reached by the cube. -/
def rowBox : Finset Index :=
  Fintype.piFinset fun i : Fin 3 =>
    RationalTensor.coordRange (if i = 0 then 2 else 1)

def divisor (n : Index) : ℚ := 2 * (∑ i, (n i : ℚ)^2) - 3

def trialQ (j n : Index) : ℚ := if j = n then (divisor n)⁻¹ else 0

def trial (j n : Index) : ℂ := (trialQ j n : ℂ)

abbrev entryQ := data.normalizedEntry 0

private theorem zero_phase : RationalTensor.realPhase 0 = 0 := by
  funext i
  simp [RationalTensor.realPhase]

private theorem entryQ_cast (m n : Index) :
    tensor.normalizedEntry 0 m n = (entryQ m n : ℂ) := by
  simpa only [zero_phase] using data.normalizedEntry_cast 0 m n

def residualQ (m n : Index) : ℚ :=
  (entryQ m n - (if m = n then 3 else 0)) * (divisor n)⁻¹ - (if m = n then 1 else 0)

/-- This is an entrywise identity for every lattice row, including exterior rows. -/
theorem residualQ_cast (m n : Index) (hn : n ∈ modeCube 1) :
    tensor.residual 0 3 (modeCube 1) trial m n = (residualQ m n : ℂ) := by
  classical
  unfold TrigTensor.residual
  rw [Finset.sum_eq_single_of_mem n hn (fun j _ hj => by simp [trial, trialQ, hj])]
  by_cases he : m = n <;> simp [trial, trialQ, entryQ_cast, residualQ, he]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem rational_sum :
    (∑ n ∈ modeCube 1, ∑ m ∈ rowBox, residualQ m n ^ 2) = 49/450 := by
  decide +kernel

private theorem diagonal_zero : ∀ n ∈ modeCube 1, residualQ n n = 0 := by decide +kernel

private theorem inverse_sum :
    (∑ n ∈ modeCube 1, ((divisor n)⁻¹)^2) = 19 := by decide +kernel

private theorem cube_subset_box : modeCube 1 ⊆ rowBox := by decide +kernel

/-- Holding the trial at its energy-3 value adds a diagonal correction. -/
theorem residual_at (s : ℝ) (m n : Index) (hn : n ∈ modeCube 1) :
    tensor.residual 0 s (modeCube 1) trial m n =
    (residualQ m n : ℂ) +
      (if m = n then ((3-s : ℝ) : ℂ) * (((divisor n)⁻¹ : ℚ) : ℂ) else 0) := by
  classical
  unfold TrigTensor.residual
  rw [Finset.sum_eq_single_of_mem n hn (fun j _ hj => by simp [trial, trialQ, hj])]
  by_cases he : m = n <;> simp [trial, trialQ, entryQ_cast, residualQ, he]
  ring

private theorem norm_formula (s : ℝ) (m n : Index) (hn : n ∈ modeCube 1) :
    ‖tensor.residual 0 s (modeCube 1) trial m n‖ ^ 2 =
      ((residualQ m n ^ 2 : ℚ) : ℝ) +
        if m = n then (s-3)^2 * ((((divisor n)⁻¹)^2 : ℚ) : ℝ) else 0 := by
  rw [residual_at s m n hn]
  by_cases he : m = n
  · subst m
    simp only [ite_true, diagonal_zero n hn, Rat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add, norm_mul, Complex.norm_real, Complex.norm_ratCast, mul_pow, Real.norm_eq_abs,
      sq_abs, Rat.cast_pow]
    ring
  · simp [he, Complex.norm_ratCast, sq_abs]

/-- Exact squared Frobenius norm, including the exterior rows, at every real energy. -/
theorem frobenius_formula (s : ℝ) :
    (∑ n ∈ modeCube 1, ∑ m ∈ rowBox, ‖tensor.residual 0 s (modeCube 1) trial m n‖^2)
      = 49/450 + 19*(s-3)^2 := by
  calc
    _ = ∑ n ∈ modeCube 1, ((∑ m ∈ rowBox, ((residualQ m n ^ 2 : ℚ) : ℝ)) +
          (s-3)^2 * ((((divisor n)⁻¹)^2 : ℚ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp_rw [norm_formula s _ n hn, Finset.sum_add_distrib]
      simp [cube_subset_box hn]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hb : (∑ n ∈ modeCube 1, ∑ m ∈ rowBox, ((residualQ m n ^ 2 : ℚ) : ℝ))
          = 49/450 := by
        norm_cast
        rw [rational_sum]
        norm_num
      have hi : (∑ n ∈ modeCube 1, ((((divisor n)⁻¹)^2 : ℚ) : ℝ))
          = 19 := by exact_mod_cast inverse_sum
      rw [hb, hi]
      ring

theorem all_rows_in_box : tensor.residualRows (modeCube 1) (modeCube 1) ⊆ rowBox := by
  decide +kernel

/-- Checking only the trial cube loses genuinely outgoing rows. -/
theorem trial_cube_misses_rows : ¬ tensor.residualRows (modeCube 1) (modeCube 1) ⊆ modeCube 1 := by
  decide +kernel

theorem nonzero_harmonic : tensor.coefficient e 0 0 = 1/20 := by
  rw [data.coefficient_cast, show data.coefficient e 0 0 = 1/20 by decide +kernel]
  norm_num

/-- The exact acceptance region for this fixed trial and the floor 19/10. -/
theorem omitted_of_quadratic (s : ℝ)
    (hs : s < (171/40)*(1 - (49/450 + 19*(s-3)^2))) :
    ¬ Present tensor.field 0 (4 * Real.pi^2 * s) := by
  have h := tensor.omitted_of_residual 0 s (19/10) 1 (modeCube 1) rowBox trial
    (by norm_num) tensor_floor (by intro j; norm_num) all_rows_in_box
  have hp : physicalPhase 0 = 0 := by funext j; simp [physicalPhase]
  rw [hp] at h
  apply h
  rw [frobenius_formula]
  convert hs using 1
  norm_num

/-- A closed interval strictly inside the exact quadratic acceptance region. -/
theorem omitted_interval (s : ℝ) (hl : 289383/100000 ≤ s) (hu : s ≤ 309386/100000) :
    ¬ Present tensor.field 0 (4 * Real.pi^2 * s) := by
  apply omitted_of_quadratic
  nlinarith only [hl, hu, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem noFlatOn_certifiedInterval : NoFlatOn tensor.field (Set.Icc
    (4 * Real.pi^2 * (289383/100000)) (4 * Real.pi^2 * (309386/100000))) := by
  intro E hE
  let c : ℝ := 4 * Real.pi^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hl : 289383/100000 ≤ E/c := (le_div_iff₀ hc).mpr (by simpa [c, mul_comm] using hE.1)
  have hu : E/c ≤ 309386/100000 := (div_le_iff₀ hc).mpr (by simpa [c, mul_comm] using hE.2)
  have h := omitted_interval (E/c) hl hu
  refine ⟨0, ?_⟩
  have hscale : 4 * Real.pi^2 * (E/c) = E := by
    change c * (E/c) = E
    field_simp
  rwa [hscale] at h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem benchmark_passes :
    data.passes 0 3 (19/10) 1 (RationalTensor.cube 1) rowBox trialQ = true := by
  decide +kernel

theorem missing_rows_rejected :
    data.passes 0 3 (19/10) 1 (RationalTensor.cube 1) (RationalTensor.cube 1) trialQ = false := by
  decide +kernel

end PeriodicAcoustic.RisingExample
