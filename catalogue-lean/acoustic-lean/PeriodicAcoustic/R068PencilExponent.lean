import PeriodicAcoustic.R068NearbyShell

/-! A finite real waveform pencil has locally stable scalar Floquet
exponent at every coefficient vector with strictly positive waveform. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic.Remark068

variable {J : Type*} [Fintype J]

/-- The waveform obtained from one finite joint symbol or eigenlabel tuple. -/
def finiteWaveform (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ) (z : J → ℝ) (t : ℝ) : ℝ :=
  base t + ∑ j, z j * coefficient j t

theorem finiteWaveform_continuous (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ)
    (hb : Continuous base) (hc : ∀ j, Continuous (coefficient j)) (z : J → ℝ) :
    Continuous (finiteWaveform base coefficient z) :=
  hb.add (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j))

theorem finiteWaveform_periodic (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ)
    (hb : Function.Periodic base 1) (hc : ∀ j, Function.Periodic (coefficient j) 1) (z : J → ℝ) :
    Function.Periodic (finiteWaveform base coefficient z) 1 := by
  intro t
  simp only [finiteWaveform,hb t,hc _ t]

private theorem periodic_fract_eq {f : ℝ → ℝ} (hp : Function.Periodic f 1) (t : ℝ) :
    f (Int.fract t) = f t := by
  simpa only [Int.fract,mul_one] using hp.sub_int_mul_eq (x := t) ⌊t⌋

private theorem periodic_positive_uniform_floor {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f 1) (hpos : ∀ t, 0 < f t) :
    ∃ a > 0, ∀ t, a ≤ f t := by
  obtain ⟨t₀,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨f t₀,hpos t₀,fun t => ?_⟩
  rw [← periodic_fract_eq hp t]
  exact hmin (unitInterval.fract_mem t)

private theorem periodic_uniform_abs_bound {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f 1) : ∃ M ≥ 0, ∀ t, |f t| ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hc.abs.continuousOn : ContinuousOn (fun t => |f t|) (Icc (0 : ℝ) 1))).bddAbove
  refine ⟨max 0 M,le_max_left _ _,fun t => ?_⟩
  rw [← periodic_fract_eq hp t]
  exact (hM ⟨Int.fract t,unitInterval.fract_mem t,rfl⟩).trans (le_max_right _ _)

/-- The finite pencil's coefficient difference is bounded uniformly in
time by a multiple of the coefficient-vector sup norm. -/
theorem finiteWaveform_difference_bound (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ)
    (hc : ∀ j, Continuous (coefficient j)) (hp : ∀ j, Function.Periodic (coefficient j) 1) :
    ∃ B ≥ 0, ∀ z w t, |finiteWaveform base coefficient z t - finiteWaveform base coefficient w t| ≤
      B*‖z-w‖ := by
  classical
  choose M hM hbound using fun j => periodic_uniform_abs_bound (hc j) (hp j)
  refine ⟨∑ j, M j,Finset.sum_nonneg (fun j _ => hM j),fun z w t => ?_⟩
  have he : finiteWaveform base coefficient z t - finiteWaveform base coefficient w t =
      ∑ j, (z j-w j)*coefficient j t := by
    simp only [finiteWaveform,← Finset.sum_sub_distrib,sub_mul,add_sub_add_left_eq_sub]
  rw [he]
  calc
    _ ≤ ∑ j, |(z j-w j)*coefficient j t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, M j*‖z-w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,mul_comm (M j)]
      have h : |z j-w j| ≤ ‖z-w‖ := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (z-w) j
      exact mul_le_mul h (hbound j t) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- A positive waveform keeps a positive uniform lower bound on a
coefficient neighborhood. -/
theorem finiteWaveform_positive_floor_near (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ)
    (hb : Continuous base) (hbp : Function.Periodic base 1)
    (hc : ∀ j, Continuous (coefficient j)) (hcp : ∀ j, Function.Periodic (coefficient j) 1)
    (z : J → ℝ) (hpos : ∀ t, 0 < finiteWaveform base coefficient z t) :
    ∃ m > 0, ∃ ρ > 0, ∀ w, ‖w-z‖ < ρ → ∀ t, m^2 ≤ finiteWaveform base coefficient w t := by
  obtain ⟨B,hB,hDiff⟩ := finiteWaveform_difference_bound base coefficient hc hcp
  obtain ⟨a,ha,hFloor⟩ := periodic_positive_uniform_floor
    (finiteWaveform_continuous base coefficient hb hc z)
    (finiteWaveform_periodic base coefficient hbp hcp z) hpos
  let m := Real.sqrt (a/2)
  let ρ := (a/2)/(B+1)
  have hBpos : 0 < B+1 := by linarith
  refine ⟨m,Real.sqrt_pos.mpr (half_pos ha),ρ,div_pos (half_pos ha) hBpos,?_⟩
  intro w hw t
  have hDist : ‖w-z‖*(B+1) < a/2 := (lt_div_iff₀ hBpos).mp hw
  have hBdist : B*‖w-z‖ < a/2 := by nlinarith only [hDist,norm_nonneg (w-z)]
  have hGap := abs_le.mp (hDiff w z t)
  rw [show m^2 = a/2 from Real.sq_sqrt (half_pos ha).le]
  linarith only [hGap.1,hBdist,hFloor t]

/-- Actual local Lipschitz continuity for the finite pencil
exponent, from the checked scalar Riccati comparison. No uniform bound
on every positive parameter vector is required. -/
theorem continuousAt_finiteWaveform_exponent {σ : ℝ} (hσ : 0 < σ)
    (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ)
    (hb : Continuous base) (hbp : Function.Periodic base 1)
    (hc : ∀ j, Continuous (coefficient j)) (hcp : ∀ j, Function.Periodic (coefficient j) 1)
    (r : (J → ℝ) → ℝ → ℝ)
    (hr : ∀ w, (∀ t, 0 < finiteWaveform base coefficient w t) →
      PositivePeriodicRiccati σ (finiteWaveform base coefficient w) (r w))
    (z : J → ℝ) (hpos : ∀ t, 0 < finiteWaveform base coefficient z t) :
    ContinuousAt (fun w => riccatiExponent (r w)) z := by
  obtain ⟨B,hB,hDiff⟩ := finiteWaveform_difference_bound base coefficient hc hcp
  obtain ⟨m,hm,ρ,hρ,hFloor⟩ := finiteWaveform_positive_floor_near base coefficient hb hbp hc hcp z hpos
  let C := (B+1)/(2*m)
  have hC : 0 < C := div_pos (by linarith) (by positivity)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min ρ (ε/C),lt_min hρ (div_pos hε hC),fun w hw => ?_⟩
  rw [dist_eq_norm] at hw
  have hwρ : ‖w-z‖ < ρ := hw.trans_le (min_le_left _ _)
  have hwε : ‖w-z‖ < ε/C := hw.trans_le (min_le_right _ _)
  have hZ : ‖z-z‖ < ρ := by simpa only [sub_self,norm_zero] using hρ
  have hWpos (t : ℝ) : 0 < finiteWaveform base coefficient w t :=
    (sq_pos_of_pos hm).trans_le (hFloor w hwρ t)
  have hh := riccatiExponent_lipschitz_of_uniform_floor hσ hm
    (mul_nonneg hB (norm_nonneg (w-z)))
    (finiteWaveform_continuous base coefficient hb hc w)
    (finiteWaveform_continuous base coefficient hb hc z)
    (hFloor w hwρ) (hFloor z hZ) (hr w hWpos) (hr z hpos) (hDiff w z)
  change dist (riccatiExponent (r w)) (riccatiExponent (r z)) < ε
  rw [Real.dist_eq]
  refine hh.trans_lt ?_
  have hW := (lt_div_iff₀ hC).mp hwε
  have hB' : B/(2*m) ≤ C := div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    B*‖w-z‖/(2*m) = ‖w-z‖*(B/(2*m)) := by ring
    _ ≤ ‖w-z‖*C := mul_le_mul_of_nonneg_left hB' (norm_nonneg _)
    _ < ε := hW

/-- The nearby-label calibration forces the same actual scalar exponent
at every point of the classical shell for a finite waveform pencil. -/
theorem common_finiteWaveform_exponent_of_nearby_labels
    {X ι : Type*} (j₀ : J) (s : X → J → ℝ) (hs : ∀ x, s x j₀ = 1)
    {σ : ℝ} (hσ : 0 < σ) (base : ℝ → ℝ) (coefficient : J → ℝ → ℝ)
    (hb : Continuous base) (hbp : Function.Periodic base 1)
    (hc : ∀ j, Continuous (coefficient j)) (hcp : ∀ j, Function.Periodic (coefficient j) 1)
    (r : (J → ℝ) → ℝ → ℝ)
    (hr : ∀ w, (∀ t, 0 < finiteWaveform base coefficient w t) →
      PositivePeriodicRiccati σ (finiteWaveform base coefficient w) (r w))
    (hpos : ∀ x t, 0 < finiteWaveform base coefficient (s x) t)
    (eigenvalue : ℕ → ι → J → ℝ) (ε δ ν : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hNear : ∀ x, ∀ᶠ n in atTop, ∃ i, ∀ j, |eigenvalue n i j-s x j| ≤ ε n)
    (hCal : ∀ᶠ n in atTop, ∀ i, |eigenvalue n i j₀-1| ≤ ε n →
      |riccatiExponent (r (eigenvalue n i))-ν n| ≤ C*|eigenvalue n i j₀-1| + δ n) :
    ∀ x y, riccatiExponent (r (s x)) = riccatiExponent (r (s y)) :=
  common_exponent_of_nearby_joint_labels j₀ s hs
    (fun z => riccatiExponent (r z))
    (fun x => continuousAt_finiteWaveform_exponent hσ base coefficient hb hbp hc hcp r hr
      (s x) (hpos x)) eigenvalue ε δ ν C hC hε hδ hNear hCal

end PeriodicAcoustic.Remark068
