import PeriodicAcoustic.Class41LowKineticClearance

/-! Only finitely many physical first channels meet a padded layered shell. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

/-- The physical channel projection of a padded layered shell is zero
beyond a finite symmetric interval of integer momenta. -/
theorem exists_paddedLayeredShell_finite_firstChannels
    (B F : UnitAddCircle → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b : TransversePhase) {E L : ℝ} (hpad : E+L < p*(2*Real.pi)^2) :
    ∃ I : Finset ℤ, ∀ m ∉ I,
      (firstChannelL2Projection m).comp (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
        hG hGsym p ha₀ hell b 0 E L 0).starProjection = 0 := by
  let s := 2*Real.pi
  have hs : 0 < s := by dsimp only [s]; positivity
  let r := Real.sqrt (max (E+L) 0 / a₀)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|b 0|+r)/s)
  refine ⟨Finset.Icc (-(N:ℤ)) (N:ℤ), fun m hm => ?_⟩
  have hm' : (N:ℝ) < |(m:ℝ)| := by
    by_contra! h
    have hh := abs_le.mp h
    apply hm
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  have hN' : |b 0|+r < s*(N:ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hs).mp hN
  have htri := abs_add_le (b 0+s*(m:ℝ)) (-b 0)
  rw [show b 0+s*(m:ℝ)+ -b 0 = s*(m:ℝ) by ring, abs_mul, abs_neg, abs_of_pos hs] at htri
  have hr : r < |b 0+s*(m:ℝ)| :=
    (lt_of_add_lt_add_left (show |b 0|+r < |b 0|+|b 0+s*(m:ℝ)| from by
      linarith only [hN', mul_lt_mul_of_pos_left hm' hs, htri]))
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr hr
  rw [sq_abs, show r^2 = max (E+L) 0 / a₀ from
    Real.sq_sqrt (div_nonneg (le_max_right _ _) ha₀.le)] at hsq
  have hkin : E+L < a₀*(b 0+s*(m:ℝ))^2 :=
    (le_max_left _ _).trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ ha₀).mp hsq)
  exact paddedLayeredChannel_eq_zero_of_kinetic_floor B F p hp hG hGsym hG₀ ha₀ hell b hpad m hkin

end PeriodicAcoustic.Class44
