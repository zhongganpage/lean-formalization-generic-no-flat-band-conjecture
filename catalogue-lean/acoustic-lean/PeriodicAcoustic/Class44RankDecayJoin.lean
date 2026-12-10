import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The Class 44 branch estimates yield a single energy-uniform rank
weight with decay of order one third in the integer shift. -/

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class44

/-- At `D = H^(1/5)` the exterior error and the two estimates inside
the dangerous interval are bounded by a common multiple of
`H^(-1/3)`, uniform in energy. -/
theorem shellAverage_le_of_branch_rates
    {H E A Kout Klo Khi : ℝ} (hH : 1 ≤ H) (hA : 0 < A)
    (hKout : 0 ≤ Kout) (hKlo : 0 ≤ Klo) (hKhi : 0 ≤ Khi)
    (F : ℝ≥0∞)
    (hLow : E ≤ A*H^2 →
      let D := H^(1/5:ℝ)
      F ≤ ENNReal.ofReal (Kout*D^(-2:ℝ)+Klo*(Real.sqrt (D/H)+H^(2/3:ℝ)/H)))
    (hHigh : A*H^2 < E →
      let D := H^(1/5:ℝ)
      F ≤ ENNReal.ofReal (Kout*D^(-2:ℝ)+Khi*((Real.sqrt E)⁻¹+D/H))) :
    F ≤ ENNReal.ofReal ((Kout+2*Klo+Khi*(A^(-(1/2:ℝ))+1))*H^(-(1/3:ℝ))) := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  let D := H^(1/5:ℝ)
  let T := H^(-(1/3:ℝ))
  have hT : 0 ≤ T := Real.rpow_nonneg hHp.le _
  have hExt : D^(-2:ℝ) ≤ T := by
    dsimp only [D,T]
    rw [← Real.rpow_mul hHp.le]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hDiv : D/H = H^(-(4/5:ℝ)) := by
    dsimp only [D]
    rw [← Real.rpow_sub_one hHp.ne']
    norm_num
  by_cases hEnergy : E ≤ A*H^2
  · refine (hLow hEnergy).trans (ENNReal.ofReal_le_ofReal ?_)
    change Kout*D^(-2:ℝ)+Klo*(Real.sqrt (D/H)+H^(2/3:ℝ)/H) ≤
      (Kout+2*Klo+Khi*(A^(-(1/2:ℝ))+1))*T
    have hSqrt : Real.sqrt (D/H) ≤ T := by
      rw [hDiv,Real.sqrt_eq_rpow,← Real.rpow_mul hHp.le]
      exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
    have hLowRate : H^(2/3:ℝ)/H = T := by
      dsimp only [T]
      rw [← Real.rpow_sub_one hHp.ne']
      norm_num
    rw [hLowRate]
    have hExtra : 0 ≤ Khi*(A^(-(1/2:ℝ))+1)*T :=
      mul_nonneg (mul_nonneg hKhi (by positivity)) hT
    nlinarith only [mul_le_mul_of_nonneg_left hExt hKout,
      mul_le_mul_of_nonneg_left hSqrt hKlo,hExtra]
  · have hE : A*H^2 < E := lt_of_not_ge hEnergy
    have hAH : 0 < A*H^2 := mul_pos hA (sq_pos_of_pos hHp)
    refine (hHigh hE).trans (ENNReal.ofReal_le_ofReal ?_)
    change Kout*D^(-2:ℝ)+Khi*((Real.sqrt E)⁻¹+D/H) ≤
      (Kout+2*Klo+Khi*(A^(-(1/2:ℝ))+1))*T
    have hInv : (Real.sqrt E)⁻¹ ≤ A^(-(1/2:ℝ))*T := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg (hAH.trans hE).le]
      calc
        _ ≤ (A*H^2)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_nonpos hAH hE.le (by norm_num)
        _ = A^(-(1/2:ℝ))*H^(-1:ℝ) := by
          rw [Real.mul_rpow hA.le (sq_nonneg H),← Real.rpow_two H,← Real.rpow_mul hHp.le]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hH (by norm_num)) (Real.rpow_nonneg hA.le _)
    have hDivT : D/H ≤ T :=
      hDiv.le.trans (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
    have hExtra : 0 ≤ Klo*T := mul_nonneg hKlo hT
    nlinarith only [mul_le_mul_of_nonneg_left hExt hKout,
      mul_le_mul_of_nonneg_left hInv hKhi,mul_le_mul_of_nonneg_left hDivT hKhi,hExtra]

private theorem tendsto_int_abs_cofinite_atTop :
    Tendsto (fun h : ℤ => |(h:ℝ)|) cofinite atTop := by
  refine tendsto_atTop.mpr ?_
  intro a
  obtain ⟨n,hn⟩ := exists_nat_ge a
  apply mem_of_superset (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).compl_mem_cofinite
  intro h hh
  refine hn.trans (le_of_not_gt (fun hb => hh ?_))
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hb
  exact ⟨by exact_mod_cast hlo.le,by exact_mod_cast hhi.le⟩

/-- A uniform estimate handles the finite set of short shifts. The
two large-shift branch bounds give a nonnegative bounded weight tending
to zero off finite sets, with the cutoff independent of energy. -/
theorem exists_uniform_shellAverage_weight
    {A H₀ Kout Klo Khi Kbase : ℝ} (hA : 0 < A) (hH₀ : 1 ≤ H₀)
    (hKout : 0 ≤ Kout) (hKlo : 0 ≤ Klo) (hKhi : 0 ≤ Khi) (hKbase : 0 ≤ Kbase)
    (F : ℤ → ℝ → ℝ≥0∞)
    (hBase : ∀ h E, 0 ≤ E → F h E ≤ ENNReal.ofReal Kbase)
    (hLow : ∀ (h : ℤ) (E : ℝ), let H := |(h:ℝ)|; let D := H^(1/5:ℝ)
      H₀ ≤ H → 0 ≤ E → E ≤ A*H^2 →
        F h E ≤ ENNReal.ofReal (Kout*D^(-2:ℝ)+Klo*(Real.sqrt (D/H)+H^(2/3:ℝ)/H)))
    (hHigh : ∀ (h : ℤ) (E : ℝ), let H := |(h:ℝ)|; let D := H^(1/5:ℝ)
      H₀ ≤ H → 0 ≤ E → A*H^2 < E →
        F h E ≤ ENNReal.ofReal (Kout*D^(-2:ℝ)+Khi*((Real.sqrt E)⁻¹+D/H))) :
    ∃ w : ℤ → ℝ, (∀ h, 0 ≤ w h) ∧ (∃ C : ℝ, ∀ h, w h ≤ C) ∧
      Tendsto w cofinite (𝓝 0) ∧ ∀ h E, 0 ≤ E → F h E ≤ ENNReal.ofReal (w h) := by
  let C := Kout+2*Klo+Khi*(A^(-(1/2:ℝ))+1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let w (h : ℤ) := if H₀ ≤ |(h:ℝ)| then C*|(h:ℝ)|^(-(1/3:ℝ)) else Kbase
  refine ⟨w,?_,⟨max C Kbase,?_⟩,?_,?_⟩
  · intro h
    by_cases hh : H₀ ≤ |(h:ℝ)|
    · simpa only [w,hh,ite_true] using (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg (h:ℝ)) _))
    · simp [w,hh,hKbase]
  · intro h
    by_cases hh : H₀ ≤ |(h:ℝ)|
    · have hOne : |(h:ℝ)|^(-(1/3:ℝ)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (hH₀.trans hh)
          (show -(1/3:ℝ) ≤ 0 by norm_num)).trans_eq (Real.rpow_zero _)
      have hw := (mul_le_of_le_one_right hC hOne).trans (le_max_left C Kbase)
      simpa only [w,hh,ite_true] using hw
    · simp [w,hh]
  · have hTail : Tendsto (fun h : ℤ => C*|(h:ℝ)|^(-(1/3:ℝ))) cofinite (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using
        ((tendsto_rpow_neg_atTop (show 0 < (1/3:ℝ) by norm_num)).comp
          tendsto_int_abs_cofinite_atTop).const_mul C
    apply hTail.congr'
    filter_upwards [tendsto_atTop.mp tendsto_int_abs_cofinite_atTop H₀] with h hh
    simp [w,hh]
  · intro h E hE
    by_cases hh : H₀ ≤ |(h:ℝ)|
    · simpa only [w,hh,ite_true,C] using
        shellAverage_le_of_branch_rates (hH₀.trans hh) hA hKout hKlo hKhi
          (F h E) (hLow h E hh hE) (hHigh h E hh hE)
    · simpa only [w,hh,ite_false] using hBase h E hE

end PeriodicAcoustic.Class44
