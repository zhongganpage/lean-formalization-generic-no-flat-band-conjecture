import PeriodicAcoustic.Class70OpticalStripInverse
import PeriodicAcoustic.Class70PositiveStrip
import PeriodicAcoustic.Class70IndependentOpticalField
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Complex extensions of the two genuine normalized optical coordinates
with strictly positive widths chosen from the transverse profiles. -/

noncomputable section

open UnitAddTorus Set
open scoped ContDiff

namespace PeriodicAcoustic.Class70

theorem exists_positive_real_part_opticalStrip
    {a : ℝ} (ha : 0 < a) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (opticalStrip a))
    (hPer : ∀ z ∈ opticalStrip a, ∀ n : ℤ, f (z+(n : ℂ)) = f z)
    (hPos : ∀ x : ℝ, 0 < (f x).re) :
    ∃ b > 0, ∃ m > 0, opticalStrip b ⊆ opticalStrip a ∧
      ∀ z ∈ opticalStrip b, m ≤ (f z).re := by
  let F (z : Fin 3 → ℂ) := f (z 0)
  have hConvert (b : ℝ) (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (fun _ => b)) :
      z 0 ∈ opticalStrip b := abs_lt.mp (hz 0)
  have hAna : AnalyticOnNhd ℂ F (coordinateStrip (fun _ => a)) := by
    intro z hz
    exact (hf _ (hConvert a z hz)).comp (f := fun q : Fin 3 → ℂ => q 0) (x := z)
      ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have hFP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip (fun _ => a)) :
      F (z+(fun i => (n i : ℂ))) = F z := hPer _ (hConvert a z hz) (n 0)
  obtain ⟨b,hb,m,hm,hSub,hBound⟩ := exists_positive_real_part_coordinateStrip
    (fun _ => a) (fun _ => ha) F hAna hFP (fun x => hPos (x 0))
  refine ⟨b,hb,m,hm,?_,?_⟩
  · intro z hz
    exact hConvert a (fun _ => z) (hSub (fun _ => abs_lt.mpr hz))
  · intro z hz
    exact hBound (fun _ => z) (fun _ => abs_lt.mpr hz)

def complexOpticalJacobian (U : ℂ → ℂ) (L : ℝ) (z : ℂ) : ℂ :=
  (U z ^ (1/2 : ℂ))⁻¹/(L : ℂ)

theorem analyticOnNhd_complexOpticalJacobian {a : ℝ} (U : ℂ → ℂ) (L : ℝ)
    (hU : AnalyticOnNhd ℂ U (opticalStrip a)) (hPos : ∀ z ∈ opticalStrip a, 0 < (U z).re)
    (hL : 0 < L) : AnalyticOnNhd ℂ (complexOpticalJacobian U L) (opticalStrip a) := by
  intro z hz
  have hBranch : AnalyticAt ℂ (fun w : ℂ => U w ^ (1/2 : ℂ)) z := (hU z hz).cpow analyticAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl (hPos z hz)))
  have ho : U z ≠ 0 := by
    intro he
    have hp := hPos z hz
    simp only [he,Complex.zero_re,lt_self_iff_false] at hp
  exact (hBranch.inv (Complex.cpow_ne_zero_iff.mpr (Or.inl ho))).div
    analyticAt_const (Complex.ofReal_ne_zero.mpr hL.ne')

theorem complexOpticalJacobian_agrees_real
    (u : Fin 2 → UnitAddCircle → ℝ) (j : Fin 2) (U : ℂ → ℂ)
    (hU : ∀ x : ℝ, U x = (u j x : ℂ)) (hPos : ∀ y, 0 < u j y) (x : ℝ) :
    complexOpticalJacobian U (independentOpticalLength u j) x =
      (independentOpticalJacobian u j x : ℂ) := by
  have hS : ((u j x : ℂ) ^ (1/2 : ℂ)) = (Real.sqrt (u j x) : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (hPos x).le,Complex.ofReal_div]
    simp only [Complex.ofReal_one,Complex.ofReal_ofNat]
  unfold complexOpticalJacobian independentOpticalJacobian opticalJacobian
  rw [hU,hS,Complex.ofReal_div,Real.sqrt_div zero_le_one,Real.sqrt_one,one_div,Complex.ofReal_inv]
  rfl

/-- For each actual normalized optical chart there is a holomorphic inverse
on an entire smaller strip, chosen independently of every axial winding. -/
theorem exists_independentOpticalComplexChart
    (u : Fin 2 → UnitAddCircle → ℝ) (hu : ∀ j, ContDiff ℝ ∞ (fun z : ℝ => u j z))
    (hPos : ∀ j z, 0 < u j z) (j : Fin 2) (U : ℂ → ℂ) {w : ℝ} (hw : 0 < w)
    (hU : AnalyticOnNhd ℂ U (opticalStrip w))
    (hPer : ∀ z ∈ opticalStrip w, ∀ n : ℤ, U (z+(n : ℂ)) = U z)
    (hReal : ∀ x : ℝ, U x = (u j x : ℂ)) :
    ∃ a > 0, ∃ b > 0, opticalStrip a ⊆ opticalStrip w ∧
      Nonempty (ComplexOpticalChart (independentOpticalChart u hu hPos j)
        (complexOpticalJacobian U (independentOpticalLength u j)) a b) := by
  obtain ⟨s,hs,m,hm,hS,hBound⟩ :=
    exists_positive_real_part_opticalStrip hw U hU hPer (fun x => by
      rw [hReal,Complex.ofReal_re]; exact hPos j x)
  let A := complexOpticalJacobian U (independentOpticalLength u j)
  have hL : 0 < independentOpticalLength u j :=
    opticalLength_pos _ _ (hu j).continuous continuous_const (fun x => hPos j x)
      (fun _ => zero_lt_one)
  have hAAna : AnalyticOnNhd ℂ A (opticalStrip s) :=
    analyticOnNhd_complexOpticalJacobian U _ (hU.mono hS)
      (fun z hz => hm.trans_le (hBound z hz)) hL
  have hAPer (z : ℂ) (hz : z ∈ opticalStrip s) (n : ℤ) :
      A (z+(n : ℂ)) = A z := by
    simp only [A,complexOpticalJacobian,hPer z (hS hz) n]
  have hAReal (x : ℝ) : A x = (independentOpticalJacobian u j x : ℂ) :=
    complexOpticalJacobian_agrees_real u j U hReal (hPos j) x
  obtain ⟨a,ha,c,hc,hAS,hABound⟩ :=
    exists_positive_real_part_opticalStrip hs A hAAna hAPer (fun x => by
      rw [hAReal,Complex.ofReal_re]
      exact independentOpticalJacobian_pos u (fun j => (hu j).continuous) hPos j x)
  obtain ⟨b,hb,hC⟩ := exists_complexOpticalChart ha (independentOpticalChart u hu hPos j) A
    (hAAna.mono hAS) (fun z hz => hc.trans_le (hABound z hz))
    (fun z hz => hAPer z (hAS hz)) hAReal
  exact ⟨a,ha,b,hb,hAS.trans hS,hC⟩

end PeriodicAcoustic.Class70

