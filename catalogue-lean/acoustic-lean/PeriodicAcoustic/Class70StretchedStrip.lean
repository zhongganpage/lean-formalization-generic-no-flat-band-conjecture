import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Fixed complex strips for the stretched layered shear and its
normalized principal perturbation. -/

noncomputable section

open Set Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

def coordinateStrip (w : Fin 3 → ℝ) : Set (Fin 3 → ℂ) :=
  {z | ∀ i, |(z i).im| < w i}

def inverseStretchedShear (ψ : Fin 2 → ℂ → ℂ) (d : ℝ) (z : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  Fin.cases (z 0) (fun i => z i.succ - (d : ℂ)*ψ i (z 0))

theorem inverseStretchedShear_transverse_displacement
    (ψ : Fin 2 → ℂ → ℂ) (d P : ℝ) (z : Fin 3 → ℂ)
    (hψ : ∀ i, ‖ψ i (z 0)‖ ≤ P) (i : Fin 2) :
    ‖inverseStretchedShear ψ d z i.succ-z i.succ‖ ≤ |d| * P := by
  simp only [inverseStretchedShear,Fin.cases_succ,sub_sub_cancel_left,norm_neg,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hψ i) (abs_nonneg d)

theorem mapsTo_inverseStretchedShear_coordinateStrip
    (ψ : Fin 2 → ℂ → ℂ) (d P : ℝ) (u w : Fin 3 → ℝ)
    (h₀ : u 0 ≤ w 0) (hWidth : ∀ j : Fin 2, u j.succ+|d| * P ≤ w j.succ)
    (hψ : ∀ i t, |t.im| < u 0 → ‖ψ i t‖ ≤ P) :
    MapsTo (inverseStretchedShear ψ d) (coordinateStrip u) (coordinateStrip w) := by
  intro z hz i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (hz 0).trans_le h₀
  · have hIm : |((d : ℂ)*ψ j (z 0)).im| ≤ |d| * P := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hψ j (z 0) (hz 0)) (abs_nonneg d)
    change |(z j.succ-(d : ℂ)*ψ j (z 0)).im| < w j.succ
    rw [Complex.sub_im]
    have hAbs : |(z j.succ).im-((d : ℂ)*ψ j (z 0)).im| ≤
        |(z j.succ).im|+|((d : ℂ)*ψ j (z 0)).im| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (z j.succ).im ((d : ℂ)*ψ j (z 0)).im
    exact (hAbs.trans_lt (add_lt_add_of_lt_of_le (hz j.succ) hIm)).trans_le (hWidth j)

theorem analyticOnNhd_inverseStretchedShear
    (ψ : Fin 2 → ℂ → ℂ) (d : ℝ) (w : Fin 3 → ℝ)
    (hψ : ∀ i, AnalyticOnNhd ℂ (ψ i) {t | |t.im| < w 0}) :
    AnalyticOnNhd ℂ (inverseStretchedShear ψ d) (coordinateStrip w) := by
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  have hCoord (j : Fin 3) : AnalyticAt ℂ (fun q : Fin 3 → ℂ => q j) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt z
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hCoord 0
  · have h : AnalyticAt ℂ (fun q : Fin 3 → ℂ => ψ j (q 0)) z :=
      (hψ j (z 0) (hz 0)).comp (f := fun q : Fin 3 → ℂ => q 0) (x := z) (hCoord 0)
    exact (hCoord j.succ).sub (analyticAt_const.mul h)

/-- Uniform bounds for the inverse shear on any fixed inner strip. -/
theorem exists_small_inverseStretchedShear_strip
    (ψ : Fin 2 → ℂ → ℂ) (P : ℝ) (hP : 0 ≤ P) (u w : Fin 3 → ℝ)
    (h₀ : u 0 ≤ w 0) (hWidth : ∀ j : Fin 2, u j.succ < w j.succ)
    (hψ : ∀ i t, |t.im| < u 0 → ‖ψ i t‖ ≤ P) :
    ∃ d₀ > 0, ∀ d ∈ Icc 0 d₀,
      MapsTo (inverseStretchedShear ψ d) (coordinateStrip u) (coordinateStrip w) := by
  let m := min (w 1-u 1) (w 2-u 2)
  have hm : 0 < m := lt_min (sub_pos.mpr (hWidth 0)) (sub_pos.mpr (hWidth 1))
  let d₀ := m/(1+P)
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
  refine ⟨d₀,hd₀,fun d hd => mapsTo_inverseStretchedShear_coordinateStrip ψ d P u w h₀ ?_ hψ⟩
  intro j
  have hdMul := (le_div_iff₀ (show 0 < 1+P by positivity)).mp hd.2
  have h : |d| * P ≤ m := by
    rw [abs_of_nonneg hd.1]
    nlinarith only [hdMul,hd.1]
  have hj : m ≤ w j.succ-u j.succ := by
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith only [h,hj]

def normalizedStretchedPerturbation
    (α : (Fin 3 → ℂ) → ℂ) (J : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (d ν : ℝ) (z : Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let x := inverseStretchedShear ψ d z
  (α x+(ν : ℂ))⁻¹ • (J x * (R x - (ν : ℂ) • Matrix.single 0 0 1) * (J x).transpose)

theorem norm_normalizedStretchedPerturbation_entry_le
    (α : (Fin 3 → ℂ) → ℂ) (J R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (d ν ε K m : ℝ) (z : Fin 3 → ℂ)
    (hν : 0 ≤ ν) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hm : 0 < m)
    (hα : m ≤ (α (inverseStretchedShear ψ d z)).re)
    (hJ : ∀ i j, ‖J (inverseStretchedShear ψ d z) i j‖ ≤ K)
    (hR : ∀ i j, ‖R (inverseStretchedShear ψ d z) i j‖ ≤ ε) (i j : Fin 3) :
    ‖normalizedStretchedPerturbation α J R ψ d ν z i j‖ ≤ (9*K^2/m)*(ν+ε) := by
  let x := inverseStretchedShear ψ d z
  let S : Matrix (Fin 3) (Fin 3) ℂ := R x - (ν : ℂ) • Matrix.single 0 0 1
  have hS (p q : Fin 3) : ‖S p q‖ ≤ ν+ε := by
    have hSingle : ‖((ν : ℂ) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ)) p q‖ ≤ ν := by
      simp only [Matrix.smul_apply,Matrix.single,Matrix.of_apply]
      split
      · rw [smul_eq_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hν]
      · simpa only [smul_zero,norm_zero] using hν
    change ‖R x p q-((ν : ℂ) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ)) p q‖ ≤ ν+ε
    exact (norm_sub_le _ _).trans (by linarith only [hR p q,hSingle])
  have hEach (p q : Fin 3) :
      ‖J x i p * S p q * J x j q‖ ≤ K*(ν+ε)*K := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (hJ i p) (hS p q) (norm_nonneg _) hK) (hJ j q)
      (norm_nonneg _) (mul_nonneg hK (add_nonneg hν hε))
  have hMul : ‖(J x * S * (J x).transpose) i j‖ ≤ 9*K^2*(ν+ε) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q : Fin 3, ∑ p : Fin 3, K*(ν+ε)*K :=
        Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun p _ => hEach p q)
      _ = _ := by norm_num; ring
  have hInv : ‖(α x+(ν : ℂ))⁻¹‖ ≤ m⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ hm
    exact (show m ≤ (α x+(ν : ℂ)).re by rw [Complex.add_re,Complex.ofReal_re]; linarith only [hα,hν]).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  calc
    _ = ‖(α x+(ν : ℂ))⁻¹‖ * ‖(J x * S * (J x).transpose) i j‖ := by
      simp only [normalizedStretchedPerturbation,Matrix.smul_apply,smul_eq_mul,norm_mul,x,S]
    _ ≤ m⁻¹ * (9*K^2*(ν+ε)) := mul_le_mul hInv hMul (norm_nonneg _) (inv_nonneg.mpr hm.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

end PeriodicAcoustic.Class70
