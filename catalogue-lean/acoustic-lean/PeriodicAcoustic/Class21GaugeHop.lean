import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The anisotropic cost of one axial Riccati gauge hop. The axial and
transverse stretch are kept distinct, as needed by Class 24. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.Class21

def scaledTransverseHop (h : ℝ) (d : Fin 2 → ℝ) (g : Fin 2 → ℤ) : Fin 2 → ℂ :=
  fun j => ((2 * Real.pi * h * d j * (g j : ℝ) : ℝ) : ℂ)

def transverseHopPath (ξ : Fin 2 → ℂ) (h : ℝ) (d : Fin 2 → ℝ) (g : Fin 2 → ℤ)
    (t : ℝ) : Fin 2 → ℂ :=
  ξ - t • scaledTransverseHop h d g

def gaugeAngularCost (d₀ : ℝ) (d K : Fin 2 → ℝ) (g : Fin 2 → ℤ) : ℝ :=
  ∑ j, (d j / d₀) * K j * |(g j : ℝ)|

private theorem scaledTransverseHop_basis (h : ℝ) (d : Fin 2 → ℝ) (g : Fin 2 → ℤ) :
    scaledTransverseHop h d g =
      ∑ j, (scaledTransverseHop h d g j) • Pi.single j (1 : ℂ) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem realFDeriv_hop_le (h : ℝ) (hh : 0 ≤ h) (d K : Fin 2 → ℝ)
    (hd : ∀ j, 0 ≤ d j) (g : Fin 2 → ℤ) (D : (Fin 2 → ℂ) →L[ℂ] ℂ)
    (hD : ∀ j, 2 * Real.pi * |(D (Pi.single j (1 : ℂ))).re| ≤ K j) :
    |(D (-scaledTransverseHop h d g)).re| ≤ h * ∑ j, d j * K j * |(g j : ℝ)| := by
  rw [scaledTransverseHop_basis, map_neg, Complex.neg_re, abs_neg, map_sum, Complex.re_sum]
  simp only [map_smul, smul_eq_mul, scaledTransverseHop, Complex.re_ofReal_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hh) (hd j))]
  calc
    _ = (h * d j * |(g j : ℝ)|) * (2 * Real.pi * |(D (Pi.single j (1 : ℂ))).re|) := by ring
    _ ≤ (h * d j * |(g j : ℝ)|) * K j :=
      mul_le_mul_of_nonneg_left (hD j) (mul_nonneg (mul_nonneg hh (hd j)) (abs_nonneg _))
    _ = _ := by ring

theorem realGaugeHopDifference_le
    (F : (Fin 2 → ℂ) → ℂ) (D : ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ)
    (ξ : Fin 2 → ℂ) (h : ℝ) (hh : 0 ≤ h) (d K : Fin 2 → ℝ)
    (hd : ∀ j, 0 ≤ d j) (g : Fin 2 → ℤ)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt F (D t) (transverseHopPath ξ h d g t))
    (hCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2 * Real.pi * |(D t (Pi.single j (1 : ℂ))).re| ≤ K j) :
    |(F ξ).re - (F (ξ - scaledTransverseHop h d g)).re| ≤
      h * ∑ j, d j * K j * |(g j : ℝ)| := by
  let v := scaledTransverseHop h d g
  let z := transverseHopPath ξ h d g
  let f (t : ℝ) := (F (z t)).re
  have hz (t : ℝ) : HasDerivAt z (-v) t := by
    change HasDerivAt ((fun _ : ℝ => ξ) - fun x => id x • scaledTransverseHop h d g)
      (-scaledTransverseHop h d g) t
    simpa only [one_smul, zero_sub] using
      (hasDerivAt_const t ξ).sub ((hasDerivAt_id t).smul_const (scaledTransverseHop h d g))
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f ((D t (-v)).re) t := by
    have hComp := ((hDiff t ht).restrictScalars ℝ).comp_hasDerivAt t (hz t)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hComp
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(D t (-v)).re‖ ≤ h * ∑ j, d j * K j * |(g j : ℝ)| := by
    rw [Real.norm_eq_abs]
    exact realFDeriv_hop_le h hh d K hd g (D t) (hCap t (Ico_subset_Icc_self ht))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hf t ht).hasDerivWithinAt) hBound
  rw [Real.norm_eq_abs, abs_sub_comm] at h
  simpa only [f, z, transverseHopPath, zero_smul, one_smul, sub_zero] using h

/-- Separate angular widths account exactly for the cost of the
gauge ratio, with axial scale `h * d₀`. -/
theorem norm_gaugeHop_le
    (F : (Fin 2 → ℂ) → ℂ) (D : ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ)
    (ξ : Fin 2 → ℂ) (h d₀ : ℝ) (hh : 0 < h) (hd₀ : 0 < d₀) (d K : Fin 2 → ℝ)
    (hd : ∀ j, 0 ≤ d j) (g : Fin 2 → ℤ)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt F (D t) (transverseHopPath ξ h d g t))
    (hCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2 * Real.pi * |(D t (Pi.single j (1 : ℂ))).re| ≤ K j) :
    ‖Complex.exp ((F ξ - F (ξ - scaledTransverseHop h d g)) / ((h * d₀ : ℝ) : ℂ))‖ ≤
      Real.exp (gaugeAngularCost d₀ d K g) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  rw [Complex.div_ofReal_re, Complex.sub_re]
  apply (div_le_iff₀ (mul_pos hh hd₀)).mpr
  refine (le_abs_self _).trans ((realGaugeHopDifference_le F D ξ h hh.le d K hd g hDiff hCap).trans_eq ?_)
  unfold gaugeAngularCost
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd₀.ne']

end PeriodicAcoustic.Class21
