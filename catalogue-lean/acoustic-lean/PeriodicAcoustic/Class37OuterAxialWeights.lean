import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Field

/-! Exact scalar weights in the normalized signed axial form of Class 37. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class37

/-- Axial Fourier momentum for a unit-period coordinate. -/
def axialLabelMomentum (n : ℤ) : ℝ := 2*Real.pi*(n : ℝ)

/-- The geometric mean of the magnitudes of two axial momenta. -/
def axialGeometricWeight (n m : ℤ) : ℝ := Real.sqrt |axialLabelMomentum n * axialLabelMomentum m|

/-- The normalized coefficient of the same-sign anticommutator. -/
def axialNormalizedSameSignWeight (n m : ℤ) : ℝ :=
  (|axialLabelMomentum n| + |axialLabelMomentum m|) / axialGeometricWeight n m

/-- The normalized magnitude of the real opposite-sign coupling. -/
def axialNormalizedCrossWeight (τ : ℝ) (n m : ℤ) : ℝ :=
  axialGeometricWeight n m + τ^2 / axialGeometricWeight n m

private theorem outer_magnitude_le {N : ℕ} {n : ℤ} (hn : N+1 ≤ n.natAbs) :
    (N : ℝ)+1 ≤ |(n : ℝ)| := by
  have h := (Nat.cast_le (α := ℝ)).mpr hn
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] using h

private theorem outer_label_nonzero {N : ℕ} {n : ℤ} (hn : N+1 ≤ n.natAbs) : n ≠ 0 := by
  intro h
  simp [h] at hn

theorem axialGeometricWeight_eq (n m : ℤ) :
    axialGeometricWeight n m = (2*Real.pi) * (Real.sqrt |(n : ℝ)| * Real.sqrt |(m : ℝ)|) := by
  let p := 2*Real.pi
  have hp : 0 ≤ p := by dsimp [p]; positivity
  change Real.sqrt |(p*(n : ℝ))*(p*(m : ℝ))| = _
  rw [abs_mul, abs_mul p, abs_mul p, abs_of_nonneg hp,
    show (p*|(n : ℝ)|)*(p*|(m : ℝ)|) = p^2*(|(n : ℝ)| * |(m : ℝ)|) by ring,
    Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp, Real.sqrt_mul (abs_nonneg (n : ℝ))]

private theorem sqrt_product_le_of_lower {x y K : ℝ} (hK : 0 ≤ K) (hx : K ≤ x) (hy : K ≤ y) :
    K ≤ Real.sqrt x * Real.sqrt y := by
  calc
    K = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem sqrt_ratio_sub_two_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x+y)/(Real.sqrt x*Real.sqrt y)-2 =
      (Real.sqrt x-Real.sqrt y)^2/(Real.sqrt x*Real.sqrt y) := by
  have hden : 0 < Real.sqrt x*Real.sqrt y := mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  field_simp [hden.ne']
  nlinarith only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

/-- The exact difference from `2` after normalizing the anticommutator. -/
theorem axialNormalizedSameSignWeight_sub_two_eq {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) :
    axialNormalizedSameSignWeight n m - 2 =
      (Real.sqrt |(n : ℝ)| - Real.sqrt |(m : ℝ)|)^2 /
        (Real.sqrt |(n : ℝ)| * Real.sqrt |(m : ℝ)|) := by
  have hn₀ : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hm₀ : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have hp : 0 < 2*Real.pi := by positivity
  rw [axialNormalizedSameSignWeight, axialGeometricWeight_eq, axialLabelMomentum, axialLabelMomentum,
    abs_mul, abs_mul (2*Real.pi), abs_of_pos hp, ← mul_add, mul_div_mul_left _ _ hp.ne']
  exact sqrt_ratio_sub_two_eq hn₀ hm₀

private theorem sqrt_ratio_sub_two_le {x y K : ℝ} (hK : 0 < K) (hx : K ≤ x) (hy : K ≤ y) :
    (Real.sqrt x-Real.sqrt y)^2/(Real.sqrt x*Real.sqrt y) ≤ (x-y)^2/(4*K^2) := by
  have hprod : K ≤ Real.sqrt x * Real.sqrt y := sqrt_product_le_of_lower hK.le hx hy
  have hsum : 4*K ≤ (Real.sqrt x+Real.sqrt y)^2 := by
    have h := add_le_add (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr h
    nlinarith only [hsq,Real.sq_sqrt hK.le]
  have hid : (Real.sqrt x-Real.sqrt y)^2*(Real.sqrt x+Real.sqrt y)^2 = (x-y)^2 := by
    calc
      _ = ((Real.sqrt x)^2-(Real.sqrt y)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hK.le.trans hx), Real.sq_sqrt (hK.le.trans hy)]
  apply (div_le_div_iff₀ (hK.trans_le hprod) (by positivity)).mpr
  calc
    _ = ((Real.sqrt x-Real.sqrt y)^2*(4*K))*K := by ring
    _ ≤ (x-y)^2*K := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) hK.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)

/-- The second-moment bound on the normalization defect holds for any
two outer labels. The same-sign part of the signed form uses this weight. -/
theorem axialNormalizedSameSignWeight_sub_two_bounds {N : ℕ} {n m : ℤ}
    (hn : N+1 ≤ n.natAbs) (hm : N+1 ≤ m.natAbs) :
    0 ≤ axialNormalizedSameSignWeight n m-2 ∧
      axialNormalizedSameSignWeight n m-2 ≤ |(n : ℝ)-(m : ℝ)|^2/(4*((N : ℝ)+1)^2) := by
  rw [axialNormalizedSameSignWeight_sub_two_eq (outer_label_nonzero hn) (outer_label_nonzero hm)]
  refine ⟨by positivity, ?_⟩
  apply (sqrt_ratio_sub_two_le (by positivity) (outer_magnitude_le hn) (outer_magnitude_le hm)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_abs_sub_abs_le_abs_sub (n : ℝ) (m : ℝ))

/-- Opposite axial signs turn the sum of magnitudes into the separation
of the two labels. -/
theorem abs_sub_eq_of_opposite_axial_signs {n m : ℤ}
    (hopp : (n < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < n)) :
    |(n : ℝ)-(m : ℝ)| = |(n : ℝ)|+|(m : ℝ)| := by
  rcases hopp with ⟨hn,hm⟩ | ⟨hm,hn⟩
  · have hx : (n : ℝ) < 0 := by exact_mod_cast hn
    have hy : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_neg hx, abs_of_pos hy, abs_of_neg (sub_neg.mpr (hx.trans hy))]
    ring
  · have hx : 0 < (n : ℝ) := by exact_mod_cast hn
    have hy : (m : ℝ) < 0 := by exact_mod_cast hm
    rw [abs_of_pos hx, abs_of_neg hy, abs_of_pos (sub_pos.mpr (hy.trans hx))]
    ring

/-- Opposite outer labels require a Fourier displacement of at least
twice the first retained exterior magnitude. -/
theorem opposite_outer_separation {N : ℕ} {n m : ℤ} (hn : N+1 ≤ n.natAbs) (hm : N+1 ≤ m.natAbs)
    (hopp : (n < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < n)) : 2*(N+1) ≤ (n-m).natAbs := by
  have h := add_le_add (outer_magnitude_le hn) (outer_magnitude_le hm)
  rw [← abs_sub_eq_of_opposite_axial_signs hopp] at h
  have hcast : ((2*(N+1) : ℕ) : ℝ) ≤ ((n-m).natAbs : ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    linarith only [h]
  exact_mod_cast hcast

private theorem axialGeometricWeight_lower {N : ℕ} {n m : ℤ}
    (hn : N+1 ≤ n.natAbs) (hm : N+1 ≤ m.natAbs) :
    (2*Real.pi)*((N : ℝ)+1) ≤ axialGeometricWeight n m := by
  rw [axialGeometricWeight_eq]
  exact mul_le_mul_of_nonneg_left
    (sqrt_product_le_of_lower (by positivity) (outer_magnitude_le hn) (outer_magnitude_le hm)) (by positivity)

private theorem axialGeometricWeight_upper {n m : ℤ}
    (hopp : (n < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < n)) :
    axialGeometricWeight n m ≤ Real.pi*|(n : ℝ)-(m : ℝ)| := by
  have hsum : 0 ≤ |(n : ℝ)|+|(m : ℝ)| := by positivity
  have hprod : |(n : ℝ)| * |(m : ℝ)| ≤ ((|(n : ℝ)|+|(m : ℝ)|)/2)^2 := by
    nlinarith only [sq_nonneg (|(n : ℝ)|-|(m : ℝ)|)]
  have h := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (abs_nonneg (n : ℝ)),Real.sqrt_sq (div_nonneg hsum (by norm_num))] at h
  rw [axialGeometricWeight_eq,abs_sub_eq_of_opposite_axial_signs hopp]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)).trans_eq (by ring)

/-- At height one the crossing is controlled by the source first-moment
weight `π |n-m| + 1`. -/
theorem axialNormalizedCrossWeight_one_le {N : ℕ} {n m : ℤ}
    (hn : N+1 ≤ n.natAbs) (hm : N+1 ≤ m.natAbs)
    (hopp : (n < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < n)) :
    axialNormalizedCrossWeight 1 n m ≤ Real.pi*|(n : ℝ)-(m : ℝ)|+1 := by
  have hden : 1 ≤ axialGeometricWeight n m := by
    apply le_trans _ (axialGeometricWeight_lower hn hm)
    nlinarith only [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) N,
      mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) N)]
  have hdiv : 1/axialGeometricWeight n m ≤ 1 :=
    (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by simpa only [one_mul] using hden)
  simpa only [axialNormalizedCrossWeight, one_pow] using add_le_add (axialGeometricWeight_upper hopp) hdiv

/-- At the taller height, the real crossing still costs only one Fourier
moment. The bound holds at every height up to `N+1`. -/
theorem axialNormalizedCrossWeight_le_of_height_le {N : ℕ} {n m : ℤ} {τ : ℝ}
    (hn : N+1 ≤ n.natAbs) (hm : N+1 ≤ m.natAbs) (hτ₀ : 0 ≤ τ) (hτ : τ ≤ (N : ℝ)+1)
    (hopp : (n < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < n)) :
    axialNormalizedCrossWeight τ n m ≤ (Real.pi+1/(4*Real.pi))*|(n : ℝ)-(m : ℝ)| := by
  have hden := axialGeometricWeight_lower hn hm
  have hK : 0 < (N : ℝ)+1 := by positivity
  have hp : 0 < 2*Real.pi := by positivity
  have hpos := (mul_pos hp hK).trans_le hden
  have hdiv : τ^2/axialGeometricWeight n m ≤ ((N : ℝ)+1)/(2*Real.pi) := by
    apply (div_le_div_iff₀ hpos hp).mpr
    have hsq := (sq_le_sq₀ hτ₀ hK.le).mpr hτ
    linarith only [mul_le_mul_of_nonneg_right hsq hp.le, mul_le_mul_of_nonneg_right hden hK.le]
  have hsep : 2*((N : ℝ)+1) ≤ |(n : ℝ)-(m : ℝ)| := by
    rw [abs_sub_eq_of_opposite_axial_signs hopp]
    linarith only [outer_magnitude_le hn, outer_magnitude_le hm]
  have hscaled : ((N : ℝ)+1)/(2*Real.pi) ≤ |(n : ℝ)-(m : ℝ)|/(4*Real.pi) := by
    apply (div_le_div_iff₀ hp (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hsep hp.le]
  calc
    axialNormalizedCrossWeight τ n m ≤ Real.pi*|(n : ℝ)-(m : ℝ)| + |(n : ℝ)-(m : ℝ)|/(4*Real.pi) :=
      add_le_add (axialGeometricWeight_upper hopp) (hdiv.trans hscaled)
    _ = _ := by ring

/-- A Fourier coefficient of degree at most `M` cannot cross the two
outer signs once the central cutoff is `M/2` (integer division). -/
theorem outer_opposite_coefficient_zero_of_degree {𝕜 : Type*} [Zero 𝕜] (a : ℤ → 𝕜) (M : ℕ)
    (ha : ∀ k, M < k.natAbs → a k = 0) {n m : ℤ}
    (hn : M/2+1 ≤ n.natAbs) (hm : M/2+1 ≤ m.natAbs)
    (hopp : (n < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < n)) : a (n-m) = 0 := by
  have h := opposite_outer_separation hn hm hopp
  exact ha _ (by omega)

/-- A finite quadratic sum with bandwidth `M` is bounded by the number
of possible neighbors times the squared norm of its input. -/
theorem finite_banded_quadratic_sum_le (J : Finset ℤ) (M : ℕ) (w : ℤ → ℝ) :
    (∑ r ∈ J, ∑ m ∈ J, if (r-m).natAbs ≤ M then w r*w m else 0) ≤
      (2*(M : ℝ)+1)*(∑ r ∈ J, (w r)^2) := by
  have hcard (r : ℤ) : (J.filter fun m => (r-m).natAbs ≤ M).card ≤ 2*M+1 := by
    have hsub : (J.filter fun m => (r-m).natAbs ≤ M) ⊆ Finset.Icc (r-(M : ℤ)) (r+(M : ℤ)) := by
      intro m hm
      have hz : |r-m| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Finset.mem_filter.mp hm).2
      obtain ⟨hl,hu⟩ := abs_le.mp hz
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Int.card_Icc]
    omega
  let S := ∑ r ∈ J, ∑ m ∈ J, if (r-m).natAbs ≤ M then (w r)^2 else 0
  have hS : S ≤ (2*(M : ℝ)+1)*(∑ r ∈ J, (w r)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast hcard r
  have hswap : (∑ r ∈ J, ∑ m ∈ J, if (r-m).natAbs ≤ M then (w m)^2 else 0) = S := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro m _
    rw [show m-r = -(r-m) by omega, Int.natAbs_neg]
  have hpair (r m : ℤ) : (if (r-m).natAbs ≤ M then w r*w m else 0) ≤
      ((if (r-m).natAbs ≤ M then (w r)^2 else 0) + (if (r-m).natAbs ≤ M then (w m)^2 else 0))/2 := by
    split_ifs
    · nlinarith only [sq_nonneg (w r-w m)]
    · norm_num
  calc
    _ ≤ ∑ r ∈ J, ∑ m ∈ J,
        ((if (r-m).natAbs ≤ M then (w r)^2 else 0) + (if (r-m).natAbs ≤ M then (w m)^2 else 0))/2 :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun m _ => hpair r m))
    _ = S := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib,hswap]
      change (S+S)/2 = S
      ring
    _ ≤ _ := hS

end PeriodicAcoustic.Class37
