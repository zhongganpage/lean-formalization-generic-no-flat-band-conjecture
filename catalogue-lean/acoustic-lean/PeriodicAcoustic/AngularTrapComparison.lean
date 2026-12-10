import PeriodicAcoustic.AngularTrapDirection
import PeriodicAcoustic.Class20JointDivision
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact shifted momentum comparison and preliminary division scales in
the marked anisotropic geometry. -/

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace PeriodicAcoustic

def angularTrapMomentumRelabel (L : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, p.1 + (L : ℝ) * p.2)

def angularTrapMomentumUnrelabel (L : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((L : ℝ) * p.1 + p.2, -p.1)

@[simp] theorem angularTrapMomentumUnrelabel_relabel (L : ℕ) (p : ℝ × ℝ) :
    angularTrapMomentumUnrelabel L (angularTrapMomentumRelabel L p) = p := by
  apply Prod.ext
  · change (L : ℝ) * (-p.2) + (p.1 + (L : ℝ) * p.2) = p.1
    ring
  · simp [angularTrapMomentumRelabel,angularTrapMomentumUnrelabel]

@[simp] theorem angularTrapMomentumRelabel_add (L : ℕ) (p h : ℝ × ℝ) :
    angularTrapMomentumRelabel L (p+h) = angularTrapMomentumRelabel L p + angularTrapMomentumRelabel L h := by
  apply Prod.ext
  · change -(p.2+h.2) = -p.2 + -h.2
    ring
  · change (p.1+h.1)+(L : ℝ)*(p.2+h.2) = (p.1+(L : ℝ)*p.2)+(h.1+(L : ℝ)*h.2)
    ring

theorem angularTrapMomentumRelabel_lattice (L : ℕ) (g : AngularLag) :
    angularTrapMomentumRelabel L ((g.1 : ℝ), (g.2 : ℝ)) =
      (((angularTrapRelabel L g).1 : ℝ), ((angularTrapRelabel L g).2 : ℝ)) := by
  apply Prod.ext <;> simp [angularTrapMomentumRelabel,angularTrapRelabel]

/-- A shifted physical symbol is compared at the original physical step
after pulling both the momentum and the Fourier displacement to the
marked coordinates. Thus the coordinate label does not enlarge the
physical comparison length or change any shift divisor. -/
theorem angularTrap_shifted_symbol_difference (L : ℕ) (f : ℝ × ℝ → ℂ) (p h : ℝ × ℝ) :
    let f' := f ∘ angularTrapMomentumUnrelabel L
    f' (angularTrapMomentumRelabel L p + angularTrapMomentumRelabel L h) -
      f' (angularTrapMomentumRelabel L p) = f (p+h) - f p := by
  dsimp only [Function.comp_apply]
  rw [← angularTrapMomentumRelabel_add,angularTrapMomentumUnrelabel_relabel,
    angularTrapMomentumUnrelabel_relabel]

theorem angularTrap_shifted_weighted_momentum_length (L : ℕ) (a b : ℝ) (p h : ℝ × ℝ) :
    let length : ℝ × ℝ → ℝ := fun x => Real.sqrt (a*x.1^2+b*x.2^2)
    let length' := length ∘ angularTrapMomentumUnrelabel L
    length' (angularTrapMomentumRelabel L p + angularTrapMomentumRelabel L h) = length (p+h) := by
  dsimp only [Function.comp_apply]
  rw [← angularTrapMomentumRelabel_add,angularTrapMomentumUnrelabel_relabel]

/-- The stretched fast clock Jacobian, in the stated physical coordinate
order (time, low-stiffness transverse coordinate, trapped coordinate). -/
def fastTempoScaledJacobian (r lam d ux uz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![r, lam*d*ux, d*uz; 0, 1, 0; 0, 0, 1]

/-- Direct congruence before dropping any orders in the fast clock
parameter. The transverse principal block is unchanged after correction
by the common square of the fast time derivative. -/
theorem fastTempoScaledJacobian_normalized_congruence (r lam d ux uz A₀ : ℝ) (hr : r ≠ 0) :
    let J := fastTempoScaledJacobian r lam d ux uz
    (r^2)⁻¹ • (J * Matrix.diagonal ![1,r^2*A₀,r^2] * J.transpose) =
      !![1+d^2*(lam^2*A₀*ux^2+uz^2), lam*d*A₀*ux, d*uz;
         lam*d*A₀*ux, A₀, 0;
         d*uz, 0, 1] := by
  dsimp only
  have vec₂ (a b c : ℝ) : (![a,b,c] : Fin 3 → ℝ) 2 = c := rfl
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have h₂₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₂₁ : (2 : Fin 3) ≠ 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fastTempoScaledJacobian,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_three,Matrix.diagonal_apply] <;>
    norm_num [vec₂,h₀₂,h₁₂,h₂₀,h₂₁] <;>
    field_simp [hr]
  all_goals ring

/-- Once the constant components are absorbed into the layered reference,
the remaining stationary mixed coefficient is transverse and carries λ. -/
theorem fastTempoStationary_centered_mixed (lam d A₀ bx bz γ : ℝ) :
    ((lam*d*A₀*(bx+γ),d*bz) : ℝ × ℝ) - (lam*d*A₀*bx,d*bz) = (lam*d*A₀*γ,0) := by
  apply Prod.ext
  · change lam*d*A₀*(bx+γ)-lam*d*A₀*bx = lam*d*A₀*γ
    ring
  · change d*bz-d*bz = 0
    exact sub_self _

/-- Averaging the transformed mixed entries with the clock Jacobian
weight and subtracting the constant reference retains exactly the same
anisotropic factor on the nonconstant stationary component. -/
theorem fastTempoStationary_centered_mixed_weightedMean {X : Type*} [MeasurableSpace X]
    (η : Measure X) (r ux uz : X → ℝ) (lam d A₀ bx bz γ : ℝ)
    (hx : (∫ s, r s*ux s ∂η) = bx+γ) (hz : (∫ s, r s*uz s ∂η) = bz) :
    ((∫ s, (lam*d*A₀)*(r s*ux s) ∂η), (∫ s, d*(r s*uz s) ∂η)) -
      (lam*d*A₀*bx,d*bz) = (lam*d*A₀*γ,0) := by
  rw [integral_const_mul, integral_const_mul, hx, hz]
  exact fastTempoStationary_centered_mixed lam d A₀ bx bz γ

/-- A nonzero ordinary longitudinal label retains a unit lower bound
when a folded large-carrier shift is added under the retained cutoff. -/
theorem foldedLongitudinalShift_nonzero_slow_label (N K j l : ℤ) (hN : K < N)
    (hl : l ≠ 0) (hK : |j|+|l| ≤ K) : (1 : ℤ) ≤ |N*j+l| := by
  have hl' : 1 ≤ |l| := by have := abs_pos.mpr hl; omega
  have hNp : 0 < N := by have := abs_nonneg j; omega
  by_cases hj : j = 0
  · simpa [hj] using hl'
  · have hj' : 1 ≤ |j| := by have := abs_pos.mpr hj; omega
    have hprod : N ≤ |N*j| := by
      rw [abs_mul,abs_of_pos hNp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' hNp.le
    have ht : |N*j| ≤ |N*j+l| + |l| := by
      have h := abs_add_le (N*j+l) (-l)
      rwa [add_neg_cancel_right,abs_neg] at h
    have hja := abs_nonneg j
    omega

/-- The existing joint division identity is quantitative at the real
carrier scale. Both coefficients gain the inverse of the common real
lower divisor even if either of the two separate divisors vanishes. -/
theorem realJointDivision_scale_bound (f D u : ℂ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ ≤ ‖f‖+‖D‖) :
    let V := Class20.realJointDenominator f D
    max ‖-u*star D/V‖ ‖u*star f/V‖ ≤ 2*‖u‖/μ := by
  let V := Class20.realJointDenominator f D
  have hVge := Class20.jointDenominator_norm_ge (δ := V) hμ hgap (by
    change ‖V-V‖ ≤ μ^2/4
    rw [sub_self,norm_zero]
    positivity)
  have hVp : 0 < ‖V‖ := (by positivity : 0 < μ^2/4).trans_le hVge
  have hV : ‖V‖ = ‖f‖^2+‖D‖^2 := by
    change ‖Class20.realJointDenominator f D‖ = _
    rw [Class20.realJointDenominator_eq,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hb (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : μ ≤ a+b) : μ*b ≤ 2*(a^2+b^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right h hb,sq_nonneg (a-b),sq_nonneg a,mul_nonneg ha hb]
  have hdiv (a : ℝ) (ha : μ*a ≤ 2*‖V‖) : ‖u‖*a/‖V‖ ≤ 2*‖u‖/μ := by
    apply (div_le_iff₀ hVp).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hμ).mpr
    calc
      _ = ‖u‖*(μ*a) := by ring
      _ ≤ ‖u‖*(2*‖V‖) := mul_le_mul_of_nonneg_left ha (norm_nonneg u)
      _ = _ := by ring
  apply max_le
  · rw [norm_div,norm_mul,norm_neg,norm_star]
    exact hdiv _ (by simpa only [hV] using hb ‖f‖ ‖D‖ (norm_nonneg _) (norm_nonneg _) hgap)
  · rw [norm_div,norm_mul,norm_star]
    have h := hb ‖D‖ ‖f‖ (norm_nonneg _) (norm_nonneg _) (by rwa [add_comm])
    exact hdiv _ (by simpa only [hV,add_comm (‖D‖^2)] using h)

/-- The fast-tempo and centered stationary groups have different size
gains. The first has the large R divisor, while the second keeps the
anisotropic λ gain and uses its unit longitudinal divisor. -/
theorem angularTrap_two_preliminary_division_gains
    (f₁ D₁ u₁ f₂ D₂ u₂ : ℂ) {c R M d lam : ℝ} (hc : 0 < c) (hR : 0 < R)
    (h₁ : c*R ≤ ‖f₁‖+‖D₁‖) (h₂ : c ≤ ‖f₂‖+‖D₂‖)
    (hu₁ : ‖u₁‖ ≤ M*d) (hu₂ : ‖u₂‖ ≤ M*lam*d) :
    let V₁ := Class20.realJointDenominator f₁ D₁
    let V₂ := Class20.realJointDenominator f₂ D₂
    max ‖-u₁*star D₁/V₁‖ ‖u₁*star f₁/V₁‖ ≤ 2*M*d/(c*R) ∧
    max ‖-u₂*star D₂/V₂‖ ‖u₂*star f₂/V₂‖ ≤ 2*M*lam*d/c := by
  constructor
  · apply (realJointDivision_scale_bound f₁ D₁ u₁ (mul_pos hc hR) h₁).trans
    rw [show 2*M*d = 2*(M*d) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ (by norm_num)) (mul_pos hc hR).le
  · apply (realJointDivision_scale_bound f₂ D₂ u₂ hc h₂).trans
    rw [show 2*M*lam*d = 2*(M*lam*d) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₂ (by norm_num)) hc.le

/-- Combining the label and scalar division estimates preserves both
gains with the actual stretched temporal and ordinary longitudinal
displacements. The two optical divisor comparisons are the hypotheses. -/
theorem angularTrap_division_gains_from_displacements
    (f₁ D₁ u₁ f₂ D₂ u₂ : ℂ) {c M Λ B d lam : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hΛ : 0 < Λ) {jT N K j l : ℤ}
    (hjT : jT ≠ 0) (hN : K < N) (hl : l ≠ 0) (hK : |j|+|l| ≤ K)
    (h₁ : c*|M*(jT : ℝ)/Λ| ≤ ‖f₁‖+‖D₁‖)
    (h₂ : c*|((N*j+l : ℤ) : ℝ)| ≤ ‖f₂‖+‖D₂‖)
    (hu₁ : ‖u₁‖ ≤ B*d) (hu₂ : ‖u₂‖ ≤ B*lam*d) :
    let V₁ := Class20.realJointDenominator f₁ D₁
    let V₂ := Class20.realJointDenominator f₂ D₂
    max ‖-u₁*star D₁/V₁‖ ‖u₁*star f₁/V₁‖ ≤ 2*B*d/(c*(M/Λ)) ∧
    max ‖-u₂*star D₂/V₂‖ ‖u₂*star f₂/V₂‖ ≤ 2*B*lam*d/c := by
  have ht := nonzero_fast_time_lower_displacement M Λ hM.le hΛ jT hjT
  have hz : (1 : ℝ) ≤ |((N*j+l : ℤ) : ℝ)| := by
    exact_mod_cast foldedLongitudinalShift_nonzero_slow_label N K j l hN hl hK
  have hc₁ := (mul_le_mul_of_nonneg_left ht hc.le).trans h₁
  have hc₂ := (mul_le_mul_of_nonneg_left hz hc.le).trans h₂
  rw [mul_one] at hc₂
  exact angularTrap_two_preliminary_division_gains f₁ D₁ u₁ f₂ D₂ u₂
    hc (div_pos hM hΛ) hc₁ hc₂ hu₁ hu₂

end PeriodicAcoustic
