import PeriodicAcoustic.BoundaryBilateralSpectralSeed
import PeriodicAcoustic.BoundaryBilateralTails
import Mathlib.Tactic

/-! The compact bilateral transfer gives a singular pencil throughout
the punctured complex plane. -/

noncomputable section

namespace PeriodicAcoustic.BoundaryBilateral

open private gaussianWeight_tail sqrtWeight_tail gaussianWeight_bound sqrtWeight_bound
  from PeriodicAcoustic.BoundaryBilateralShift

/-- The precise operator and analytic null vector properties of the
bilateral boundary countermodel. -/
def BilateralCountermodel (w : ℤ → ℝ) : Prop :=
  ∃ (ρ : ℝ) (K : Seq →L[ℂ] Seq), 0 < ρ ∧
    (∀ x n, K x n = ((w (n-1)/ρ : ℝ) : ℂ)*x (n-1)) ∧
    IsCompactOperator K ∧ IsCompactOperator K.adjoint ∧
    Function.Injective K ∧ Function.Injective K.adjoint ∧
    DenseRange K ∧ DenseRange K.adjoint ∧
    (∃ U : ℂ → Seq, AnalyticOnNhd ℂ U ({0}ᶜ : Set ℂ) ∧
      ∀ z : ℂ, z ≠ 0 → U z ≠ 0 ∧ pencil K z (U z) = 0) ∧
    ∀ x : Seq, x ≠ 0 → pencil K 1 x = 0 → ¬ (∃ S : Finset ℤ, ∀ n ∉ S, x n = 0)

theorem bilateralCountermodel_of_decaying_weights (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : ∀ n, w n ≠ 0)
    (hTail : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |w n| ≤ ε) : BilateralCountermodel w := by
  obtain ⟨ρ,hρ,x,hx0,hRec⟩ := weightedShift_exists_negative_eigenvector w M hM hw (h0 0) hTail
  have hExponential := absolutelyExponential_of_bilateral_recurrence w x hρ hRec hTail
  let v (n : ℤ) := w n/ρ
  let L := M/ρ
  have hL : 0 ≤ L := div_nonneg hM hρ.le
  have hv (n : ℤ) : |v n| ≤ L := by
    simp only [v,L,abs_div,abs_of_pos hρ]
    exact div_le_div_of_nonneg_right (hw n) hρ.le
  have hv0 (n : ℤ) : v n ≠ 0 := div_ne_zero (h0 n) hρ.ne'
  have hvTail : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |v n| ≤ ε := by
    intro ε hε
    obtain ⟨S,hS⟩ := hTail (ε*ρ) (mul_pos hε hρ)
    refine ⟨S,fun n hn => ?_⟩
    simp only [v,abs_div,abs_of_pos hρ]
    exact (div_le_iff₀ hρ).mpr (hS n hn)
  let K := weightedShift v L hL hv
  have hKernel : pencil K 1 x = 0 := by
    apply lp.ext
    funext n
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    simp only [K,pencil_coordinate,one_mul,inv_one,lp.coeFn_zero,Pi.zero_apply]
    calc
      _ = x n+(ρ : ℂ)⁻¹*((w (n-1) : ℂ)*x (n-1)+(w n : ℂ)*x (n+1)) := by
        simp only [v,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
        ring
      _ = 0 := by rw [hRec n,mul_neg,← mul_assoc,inv_mul_cancel₀ hρC,one_mul,add_neg_cancel]
  refine ⟨ρ,K,hρ,weightedShift_apply v L hL hv,
    weightedShift_isCompactOperator v L hL hv hvTail,
    weightedShift_adjoint_isCompactOperator v L hL hv hvTail,
    weightedShift_injective v L hL hv hv0,
    weightedShift_adjoint_injective v L hL hv hv0,
    weightedShift_denseRange v L hL hv hv0,
    weightedShift_adjoint_denseRange v L hL hv hv0,
    ⟨gaugeSeries x,gaugeSeries_analytic x hExponential,
      gaugeSeries_kernel v L hL hv hExponential hx0 hKernel⟩,
    pencil_one_kernel_not_finitely_supported v L hL hv hv0⟩

theorem gaussianBilateralCountermodel : BilateralCountermodel gaussianWeight :=
  bilateralCountermodel_of_decaying_weights _ 1 zero_le_one gaussianWeight_bound
    (fun n => (gaussianWeight_pos n).ne') gaussianWeight_tail

theorem sqrtBilateralCountermodel : BilateralCountermodel sqrtWeight :=
  bilateralCountermodel_of_decaying_weights _ 1 zero_le_one sqrtWeight_bound
    (fun n => (sqrtWeight_pos n).ne') sqrtWeight_tail


end PeriodicAcoustic.BoundaryBilateral
